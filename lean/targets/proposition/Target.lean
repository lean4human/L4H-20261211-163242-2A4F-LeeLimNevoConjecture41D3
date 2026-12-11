import Mathlib

/-- A finite abstract simplicial complex whose vertex set is exactly `Fin n`. -/
def LeeLimNevoThreeTorusIsComplex {n : ℕ} (K : Finset (Finset (Fin n))) : Prop :=
  ∅ ∈ K ∧
  (∀ v : Fin n, {v} ∈ K) ∧
  (∀ s ∈ K, ∀ t : Finset (Fin n), t ⊆ s → t ∈ K)

/-- Increasing lists enumerate the oriented simplices used to evaluate cochains. -/
def LeeLimNevoThreeTorusIsSimplex {n : ℕ} (K : Finset (Finset (Fin n))) (k : ℕ)
    (vertices : List (Fin n)) : Prop :=
  vertices.length = k + 1 ∧
  vertices.Pairwise (fun v w => v < w) ∧
  vertices.toFinset ∈ K

abbrev LeeLimNevoThreeTorusCochain (n : ℕ) := List (Fin n) → ℚ

/-- The alternating face sum on an increasing list of vertices. -/
def leeLimNevoThreeTorusCoboundary {n : ℕ} (f : LeeLimNevoThreeTorusCochain n)
    (vertices : List (Fin n)) : ℚ :=
  (Finset.range vertices.length).sum (fun i =>
    (-1 : ℚ) ^ i * f (vertices.eraseIdx i))

def LeeLimNevoThreeTorusIsCocycle {n : ℕ} (K : Finset (Finset (Fin n))) (k : ℕ)
    (f : LeeLimNevoThreeTorusCochain n) : Prop :=
  ∀ vertices, LeeLimNevoThreeTorusIsSimplex K (k + 1) vertices →
    leeLimNevoThreeTorusCoboundary f vertices = 0

/-- Equality modulo rational coboundaries in ordinary cohomology. -/
def LeeLimNevoThreeTorusCohomologous {n : ℕ} (K : Finset (Finset (Fin n))) (k : ℕ)
    (f g : LeeLimNevoThreeTorusCochain n) : Prop :=
  match k with
  | 0 => ∀ vertices, LeeLimNevoThreeTorusIsSimplex K 0 vertices → f vertices = g vertices
  | j + 1 => ∃ b : LeeLimNevoThreeTorusCochain n,
      ∀ vertices, LeeLimNevoThreeTorusIsSimplex K (j + 1) vertices →
        f vertices - g vertices = leeLimNevoThreeTorusCoboundary b vertices

/-- Iterated Alexander–Whitney cup product of degree-one cochains.
    The empty product represents the unit. -/
def leeLimNevoThreeTorusCupMonomial {n : ℕ} (g : Fin 3 → LeeLimNevoThreeTorusCochain n) :
    List (Fin 3) → List (Fin n) → ℚ
  | [], _ => 1
  | i :: is, v :: w :: vs => g i [v, w] * leeLimNevoThreeTorusCupMonomial g is (w :: vs)
  | _ :: _, _ => 0

abbrev LeeLimNevoThreeTorusExteriorIndex (k : ℕ) := {s : Finset (Fin 3) // s.card = k}

def leeLimNevoThreeTorusMonomial {n k : ℕ} (g : Fin 3 → LeeLimNevoThreeTorusCochain n)
    (s : LeeLimNevoThreeTorusExteriorIndex k) : LeeLimNevoThreeTorusCochain n :=
  leeLimNevoThreeTorusCupMonomial g (([0, 1, 2] : List (Fin 3)).filter
    (fun i => decide (i ∈ s.val)))

noncomputable def leeLimNevoThreeTorusLinearCombination {n : ℕ}
    (g : Fin 3 → LeeLimNevoThreeTorusCochain n) (k : ℕ)
    (a : LeeLimNevoThreeTorusExteriorIndex k → ℚ) : LeeLimNevoThreeTorusCochain n :=
  fun vertices => Finset.univ.sum (fun s : LeeLimNevoThreeTorusExteriorIndex k =>
    a s * leeLimNevoThreeTorusMonomial g s vertices)

/-- The ordered cup monomials in three degree-one classes form a basis in every degree.
    Graded commutativity over the rationals makes the resulting ring exterior.
    The empty subset gives the unit and there are no basis indices above degree three. -/
def LeeLimNevoThreeTorusHasRing {n : ℕ} (K : Finset (Finset (Fin n))) : Prop :=
  ∃ g : Fin 3 → LeeLimNevoThreeTorusCochain n,
    (∀ i, LeeLimNevoThreeTorusIsCocycle K 1 (g i)) ∧
    (∀ (k : ℕ) (s : LeeLimNevoThreeTorusExteriorIndex k),
      LeeLimNevoThreeTorusIsCocycle K k (leeLimNevoThreeTorusMonomial g s)) ∧
    (∀ (k : ℕ) (f : LeeLimNevoThreeTorusCochain n),
      LeeLimNevoThreeTorusIsCocycle K k f →
      ∃! a : LeeLimNevoThreeTorusExteriorIndex k → ℚ,
        LeeLimNevoThreeTorusCohomologous K k f (leeLimNevoThreeTorusLinearCombination g k a))

/-- Lee–Lim–Nevo, Conjecture 4.1 for the three-torus. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (K : Finset (Finset (Fin n))),
    LeeLimNevoThreeTorusIsComplex K →
    LeeLimNevoThreeTorusHasRing K →
    15 ≤ n
