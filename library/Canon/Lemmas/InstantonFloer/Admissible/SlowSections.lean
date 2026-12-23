/-
Smooth sections over the cylinder that decay at one end and grow slowly at the other.
-/
import Canon.InstantonFloer.Admissible.Orientation.PathOperators

/-!
# Slow sections over the cylinder

The orientation operators act on the weighted Sobolev spaces `exp (-ε t) L²_k`, and also on the
smooth sections that decay exponentially towards `+∞` and grow less than every exponential towards
`-∞`.

## Main definitions

* `InstantonFloer.Admissible.weightedSections`: these sections.
* `InstantonFloer.Admissible.evalForms`: the evaluations at points.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}

variable (A) in
/-- The linear forms that evaluate a path of pairs at a time and a point of a chart. -/
def evalForms : Set (FramePairPath A → ℝ) :=
  {q | ∃ (t : ℝ) (i : A.Index) (x : Coord 3) (a : End3) (b : Fin 3 → End3), x ∈ A.domain i ∧
    q = fun u => innerEnd ((u t).1 i x) a + ∑ μ, innerEnd ((u t).2 i x μ) (b μ)}

/-- A path of pairs grows less than every exponential towards `-∞`, with all derivatives, uniformly
on each compact set of each chart. -/
def HasSubexponentialGrowth (u : FramePairPath A) : Prop :=
  ∀ η > 0, ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ A.domain i → ∀ k : ℕ, ∃ c : ℝ,
    ∀ t ≤ 0, ∀ x ∈ C,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤
          c * Real.exp (η * |t|) ∧
        ∀ μ, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤
          c * Real.exp (η * |t|)

/-- The smooth sections over the cylinder that decay exponentially towards `+∞` and grow less than
every exponential towards `-∞`. -/
def weightedSections (P : BifoldBundle A) : Set (FramePairPath A) :=
  {u | (∀ t, P.IsZeroForm (u t).1 ∧ P.IsOneForm (u t).2) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (univ ×ˢ A.domain i) ∧
      ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (univ ×ˢ A.domain i)) ∧
    InstantonWeb.IsExpSmall (Ici 0) u ∧ HasSubexponentialGrowth u}

end InstantonFloer.Admissible
