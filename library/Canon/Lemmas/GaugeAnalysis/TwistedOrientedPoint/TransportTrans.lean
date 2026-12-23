/-
Borders are carried by products of rotations of the frames.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex

/-!
# Composites of transports of borders

## Main results

* `GaugeAnalysis.TwistedOrientation.transport_conjugateBy_congr`: a border on orienting sections is
  carried alike by rotations that agree on the charts.
* `GaugeAnalysis.TwistedOrientation.transport_conjugateBy_trans`: a border carried twice is carried by
  the product of the rotations.
-/

open scoped Manifold
open Set
open InstantonWeb FarTopology.Excision
open SingularInstanton (Border)

noncomputable section

namespace GaugeAnalysis.TwistedOrientation

section Borders

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K}
  {P : BifoldBundle A}

/-- A border on orienting sections is carried alike by rotations that agree on the charts. -/
theorem transport_conjugateBy_congr {f : Border (PairPaths A) (PairPaths A)} {D}
    (hf : f.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations A))
    {τ τ' : FrameZeroForm A} (h : ∀ i, ∀ x ∈ A.domain i, τ i x = τ' i x) :
    f.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r)) =
      f.transport (conjugateBy τ') (conjugateBy fun i r => star (τ' i r)) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  have e1 : (fun j => conjugateBy τ (ψ j)) = fun j => conjugateBy τ' (ψ j) := funext fun j => by
    have hψ : ψ j ∈ orientingSections P := hf.1 j
    refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    simp only [conjugateBy] <;>
    by_cases hx : x ∈ A.domain i
    · rw [h i x hx]
    · simp [(hψ.1 t).1.2.1 i x hx]
    · rw [h i x hx]
    · simp [(hψ.1 t).2.2.1 i x hx]
  have e2 : (fun u => Q (conjugateBy (fun i r => star (τ i r)) u)) =
      fun u => Q (conjugateBy (fun i r => star (τ' i r)) u) := funext fun u => funext fun k => by
    have hq : (fun u => Q u k) ∈ pointEvaluations A := hf.2.1 k
    obtain ⟨t, i, x, a, b, hx, e⟩ := hq
    have e' : ∀ u, Q u k = _ := fun u => congrFun e u
    simp only [e', conjugateBy, h i x hx]
  show (⟨m, n, fun j => conjugateBy τ (ψ j), fun u => Q (conjugateBy _ u), M⟩ : Border _ _) =
    ⟨m, n, fun j => conjugateBy τ' (ψ j), fun u => Q (conjugateBy _ u), M⟩
  rw [e1, e2]

/-- A border carried twice is carried by the product of the rotations. -/
theorem transport_conjugateBy_trans (f : Border (PairPaths A) (PairPaths A))
    (τ τ' : FrameZeroForm A) :
    (f.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))).transport (conjugateBy τ')
        (conjugateBy fun i r => star (τ' i r)) =
      f.transport (conjugateBy fun i r => τ' i r * τ i r)
        (conjugateBy fun i r => star (τ' i r * τ i r)) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  show (⟨m, n, fun j => conjugateBy τ' (conjugateBy τ (ψ j)),
      fun u => Q (conjugateBy _ (conjugateBy _ u)), M⟩ : Border _ _) =
    ⟨m, n, fun j => conjugateBy _ (ψ j), fun u => Q (conjugateBy _ u), M⟩
  have e : ∀ (σ σ' : FrameZeroForm A) (u : PairPaths A),
      conjugateBy σ' (conjugateBy σ u) = conjugateBy (fun i r => σ' i r * σ i r) u :=
    fun σ σ' u => by
      refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
        (funext fun i => funext fun x => funext fun μ => ?_) <;>
      simp only [conjugateBy, star_mul, mul_assoc]
  simp only [e, star_mul]

end Borders

end GaugeAnalysis.TwistedOrientation

end
