/-
First lemmas: moving Hessians on the orders of the scale.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BoundedSmooth
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Regularity

/-!
# Moving Hessians on the orders of the scale: first lemmas

## Main results

* `FarTopology.InstantonClosed.Cylinder.hasDerivAt_operator_of_weak`: derivatives in operator norm
  from weak derivatives.
-/

open Set Module MeasureTheory Filter Topology UniformSpace
open scoped ContDiff  RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M]
   [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- A path of operators is differentiable in operator norm from its weak derivatives on a dense
set, when these are given by a path of operators continuous in operator norm. -/
theorem hasDerivAt_operator_of_weak {X H S D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [AddCommGroup S]
    [Module ℝ S] {d : D → X} (hd : DenseRange d) {i : S →ₗ[ℝ] H} (hi : DenseRange i)
    {T T' : ℝ → X →L[ℝ] H} (hc : Continuous T')
    (h : ∀ u φ t, HasDerivAt (fun s => ⟪T s (d u), i φ⟫) ⟪T' t (d u), i φ⟫ t) (t : ℝ) :
    HasDerivAt T (T' t) t := by
  set G := fun t => T 0 + ∫ r in (0 : ℝ)..t, T' r with hG
  have hGd : ∀ t, HasDerivAt G (T' t) t := fun t =>
    ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have heq : T = G := funext fun t => ContinuousLinearMap.ext fun x => by
    refine hd.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
    have h1 : ∀ r, HasDerivAt (fun r => T r (d u)) (T' r (d u)) r :=
      hasDerivAt_of_weak hi (L := ContinuousLinearMap.id ℝ H) Function.injective_id
        (hc.clm_apply continuous_const) (h u)
    have h2 : ∀ r, HasDerivAt (fun r => G r (d u)) (T' r (d u)) r := fun r =>
      (ContinuousLinearMap.apply ℝ H (d u)).hasFDerivAt.comp_hasDerivAt r (hGd r)
    have h3 := is_const_of_deriv_eq_zero (fun r => ((h1 r).fun_sub (h2 r)).differentiableAt)
      (fun r => ((h1 r).fun_sub (h2 r)).deriv.trans (sub_self _)) t 0
    simpa [hG, sub_eq_zero] using h3
  exact heq ▸ hGd t

end FarTopology.InstantonClosed.Cylinder
