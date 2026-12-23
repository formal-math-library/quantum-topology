/-
Arcs in general position to each other and to vertical lines.
-/
import Canon.Diagram.Plane
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Arcs in general position

Arcs of the plane that cross transversally have finitely many crossings, and almost every vertical
line is nowhere tangent to finitely many arcs.

## Main results

* `FurtherTheory.GoldmanTuraev.finite_arc_crossings`.
* `FurtherTheory.GoldmanTuraev.exists_transverse_abscissa`.
-/

open Set Filter Topology MeasureTheory
open Diagram (planeDet)

noncomputable section

namespace FurtherTheory.GoldmanTuraev

/-- Near a transverse crossing two curves have no other one. -/
theorem eventually_ne_of_planeDet_ne_zero {X Y : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v w : EuclideanSpace ℝ (Fin 2)} {z : ℝ × ℝ} (hX : HasDerivAt X v z.1)
    (hY : HasDerivAt Y w z.2) (hd : planeDet v w ≠ 0) : ∀ᶠ p in 𝓝[≠] z, X p.1 ≠ Y p.2 := by
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w with hL
  have hF : HasFDerivAt (fun p : ℝ × ℝ => X p.1 - Y p.2) L z := by
    refine ((hX.hasFDerivAt.comp z hasFDerivAt_fst).sub
      (hY.hasFDerivAt.comp z hasFDerivAt_snd)).congr_fderiv ?_
    ext <;> simp [hL]
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith L.toLinearMap
    (LinearMap.ker_eq_bot'.2 fun x hx => by
      have h1 : x.1 * v 0 - x.2 * w 0 = 0 := by simpa [hL] using congrArg (fun v => v 0) hx
      have h2 : x.1 * v 1 - x.2 * w 1 = 0 := by simpa [hL] using congrArg (fun v => v 1) hx
      have e1 : x.1 * planeDet v w = 0 := by
        simp only [planeDet]
        linear_combination w 1 * h1 - w 0 * h2
      have e2 : x.2 * planeDet v w = 0 := by
        simp only [planeDet]
        linear_combination v 1 * h1 - v 0 * h2
      exact Prod.ext ((mul_eq_zero.1 e1).resolve_right hd) ((mul_eq_zero.1 e2).resolve_right hd))
  filter_upwards [hF.eventually_ne ⟨K, hK⟩ (c := 0)] with p hp using sub_ne_zero.1 hp

/-- **Transverse arcs have finitely many crossings.** -/
theorem finite_arc_crossings {X X' Y Y' : ℝ → EuclideanSpace ℝ (Fin 2)} (hX : Continuous X)
    (hY : Continuous Y) (hX' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt X (X' t) t)
    (hY' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Y (Y' t) t)
    (hcross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, X s = Y t →
      s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 ∧ planeDet (X' s) (Y' t) ≠ 0) :
    {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ X z.1 = Y z.2}.Finite := by
  refine ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq (hX.comp continuous_fst)
    (hY.comp continuous_snd))).finite (isDiscrete_iff_nhdsNE.2 fun z hz => ?_)
  obtain ⟨h1, h2, hd⟩ := hcross _ hz.1.1 _ hz.1.2 hz.2
  rw [inf_principal_eq_bot]
  filter_upwards [eventually_ne_of_planeDet_ne_zero (hX' _ h1) (hY' _ h2) hd] with p hp hmem
    using hp hmem.2

/-- **Transverse vertical lines.**  In every interval there is an abscissa outside a given finite
set at which finitely many arcs are nowhere vertical. -/
theorem exists_transverse_abscissa {ι : Type*} [Finite ι]
    {X X' : ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hX : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (X i) (X' i t) t) {bad : Set ℝ} (hbad : bad.Finite)
    {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, x ∉ bad ∧ ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, X i t 0 = x → X' i t 0 ≠ 0 := by
  have hcrit : ∀ i, volume ((fun u => X i u 0) '' {u ∈ Ioo (0 : ℝ) 1 | X' i u 0 = 0}) = 0 :=
    fun i => addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun u hu => ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt u
        (hX i u hu.1)).hasFDerivAt.hasFDerivWithinAt)
      fun u hu => by simp [hu.2, ContinuousLinearMap.det]
  obtain ⟨x, hx, hxN⟩ : ∃ x ∈ Ioo a b,
      x ∉ bad ∪ ⋃ i, (fun u => X i u 0) '' {u ∈ Ioo (0 : ℝ) 1 | X' i u 0 = 0} := by
    refine Set.not_subset.1 fun hsub => ?_
    have h := measure_mono (μ := volume) hsub
    rw [measure_union_null (hbad.measure_zero volume) (measure_iUnion_null hcrit), Real.volume_Ioo,
      nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    linarith
  exact ⟨x, hx, fun h => hxN (Or.inl h), fun i t ht hu h0 => hxN (Or.inr
    (mem_iUnion.2 ⟨i, t, ⟨ht, h0⟩, hu⟩))⟩

end FurtherTheory.GoldmanTuraev

end
