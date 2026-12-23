/-
Invertible ends as operators on the half plane with one marked point.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Fredholm
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Operator

/-!
# The half plane with one marked point

An end that is invertible after a shift by `s` gives a bijective operator on the half plane with one
marked point `a`, for the weight `|z - a| ^ (-s)`.

## Main results

* `ScaledHalfPlane.operator_eq_of_eqOn`: operators depend on terms on the half plane alone.
* `ScaledHalfPlane.weightTerm_scale_rpow`: the term of a power of the distance.
* `ScaledHalfPlane.bijective_operator_scale_rpow`: the operator of an end.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {C : ℝ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}
  {B B' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- The operator depends on the term of order zero on the half plane alone. -/
theorem operator_eq_of_eqOn (hX : IsMarking X) (hw : IsWeight X C w) (hB : IsTerm X B)
    (hB' : IsTerm X B') (h : EqOn B B' (upperHalf \ X)) :
    operator X w F B = operator X w F B' := by
  refine ContinuousLinearMap.ext fun ξ => Lp.ext ((ae_area_iff hX hw).2 ?_)
  filter_upwards [hB.operator_ae_eq hX hw ξ, hB'.operator_ae_eq hX hw ξ,
    ae_restrict_mem isClosed_upperHalf.measurableSet, ae_notMem X] with z h1 h2 h3 h4
  rw [h1, h2, symbol_apply, symbol_apply, h ⟨h3, h4⟩]

theorem scale_singleton (a z : ℂ) : scale {a} z = ‖z - a‖ := by
  simp [scale, density]

/-- The term that a power of the distance to a point takes off. -/
theorem weightTerm_scale_rpow {a z : ℂ} (hz : z ∈ upperHalf) (hza : z ≠ a) (s : ℝ) :
    (weightTerm (fun z => scale {a} z ^ s) z : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) =
      ((starRingEnd ℂ) (z - a))⁻¹ • s • ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
  have h0 : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza)
  have hp (y : ℂ) : scale {a} y ^ s = (‖y - a‖ ^ 2) ^ (s / 2) := by
    rw [scale_singleton, ← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have h1 : HasFDerivAt (fun y : ℂ => ‖y - a‖ ^ 2) _ z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a).norm_sq
  have h2 := ((h1.rpow_const (p := s / 2)
    (.inl (pow_ne_zero 2 h0.ne'))).hasFDerivWithinAt).fderivWithin (uniqueDiffOn_upperHalf z hz)
  rw [Real.rpow_sub_one (pow_ne_zero 2 h0.ne')] at h2
  have h4 : 0 < (‖z - a‖ ^ 2) ^ (s / 2) := Real.rpow_pos_of_pos (pow_pos h0 2) _
  have h5 : (‖z - a‖ : ℂ) ^ 2 = (z - a) * (starRingEnd ℂ) (z - a) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h7 : z - a ≠ 0 := sub_ne_zero.2 hza
  have h6 : (starRingEnd ℂ) (z - a) ≠ 0 := (map_ne_zero _).2 h7
  have h8 : ((z - a).re : ℂ) + (z - a).im * Complex.I = z - a := Complex.re_add_im _
  have h9 (v : ℂ) : fderivWithin ℝ (fun y : ℂ => (‖y - a‖ ^ 2) ^ (s / 2)) upperHalf z v =
      s * (‖z - a‖ ^ 2) ^ (s / 2) / ‖z - a‖ ^ 2 * ⟪z - a, v⟫ := by
    rw [h2]
    simp
    ring
  have h10 : ⟪z - a, 1⟫ = (z - a).re := by simp [Complex.inner]
  have h11 : ⟪z - a, Complex.I⟫ = (z - a).im := by
    simp [Complex.inner]
    ring
  have h12 : ((‖z - a‖ ^ 2) ^ (s / 2) : ℝ) ≠ (0 : ℂ) := Complex.ofReal_ne_zero.2 h4.ne'
  have key : (((‖z - a‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)⁻¹ *
      (((s * (‖z - a‖ ^ 2) ^ (s / 2) / ‖z - a‖ ^ 2 * (z - a).re : ℝ) : ℂ) +
        Complex.I * ((s * (‖z - a‖ ^ 2) ^ (s / 2) / ‖z - a‖ ^ 2 * (z - a).im : ℝ) : ℂ)) =
      ((starRingEnd ℂ) (z - a))⁻¹ * s := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, h5, mul_left_comm Complex.I, ← mul_add, mul_comm Complex.I, h8]
    field_simp
  rw [weightTerm, hp, funext hp, h9, h9, h10, h11, key]
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  simp [mul_assoc]

/-- The operator of an invertible end about a real point. -/
theorem bijective_operator_endTerm (hT : IsInvertibleEnd T) (a : ℝ) :
    Function.Bijective (operator {(a : ℂ)} (fun _ => 1) (realBoundary d)
      fun z => endTerm T (z - a)) := by
  obtain ⟨M, N, -, -, h⟩ := exists_affineEquiv (F := realBoundary d) (X := {0}) (w := fun _ => 1)
    (isMarking_singleton (by simp)) isWeight_one one_pos a
  have h1 : ∀ Y B F, Y = ({0} : Finset ℂ).image (fun x => ((1 : ℝ) : ℂ) * x + (a : ℂ)) →
      B = (fun z : ℂ => (((1 : ℝ) : ℂ)⁻¹) • endTerm T ((z - a) / (1 : ℝ))) →
      F = (fun s => realBoundary d ((s - a) / 1)) →
      Function.Bijective (operator Y (fun _ => 1) F B) := by
    rintro _ _ _ rfl rfl rfl
    have h2 : ⇑N ∘ operator {0} (fun _ => 1) (realBoundary d) (endTerm T) = _ ∘ M :=
      funext (h (endTerm T))
    exact (Function.Bijective.of_comp_iff _ M.bijective).1 (h2 ▸ N.bijective.comp hT.2)
  exact h1 _ _ _ (by simp) (funext fun z => by simp) rfl

/-- The operator of an end about a real point, for a weight that makes it invertible. -/
theorem bijective_operator_scale_rpow {s : ℝ}
    (hT : IsInvertibleEnd fun θ => T θ + s • ContinuousLinearMap.id ℝ (Fin d → ℂ)) (a : ℝ) :
    Function.Bijective (operator {(a : ℂ)} (fun z => scale {(a : ℂ)} z ^ (-s)) (realBoundary d)
      fun z => endTerm T (z - a)) := by
  have hX : IsMarking {(a : ℂ)} := isMarking_singleton (by simp)
  have hw := (isWeight_scale hX).rpow (-s)
  have hT' : ContinuousOn T (Icc 0 Real.pi) :=
    (hT.1.sub continuousOn_const).congr fun θ _ => (add_sub_cancel_right _ _).symm
  have hB : IsTerm {(a : ℂ)} fun z => endTerm T (z - a) :=
    (hasLimits_endTerm hT' (by simp)).isTerm hX
  obtain ⟨M, N, -, -, h⟩ := exists_weightEquiv hX hw (realBoundary d)
  have h1 := operator_eq_of_eqOn (F := realBoundary d) hX isWeight_one
    (hB.sub (isTerm_weightTerm hw hX)) ((hasLimits_endTerm hT.1 (by simp)).isTerm hX) fun z hz => by
      rw [weightTerm_scale_rpow hz.1 (by simpa using hz.2), endTerm, endTerm]
      refine ContinuousLinearMap.ext fun v => ?_
      simp [sub_eq_add_neg]
  have h2 : (operator {(a : ℂ)} (fun z => scale {(a : ℂ)} z ^ (-s)) (realBoundary d)
      fun z => endTerm T (z - a) : _ → _) =
        N.symm ∘ operator {(a : ℂ)} (fun _ => 1) (realBoundary d) (fun z =>
          endTerm (fun θ => T θ + s • ContinuousLinearMap.id ℝ (Fin d → ℂ)) (z - a)) ∘ M := by
    funext ξ
    refine N.injective ?_
    rw [h _ hB, h1, Function.comp_apply, N.apply_symm_apply, Function.comp_apply]
  rw [h2]
  exact N.symm.bijective.comp ((bijective_operator_endTerm hT a).comp M.bijective)

end ScaledHalfPlane

end
