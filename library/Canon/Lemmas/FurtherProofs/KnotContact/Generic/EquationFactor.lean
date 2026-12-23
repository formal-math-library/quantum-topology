/-
The factor of the universal equation.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Frame
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedFields
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothSections

/-!
# The factor of the universal equation

The equation of holomorphic maps for the structure of `W` is multiplied by `1 - W`, so that it is
affine in `W`.  In the complex frames along a bounded map this factor is a bounded field of
isomorphisms, with bounded inverses.

## Main definition

* `KnotContact.frameEndomorphism J B u`: a field of endomorphisms in the frames along a map.

## Main results

* `KnotContact.IsBoundedMap.isBoundedField_frameEndomorphism`: bounded fields.
* `KnotContact.IsVariedFamily.exists_factorEquiv`: the factor as an isomorphism.
-/

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily punctured fibreScaling)
open FloerAnalysis (GLUA.IsBoundedField GLUA.pointwiseOperator GLUA.coeFn_pointwiseOperator)
open ScaledHalfPlane (area)

variable {𝒯 : Set Target} {L : Set Phase} {J W : Phase → Phase →L[ℝ] Phase} {T : Target}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {X : Finset ℂ} {C : ℝ} {u : ℂ → Phase} {t₀ : Parameters}

/-- In the complex frames of a family, endomorphisms are bounded by their size in the cylindrical
metric. -/
theorem exists_norm_frame_le (h𝒯 : IsFamily 𝒯) (R : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ T ∈ 𝒯, ∀ x : Phase,
    x.2 ≠ 0 → ‖x.1‖ ≤ R → ∀ B : Phase →L[ℝ] Phase,
      ‖(complexFrame T.acs x).inverse.comp (B.comp (complexFrame T.acs x))‖ ≤
        K * ‖(fibreScaling ‖x.2‖⁻¹).comp (B.comp (fibreScaling ‖x.2‖))‖ := by
  obtain ⟨C, hC, h⟩ := exists_complexFrame_bound h𝒯 R
  refine ⟨C * (2 * C), by positivity, fun T hT x hx hxR B => ?_⟩
  obtain ⟨hi, hP⟩ := h T hT x hx hxR
  have hc : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  set S := fibreScaling ‖x.2‖⁻¹
  have hS (y : Phase) : ‖y.1‖ + ‖x.2‖⁻¹ * ‖y.2‖ = ‖(S y).1‖ + ‖(S y).2‖ := by
    simp [S, fibreScaling, norm_smul]
  have hS' (y : Phase) : fibreScaling ‖x.2‖ (S y) = y := scaleFibre_inv hc.ne' y
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set A := S.comp (B.comp (fibreScaling ‖x.2‖))
  have h1 := (hP ((complexFrame T.acs x).inverse (B (complexFrame T.acs x v)))).1
  rw [hi.self_apply_inverse, hS, inv_mul_le_iff₀ hC] at h1
  have h2 : S (B (complexFrame T.acs x v)) = A (S (complexFrame T.acs x v)) := by
    simp only [A, ContinuousLinearMap.comp_apply, hS']
  rw [h2] at h1
  have h3 : ‖S (complexFrame T.acs x v)‖ ≤ C * ‖v‖ := by
    refine le_trans ?_ (hP v).2
    rw [hS]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h4 := A.le_opNorm (S (complexFrame T.acs x v))
  refine h1.trans ?_
  calc C * (‖(A (S (complexFrame T.acs x v))).1‖ + ‖(A (S (complexFrame T.acs x v))).2‖)
      ≤ C * (2 * (‖A‖ * (C * ‖v‖))) := by
        gcongr
        have h5 := norm_fst_le (A (S (complexFrame T.acs x v)))
        have h6 := norm_snd_le (A (S (complexFrame T.acs x v)))
        have h7 : ‖A‖ * ‖S (complexFrame T.acs x v)‖ ≤ ‖A‖ * (C * ‖v‖) := by gcongr
        linarith
    _ = _ := by ring

/-- The cylindrical structure is bounded in the cylindrical metric. -/
theorem IsCylindrical.exists_norm_scaled_le (hJ : IsCylindrical J) (R : ℝ) : ∃ M : ℝ, ∀ x : Phase,
    x.2 ≠ 0 → ‖x.1‖ ≤ R → ‖(fibreScaling ‖x.2‖⁻¹).comp ((J x).comp (fibreScaling ‖x.2‖))‖ ≤ M := by
  have hK : IsCompact (closedBall (0 : Space) R ×ˢ sphere (0 : Space) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hJ.contDiffOn.continuousOn.mono
    fun x hx => ne_of_mem_of_not_mem hx.2 (by simp))
  refine ⟨M, fun x hx hxR => ?_⟩
  have hc : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have h2 : (fibreScaling ‖x.2‖⁻¹).comp ((J x).comp (fibreScaling ‖x.2‖)) =
      J (scaleFibre ‖x.2‖⁻¹ x) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := scaleFibre_inv (inv_ne_zero hc.ne') v
    rw [inv_inv] at h1
    exact (hJ.apply_scale x ‖x.2‖⁻¹ hx (inv_pos.2 hc) (scaleFibre ‖x.2‖ v)).symm.trans
      (congrArg (J (scaleFibre ‖x.2‖⁻¹ x)) h1)
  rw [h2]
  exact hM _ ⟨by simpa [scaleFibre] using hxR, by simp [scaleFibre, norm_smul, hc.ne']⟩

/-- A field of endomorphisms in the frames along a map. -/
def frameEndomorphism (J' : Phase → Phase →L[ℝ] Phase) (B : Phase → Phase →L[ℝ] Phase)
    (u : ℂ → Phase) (z : ℂ) : Vec →L[ℝ] Vec :=
  (complexFrame J' (u z)).inverse.comp ((B (u z)).comp (complexFrame J' (u z)))

/-- Along a bounded map the endomorphisms that are bounded at all scales form a bounded field. -/
theorem IsBoundedMap.isBoundedField_frameEndomorphism (h𝒯 : IsFamily 𝒯) (hT : T ∈ 𝒯)
    (hu : IsBoundedMap L X C u) {B : Phase → Phase →L[ℝ] Phase} (hB : ContinuousOn B {x | x.2 ≠ 0})
    {M : ℝ} (hM : ∀ x : Phase, x.2 ≠ 0 → ‖x.1‖ ≤ C →
      ‖(fibreScaling ‖x.2‖⁻¹).comp ((B x).comp (fibreScaling ‖x.2‖))‖ ≤ M) (w : ℂ → ℝ) :
    GLUA.IsBoundedField (area X w) (frameEndomorphism T.acs B u) := by
  obtain ⟨K, hK, h⟩ := exists_norm_frame_le h𝒯 C
  obtain ⟨_, _, hi⟩ := exists_complexFrame_bound h𝒯 C
  have hP : ContinuousOn (fun z => complexFrame T.acs (u z)) (upperHalf \ X) := fun z hz =>
    (contDiffAt_complexFrame (h𝒯.contDiffOn_acs T hT)
      (hu.fibre_ne_zero z hz)).continuousAt.comp_continuousWithinAt
        (hu.contDiffOn.continuousOn z hz)
  have hPi : ContinuousOn (fun z => (complexFrame T.acs (u z)).inverse) (upperHalf \ X) :=
    fun z hz => ContinuousAt.comp_continuousWithinAt (g := ContinuousLinearMap.inverse)
      (f := fun z => complexFrame T.acs (u z)) ((hi T hT _ (hu.fibre_ne_zero z hz)
        (hu.norm_le z hz)).1.contDiffAt_map_inverse (n := 0)).continuousAt (hP z hz)
  refine ⟨(ScaledHalfPlane.aestronglyMeasurable_of_continuousOn (hPi.clm_comp ((hB.comp
    hu.contDiffOn.continuousOn hu.fibre_ne_zero).clm_comp hP))).mono_ac
      (ScaledHalfPlane.area_absolutelyContinuous X w), K * M, ?_⟩
  filter_upwards [ScaledHalfPlane.ae_mem_area X w] with z hz
  exact (h T hT _ (hu.fibre_ne_zero z hz) (hu.norm_le z hz) _).trans
    (mul_le_mul_of_nonneg_left (hM _ (hu.fibre_ne_zero z hz) (hu.norm_le z hz)) hK)

/-- The inverse of `1 - W` for the structure of `W`. -/
theorem IsContraction.inverse_sub {J₀ W : Phase →L[ℝ] Phase} (hW : IsContraction J₀ W)
    (hJ : ∀ v, J₀ (J₀ v) = -v) : (ContinuousLinearMap.id ℝ Phase - W).inverse =
      (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ Phase - (uncayley J₀ W).comp J₀) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := (hW.uncayley_apply_eq_iff (J₀ v) _).1 rfl
  rw [hJ, map_neg] at h1
  have h2 : (ContinuousLinearMap.id ℝ Phase - W)
      ((2 : ℝ)⁻¹ • (v - uncayley J₀ W (J₀ v))) = v := by
    simp only [map_smul, map_sub, sub_apply, ContinuousLinearMap.id_apply]
    linear_combination (norm := module) -(2 : ℝ)⁻¹ • h1
  have h3 := hW.isInvertible_sub.inverse_apply_self ((2 : ℝ)⁻¹ • (v - uncayley J₀ W (J₀ v)))
  rwa [h2] at h3

/-- The structures of a family are bounded in the cylindrical metric. -/
theorem exists_norm_scaled_acs_le (h𝒯 : IsFamily 𝒯) (R : ℝ) : ∃ M : ℝ, ∀ T ∈ 𝒯, ∀ x : Phase,
    x.2 ≠ 0 → ‖x.1‖ ≤ R →
      ‖(fibreScaling ‖x.2‖⁻¹).comp ((T.acs x).comp (fibreScaling ‖x.2‖))‖ ≤ M := by
  obtain ⟨M, -, hM⟩ := (hasUniformDerivBounds_acs h𝒯 (R + 1)).exists_norm_le
  refine ⟨M, fun T hT x hx hxR => ?_⟩
  have hc : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have h1 : ‖(scaleFibre ‖x.2‖⁻¹ x).2‖ = 1 := norm_smul_inv_norm hx
  have h2 := hM ⟨_, h𝒯.scale_mem T hT _ hc⟩ (scaleFibre ‖x.2‖⁻¹ x) ⟨by rw [h1]; norm_num,
    by rw [h1]; norm_num, hxR.trans_lt (lt_add_one R)⟩
  change ‖(fibreScaling ‖x.2‖⁻¹).comp ((T.acs (scaleFibre ‖x.2‖ (scaleFibre ‖x.2‖⁻¹ x))).comp
    (fibreScaling ‖x.2‖))‖ ≤ M at h2
  rwa [scaleFibre_inv hc.ne'] at h2

variable (h : IsVariedFamily J W μ)
include h

/-- The factor `1 - W` of the equation is bounded. -/
theorem IsVariedFamily.exists_norm_sub_le (t : Parameters) : ∃ M : ℝ, ∀ x : Phase, x.2 ≠ 0 →
    ‖(fibreScaling ‖x.2‖⁻¹).comp ((ContinuousLinearMap.id ℝ Phase - (W + combine μ t) x).comp
      (fibreScaling ‖x.2‖))‖ ≤ M := by
  obtain ⟨C₁, h1, hC₁⟩ := h.exists_norm_rescale_le
  obtain ⟨C₂, h2, hC₂⟩ := h.exists_norm_rescale_combine_le
  refine ⟨1 + (C₁ + C₂ * ‖t‖), fun x hx => ?_⟩
  have hc : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have h3 : (fibreScaling ‖x.2‖⁻¹).comp ((ContinuousLinearMap.id ℝ Phase -
      (W + combine μ t) x).comp (fibreScaling ‖x.2‖)) = ContinuousLinearMap.id ℝ Phase -
        (rescale ‖x.2‖ W (scaleFibre ‖x.2‖⁻¹ x) +
          rescale ‖x.2‖ (combine μ t) (scaleFibre ‖x.2‖⁻¹ x)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : fibreScaling ‖x.2‖⁻¹ (fibreScaling ‖x.2‖ v) = v := by
      have := scaleFibre_inv (inv_ne_zero hc.ne') v
      rwa [inv_inv] at this
    simp only [rescale, scaleFibre_inv hc.ne', ContinuousLinearMap.comp_apply, sub_apply, add_apply,
      Pi.add_apply, map_sub, map_add, ContinuousLinearMap.id_apply, h1]
  have h4 : ‖(scaleFibre ‖x.2‖⁻¹ x).2‖ = 1 := norm_smul_inv_norm hx
  rw [h3]
  refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
    ((norm_add_le _ _).trans (add_le_add (hC₁ _ hc _ ?_ ?_).1 (hC₂ t _ hc _ ?_ ?_)))) <;>
    rw [h4] <;> norm_num

/-- The inverse of the factor `1 - W` of the equation is bounded. -/
theorem IsVariedFamily.exists_norm_inverse_sub_le (h𝒯 : IsFamily 𝒯) (hT : T ∈ 𝒯) {t : Parameters}
    (ht : ‖t‖ < 1) (hTt : EqOn T.acs (vary J (W + combine μ t)) punctured) (R : ℝ) :
    ∃ M : ℝ, ∀ x : Phase, x.2 ≠ 0 → ‖x.1‖ ≤ R →
      ‖(fibreScaling ‖x.2‖⁻¹).comp ((ContinuousLinearMap.id ℝ Phase -
        (W + combine μ t) x).inverse.comp (fibreScaling ‖x.2‖))‖ ≤ M := by
  obtain ⟨M₁, h1⟩ := exists_norm_scaled_acs_le h𝒯 R
  obtain ⟨M₂, h2⟩ := h.isCylindrical.exists_norm_scaled_le R
  refine ⟨‖(2 : ℝ)⁻¹‖ * (1 + M₁ * M₂), fun x hx hxR => ?_⟩
  have hc : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have h3 := (h.isContraction t ht x hx).inverse_sub (h.isCylindrical.apply_apply x hx)
  have h4 : uncayley (J x) (W x + combine μ t x) = T.acs x := (hTt hx).symm
  have h5 : (fibreScaling ‖x.2‖⁻¹).comp ((ContinuousLinearMap.id ℝ Phase -
      (W + combine μ t) x).inverse.comp (fibreScaling ‖x.2‖)) =
        (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ Phase -
          ((fibreScaling ‖x.2‖⁻¹).comp ((T.acs x).comp (fibreScaling ‖x.2‖))).comp
            ((fibreScaling ‖x.2‖⁻¹).comp ((J x).comp (fibreScaling ‖x.2‖)))) := by
    have h6 (v : Phase) : fibreScaling ‖x.2‖⁻¹ (fibreScaling ‖x.2‖ v) = v := by
      have := scaleFibre_inv (inv_ne_zero hc.ne') v
      rwa [inv_inv] at this
    have h7 (v : Phase) : fibreScaling ‖x.2‖ (fibreScaling ‖x.2‖⁻¹ v) = v :=
      scaleFibre_inv hc.ne' v
    rw [Pi.add_apply, h3, h4]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply, map_smul, map_sub,
      ContinuousLinearMap.id_apply, h6, h7]
  rw [h5, norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    ContinuousLinearMap.norm_id_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)))
      (norm_nonneg _)
  exact mul_le_mul (h1 T hT x hx hxR) (h2 x hx hxR) (norm_nonneg _)
    ((norm_nonneg _).trans (h1 T hT x hx hxR))

/-- The factor `1 - W` of the equation gives an isomorphism of the right-hand sides. -/
theorem IsVariedFamily.exists_factorEquiv (h𝒯 : IsFamily 𝒯) (hT : T ∈ 𝒯)
    (hu : IsBoundedMap L X C u) (ht₀ : ‖t₀‖ < 1)
    (hTt : EqOn T.acs (vary J (W + combine μ t₀)) punctured) (w : ℂ → ℝ) :
    ∃ e : Lp Vec 4 (area X w) ≃L[ℝ] Lp Vec 4 (area X w), ∀ g, e g =ᵐ[area X w] fun z =>
      frameEndomorphism T.acs (fun x => ContinuousLinearMap.id ℝ Phase - (W + combine μ t₀) x) u z
        (g z) := by
  have hae := ScaledHalfPlane.ae_mem_area X w
  have hWc : ∀ y : Phase, y.2 ≠ 0 → IsContraction (J y) ((W + combine μ t₀) y) :=
    h.isContraction t₀ ht₀
  obtain ⟨_, _, hi⟩ := exists_complexFrame_bound h𝒯 C
  replace hi {z : ℂ} (hz : z ∈ upperHalf \ X) :=
    (hi T hT _ (hu.fibre_ne_zero z hz) (hu.norm_le z hz)).1
  have hW₀ : ContinuousOn (W + combine μ t₀) {x | x.2 ≠ 0} :=
    h.contDiffOn_base.continuousOn.add (h.contDiffOn_combine t₀).continuousOn
  obtain ⟨M₁, hM₁⟩ := h.exists_norm_sub_le t₀
  obtain ⟨M₂, hM₂⟩ := h.exists_norm_inverse_sub_le h𝒯 hT ht₀ hTt C
  have hG₁ := hu.isBoundedField_frameEndomorphism h𝒯 hT
    (B := fun x => ContinuousLinearMap.id ℝ Phase - (W + combine μ t₀) x)
    (continuousOn_const.sub hW₀) (fun x hx _ => hM₁ x hx) w
  have hG₂ := hu.isBoundedField_frameEndomorphism h𝒯 hT
    (B := fun x => (ContinuousLinearMap.id ℝ Phase - (W + combine μ t₀) x).inverse)
    (fun x hx => ContinuousAt.comp_continuousWithinAt
      (g := ContinuousLinearMap.inverse)
      ((hWc x hx).isInvertible_sub.contDiffAt_map_inverse (n := 0)).continuousAt
        (continuousWithinAt_const.sub (hW₀ x hx))) hM₂ w
  have hinv {z : ℂ} (hz : z ∈ upperHalf \ X) (v : Phase) :
      (ContinuousLinearMap.id ℝ Phase - (W + combine μ t₀) (u z))
        ((ContinuousLinearMap.id ℝ Phase - (W + combine μ t₀) (u z)).inverse v) = v :=
    (hWc _ (hu.fibre_ne_zero z hz)).isInvertible_sub.self_apply_inverse v
  refine ⟨.equivOfInverse (GLUA.pointwiseOperator _ hG₁) (GLUA.pointwiseOperator _ hG₂)
    (fun g => by
      refine Lp.ext ?_
      filter_upwards [hae, GLUA.coeFn_pointwiseOperator _ hG₁ g,
        GLUA.coeFn_pointwiseOperator _ hG₂ (GLUA.pointwiseOperator _ hG₁ g)] with z hz h1 h2
      rw [h2, h1]
      simp only [frameEndomorphism, ContinuousLinearMap.comp_apply, (hi hz).self_apply_inverse,
        (hWc _ (hu.fibre_ne_zero z hz)).isInvertible_sub.inverse_apply_self,
        (hi hz).inverse_apply_self]) fun g => by
      refine Lp.ext ?_
      filter_upwards [hae, GLUA.coeFn_pointwiseOperator _ hG₂ g,
        GLUA.coeFn_pointwiseOperator _ hG₁ (GLUA.pointwiseOperator _ hG₂ g)] with z hz h1 h2
      rw [h2, h1]
      simp only [frameEndomorphism, ContinuousLinearMap.comp_apply, (hi hz).self_apply_inverse,
        hinv hz, (hi hz).inverse_apply_self], GLUA.coeFn_pointwiseOperator _ hG₁⟩

end KnotContact

end
