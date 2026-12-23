/-
The framing of the standard end link against the contact framing of its Legendrian model.
-/
import Canon.Lemmas.Lasagna.SphereSquare.EndLinkModel.LegendrianModel
import Canon.Lemmas.Legendrian.FramedPushoff

/-!
# Framed linking of the standard link and its Legendrian model

The strands of the standard link are isotopic to those of the Legendrian model as framed knots,
with the vertical field on the latter.  A meridian does not know the number of strands.  So the
difference of the two framed linkings is bounded in terms of the number of meridians alone.

## Main results

* `Lasagna.EndLinkModel.componentKnot_strand_isotopicB`: the strands.
* `Lasagna.EndLinkModel.exists_framedLinking_bound`: the bound.
-/

open scoped Manifold ContDiff Real Topology
open Knot Filter
open Diagram (vertical)
open Real (smoothTransition)

noncomputable section

namespace Lasagna.EndLinkModel

/-! ### The deformed torus of the strands -/

/-- The torus of the strands moved by the deformation at a parameter. -/
def deformedTorus (q : ℝ × (ℝ × ℝ)) : EuclideanSpace ℝ (Fin 3) :=
  contactDeform q.1 (torusMap strandRadius q.2)

/-- The radius of the strands is below one in absolute value. -/
theorem abs_strandRadius_lt : |strandRadius| < 1 := by
  rw [abs_of_pos strandRadius_pos.1]
  linarith [strandRadius_pos.2]

/-- The deformed torus is smooth. -/
theorem contDiff_deformedTorus : ContDiff ℝ ∞ deformedTorus :=
  contDiff_contactDeform contDiff_fst ((contDiff_torusMap abs_strandRadius_lt).comp contDiff_snd)

/-- The derivative of the deformed torus along a curve at a fixed parameter. -/
theorem hasDerivAt_deformedTorus (u : ℝ) {x : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {r : ℝ}
    (hx : HasDerivAt x v r) :
    HasDerivAt (fun s => deformedTorus (u, x s)) (fderiv ℝ deformedTorus (u, x r) (0, v)) r :=
  HasFDerivAt.comp_hasDerivAt (l := deformedTorus) r
    (contDiff_deformedTorus.differentiable (by simp) (u, x r)).hasFDerivAt
    ((hasDerivAt_const r u).prodMk hx)

/-- The derivative along the line through a point. -/
theorem hasDerivAt_line (x v : ℝ × ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

/-- The deformed torus is immersed. -/
theorem fderiv_deformedTorus_ne_zero {u : ℝ} (hu : 0 ≤ u) (x : ℝ × ℝ) {v : ℝ × ℝ} (hv : v ≠ 0) :
    fderiv ℝ deformedTorus (u, x) (0, v) ≠ 0 := by
  have h := ((contDiff_torusMap abs_strandRadius_lt).differentiable (by simp)
    x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line x v) (by simp)
  have hne : deriv (fun s : ℝ => torusMap strandRadius (x + s • v)) 0 ≠ 0 := by
    intro h0
    refine hv (fderiv_torusMap_injective abs_strandRadius_lt strandRadius_pos.1.ne' x
      ((h.deriv.symm.trans h0).trans (map_zero _).symm))
  have h2 := deriv_contactDeform_ne_zero hu h.differentiableAt hne
  have h3 := (hasDerivAt_deformedTorus u (hasDerivAt_line x v)).deriv
  simp only [zero_smul, add_zero] at h3
  rw [← h3]
  exact h2

/-- Before the deformation it is the torus. -/
theorem fderiv_deformedTorus_zero (x v : ℝ × ℝ) :
    fderiv ℝ deformedTorus (0, x) (0, v) = fderiv ℝ (torusMap strandRadius) x v := by
  have h := ((contDiff_torusMap abs_strandRadius_lt).differentiable (by simp)
    x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line x v) (by simp)
  have h3 := (hasDerivAt_deformedTorus 0 (hasDerivAt_line x v)).deriv
  simp only [deformedTorus, contactDeform_zero, zero_smul, add_zero] at h3
  exact h3.symm.trans h.deriv

/-- The value of the contact form on a velocity of the deformed torus at the parameter one. -/
theorem deformedTorus_contact (x v : ℝ × ℝ) :
    ∃ K > 0, fderiv ℝ deformedTorus (1, x) (0, v) 2 -
      deformedTorus (1, x) 1 * fderiv ℝ deformedTorus (1, x) (0, v) 0 = K * v.2 := by
  have hx := hasDerivAt_line x v
  have h1 : HasDerivAt (fun s : ℝ => (x + s • v).1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add x.1
  have h2 : HasDerivAt (fun s : ℝ => (x + s • v).2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add x.2
  have h := deriv_contact_pagePoint h1 (h2.cos.const_mul strandRadius)
    (h2.sin.const_mul strandRadius) fun s => norm_torusMap_lt abs_strandRadius_lt _
  have h3 := (hasDerivAt_deformedTorus 1 hx).deriv
  simp only [zero_smul, add_zero] at h3
  simp only [deformedTorus, torusMap] at h3
  rw [h3] at h
  simp only [zero_smul, add_zero] at h
  refine ⟨2 / ((1 + turnRe x.1 ⟨strandRadius * Real.cos x.2, strandRadius * Real.sin x.2⟩) ^ 2 +
    turnIm x.1 ⟨strandRadius * Real.cos x.2, strandRadius * Real.sin x.2⟩ ^ 2) *
      strandRadius ^ 2, ?_, ?_⟩
  · have := one_add_turnRe_pos x.1 (norm_torusMap_lt abs_strandRadius_lt x.2)
    have := strandRadius_pos.1
    positivity
  · refine h.trans ?_
    set D := 2 / ((1 + turnRe x.1 ⟨strandRadius * Real.cos x.2, strandRadius * Real.sin x.2⟩) ^ 2 +
      turnIm x.1 ⟨strandRadius * Real.cos x.2, strandRadius * Real.sin x.2⟩ ^ 2)
    linear_combination (D * (strandRadius ^ 2 * v.2 - 3 * v.1 * strandRadius ^ 2)) *
      Real.sin_sq_add_cos_sq x.2 - 3 * D * v.1 * strandRadius_sq

variable {k₁ k₂ : ℕ} (σ : Fin k₁ ⊕ Fin k₂ → Bool)

/-- **The strands are isotopic as framed knots.** -/
theorem componentKnot_strand_isotopicB (a : Fin k₁) :
    ((standardFramed k₁ k₂ σ).componentKnot (finSumFinEquiv (.inl a))).IsotopicB
      ((isLegendrian_legendrianModel σ).verticalFramed.componentKnot
        (finSumFinEquiv (.inl a))) := by
  set c := signOf (σ (.inl a))
  set φ := strandPhase k₂ a
  have hc : c ≠ 0 := by rcases signOf_eq (σ (.inl a)) with e | e <;> simp [c, e]
  set D : ℝ → ℝ := fun u => smoothTransition (2 * u)
  set B : ℝ → ℝ := fun u => smoothTransition (2 * u - 1)
  have hD : ContDiff ℝ ∞ D := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hB : ContDiff ℝ ∞ B := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => (D p.1, (c * p.2, φ)) :=
    (hD.comp contDiff_fst).prodMk ((contDiff_const.mul contDiff_snd).prodMk contDiff_const)
  have hγ : ∀ u θ : ℝ, HasDerivAt (fun s => deformedTorus (u, (c * s, φ)))
      (fderiv ℝ deformedTorus (u, (c * θ, φ)) (0, (c, 0))) θ := fun u θ =>
    hasDerivAt_deformedTorus u ((((hasDerivAt_id θ).const_mul c).congr_deriv (mul_one c)).prodMk
      (hasDerivAt_const θ φ))
  have hcomp : ∀ u, (fun s => deformedTorus (u, (c * s, φ))) =
      stageCurve σ (1 - u) (.inl a) := fun u => by
    funext s
    simp [stageCurve, stageAngle, stagePage, deformedTorus, torusMap, c, φ]
  have hper : ∀ θ, ∃ k : ℤ, c * (θ + 2 * π) = c * θ + k * (2 * π) :=
    signOf_mul_add_two_pi (σ (.inl a))
  refine FramedLink.isotopic_of_family _ _ (fun u _ θ => deformedTorus (D u, (c * θ, φ)))
    (fun u _ θ => (1 - B u) • fderiv ℝ deformedTorus (D u, (c * θ, φ)) (0, (0, 1)) +
      B u • vertical) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ => contDiff_deformedTorus.comp hq
  · intro _
    exact ((contDiff_const.sub (hB.comp contDiff_fst)).smul
      (((contDiff_deformedTorus.fderiv_right (m := ∞) (by simp)).comp hq).clm_apply
        contDiff_const)).add ((hB.comp contDiff_fst).smul contDiff_const)
  · intro u _ _
    show Function.Periodic (fun s => deformedTorus (D u, (c * s, φ))) _
    rw [hcomp]
    exact stageCurve_periodic σ _ _
  · intro u _ _ t
    show deriv (fun s => deformedTorus (D u, (c * s, φ))) t ≠ 0
    rw [hcomp]
    exact deriv_stageCurve_ne_zero σ (sub_le_self _ (smoothTransition.nonneg _)) _ _
  · intro u _ i j s t h
    refine ⟨Subsingleton.elim i j, ?_⟩
    have h1 : stageCurve σ (1 - D u) (.inl a) s = stageCurve σ (1 - D u) (.inl a) t := by
      simpa only [← congrFun (hcomp (D u))] using h
    exact (stageCurve_injective σ (sub_le_self _ (smoothTransition.nonneg _)) _ _ s t h1).2
  · intro u _ _ θ
    obtain ⟨k, hk⟩ := hper θ
    have hT : deformedTorus =
        fun q : ℝ × ℝ × ℝ => deformedTorus (q + (0, ((k : ℝ) * (2 * π), 0))) := funext fun q => by
      simp only [deformedTorus, Prod.fst_add, Prod.snd_add, add_zero]
      rw [show q.2 + ((k : ℝ) * (2 * π), 0) =
        (q.2.1 + k * (2 * π), q.2.2 + ((0 : ℤ) : ℝ) * (2 * π)) by simp [Prod.ext_iff],
        torusMap_add_int_mul]
    have e : fderiv ℝ deformedTorus (D u, (c * θ + k * (2 * π), φ)) =
        fderiv ℝ deformedTorus (D u, (c * θ, φ)) := by
      conv_rhs => rw [hT, fderiv_comp_add_right]
      simp
    simp only [hk, e]
  · intro u _ _ t r h
    rw [(hγ (D u) t).deriv] at h
    rcases eq_or_lt_of_le (smoothTransition.nonneg (2 * u - 1)) with hb | hb
    · simp only [B, ← hb, sub_zero, one_smul, zero_smul, add_zero, ← map_smul] at h
      refine fderiv_deformedTorus_ne_zero (u := D u) (smoothTransition.nonneg _) (c * t, φ)
        (v := (0, 1) - r • (c, 0)) (by simp [Prod.ext_iff]) ?_
      rw [show ((0 : ℝ), ((0, 1) - r • (c, 0) : ℝ × ℝ)) = (0, (0, 1)) - r • (0, (c, 0)) by
        simp, map_sub, h, sub_self]
    · have hu : D u = 1 := by
        refine smoothTransition.one_of_one_le ?_
        by_contra hlt
        exact hb.ne' (smoothTransition.zero_of_nonpos (by linarith))
      simp only [hu] at h
      obtain ⟨K, hK, hV⟩ := deformedTorus_contact (c * t, φ) (0, 1)
      obtain ⟨K', -, hW⟩ := deformedTorus_contact (c * t, φ) (c, 0)
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simp [vertical] at e0 e2
      have hb1 : B u ≤ 1 := smoothTransition.le_one _
      have hzero : (1 - B u) * K + B u = 0 := by
        linear_combination e2 - deformedTorus (1, (c * t, φ)) 1 * e0 - (1 - B u) * hV + r * hW
      rcases eq_or_lt_of_le hb1 with h1 | h1
      · rw [h1] at hzero
        norm_num at hzero
      · nlinarith [mul_pos (sub_pos.2 h1) hK]
  · intro _ θ
    show deformedTorus (D 0, (c * θ, φ)) = standardCurve σ _ θ
    simp [deformedTorus, D, contactDeform_zero, standardCurve, componentPath, componentRadius,
      strandRadius, c, φ]
  · intro _ θ
    show _ = standardVec σ _ θ
    have h0 : B 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    simp [D, h0, fderiv_deformedTorus_zero, standardVec, componentPath, componentRadius,
      componentDirection, strandRadius, c, φ]
  · intro _ θ
    show deformedTorus (D 1, (c * θ, φ)) = legendrianModel σ _ θ
    rw [congrFun (hcomp (D 1))]
    simp [D, legendrianModel_apply, Real.smoothTransition.one_of_one_le]
  · intro _ θ
    show _ = vertical
    have h1 : B 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
    simp [h1]

/-- The signs of the meridians alone. -/
def meridianSigns : Fin 0 ⊕ Fin k₂ → Bool := Sum.elim Fin.elim0 fun b => σ (.inr b)

/-- A meridian does not know the strands. -/
theorem pushoff_meridian (b : Fin k₂) (δ : ℝ) :
    linkingIntegral ((standardFramed k₁ k₂ σ).toFun (finSumFinEquiv (.inr b)))
        ((standardFramed k₁ k₂ σ).pushoff (finSumFinEquiv (.inr b)) δ) =
      linkingIntegral ((standardFramed 0 k₂ (meridianSigns σ)).toFun (finSumFinEquiv (.inr b)))
        ((standardFramed 0 k₂ (meridianSigns σ)).pushoff (finSumFinEquiv (.inr b)) δ) ∧
    linkingIntegral ((isLegendrian_legendrianModel σ).verticalFramed.toFun (finSumFinEquiv (.inr b)))
        ((isLegendrian_legendrianModel σ).verticalFramed.pushoff (finSumFinEquiv (.inr b)) δ) =
      linkingIntegral ((isLegendrian_legendrianModel (meridianSigns σ)).verticalFramed.toFun
          (finSumFinEquiv (.inr b)))
        ((isLegendrian_legendrianModel (meridianSigns σ)).verticalFramed.pushoff
          (finSumFinEquiv (.inr b)) δ) := by
  constructor <;> refine congrArg₂ linkingIntegral ?_ (funext fun t => ?_) <;>
    simp only [FramedLink.pushoff, standardFramed, Link.IsLegendrian.verticalFramed,
      FramedLink.withFraming, legendrianModel_apply, Equiv.symm_apply_apply] <;>
    rfl

/-- **The framed linking of the standard link and the linking of the vertical push-off of its
Legendrian model differ by a bound in the number of meridians alone.** -/
theorem exists_framedLinking_bound (k₂ : ℕ) :
    ∃ C : ℤ, ∀ (k₁ : ℕ) (σ : Fin k₁ ⊕ Fin k₂ → Bool), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |(standardFramed k₁ k₂ σ).framedLinking δ - (legendrianModel σ).pushoffLinking δ| ≤
        4 * π * C := by
  have hr : ∀ (τ : Fin 0 ⊕ Fin k₂ → Bool) (i : Fin (0 + k₂)), ∃ r : ℝ,
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        |linkingIntegral ((standardFramed 0 k₂ τ).toFun i) ((standardFramed 0 k₂ τ).pushoff i δ) -
          linkingIntegral ((isLegendrian_legendrianModel τ).verticalFramed.toFun i)
            ((isLegendrian_legendrianModel τ).verticalFramed.pushoff i δ)| ≤ r := by
    intro τ i
    obtain ⟨ε, hε, h⟩ := (standardFramed 0 k₂ τ).exists_pos_linkingIntegral_pushoff_eq
    obtain ⟨ε', hε', h'⟩ :=
      (isLegendrian_legendrianModel τ).verticalFramed.exists_pos_linkingIntegral_pushoff_eq
    refine ⟨|linkingIntegral ((standardFramed 0 k₂ τ).toFun i)
        ((standardFramed 0 k₂ τ).pushoff i ε) -
      linkingIntegral ((isLegendrian_legendrianModel τ).verticalFramed.toFun i)
        ((isLegendrian_legendrianModel τ).verticalFramed.pushoff i ε')|, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hε, Ioc_mem_nhdsGT hε'] with δ hδ hδ'
    rw [(h δ hδ.1 hδ.2 i i).1, (h' δ hδ'.1 hδ'.2 i i).1]
  choose r hr using hr
  refine ⟨⌈(∑ τ, ∑ i, |r τ i|) / (4 * π)⌉, fun k₁ σ => ?_⟩
  have hb := FramedLink.eventually_abs_framedLinking_sub_le
    (K := standardFramed k₁ k₂ σ) (K' := (isLegendrian_legendrianModel σ).verticalFramed)
    (isotopicB_legendrianModel σ)
    (fun i => Sum.elim (fun _ => 0)
      (fun b => r (meridianSigns σ) (finSumFinEquiv (.inr b))) (finSumFinEquiv.symm i)) fun i => by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    rcases j with a | b
    · filter_upwards [FramedLink.eventually_linkingIntegral_pushoff_self_eq
        (componentKnot_strand_isotopicB σ a)] with δ hδ
      rw [hδ, sub_self, abs_zero, Equiv.symm_apply_apply, Sum.elim_inl]
    · filter_upwards [hr (meridianSigns σ) (finSumFinEquiv (.inr b))] with δ hδ
      rw [(pushoff_meridian σ b δ).1, (pushoff_meridian σ b δ).2, Equiv.symm_apply_apply]
      exact hδ
  filter_upwards [hb] with δ hδ
  rw [(isLegendrian_legendrianModel σ).framedLinking_verticalFramed] at hδ
  refine hδ.trans ?_
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Finset.sum_const_zero, zero_add, Sum.elim_inr]
  calc ∑ b, r (meridianSigns σ) (finSumFinEquiv (.inr b))
      ≤ ∑ b, |r (meridianSigns σ) (finSumFinEquiv (.inr b))| :=
        Finset.sum_le_sum fun b _ => le_abs_self _
    _ = ∑ i, |r (meridianSigns σ) i| := by
        rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
        simp
    _ ≤ ∑ τ, ∑ i, |r τ i| :=
        Finset.single_le_sum (f := fun τ => ∑ i, |r τ i|)
          (fun τ _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ _)
    _ ≤ _ := by
        rw [mul_comm (4 * π)]
        exact (div_le_iff₀ (by positivity)).1 (Int.le_ceil _)

end Lasagna.EndLinkModel
