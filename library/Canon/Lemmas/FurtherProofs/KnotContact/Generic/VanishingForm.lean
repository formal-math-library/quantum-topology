/-
A primitive of the symplectic form that vanishes on the cone over a link.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Lift
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A form that vanishes on the link

The form `p dq` vanishes on the vectors tangent to the cone over a link, but not on all vectors at
its points.  For a field `X` of space that vanishes on the link, with the identity as derivative up
to vectors tangent to the knot, the form `p dq - d⟨p, X⟩` does, and it has the same exterior
derivative.

## Main definitions

* `KnotContact.formCovector X`, `KnotContact.formSize X`: the coefficient of `dq` in this form, and
  the square of the size of the form.

## Main results

* `KnotContact.exists_radialField`: there are such fields.
* `KnotContact.exists_formSize_bounds`: the form and the derivative of its size are bounded by its
  size.
-/

open Set Metric
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {X : Space → Space}

private theorem exists_radialField_at (hp : ∀ s, K 0 s ≠ p) (q₀ : Space) :
    ∃ (U : Set Space) (g : Space → Space), IsOpen U ∧ q₀ ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ x ∈ conormalCone K ∪ fibreCone p, x.1 ∈ U →
        g x.1 = 0 ∧ ∀ v, ⟪x.2, fderiv ℝ g x.1 v⟫ = ⟪x.2, v⟫ := by
  have hc : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous
    (by positivity) (K.contDiff 0).continuous).isClosed
  by_cases hq : q₀ ∈ range (K 0)
  · obtain ⟨s₀, rfl⟩ := hq
    obtain ⟨σ, U, hU, hsU, hσ, -, -, hσK⟩ := Compactness.exists_smooth_parameter K s₀
    refine ⟨U ∩ {p}ᶜ, fun q => q - K 0 (σ q), hU.inter isOpen_compl_singleton, ⟨hsU, hp s₀⟩,
      contDiffOn_id.sub ((K.contDiff 0).comp_contDiffOn (hσ.mono inter_subset_left)), ?_⟩
    rintro x (⟨-, s, hs, hx⟩ | ⟨hx, -⟩) ⟨hxU, hxp⟩
    · have h1 := hσK _ hxU ⟨s, hs⟩
      refine ⟨sub_eq_zero.2 h1.symm, fun v => ?_⟩
      have h2 : HasFDerivAt σ _ x.1 :=
        ((hσ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
      have h3 := ((K.contDiff 0).differentiable (by simp) (σ x.1)).hasFDerivAt.comp x.1 h2
      have h4 : ⟪x.2, deriv (K 0) (σ x.1)⟫ = 0 := by
        rw [← (deriv_parameter K (σ x.1)).1, h1, ← hs, (deriv_parameter K s).1, hx]
      refine (congrArg (fun A : Space →L[ℝ] Space => ⟪x.2, A v⟫)
        ((hasFDerivAt_id x.1).sub h3).fderiv).trans ?_
      simp [inner_sub_right, fderiv_eq_smul_deriv, real_inner_smul_right, h4]
    · exact (hxp hx).elim
  · refine ⟨(range (K 0))ᶜ, fun q => q - p, hc.isOpen_compl, hq, contDiffOn_id.sub contDiffOn_const,
      ?_⟩
    rintro x (⟨-, s, hs, hx⟩ | ⟨hx, -⟩) hxU
    · exact (hxU ⟨s, hs⟩).elim
    · exact ⟨sub_eq_zero.2 hx, fun v => congrArg (fun A : Space →L[ℝ] Space => ⟪x.2, A v⟫)
        ((hasFDerivAt_id x.1).sub_const p).fderiv⟩

/-- **The field.**  There is a smooth field with compact support that vanishes on a knot and at a
point, and whose derivative there is the identity up to vectors tangent to the knot. -/
theorem exists_radialField (hp : ∀ s, K 0 s ≠ p) : ∃ X : Space → Space, ContDiff ℝ ∞ X ∧
    HasCompactSupport X ∧ ∀ x ∈ conormalCone K ∪ fibreCone p,
      X x.1 = 0 ∧ ∀ v, ⟪x.2, fderiv ℝ X x.1 v⟫ = ⟪x.2, v⟫ := by
  have hc : IsCompact (insert p (range (K 0))) := ((K.periodic 0).compact_of_continuous
    (by positivity) (K.contDiff 0).continuous).insert p
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball 0
  choose U g hU hqU hg hgL using exists_radialField_at hp
  obtain ⟨t, -, ht⟩ := hc.elim_nhds_subcover (fun q => U q ∩ ball 0 R)
    fun q hq => ((hU q).inter isOpen_ball).mem_nhds ⟨hqU q, hR hq⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Space) hc.isClosed
    (fun i : t => U i ∩ ball 0 R) (fun i => (hU i).inter isOpen_ball) (by rwa [iUnion_subtype])
  have hs (i : t) : ContDiff ℝ ∞ fun q => f i q • g i q := (f.contMDiff_smul fun q hq =>
    ((hg i).contDiffAt ((hU i).mem_nhds (hf i hq).1)).contMDiffAt).contDiff
  refine ⟨fun q => ∑ i, f i q • g i q, ContDiff.sum fun i _ => hs i, .intro
    (isCompact_closedBall 0 R) fun q hq => Finset.sum_eq_zero fun i _ => ?_, fun x hx => ?_⟩
  · rw [image_eq_zero_of_notMem_tsupport fun h => hq (ball_subset_closedBall (hf i h).2), zero_smul]
  have h1 (i : t) : f i x.1 • g i x.1 = 0 ∧ ∀ v,
      ⟪x.2, fderiv ℝ (fun q => f i q • g i q) x.1 v⟫ = f i x.1 * ⟪x.2, v⟫ := by
    by_cases h : x.1 ∈ tsupport (f i)
    · obtain ⟨h2, h3⟩ := hgL i x hx (hf i h).1
      refine ⟨by rw [h2, smul_zero], fun v => ?_⟩
      rw [fderiv_fun_smul ((f i).contMDiff.contDiff.differentiable (by simp) _)
        (((hg i).contDiffAt ((hU i).mem_nhds (hf i h).1)).differentiableAt (by simp))]
      simp [h2, h3, real_inner_smul_right]
    · have h4 := notMem_tsupport_iff_eventuallyEq.1 h
      have h5 : (fun q => f i q • g i q) =ᶠ[nhds x.1] fun _ => 0 := h4.mono fun q hq => by
        simp [hq]
      exact ⟨h5.eq_of_nhds, fun v => by simp [h5.fderiv_eq, h4.eq_of_nhds]⟩
  refine ⟨Finset.sum_eq_zero fun i _ => (h1 i).1, fun v => ?_⟩
  have hx' : x.1 ∈ insert p (range (K 0)) := by
    rcases hx with ⟨-, s, hs, -⟩ | ⟨h, -⟩
    · exact .inr ⟨s, hs⟩
    · exact .inl h
  rw [fderiv_fun_sum fun i _ => (hs i).differentiable (by simp) _, sum_apply, inner_sum]
  simp only [(h1 _).2]
  rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, f.sum_eq_one hx', one_mul]

/-- The coefficient of `dq` in the form `p dq - d⟨p, X⟩`. -/
def formCovector (X : Space → Space) (x : Phase) : Space :=
  x.2 - adjointMap (fderiv ℝ X x.1) x.2

/-- The square of the size of the form `p dq - d⟨p, X⟩`, where covectors are compared with `p`. -/
def formSize (X : Space → Space) (x : Phase) : ℝ :=
  ‖formCovector X x‖ ^ 2 + ‖x.2‖ ^ 2 * ‖X x.1‖ ^ 2

theorem inner_formCovector (x : Phase) (w : Space) :
    ⟪formCovector X x, w⟫ = ⟪x.2, w⟫ - ⟪x.2, fderiv ℝ X x.1 w⟫ := by
  rw [formCovector, inner_sub_left]
  exact congrArg _ (ContinuousLinearMap.adjoint_inner_left _ _ _)

/-- The coefficients of the form `p dq - d⟨p, X⟩`. -/
theorem inner_sub_fderiv (hX : ContDiff ℝ ∞ X) (x v : Phase) :
    ⟪x.2, v.1⟫ - fderiv ℝ (fun y : Phase => ⟪y.2, X y.1⟫) x v =
      ⟪formCovector X x, v.1⟫ - ⟪v.2, X x.1⟫ := by
  have h3 : HasFDerivAt (fun y : Phase => X y.1) _ x :=
    (hX.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst
  rw [((hasFDerivAt_snd (p := x)).inner ℝ h3).fderiv, inner_formCovector]
  simp
  ring

/-- Off the zero section the size is zero only where both coefficients are. -/
theorem formSize_eq_zero_iff {x : Phase} (hx : x.2 ≠ 0) :
    formSize X x = 0 ↔ formCovector X x = 0 ∧ X x.1 = 0 := by
  rw [formSize, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp [hx]

private theorem norm_adjointMap_apply_le (A : Space →L[ℝ] Space) (w : Space) :
    ‖adjointMap A w‖ ≤ ‖A‖ * ‖w‖ :=
  (adjointMap A).le_of_opNorm_le (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A).le w

theorem contDiff_formSize (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (formSize X) := by
  have h1 : ContDiff ℝ ∞ (formCovector X) := contDiff_snd.sub ((adjointMap.contDiff.comp
    ((hX.fderiv_right (m := ∞) (by simp)).comp contDiff_fst)).clm_apply contDiff_snd)
  exact (h1.norm_sq ℝ).add ((contDiff_snd.norm_sq ℝ).mul ((hX.comp contDiff_fst).norm_sq ℝ))

/-- The form and the derivative of its size are bounded by the size, in the cylindrical metric. -/
theorem exists_formSize_bounds (hX : ContDiff ℝ ∞ X) (hc : HasCompactSupport X) :
    ∃ C, ∀ x : Phase, formSize X x ≤ C * ‖x.2‖ ^ 2 ∧
      ∀ (v : Phase) (g : ℝ), ‖v.1‖ ≤ g → ‖v.2‖ ≤ ‖x.2‖ * g →
        |⟪x.2, v.1⟫ - fderiv ℝ (fun y : Phase => ⟪y.2, X y.1⟫) x v| ≤ C * √(formSize X x) * g ∧
          |fderiv ℝ (formSize X) x v| ≤ C * √(formSize X x) * ‖x.2‖ * g := by
  have hX1 : ContDiff ℝ ∞ (fderiv ℝ X) := hX.fderiv_right (m := ∞) (by simp)
  obtain ⟨B₀, hB₀⟩ := hX.continuous.bounded_above_of_compact_support hc
  obtain ⟨B₁, hB₁⟩ := hX.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨B₂, hB₂⟩ := hX1.lipschitzWith_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ)) (by simp)
  obtain ⟨B, hB, h0, h1, h2⟩ : ∃ B : ℝ, 0 ≤ B ∧ (∀ q, ‖X q‖ ≤ B) ∧ (∀ q, ‖fderiv ℝ X q‖ ≤ B) ∧
      ∀ q, ‖fderiv ℝ (fderiv ℝ X) q‖ ≤ B :=
    ⟨max B₀ (max B₁ B₂), (norm_nonneg _).trans ((hB₀ 0).trans (le_max_left _ _)),
      fun q => (hB₀ q).trans (le_max_left _ _),
      fun q => (norm_fderiv_le_of_lipschitz ℝ hB₁).trans
        ((le_max_left _ _).trans (le_max_right _ _)),
      fun q => (norm_fderiv_le_of_lipschitz ℝ hB₂).trans
        ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hd (x : Phase) : ‖formCovector X x‖ ≤ √(formSize X x) ∧ ‖x.2‖ * ‖X x.1‖ ≤ √(formSize X x) :=
    ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity)),
      Real.le_sqrt_of_sq_le ((mul_pow _ _ _).trans_le (le_add_of_nonneg_left (sq_nonneg _)))⟩
  refine ⟨2 + 8 * B + 2 * (1 + B) ^ 2, fun x => ⟨?_, fun v g hv1 hv2 => ⟨?_, ?_⟩⟩⟩
  · have h3 : ‖formCovector X x‖ ≤ (1 + B) * ‖x.2‖ := by
      refine (norm_sub_le _ _).trans ?_
      nlinarith [norm_adjointMap_apply_le (fderiv ℝ X x.1) x.2, h1 x.1, norm_nonneg x.2]
    have h4 : ‖x.2‖ * ‖X x.1‖ ≤ (1 + B) * ‖x.2‖ := by nlinarith [h0 x.1, norm_nonneg x.2]
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h6 := pow_le_pow_left₀ (by positivity) h4 2
    rw [mul_pow ‖x.2‖] at h6
    rw [formSize]
    nlinarith [mul_nonneg hB (sq_nonneg ‖x.2‖), sq_nonneg ‖x.2‖]
  · have h6 := (abs_real_inner_le_norm (formCovector X x) v.1).trans
      (mul_le_mul (hd x).1 hv1 (norm_nonneg _) (Real.sqrt_nonneg _))
    have h7 := (abs_real_inner_le_norm v.2 (X x.1)).trans
      (mul_le_mul_of_nonneg_right hv2 (norm_nonneg _))
    have hg := (norm_nonneg _).trans hv1
    have h8 := mul_le_mul_of_nonneg_right (hd x).2 hg
    have h9 : 0 ≤ (8 * B + 2 * (1 + B) ^ 2) * (√(formSize X x) * g) := by positivity
    rw [inner_sub_fderiv hX]
    refine (abs_sub _ _).trans ?_
    nlinarith
  · have h3 : HasFDerivAt (fun y : Phase => X y.1) _ x :=
      (hX.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst
    have h4 : HasFDerivAt (fun y : Phase => adjointMap (fderiv ℝ X y.1)) _ x :=
      adjointMap.hasFDerivAt.comp x
        ((hX1.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst)
    have h5 : HasFDerivAt (formCovector X) _ x := (hasFDerivAt_snd (p := x)).sub
      (h4.clm_apply (hasFDerivAt_snd (p := x)))
    have h6 := h5.norm_sq.add (((hasFDerivAt_snd (p := x)).norm_sq).mul h3.norm_sq)
    have hg := (norm_nonneg _).trans hv1
    set r := √(formSize X x) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hin {a b : Space} {s t : ℝ} (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ t) : |⟪a, b⟫| ≤ s * t :=
      (abs_real_inner_le_norm a b).trans
        (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
    have t1 := abs_le.1 (hin (hd x).1 hv2)
    have t2 := abs_le.1 (hin (hd x).1 ((norm_adjointMap_apply_le (fderiv ℝ X x.1) v.2).trans
      (mul_le_mul (h1 _) hv2 (norm_nonneg _) hB)))
    have t3 := abs_le.1 (hin (hd x).1 ((norm_adjointMap_apply_le (fderiv ℝ (fderiv ℝ X) x.1 v.1)
      x.2).trans (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ X) x.1).le_of_opNorm_le (h2 _)
        v.1).trans (mul_le_mul_of_nonneg_left hv1 hB)) (norm_nonneg _))))
    have t4 := abs_le.1 (hin (a := (‖x.2‖ ^ 2) • X x.1) (s := r * ‖x.2‖) ?_
      (((fderiv ℝ X x.1).le_of_opNorm_le (h1 _) v.1).trans (mul_le_mul_of_nonneg_left hv1 hB)))
    have t5 := abs_le.1 (hin (a := (‖X x.1‖ ^ 2) • x.2) (s := r * B) ?_ hv2)
    · refine (congrArg (fun A : Phase →L[ℝ] ℝ => |A v|) h6.fderiv).trans_le ?_
      rw [real_inner_smul_left] at t4 t5
      have h9 : 0 ≤ (1 + B) ^ 2 * (r * ‖x.2‖ * g) := by positivity
      refine abs_le.2 ⟨?_, ?_⟩ <;> simp <;> linarith
    · rw [norm_smul, norm_pow, norm_norm, sq, mul_right_comm, mul_comm ‖X x.1‖]
      exact mul_le_mul (hd x).2 (h0 _) (norm_nonneg _) hr0
    · rw [norm_smul, norm_pow, norm_norm, sq, mul_assoc, mul_comm r]
      exact mul_le_mul_of_nonneg_left (hd x).2 (norm_nonneg _)

end KnotContact

end
