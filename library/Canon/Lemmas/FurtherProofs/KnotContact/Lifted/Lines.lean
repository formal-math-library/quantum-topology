/-
The oriented lines of a holomorphic map for a structure lifted from the space of lines.
-/
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ConeLines
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.CircleBound
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Cylindrical

/-!
# The lines of holomorphic maps

On the contact planes a lifted structure is the same at all points of an oriented line.  So the
lines of a holomorphic map solve an equation on the space of lines, also when the structure depends
on the level, and they move at most as fast as the area allows.

## Main definitions

* `KnotContact.lineMotion`, `KnotContact.lineVector`: contact vectors as motions of lines.
* `KnotContact.lineStructure`: the structure of the space of lines, at each level.

## Main results

* `KnotContact.IsCylindrical.fderiv_orientedLine_map`: the motion of the lines.
* `KnotContact.exists_le_liouvillePairing`: the area bounds it.
* `KnotContact.isLineMap`: the equations of a holomorphic map.
* `KnotContact.le_lineDensity`: the motion of its lines is bounded by the density of its area.
-/

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness

/-- The motion of a line that a contact vector at its point next to the origin gives. -/
def lineMotion (l : Phase) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ Space Space -
    ((innerSL ℝ l.1).comp (ContinuousLinearMap.snd ℝ Space Space)).smulRight l.2).prod
      (ContinuousLinearMap.snd ℝ Space Space)

/-- The contact vector that gives a motion of a line. -/
def lineVector (l : Phase) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ Space Space -
    ((innerSL ℝ l.2).comp (ContinuousLinearMap.fst ℝ Space Space)).smulRight l.2).prod
      (ContinuousLinearMap.snd ℝ Space Space)

theorem lineMotion_apply (l v : Phase) : lineMotion l v = (v.1 - ⟪l.1, v.2⟫ • l.2, v.2) := rfl

theorem lineVector_apply (l v : Phase) : lineVector l v = (v.1 - ⟪l.2, v.1⟫ • l.2, v.2) := rfl

theorem contDiff_lineMotion : ContDiff ℝ ∞ lineMotion := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  exact (contDiff_const.sub ((contDiff_fst.inner ℝ contDiff_const).smul contDiff_snd)).prodMk
    contDiff_const

theorem contDiff_lineVector : ContDiff ℝ ∞ lineVector := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  exact (contDiff_const.sub ((contDiff_snd.inner ℝ contDiff_const).smul contDiff_snd)).prodMk
    contDiff_const

variable {J : Phase → Phase →L[ℝ] Phase} {x l v w : Phase}

theorem orientedLine_eq (x : Phase) : orientedLine x = (foot x, direction x) := rfl

theorem norm_orientedLine_snd (hx : x.2 ≠ 0) : ‖(orientedLine x).2‖ = 1 := by
  simp [orientedLine, norm_smul, hx]

theorem reebFlow_orientedLine (x : Phase) :
    reebFlow (level x) (orientedLine x) = (x.1, direction x) :=
  Prod.ext (sub_add_cancel _ _) rfl

/-- The contact vector at the point next to the origin of the line of a vector. -/
def footVector (x v : Phase) : Phase :=
  reebFlow (-level x) (contactPart x v)

theorem reebFlow_mem_contactSpace (hv : v ∈ contactSpace x) (τ : ℝ) (y : Space) :
    reebFlow τ v ∈ contactSpace (y, x.2) := by
  refine ⟨?_, hv.2⟩
  show ⟪x.2, v.1 + τ • v.2⟫ = 0
  rw [inner_add_right, real_inner_smul_right, hv.1, hv.2, mul_zero, add_zero]

theorem footVector_mem (hx : x.2 ≠ 0) (v : Phase) :
    footVector x v ∈ contactSpace (orientedLine x) :=
  reebFlow_mem_contactSpace (contactPart_mem hx v) _ _

theorem fderiv_orientedLine_apply (hx : x.2 ≠ 0) (v : Phase) :
    fderiv ℝ orientedLine x v = lineMotion (orientedLine x) (footVector x v) := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_orientedLine hx
  have h1 : ⟪direction x, (contactPart x v).2⟫ = 0 := (contactPart_mem hx v).2
  rw [hD.fderiv, hDv, lineMotion_apply]
  refine Prod.ext ?_ rfl
  have h2 : ⟪(orientedLine x).1, (footVector x v).2⟫ = ⟪x.1, (contactPart x v).2⟫ := by
    show ⟪x.1 - level x • direction x, (contactPart x v).2⟫ = _
    rw [inner_sub_left, real_inner_smul_left, h1, mul_zero, sub_zero]
  rw [h2]
  show _ = (contactPart x v).1 + -level x • (contactPart x v).2 - _ • direction x
  simp only [level, direction]
  module

theorem lineVector_lineMotion (hl : ‖l.2‖ = 1) (hv : v ∈ contactSpace l) :
    lineVector l (lineMotion l v) = v := by
  rw [lineVector_apply, lineMotion_apply]
  refine Prod.ext ?_ rfl
  simp [inner_sub_right, real_inner_smul_right, hl, show ⟪l.2, v.1⟫ = 0 from hv.1]

theorem liouvillePairing_lineMotion (hv : v ∈ contactSpace l) (hw : w ∈ contactSpace l) :
    liouvillePairing (lineMotion l v) (lineMotion l w) = liouvillePairing v w := by
  have h1 : ⟪v.2, l.2⟫ = 0 := (real_inner_comm _ _).trans hv.2
  have h2 : ⟪w.2, l.2⟫ = 0 := (real_inner_comm _ _).trans hw.2
  simp [liouvillePairing, lineMotion_apply, inner_sub_right, real_inner_smul_right, h1, h2]

/-- A lifted structure on the vectors at the points next to the origin. -/
theorem IsCylindrical.footVector_map (hJ : IsCylindrical J)
    (hl : ∀ (τ : ℝ) (x : Phase), ‖x.2‖ = 1 → ∀ v ∈ contactSpace x,
      J (reebFlow τ x) (reebFlow τ v) = reebFlow τ (J x v)) (hx : x.2 ≠ 0) (v : Phase) :
    footVector x (J x v) = J (orientedLine x) (footVector x v) := by
  have h1 (τ : ℝ) (y : Phase) : reebFlow (-τ) (reebFlow τ y) = y :=
    Prod.ext (by simp [reebFlow]) rfl
  have h2 := hl (level x) (orientedLine x) (norm_orientedLine_snd hx) _ (footVector_mem hx v)
  have h3 : reebFlow (level x) (footVector x v) = contactPart x v := by
    simpa [footVector] using h1 (-level x) (contactPart x v)
  rw [h3, reebFlow_orientedLine] at h2
  rw [footVector, hJ.contactPart_map hx]
  exact (congrArg _ h2).trans (h1 _ _)

/-- **A lifted structure moves lines** as on the contact planes at the points next to the origin. -/
theorem IsCylindrical.fderiv_orientedLine_map (hJ : IsCylindrical J)
    (hl : ∀ (τ : ℝ) (x : Phase), ‖x.2‖ = 1 → ∀ v ∈ contactSpace x,
      J (reebFlow τ x) (reebFlow τ v) = reebFlow τ (J x v)) (hx : x.2 ≠ 0) (v : Phase) :
    fderiv ℝ orientedLine x (J x v) = lineMotion (orientedLine x)
      (J (orientedLine x) (lineVector (orientedLine x) (fderiv ℝ orientedLine x v))) := by
  rw [fderiv_orientedLine_apply hx, fderiv_orientedLine_apply hx, hJ.footVector_map hl hx,
    lineVector_lineMotion (norm_orientedLine_snd hx) (footVector_mem hx v)]

/-- **The area bounds the motion of lines**, uniformly for a compact family of structures. -/
theorem exists_le_liouvillePairing {F : ℝ → Phase → Phase →L[ℝ] Phase}
    (hF : ∀ k, IsCylindrical (F k))
    (hFs : ContDiffOn ℝ ∞ (fun q : ℝ × Phase => F q.1 q.2) (univ ×ˢ punctured)) {S : Set ℝ}
    (hS : IsCompact S) (X : ℝ) : ∃ c > 0, ∀ k ∈ S, ∀ l : Phase, ‖l.1‖ ≤ X → ‖l.2‖ = 1 →
      ∀ v ∈ contactSpace l, c * ‖lineMotion l v‖ ^ 2 ≤ liouvillePairing v (F k l v) := by
  let K : Set (ℝ × Phase × Phase) :=
    S ×ˢ {y | ‖y.1.1‖ ≤ X ∧ ‖y.1.2‖ = 1 ∧ y.2 ∈ contactSpace y.1 ∧ ‖y.2‖ = 1}
  have hK : IsCompact K := by
    refine hS.prod (isCompact_of_isClosed_isBounded ?_ ?_)
    · have h1 : Continuous fun y : Phase × Phase => ⟪y.1.2, y.2.1⟫ := by fun_prop
      have h2 : Continuous fun y : Phase × Phase => ⟪y.1.2, y.2.2⟫ := by fun_prop
      exact (isClosed_le continuous_fst.fst.norm continuous_const).inter
        ((isClosed_eq continuous_fst.snd.norm continuous_const).inter
          (((isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)).inter
            (isClosed_eq continuous_snd.norm continuous_const)))
    · refine (isBounded_closedBall (x := (0 : Phase × Phase)) (r := max X 1)).subset fun y hy => ?_
      rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def y.1]
      exact max_le (max_le (le_max_of_le_left hy.1) (le_max_of_le_right hy.2.1.le))
        (le_max_of_le_right hy.2.2.2.le)
  have h0 {y : ℝ × Phase × Phase} (hy : y ∈ K) : y.2.1.2 ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [hy.2.2.1])
  have hc : ContinuousOn (fun y : ℝ × Phase × Phase =>
      liouvillePairing y.2.2 (F y.1 y.2.1 y.2.2)) K := by
    have h1 : ContinuousOn (fun y : ℝ × Phase × Phase => F y.1 y.2.1 y.2.2) K :=
      (hFs.continuousOn.comp (f := fun y : ℝ × Phase × Phase => (y.1, y.2.1)) (by fun_prop)
        fun y hy => ⟨mem_univ _, h0 hy⟩).clm_apply (by fun_prop)
    exact (continuousOn_snd.snd.snd.inner h1.fst).sub (h1.snd.inner continuousOn_snd.snd.fst)
  obtain ⟨c, hc0, hc⟩ := hK.exists_forall_le' hc (a := 0) fun y hy =>
    (hF y.1).pairing_pos y.2.1 (h0 hy) y.2.2 hy.2.2.2.1 (norm_ne_zero_iff.1 (by simp [hy.2.2.2.2]))
  refine ⟨c / (1 + |X|) ^ 2, by positivity, fun k hk l hl hl1 v hv => ?_⟩
  have h1 : ‖lineMotion l v‖ ≤ (1 + |X|) * ‖v‖ := by
    have h2 : ‖⟪l.1, v.2⟫ • l.2‖ ≤ |X| * ‖v‖ := by
      rw [norm_smul, hl1, mul_one]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (hl.trans (le_abs_self X))
        (norm_snd_le v) (norm_nonneg _) (abs_nonneg _))
    rw [lineMotion_apply, add_mul, one_mul]
    exact max_le ((norm_sub_le _ _).trans (add_le_add (norm_fst_le v) h2))
      ((norm_snd_le v).trans (le_add_of_nonneg_right (by positivity)))
  have h2 : c * ‖v‖ ^ 2 ≤ liouvillePairing v (F k l v) := by
    rcases eq_or_ne v 0 with rfl | h
    · simp [liouvillePairing]
    have hr : 0 < ‖v‖ := norm_pos_iff.2 h
    have h3 := hc (k, l, ‖v‖⁻¹ • v) ⟨hk, hl, hl1,
      ⟨(real_inner_smul_right _ _ _).trans (mul_eq_zero_of_right _ hv.1),
        (real_inner_smul_right _ _ _).trans (mul_eq_zero_of_right _ hv.2)⟩,
      by simp [norm_smul, hr.ne']⟩
    have h4 (a : ℝ) : liouvillePairing (a • v) (F k l (a • v)) =
        a ^ 2 * liouvillePairing v (F k l v) := by
      simp only [liouvillePairing, map_smul, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
        real_inner_smul_right]
      ring
    simp only [h4] at h3
    rwa [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h3
  refine le_trans ?_ h2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc0.le
  rw [← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- The motion of the lines for a structure that is in a family of lifted ones, at a place that
depends on the level. -/
def lineStructure (F : ℝ → Phase → Phase →L[ℝ] Phase) (κ : ℝ → ℝ) (q : ℝ × Phase) :
    Phase →L[ℝ] Phase :=
  (lineMotion q.2).comp ((F (κ q.1) q.2).comp (lineVector q.2))

theorem contDiffOn_lineStructure {F : ℝ → Phase → Phase →L[ℝ] Phase}
    (hFs : ContDiffOn ℝ ∞ (fun q : ℝ × Phase => F q.1 q.2) (univ ×ˢ punctured)) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) : ContDiffOn ℝ ∞ (lineStructure F κ) (univ ×ˢ punctured) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × Phase => F (κ q.1) q.2) (univ ×ˢ punctured) :=
    hFs.comp (f := fun q : ℝ × Phase => (κ q.1, q.2))
      ((hκ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun q hq => ⟨mem_univ _, hq.2⟩
  exact (contDiff_lineMotion.comp contDiff_snd).contDiffOn.clm_comp
    (h1.clm_comp (contDiff_lineVector.comp contDiff_snd).contDiffOn)

theorem fderiv_level_apply (hx : x.2 ≠ 0) (v : Phase) :
    fderiv ℝ level x v = ⟪direction x, v.1⟫ + ⟪foot x, (fderiv ℝ orientedLine x v).2⟫ := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_direction hx
  have h1 : HasFDerivAt level _ x := (hasFDerivAt_fst (p := x) (𝕜 := ℝ)).inner ℝ hD
  have h2 : ⟪direction x, (contactPart x v).2⟫ = 0 := (contactPart_mem hx v).2
  rw [h1.fderiv, fderiv_orientedLine_apply hx]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    hDv]
  show ⟪x.1, (contactPart x v).2⟫ + ⟪v.1, direction x⟫ = _ + ⟪foot x, (contactPart x v).2⟫
  rw [foot, inner_sub_left, real_inner_smul_left, h2, real_inner_comm v.1]
  ring

theorem fderiv_line_apply {u : ℂ → Phase} {w : ℂ} (hu : DifferentiableAt ℝ u w)
    (h0 : (u w).2 ≠ 0) (v : ℂ) : fderiv ℝ (fun w => orientedLine (u w)) w v =
      fderiv ℝ orientedLine (u w) (fderiv ℝ u w v) := by
  have h1 : HasFDerivAt (fun w => orientedLine (u w)) _ w :=
    ((contDiffAt_orientedLine h0).differentiableAt (by simp)).hasFDerivAt.comp w hu.hasFDerivAt
  rw [h1.fderiv, ContinuousLinearMap.comp_apply]

/-- **Holomorphic maps give line maps.** -/
theorem isLineMap {F : ℝ → Phase → Phase →L[ℝ] Phase} (hF : ∀ k, IsCylindrical (F k))
    (hl : ∀ (k τ : ℝ) (x : Phase), ‖x.2‖ = 1 → ∀ v ∈ contactSpace x,
      F k (reebFlow τ x) (reebFlow τ v) = reebFlow τ (F k x v)) {κ : ℝ → ℝ} {Z : ℝ}
    (hJ : IsCylindrical J) {u : ℂ → Phase} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hu : HolomorphicCurve.IsHolomorphicOn J u Ω) (h0 : MapsTo u Ω punctured)
    (hJF : ∀ w ∈ Ω, J (u w) = F (κ (level (u w) / Z)) (u w)) :
    IsLineMap (lineStructure F κ) Z (fun w => Real.log ‖(u w).2‖) (fun w => level (u w))
      (fun w => orientedLine (u w)) Ω := by
  have hd (w : ℂ) (hw : w ∈ Ω) : DifferentiableAt ℝ u w :=
    (hu.1.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
  have hI (w : ℂ) (hw : w ∈ Ω) (v : ℂ) :
      fderiv ℝ u w (Complex.I * v) = J (u w) (fderiv ℝ u w v) :=
    hu.fderiv_mul_I hw (hJ.apply_apply _ (h0 hw)) v
  have hO : ContDiffOn ℝ ∞ orientedLine punctured := fun x hx =>
    (contDiffAt_orientedLine hx).contDiffWithinAt
  refine ⟨(hu.1.snd.norm ℝ h0).log fun w hw => norm_ne_zero_iff.2 (h0 hw),
    contDiffOn_level.comp hu.1 h0, hO.comp hu.1 h0, fun w hw v => ?_, fun w hw v => ?_⟩
  · have hx : (u w).2 ≠ 0 := h0 hw
    have h1 : HasFDerivAt (fun w => level (u w)) _ w :=
      ((contDiffOn_level.contDiffAt (isOpen_punctured.mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt.comp w (hd w hw).hasFDerivAt
    have h2 : HasFDerivAt (fun w => Real.log ‖(u w).2‖) _ w :=
      ((hasFDerivAt_norm_snd hx).comp w (hd w hw).hasFDerivAt).log (norm_ne_zero_iff.2 hx)
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, fderiv_level_apply hx,
      fderiv_line_apply (hd w hw) hx, h2.fderiv, hI w hw]
    have h3 := hJ.inner_apply_fst hx (fderiv ℝ u w v)
    simp only [orientedLine_eq, add_sub_cancel_right, direction, real_inner_smul_left, h3]
    simp
  · rw [fderiv_line_apply (hd w hw) (h0 hw), fderiv_line_apply (hd w hw) (h0 hw), hI w hw,
      hJF w hw, (hF _).fderiv_orientedLine_map (hl _) (h0 hw)]
    rfl

/-- **The density of the area bounds the motion of the lines** of a holomorphic map. -/
theorem le_lineDensity (hJ : IsCylindrical J)
    (hl : ∀ (τ : ℝ) (x : Phase), ‖x.2‖ = 1 → ∀ v ∈ contactSpace x,
      J (reebFlow τ x) (reebFlow τ v) = reebFlow τ (J x v)) {u : ℂ → Phase} {w : ℂ}
    (hu : DifferentiableAt ℝ u w) (h0 : (u w).2 ≠ 0)
    (hI : ∀ v, fderiv ℝ u w (Complex.I * v) = J (u w) (fderiv ℝ u w v)) {c : ℝ}
    (hc : ∀ v ∈ contactSpace (orientedLine (u w)), c * ‖lineMotion (orientedLine (u w)) v‖ ^ 2 ≤
      liouvillePairing v (J (orientedLine (u w)) v)) (v : ℂ) :
    c * ‖fderiv ℝ (fun w => orientedLine (u w)) w v‖ ^ 2 ≤
      lineDensity (fun w => orientedLine (u w)) w * ‖v‖ ^ 2 := by
  set A := fderiv ℝ (fun w => orientedLine (u w)) w with hA
  have h1 (v : ℂ) : A v = lineMotion (orientedLine (u w)) (footVector (u w) (fderiv ℝ u w v)) := by
    rw [hA, fderiv_line_apply hu h0, fderiv_orientedLine_apply h0]
  have h2 (v : ℂ) : A v = v.re • A 1 + v.im • A Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h3 : liouvillePairing (A v) (A (Complex.I * v)) =
      lineDensity (fun w => orientedLine (u w)) w * ‖v‖ ^ 2 := by
    rw [h2 v, h2 (Complex.I * v), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, lineDensity]
    simp only [liouvillePairing, Complex.I_mul_re, Complex.I_mul_im, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have h4 := footVector_mem h0 (fderiv ℝ u w v)
  rw [← h3, h1, h1, hI, liouvillePairing_lineMotion h4 (footVector_mem h0 _),
    hJ.footVector_map hl h0]
  exact hc _ h4

end KnotContact
