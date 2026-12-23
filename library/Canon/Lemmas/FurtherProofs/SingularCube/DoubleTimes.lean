/-
Times of events two of which happen in one ball.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.FaceCorners

/-!
# Two events in one ball

Two of the events happen in one ball, and there the event `x` should be earlier than `y`.  If it is
much later, then the times of both become equal, and the difference is the length of another neck.

## Main definitions

* `FurtherProofs.SingularCube.reorder x y`: times in the wrong order become equal.
* `FurtherProofs.SingularCube.EqualTimes x y C`: the times of the events in `C` at which `x` and
  `y` happen together.
* `FurtherProofs.SingularCube.IsPair.equiv`: these times, and the difference of `x` and `y`.
* `FurtherProofs.SingularCube.IsCut.reorderedFace`: the shape of a face.

## Main results

* `FurtherProofs.SingularCube.IsCut.faceTime_reorderedFace`: the distance to the face.
* `FurtherProofs.SingularCube.IsCut.exists_isFace_right`,
  `FurtherProofs.SingularCube.IsCut.exists_isFace_left`: faces where `x` and `y` happen together.
* `FurtherProofs.SingularCube.IsPair.exists_corner_right`,
  `FurtherProofs.SingularCube.IsPair.exists_corner_left`: corners with the face at which `x` is
  much later than `y`.
* `FurtherProofs.SingularCube.cocompact_le_iSup_comap_reorder`: far out one of the gaps is large,
  or `x` is much later than `y`.
-/

open scoped ContDiff
open Filter Finset

noncomputable section

namespace FurtherProofs.SingularCube

variable {E : Type} [Fintype E] [DecidableEq E] {A B C : Finset E} {x y : E}

/-- The times at which `y` is not much earlier than `x`.  Times in the right order stay as they are,
and those in the wrong order are replaced by their mean value. -/
def reorder (x y : E) (τ : E → ℝ) : E → ℝ :=
  let s := (τ y - τ x) * Real.smoothTransition ((τ y - τ x + 1) / 2)
  fun i => if i = x then (τ x + τ y - s) / 2 else if i = y then (τ x + τ y + s) / 2 else τ i

/-- The change of the times in the wrong order. -/
private def change (d : ℝ) : ℝ := d * (1 - Real.smoothTransition ((d + 1) / 2)) / 2

omit [Fintype E] in
private theorem reorder_eq (x y : E) (τ : E → ℝ) : reorder x y τ =
    τ + change (τ y - τ x) • (Pi.single x 1 - Pi.single y 1) := by
  ext i
  by_cases hx : i = x
  · subst hx
    by_cases hy : i = y
    · subst hy
      simp [reorder]
    · simp [reorder, change, hy]
      ring
  · by_cases hy : i = y
    · subst hy
      simp [reorder, change, hx]
      ring
    · simp [reorder, change, hx, hy]

private theorem contDiff_change : ContDiff ℝ ∞ change :=
  (contDiff_id.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2)))).div_const 2

private theorem change_of_ge {d : ℝ} (h : 1 ≤ d) : change d = 0 := by
  rw [change, Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero, zero_div]

private theorem change_of_le {d : ℝ} (h : d ≤ -1) : change d = d / 2 := by
  rw [change, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

private theorem abs_change_le {d r : ℝ} (hr : 1 ≤ r) (h : -r ≤ d) : |change d| ≤ r / 2 := by
  rcases le_total 1 d with h1 | h1
  · rw [change_of_ge h1, abs_zero]
    linarith
  · rw [change, abs_div, abs_two, abs_mul]
    have h2 := Real.smoothTransition.nonneg ((d + 1) / 2)
    have h3 := Real.smoothTransition.le_one ((d + 1) / 2)
    refine div_le_div_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg d)
      (abs_le.2 ⟨by linarith, by linarith⟩)).trans (abs_le.2 ⟨h, h1.trans hr⟩)) zero_le_two

theorem contDiff_reorder : ContDiff ℝ ∞ (reorder x y) := by
  have h : reorder x y = fun τ => τ + change (τ y - τ x) • (Pi.single x 1 - Pi.single y 1) :=
    funext (reorder_eq x y)
  rw [h]
  exact contDiff_id.add ((contDiff_change.comp
    ((contDiff_apply ℝ ℝ y).sub (contDiff_apply ℝ ℝ x))).smul contDiff_const)

omit [Fintype E] in
theorem reorder_of_le {τ : E → ℝ} (h : τ x + 1 ≤ τ y) : reorder x y τ = τ := by
  rw [reorder_eq, change_of_ge (by linarith), zero_smul, add_zero]

omit [Fintype E] in
theorem reorder_of_ge (hxy : x ≠ y) {τ : E → ℝ} (h : τ y + 1 ≤ τ x) :
    reorder x y τ x = (τ x + τ y) / 2 ∧ reorder x y τ y = (τ x + τ y) / 2 := by
  rw [reorder_eq, change_of_le (by linarith)]
  constructor
  · simp [hxy]
    ring
  · simp [hxy.symm]
    ring

omit [Fintype E] in
private theorem reorder_lt_add_one (hxy : x ≠ y) (τ : E → ℝ) :
    reorder x y τ x < reorder x y τ y + 1 := by
  have h2 := Real.smoothTransition.nonneg ((τ y - τ x + 1) / 2)
  have h3 := Real.smoothTransition.le_one ((τ y - τ x + 1) / 2)
  have h4 : -1 < (τ y - τ x) * Real.smoothTransition ((τ y - τ x + 1) / 2) := by
    rcases le_or_gt (τ y - τ x) (-1) with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      linarith
    · rcases le_total 0 (τ y - τ x) with h0 | h0
      · exact neg_one_lt_zero.trans_le (mul_nonneg h0 h2)
      · nlinarith
  simp only [reorder, if_true, if_neg hxy.symm]
  linarith

omit [Fintype E] in
/-- Times which are in the right order stay as they are. -/
theorem reorder_eq_self (hxy : x ≠ y) {τ : E → ℝ}
    (h : reorder x y τ x + 1 ≤ reorder x y τ y) : reorder x y τ = τ := by
  refine reorder_of_le (by_contra fun h1 => ?_)
  have h2 := Real.smoothTransition.nonneg ((τ y - τ x + 1) / 2)
  have h3 := Real.smoothTransition.le_one ((τ y - τ x + 1) / 2)
  have h4 : (τ y - τ x) * Real.smoothTransition ((τ y - τ x + 1) / 2) < 1 := by
    rcases le_total (τ y - τ x) 0 with h0 | h0
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 h2).trans_lt one_pos
    · exact (mul_le_of_le_one_right h0 h3).trans_lt (by linarith)
  simp only [reorder, if_true, if_neg hxy.symm] at h
  linarith

omit [Fintype E] in
theorem reorder_le_add_one (hxy : x ≠ y) (τ : E → ℝ) :
    reorder x y τ x ≤ reorder x y τ y + 1 :=
  (reorder_lt_add_one hxy τ).le

/-- The times of the events in `C` at which `x` and `y` happen together. -/
def EqualTimes (x y : E) (C : Finset E) : Submodule ℝ (E → ℝ) :=
  Times C ⊓ LinearMap.eqLocus (LinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) x) (LinearMap.proj y)

private theorem single_sub_single_mem (hx : x ∈ C) (hy : y ∈ C) :
    (Pi.single x 1 - Pi.single y 1 : E → ℝ) ∈ Times C := by
  refine ⟨fun i hi => ?_, by simp⟩
  have h1 : i ≠ x := fun h => hi (h ▸ hx)
  have h2 : i ≠ y := fun h => hi (h ▸ hy)
  simp [h1, h2]

/-- The events `x` and `y` are two of the events in `C`. -/
structure IsPair (x y : E) (C : Finset E) : Prop where
  ne : x ≠ y
  left_mem : x ∈ C
  right_mem : y ∈ C

/-- Half of the difference of the events `x` and `y`. -/
private def halfDifference (x y : E) : E → ℝ := (1 / 2 : ℝ) • (Pi.single x 1 - Pi.single y 1)

omit [Fintype E] in
private theorem halfDifference_apply (hxy : x ≠ y) : halfDifference x y x = 1 / 2 ∧
    halfDifference x y y = -1 / 2 := by
  refine ⟨by simp [halfDifference, hxy], ?_⟩
  simp [halfDifference, hxy.symm]
  norm_num

namespace IsPair

variable (h : IsPair x y C)

/-- **The times up to the difference** of `x` and `y`, and the difference. -/
def equiv : ((Unit × EqualTimes x y C) × ℝ) ≃L[ℝ] Times C :=
  have hv : halfDifference x y ∈ Times C :=
    (Times C).smul_mem _ (single_sub_single_mem h.left_mem h.right_mem)
  LinearEquiv.toContinuousLinearEquiv
    { toFun p := ⟨p.1.2.1 + p.2 • halfDifference x y, (Times C).add_mem p.1.2.2.1
        ((Times C).smul_mem _ hv)⟩
      invFun τ := (((), ⟨τ.1 - (τ.1 x - τ.1 y) • halfDifference x y, (Times C).sub_mem τ.2
        ((Times C).smul_mem _ hv), by simp [halfDifference_apply h.ne]; ring⟩), τ.1 x - τ.1 y)
      map_add' p q := Subtype.ext (by simp; module)
      map_smul' r p := Subtype.ext (by simp; module)
      left_inv p := by
        have h1 : p.1.2.1 x = p.1.2.1 y := p.1.2.2.2
        refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) ?_
        · simp [h1, halfDifference_apply h.ne]
          rw [show p.2 * 2⁻¹ - p.2 * (-1 / 2) = p.2 by ring, add_sub_cancel_right]
        · simp [h1, halfDifference_apply h.ne]
          ring
      right_inv τ := Subtype.ext (by simp) }

/-- The distance to the face at which `x` is much later than `y`. -/
theorem faceTime_equiv (τ : Times C) : faceTime h.equiv (fun _ => 0) τ = τ.1 x - τ.1 y := sub_zero _

/-- If `x` is much later than `y`, the times are put in the right order. -/
theorem equiv_symm_eq {τ : Times C} (hτ : 1 ≤ τ.1 x - τ.1 y) :
    ((h.equiv.symm τ).1.2 : E → ℝ) = reorder x y τ.1 := by
  change τ.1 - (τ.1 x - τ.1 y) • halfDifference x y = _
  rw [reorder_eq, change_of_le (by linarith), halfDifference, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

end IsPair

/-- Times up to translation, in the right order. -/
theorem reorder_part (hA : x ∈ A ↔ y ∈ A) (τ : E → ℝ) {i : E} (hi : i ∈ A) :
    reorder x y (part A τ).1 i = reorder x y τ i + -mean A τ := by
  rw [reorder_eq, reorder_eq]
  by_cases hx : x ∈ A
  · simp only [Pi.add_apply, part_apply_of_mem _ hi, part_apply_of_mem _ hx,
      part_apply_of_mem _ (hA.1 hx), sub_sub_sub_cancel_right]
    ring
  · have h1 : i ≠ x := fun h => hx (h ▸ hi)
    have h2 : i ≠ y := fun h => hx (hA.2 (h ▸ hi))
    simp [part_apply_of_mem _ hi, h1, h2, sub_eq_add_neg]

namespace IsCut

/-- The shape of the face at which the events in `B` are much later than those in `A`, if `x` and
`y` belong to the same part. -/
def reorderedFace (_ : IsCut A B C) (x y : E) (τ : Times A × Times B) : ℝ :=
  softMax A (reorder x y τ.1.1) + softMax B (-reorder x y τ.2.1)

variable (h : IsCut A B C)
include h

theorem contDiff_reorderedFace : ContDiff ℝ ∞ (h.reorderedFace x y) :=
  ((contDiff_softMax A).comp (contDiff_reorder.comp ((Times A).subtypeL.contDiff.comp
    contDiff_fst))).add ((contDiff_softMax B).comp (contDiff_reorder.comp
      ((Times B).subtypeL.contDiff.comp contDiff_snd)).neg)

theorem faceTime_reorderedFace (hA : x ∈ A ↔ y ∈ A) (hB : x ∈ B ↔ y ∈ B)
    (τ : Times C) :
    faceTime h.equiv (h.reorderedFace x y) τ = gap A B (reorder x y τ.1) := by
  have h1 : softMax A (reorder x y (part A τ.1).1) = softMax A (reorder x y τ.1) + -mean A τ.1 :=
    softMax_eq_add h.nonempty_left fun i => reorder_part hA τ.1
  have h2 : softMax B (-reorder x y (part B τ.1).1) = softMax B (-reorder x y τ.1) + mean B τ.1 :=
    softMax_eq_add h.nonempty_right fun i hi => by
      rw [Pi.neg_apply, Pi.neg_apply, reorder_part hB τ.1 hi]
      ring
  rw [faceTime, equiv_symm_apply, reorderedFace, h1, h2, gap]
  ring

/-- The faces of some of the times, if they depend on the times of both parts up to translation. -/
private theorem exists_isFace {P Q R : Submodule ℝ (E → ℝ)} (hP : P ≤ Times A) (hQ : Q ≤ Times B)
    (hR : R ≤ Times C) (hPQ : ∀ τ ∈ Times C, τ ∈ R ↔ (part A τ).1 ∈ P ∧ (part B τ).1 ∈ Q) :
    ∃ (e : ((P × Q) × ℝ) ≃L[ℝ] R) (g : P × Q → ℝ), IsFace A B id e g := by
  let F : ((P × Q) × ℝ) →ₗ[ℝ] (Times A × Times B) × ℝ :=
    ((Submodule.inclusion hP).prodMap (Submodule.inclusion hQ)).prodMap .id
  have h1 (p : (P × Q) × ℝ) : ((part A (h.equiv (F p)).1, part B (h.equiv (F p)).1),
      mean B (h.equiv (F p)).1 - mean A (h.equiv (F p)).1) = F p := h.equiv.symm_apply_apply (F p)
  have hA (p : (P × Q) × ℝ) : (part A (h.equiv (F p)).1).1 = p.1.1.1 :=
    congrArg (fun q => q.1.1.1) (h1 p)
  have hB (p : (P × Q) × ℝ) : (part B (h.equiv (F p)).1).1 = p.1.2.1 :=
    congrArg (fun q => q.1.2.1) (h1 p)
  let e : ((P × Q) × ℝ) ≃ₗ[ℝ] R :=
    { toFun p := ⟨(h.equiv (F p)).1, (hPQ _ (h.equiv (F p)).2).2
        ⟨hA p ▸ p.1.1.2, hB p ▸ p.1.2.2⟩⟩
      invFun τ := ((⟨part A τ.1, ((hPQ _ (hR τ.2)).1 τ.2).1⟩,
        ⟨part B τ.1, ((hPQ _ (hR τ.2)).1 τ.2).2⟩), mean B τ.1 - mean A τ.1)
      map_add' p q := Subtype.ext (by simp)
      map_smul' r p := Subtype.ext (by simp)
      left_inv p := Prod.ext (Prod.ext (Subtype.ext (hA p)) (Subtype.ext (hB p)))
        (congrArg Prod.snd (h1 p) :)
      right_inv τ := Subtype.ext (congrArg Subtype.val
        (h.equiv.apply_symm_apply ⟨τ.1, hR τ.2⟩) :) }
  have h2 : ContDiff ℝ ∞ fun p : P × Q =>
      (Submodule.inclusion hP p.1, Submodule.inclusion hQ p.2) :=
    ((Submodule.inclusion hP).prodMap (Submodule.inclusion hQ)).toContinuousLinearMap.contDiff
  exact ⟨e.toContinuousLinearEquiv, _, h.contDiff_face.comp h2, fun _ => rfl, fun _ => rfl,
    fun τ _ => h.faceTime_eq ⟨τ.1, hR τ.2⟩⟩

/-- **The faces of the times at which `x` and `y` happen together**, if both are among the later
events. -/
theorem exists_isFace_right (hx : x ∈ B) (hy : y ∈ B) :
    ∃ (e : ((Times A × EqualTimes x y B) × ℝ) ≃L[ℝ] EqualTimes x y C)
      (g : Times A × EqualTimes x y B → ℝ), IsFace A B id e g :=
  h.exists_isFace le_rfl inf_le_left inf_le_left fun τ hτ => by
    have h1 : τ ∈ EqualTimes x y C ↔ τ x = τ y := and_iff_right hτ
    have h2 : (part B τ).1 ∈ EqualTimes x y B ↔ (part B τ).1 x = (part B τ).1 y :=
      and_iff_right (part B τ).2
    rw [h1, h2, part_apply_of_mem τ hx, part_apply_of_mem τ hy, sub_left_inj,
      and_iff_right (part A τ).2]

/-- **The faces of the times at which `x` and `y` happen together**, if both are among the earlier
events. -/
theorem exists_isFace_left (hx : x ∈ A) (hy : y ∈ A) :
    ∃ (e : ((EqualTimes x y A × Times B) × ℝ) ≃L[ℝ] EqualTimes x y C)
      (g : EqualTimes x y A × Times B → ℝ), IsFace A B id e g :=
  h.exists_isFace inf_le_left le_rfl inf_le_left fun τ hτ => by
    have h1 : τ ∈ EqualTimes x y C ↔ τ x = τ y := and_iff_right hτ
    have h2 : (part A τ).1 ∈ EqualTimes x y A ↔ (part A τ).1 x = (part A τ).1 y :=
      and_iff_right (part A τ).2
    rw [h1, h2, part_apply_of_mem τ hx, part_apply_of_mem τ hy, sub_left_inj,
      and_iff_left (part B τ).2]

end IsCut

section Corners

omit [Fintype E] in
/-- Times which agree outside of `x` and `y`. -/
private theorem reorder_apply {τ : E → ℝ} {i : E} (hx : i ≠ x) (hy : i ≠ y) :
    reorder x y τ i = τ i := by simp [reorder, hx, hy]

/-- The times of a part do not see the times of the other events. -/
private theorem part_reorder (hx : x ∉ A) (hy : y ∉ A) (τ : E → ℝ) :
    part A (reorder x y τ) = part A τ :=
  part_congr (c := 0) fun i hi => by
    rw [reorder_apply (ne_of_mem_of_not_mem hi hx) (ne_of_mem_of_not_mem hi hy), add_zero]

/-- The events `x` and `y` belong to one part. -/
private theorem part_eq_faceMap (hA : IsPair x y A) (τ : E → ℝ) :
    part A τ = faceMap hA.equiv (fun _ => 0) (τ x - τ y) (hA.equiv.symm (part A τ)).1 :=
  eq_faceMap rfl ((hA.faceTime_equiv _).trans (by
    rw [part_apply_of_mem τ hA.left_mem, part_apply_of_mem τ hA.right_mem,
      sub_sub_sub_cancel_right]))

/-- Equal times of a part. -/
private theorem coe_equiv_symm_part (hA : IsPair x y A) {τ : E → ℝ} (h : 1 ≤ τ x - τ y) :
    ((hA.equiv.symm (part A τ)).1.2 : E → ℝ) = part A (reorder x y τ) := by
  have h1 : 1 ≤ (part A τ).1 x - (part A τ).1 y := by
    rwa [part_apply_of_mem τ hA.left_mem, part_apply_of_mem τ hA.right_mem,
      sub_sub_sub_cancel_right]
  have h2 : part A ((hA.equiv.symm (part A τ)).1.2 : E → ℝ) = part A (reorder x y τ) :=
    part_congr fun i hi => by
      rw [hA.equiv_symm_eq h1, reorder_part (iff_of_true hA.left_mem hA.right_mem) τ hi]
  rw [← h2]
  exact congrArg Subtype.val (part_coe ⟨_, (hA.equiv.symm (part A τ)).1.2.2.1⟩).symm

variable {τ : Times C} (hC : IsPair x y C)
  {e : ((Times A × Times B) × ℝ) ≃L[ℝ] Times C} {g : Times A × Times B → ℝ}
  (h : IsFace A B (reorder x y) e g) (ht : 2 ≤ faceTime e g τ)
  (ht' : 2 ≤ faceTime hC.equiv (fun _ => 0) τ)
include h ht ht'

/-- **Corners with the face at which `x` is much later than `y`**, if both are among the later
events. -/
theorem IsPair.exists_corner_right (hB : IsPair x y B) (hx : x ∉ A) (hy : y ∉ A)
    {e₂₃ : ((Times A × EqualTimes x y B) × ℝ) ≃L[ℝ] EqualTimes x y C}
    {g₂₃ : Times A × EqualTimes x y B → ℝ} (h₂₃ : IsFace A B id e₂₃ g₂₃) :
    ∃ τ₂, (hC.equiv.symm τ).1.2 = faceMap e₂₃ g₂₃ (faceTime e g τ) ((e.symm τ).1.1, τ₂) ∧
      (e.symm τ).1.2 = faceMap hB.equiv (fun _ => 0) (faceTime hC.equiv (fun _ => 0) τ)
        ((hC.equiv.symm τ).1.1, τ₂) := by
  rw [hC.faceTime_equiv] at ht' ⊢
  have h1 := hC.equiv_symm_eq (one_le_two.trans ht')
  have h2 : gap A B (hC.equiv.symm τ).1.2 = faceTime e g τ := by
    rw [h1, h.time_eq τ (.inl ht)]
  refine ⟨(hB.equiv.symm (part B τ.1)).1.2, eq_faceMap (Prod.ext (Subtype.ext ?_)
    (Subtype.ext ?_)) ((h₂₃.time_eq _ (.inr (h2.symm ▸ ht))).trans h2), ?_⟩
  · rw [h₂₃.fst_eq, h1, part_reorder hx hy, h.fst_eq]
  · rw [h₂₃.snd_eq, h1, coe_equiv_symm_part hB (one_le_two.trans ht')]
  · exact (Subtype.ext (h.snd_eq τ)).trans (part_eq_faceMap hB τ.1)

/-- **Corners with the face at which `x` is much later than `y`**, if both are among the earlier
events. -/
theorem IsPair.exists_corner_left (hA : IsPair x y A) (hx : x ∉ B) (hy : y ∉ B)
    {e₂₃ : ((EqualTimes x y A × Times B) × ℝ) ≃L[ℝ] EqualTimes x y C}
    {g₂₃ : EqualTimes x y A × Times B → ℝ} (h₂₃ : IsFace A B id e₂₃ g₂₃) :
    ∃ τ₂, (hC.equiv.symm τ).1.2 = faceMap e₂₃ g₂₃ (faceTime e g τ) (τ₂, (e.symm τ).1.2) ∧
      (e.symm τ).1.1 = faceMap hA.equiv (fun _ => 0) (faceTime hC.equiv (fun _ => 0) τ)
        ((hC.equiv.symm τ).1.1, τ₂) := by
  rw [hC.faceTime_equiv] at ht' ⊢
  have h1 := hC.equiv_symm_eq (one_le_two.trans ht')
  have h2 : gap A B (hC.equiv.symm τ).1.2 = faceTime e g τ := by
    rw [h1, h.time_eq τ (.inl ht)]
  refine ⟨(hA.equiv.symm (part A τ.1)).1.2, eq_faceMap (Prod.ext (Subtype.ext ?_)
    (Subtype.ext ?_)) ((h₂₃.time_eq _ (.inr (h2.symm ▸ ht))).trans h2), ?_⟩
  · rw [h₂₃.fst_eq, h1, coe_equiv_symm_part hA (one_le_two.trans ht')]
  · rw [h₂₃.snd_eq, h1, part_reorder hx hy, h.snd_eq]
  · exact (Subtype.ext (h.fst_eq τ)).trans (part_eq_faceMap hA τ.1)

end Corners

/-- **Far out one of the gaps is large**, or `x` is much later than `y`.  No gap has `y` before and
`x` after it. -/
theorem cocompact_le_iSup_comap_reorder (hxy : x ≠ y) (hx : x ∈ C) (hy : y ∈ C) :
    cocompact (Times C) ≤
      (⨆ p : {p : Finset E × Finset E // IsCut p.1 p.2 C ∧ (y ∈ p.1 → x ∈ p.1)},
        comap (fun τ => gap p.1.1 p.1.2 (reorder x y τ.1)) atTop) ⊔
        comap (fun τ => τ.1 x - τ.1 y) atTop := by
  rintro s ⟨hs, hs'⟩
  let ρ (τ : Times C) : Times C := ⟨reorder x y τ.1, reorder_eq x y τ.1 ▸
    (Times C).add_mem τ.2 ((Times C).smul_mem _ (single_sub_single_mem hx hy))⟩
  have h1 : {σ : Times C | ∀ τ, ρ τ = σ → τ ∈ s} ∈
      ⨆ p : {p : Finset E × Finset E // IsCut p.1 p.2 C}, comap (fun τ => gap p.1.1 p.1.2 τ.1)
        atTop := by
    refine mem_iSup.2 fun p => ?_
    by_cases hp : y ∈ p.1.1 → x ∈ p.1.1
    · obtain ⟨t, ht, hts⟩ := mem_comap.1 (mem_iSup.1 hs ⟨p.1, p.2, hp⟩)
      exact mem_comap.2 ⟨t, ht, fun σ hσ τ h => hts (show gap p.1.1 p.1.2 (ρ τ).1 ∈ t from h ▸ hσ)⟩
    · push Not at hp
      have hx' : x ∈ p.1.2 := (mem_union.1 (p.2.union_eq.symm ▸ hx)).resolve_left hp.2
      refine mem_comap.2 ⟨_, mem_atTop 2, fun σ hσ τ h => ?_⟩
      exact absurd (add_one_le_of_le_gap hσ hp.1 hx') (h ▸ (reorder_lt_add_one hxy τ.1).not_ge)
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (cocompact_le_iSup_comap C h1)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨t, ht, hts⟩ := mem_comap.1 hs'
  obtain ⟨r, hr⟩ := mem_atTop_sets.1 ht
  have : ProperSpace (Times C) := FiniteDimensional.proper ℝ _
  refine mem_cocompact.2 ⟨Metric.closedBall 0 (R + max r 1), isCompact_closedBall _ _,
    fun τ hτ => ?_⟩
  rcases le_or_gt (max r 1) (τ.1 x - τ.1 y) with h | h
  · exact hts (hr _ ((le_max_left _ _).trans h))
  refine hKs (fun hτK => hτ (mem_closedBall_zero_iff.2 ?_)) τ rfl
  have h2 : (τ - ρ τ).1 = -(change (τ.1 y - τ.1 x) • (Pi.single x 1 - Pi.single y 1)) := by
    change τ.1 - reorder x y τ.1 = _
    rw [reorder_eq, sub_add_cancel_left]
  have h3 : ‖(Pi.single x 1 - Pi.single y 1 : E → ℝ)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [Pi.norm_single, Pi.norm_single]; norm_num)
  have h4 : ‖τ - ρ τ‖ ≤ max r 1 / 2 * 2 := by
    rw [Submodule.coe_norm, h2, norm_neg, norm_smul]
    exact mul_le_mul (abs_change_le (le_max_right r 1) (by linarith)) h3 (norm_nonneg _)
      (by positivity)
  linarith [norm_le_norm_add_norm_sub' τ (ρ τ), mem_closedBall_zero_iff.1 (hR hτK)]

/-- **Far out one of the gaps is large** if `x` and `y` happen together. -/
theorem cocompact_le_iSup_comap_equalTimes (hx : x ∈ C) (hy : y ∈ C) :
    cocompact (EqualTimes x y C) ≤
      ⨆ p : {p : Finset E × Finset E // IsCut p.1 p.2 C ∧ (x ∈ p.1 ↔ y ∈ p.1)},
        comap (fun τ => gap p.1.1 p.1.2 τ.1) atTop := by
  intro s hs
  have h1 : {τ : Times C | ∀ h : τ.1 x = τ.1 y, (⟨τ.1, τ.2, h⟩ : EqualTimes x y C) ∈ s} ∈
      ⨆ p : {p : Finset E × Finset E // IsCut p.1 p.2 C}, comap (fun τ => gap p.1.1 p.1.2 τ.1)
        atTop := by
    refine mem_iSup.2 fun p => ?_
    by_cases hp : x ∈ p.1.1 ↔ y ∈ p.1.1
    · obtain ⟨t, ht, hts⟩ := mem_comap.1 (mem_iSup.1 hs ⟨p.1, p.2, hp⟩)
      exact mem_comap.2 ⟨t, ht, fun τ hτ h => hts hτ⟩
    · refine mem_comap.2 ⟨_, mem_atTop 2, fun τ hτ h => (hp ?_).elim⟩
      have h2 {i : E} (hi : i ∈ C) (hi' : i ∉ p.1.1) : i ∈ p.1.2 :=
        (mem_union.1 (p.2.union_eq.symm ▸ hi)).resolve_left hi'
      by_contra! h3
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · linarith [add_one_le_of_le_gap hτ h3 (h2 hy h4)]
      · linarith [add_one_le_of_le_gap hτ h4 (h2 hx h3)]
  have h2 := LinearMap.isClosedEmbedding_of_injective (f := Submodule.inclusion
    (inf_le_left : EqualTimes x y C ≤ Times C)) (Submodule.ker_inclusion _ _ _)
  filter_upwards [h2.tendsto_cocompact (cocompact_le_iSup_comap C h1)] with τ hτ
  exact hτ τ.2.2

end FurtherProofs.SingularCube
