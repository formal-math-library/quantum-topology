/-
Two triangles patched to a rectangle at any time of the neck.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.NormalSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPatching

/-!
# Patchings at any time of a neck

The two triangles of a rectangle of height `2 T` can be patched by cut-offs with a window of any
length at any time between the punctures, not only in the middle: the patching commutes with
normal forms that agree with those of the pieces outside the window up to a multiple of the inverse
length.  On a vector the patchings of two windows differ only by the part of it that lies where the
windows differ, and a vector that is small beyond the window is almost a block.

## Main definitions

* `FloerTheory.RectangleSigns.IsNeckCut`: a window between the punctures.
* `FloerTheory.RectangleSigns.cutPatching`: the patching.

## Main results

* `FloerTheory.RectangleSigns.cutPatching_self`: at the middle it is the patching of the neck.
* `FloerTheory.RectangleSigns.exists_isPatched_cutPatching`: it is fine for long windows.
* `FloerTheory.RectangleSigns.norm_cutPatching_sub_le`: vectors seen on one side are blocks.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FarFloer.Signs (Patching TriangleW TriangleE IsModelMap sideCut sidePart isCutoff_side
  side_of_lt side_of_gt side_support sideCut_mul_sidePart exists_slope_sideCut norm_shift_comm_le
  norm_mulI rep_shiftSections)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

section Shifts

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C C₁ C₂ C' : Finset ℝ} {χ₁ χ₂ χ₁' χ₂' : ℝ → ℝ}
  {τ₁ τ₂ τ₁' τ₂' : ℝ}

/-- **Two shifts in a row** multiply the cut-offs and add the translations. -/
theorem coeFn_shiftValue_shiftValue (h₁ : IsShiftCut C C₁ χ₁ τ₁) (h₂ : IsShiftCut C₁ C' χ₂ τ₂)
    (e : Lp (Fin d → ℂ) p (puncturedMeasure C)) :
    shiftValue h₂ (shiftValue h₁ e) =ᵐ[puncturedMeasure C'] fun x =>
      (χ₂ x.2 * χ₁ (x.2 - τ₂)) •
        Punctured.scaleRatio C C' (τ₁ + τ₂) x • e (moveTime (τ₁ + τ₂) x) := by
  filter_upwards [coeFn_shiftValue_smul h₂ (shiftValue h₁ e),
    ae_moveTime (coeFn_shiftValue_smul h₁ e) C' τ₂] with x e₁ e₂
  rw [e₁, e₂, show (moveTime τ₂ x).2 = x.2 - τ₂ by simp [moveTime],
    show moveTime τ₁ (moveTime τ₂ x) = moveTime (τ₁ + τ₂) x by simp [moveTime]; ring]
  have h := (scale_spec C₁ (moveTime τ₂ x)).2.2
  have hr : Punctured.scaleRatio C₁ C' τ₂ x * Punctured.scaleRatio C C₁ τ₁ (moveTime τ₂ x) =
      Punctured.scaleRatio C C' (τ₁ + τ₂) x := by
    simp only [Punctured.scaleRatio,
      show moveTime τ₁ (moveTime τ₂ x) = moveTime (τ₁ + τ₂) x by simp [moveTime]; ring]
    linear_combination (scale C' x * unscale C (moveTime (τ₁ + τ₂) x)) * h
  rw [← hr]
  simp only [smul_smul]
  congr 1
  ring

/-- **Two pairs of shifts differ only where their cut-offs do.**  On a vector they differ as on
any vector equal to it there. -/
theorem shiftValue_shiftValue_sub_eq (h₁ : IsShiftCut C C₁ χ₁ τ₁) (h₂ : IsShiftCut C₁ C' χ₂ τ₂)
    (h₁' : IsShiftCut C C₂ χ₁' τ₁') (h₂' : IsShiftCut C₂ C' χ₂' τ₂')
    (hτ : τ₁ + τ₂ = τ₁' + τ₂') {e u : Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hu : ∀ᵐ y ∂puncturedMeasure C, χ₂ (y.2 + (τ₁ + τ₂)) * χ₁ (y.2 + τ₁) ≠
      χ₂' (y.2 + (τ₁ + τ₂)) * χ₁' (y.2 + τ₁') → u y = e y) :
    shiftValue h₂ (shiftValue h₁ e) - shiftValue h₂' (shiftValue h₁' e) =
      shiftValue h₂ (shiftValue h₁ u) - shiftValue h₂' (shiftValue h₁' u) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (shiftValue h₂ (shiftValue h₁ e))
      (shiftValue h₂' (shiftValue h₁' e)),
    Lp.coeFn_sub (shiftValue h₂ (shiftValue h₁ u)) (shiftValue h₂' (shiftValue h₁' u)),
    coeFn_shiftValue_shiftValue h₁ h₂ e, coeFn_shiftValue_shiftValue h₁' h₂' e,
    coeFn_shiftValue_shiftValue h₁ h₂ u, coeFn_shiftValue_shiftValue h₁' h₂' u,
    ae_moveTime hu C' (τ₁ + τ₂)] with x s₁ s₂ a a' b b' hx
  rw [s₁, s₂, Pi.sub_apply, Pi.sub_apply, a, a', b, b', ← hτ, ← sub_smul, ← sub_smul]
  rw [show (moveTime (τ₁ + τ₂) x).2 = x.2 - (τ₁ + τ₂) by simp [moveTime],
    show x.2 - (τ₁ + τ₂) + (τ₁ + τ₂) = x.2 by ring,
    show x.2 - (τ₁ + τ₂) + τ₁ = x.2 - τ₂ by ring,
    show x.2 - (τ₁ + τ₂) + τ₁' = x.2 - τ₂' by rw [hτ]; ring] at hx
  by_cases h : χ₂ x.2 * χ₁ (x.2 - τ₂) = χ₂' x.2 * χ₁' (x.2 - τ₂')
  · rw [h, sub_self, zero_smul, zero_smul]
  · rw [hx h]

/-- Two shifts in a row see only where their cut-offs are not zero. -/
theorem shiftValue_shiftValue_congr (h₁ : IsShiftCut C C₁ χ₁ τ₁) (h₂ : IsShiftCut C₁ C' χ₂ τ₂)
    {e u : Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hu : ∀ᵐ y ∂puncturedMeasure C,
      χ₂ (y.2 + (τ₁ + τ₂)) * χ₁ (y.2 + τ₁) ≠ 0 → u y = e y) :
    shiftValue h₂ (shiftValue h₁ e) = shiftValue h₂ (shiftValue h₁ u) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftValue_shiftValue h₁ h₂ e, coeFn_shiftValue_shiftValue h₁ h₂ u,
    ae_moveTime hu C' (τ₁ + τ₂)] with x a b hx
  rw [a, b]
  rw [show (moveTime (τ₁ + τ₂) x).2 = x.2 - (τ₁ + τ₂) by simp [moveTime],
    show x.2 - (τ₁ + τ₂) + (τ₁ + τ₂) = x.2 by ring,
    show x.2 - (τ₁ + τ₂) + τ₁ = x.2 - τ₂ by ring] at hx
  by_cases h : χ₂ x.2 * χ₁ (x.2 - τ₂) = 0
  · rw [h, zero_smul, zero_smul]
  · rw [hx h]

/-- One bound for all shifts between strips with at most two punctures. -/
theorem norm_shiftValue_le_hundred {χ : ℝ → ℝ} {τ : ℝ} (h : IsShiftCut C C' χ τ)
    (hC : C.card ≤ 2) (hC' : C'.card ≤ 2) (e : Lp (Fin d → ℂ) p (puncturedMeasure C)) :
    ‖shiftValue h e‖ ≤ 100 * ‖e‖ := by
  refine (ContinuousLinearMap.le_of_opNorm_le _ (FarFloer.Signs.norm_shiftTargets_le h) e).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg e))
  have a : (C.card : ℝ) ≤ 2 := by exact_mod_cast hC
  have a' : (C'.card : ℝ) ≤ 2 := by exact_mod_cast hC'
  have b : √(1 + 9 * (C.card : ℝ)) ≤ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  calc √(1 + 9 * (C.card : ℝ)) * (1 + 9 * C'.card) ≤ 5 * 19 :=
        mul_le_mul b (by linarith) (by positivity) (by norm_num)
    _ ≤ 100 := by norm_num

/-- Shifts of sections with equal cut-offs and translations are equal. -/
theorem shiftSections_congr {hC : IsSpaced C} {hC' : IsSpaced C'} {χ χ' : ℝ → ℝ} {τ τ' : ℝ}
    (h : IsShiftCut C C' χ τ) (h' : IsShiftCut C C' χ' τ') (e : χ = χ') (eτ : τ = τ') :
    (shiftSections h : PuncturedSections d hC p →L[ℝ] PuncturedSections d hC' p) =
      shiftSections h' := by
  subst e eτ
  rfl

/-- Shifts of right-hand sides with equal cut-offs and translations are equal. -/
theorem shiftValue_congr {χ χ' : ℝ → ℝ} {τ τ' : ℝ}
    (h : IsShiftCut C C' χ τ) (h' : IsShiftCut C C' χ' τ') (e : χ = χ') (eτ : τ = τ') :
    (shiftValue h : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] _) = shiftValue h' := by
  subst e eτ
  rfl

end Shifts

variable {d : ℕ} {T : NeckLength} {u W : ℝ}

/-- A window of length about `W` below the time `2 u`, between the punctures `0` and `2 T`. -/
def IsNeckCut (T : NeckLength) (u W : ℝ) : Prop :=
  4 ≤ W ∧ 2 ≤ 2 * u - 3 * W / 2 ∧ 2 * u - W / 2 ≤ 2 * (T : ℝ) - 2

/-- The middle of the neck is one. -/
theorem isNeckCut_self (T : NeckLength) : IsNeckCut T T T := by
  have : (4 : ℝ) < T := T.2
  exact ⟨this.le, by linarith, by linarith⟩

/-- Below the window the cut-offs are those of the first piece. -/
theorem IsNeckCut.of_lt (h : IsNeckCut T u W) {t : ℝ} (ht : t < 2 * u - 3 * W / 2) (k : Bool) :
    sideCut 1 u W k t = (bif k then 0 else 1) ∧ sidePart 1 u W k t = (bif k then 0 else 1) := by
  obtain ⟨a, b, c, e⟩ := side_of_lt (σ := 1) h.1 (U := u) (t := t) (by simpa using ht)
  cases k <;> simp [a, b, c, e]

/-- Above the window they are those of the second. -/
theorem IsNeckCut.of_gt (h : IsNeckCut T u W) {t : ℝ} (ht : 2 * u - W / 2 < t) (k : Bool) :
    sideCut 1 u W k t = (bif k then 1 else 0) ∧ sidePart 1 u W k t = (bif k then 1 else 0) := by
  obtain ⟨a, b, c, e⟩ := side_of_gt (σ := 1) h.1 (U := u) (t := t) (by simpa using ht)
  cases k <;> simp [a, b, c, e]

/-- The times at which only the piece `k` is seen. -/
def clearSide (u W : ℝ) (k : Bool) : Set ℝ :=
  bif k then Ioi (2 * u - W / 2) else Iio (2 * u - 3 * W / 2)

/-- There the cut-offs are those of this piece. -/
theorem IsNeckCut.of_mem (h : IsNeckCut T u W) {k : Bool} {t : ℝ} (ht : t ∈ clearSide u W k)
    (j : Bool) :
    sideCut 1 u W j t = (if j = k then 1 else 0) ∧
      sidePart 1 u W j t = if j = k then 1 else 0 := by
  cases k
  · obtain ⟨a, b⟩ := h.of_lt (show t < _ from ht) j
    cases j <;> simp_all
  · obtain ⟨a, b⟩ := h.of_gt (show _ < t from ht) j
    cases j <;> simp_all

/-- A cut-off that is that of one piece near both punctures inserts it. -/
theorem isShiftCut_piece {χ : ℝ → ℝ} (hχ : GLUA.IsCutoff χ) (T : NeckLength) (k : Bool)
    (h₀ : ∀ t, |t| < 1 → χ t = bif k then 0 else 1)
    (h₂ : ∀ t, |t - 2 * (T : ℝ)| < 1 → χ t = bif k then 1 else 0) :
    IsShiftCut ({0} : Finset ℝ) {0, 2 * (T : ℝ)} χ (glueShift (T : ℝ) k) := by
  have hT : (4 : ℝ) < T := T.2
  refine ⟨hχ, fun c hc t ht => ?_, fun c hc => ?_⟩
  · obtain rfl | rfl : c = 0 ∨ c = 2 * (T : ℝ) := by
      cases k <;> simp [glueShift, sub_eq_zero] at hc <;> tauto
    · rw [h₀ t (by simpa using ht), h₀ 0 (by simp)]
    · rw [h₂ t ht, h₂ (2 * (T : ℝ)) (by simp)]
  · constructor
    · intro h
      rcases Finset.mem_insert.1 h with rfl | h
      · cases k
        · simp [glueShift]
        · exact absurd (by simpa using h₀ 0 (by simp)) hc
      · obtain rfl := Finset.mem_singleton.1 h
        cases k
        · exact absurd (by simpa using h₂ (2 * (T : ℝ)) (by simp)) hc
        · simp [glueShift]
    · intro h
      cases k <;> simp [glueShift, sub_eq_zero] at h <;> simp [h]

/-- The insertion of a piece. -/
theorem isShiftCut_cutIns (h : IsNeckCut T u W) (k : Bool) :
    IsShiftCut ({0} : Finset ℝ) {0, 2 * (T : ℝ)} (sideCut 1 u W k) (glueShift (T : ℝ) k) :=
  isShiftCut_piece (isCutoff_side (isCutoff_insCut W k) 1 _) T k
    (fun _ ht => (h.of_lt (by linarith [(abs_lt.1 ht).2, h.2.1]) k).1)
    fun _ ht => (h.of_gt (by linarith [(abs_lt.1 ht).1, h.2.2]) k).1

/-- The partition of the identity, as an insertion. -/
theorem isShiftCut_cutPart (h : IsNeckCut T u W) (k : Bool) :
    IsShiftCut ({0} : Finset ℝ) {0, 2 * (T : ℝ)} (sidePart 1 u W k) (glueShift (T : ℝ) k) :=
  isShiftCut_piece (isCutoff_side (isCutoff_partCut W k) 1 _) T k
    (fun _ ht => (h.of_lt (by linarith [(abs_lt.1 ht).2, h.2.1]) k).2)
    fun _ ht => (h.of_gt (by linarith [(abs_lt.1 ht).1, h.2.2]) k).2

/-- The restriction to a piece. -/
theorem isShiftCut_cutRes (h : IsNeckCut T u W) (k : Bool) :
    IsShiftCut ({0, 2 * (T : ℝ)} : Finset ℝ) {0}
      (fun t => sidePart 1 u W k (t + glueShift (T : ℝ) k)) (-glueShift (T : ℝ) k) :=
  (isShiftCut_cutPart h k).symm

/-- The partition on the rectangle. -/
theorem isShiftCut_cutPart_self (h : IsNeckCut T u W) (k : Bool) :
    IsShiftCut ({0, 2 * (T : ℝ)} : Finset ℝ) {0, 2 * (T : ℝ)} (sidePart 1 u W k) 0 := by
  refine isShiftCut_self (isCutoff_side (isCutoff_partCut W k) 1 _) fun c hc t ht => ?_
  rcases Finset.mem_insert.1 hc with rfl | hc
  · rw [(h.of_lt (t := t) (by linarith [(abs_le.1 ht).2, h.2.1]) k).2,
      (h.of_lt (t := 0) (by linarith [h.2.1]) k).2]
  · obtain rfl := Finset.mem_singleton.1 hc
    rw [(h.of_gt (t := t) (by linarith [(abs_le.1 ht).1, h.2.2]) k).2,
      (h.of_gt (t := 2 * (T : ℝ)) (by linarith [h.2.2]) k).2]

/-- Restriction and insertion multiply by the partition. -/
theorem isShiftCut_cutProd (h : IsNeckCut T u W) (k : Bool) :
    IsShiftCut ({0, 2 * (T : ℝ)} : Finset ℝ) {0, 2 * (T : ℝ)}
      (fun t => sideCut 1 u W k t *
        sidePart 1 u W k (t - glueShift (T : ℝ) k + glueShift (T : ℝ) k))
      (-glueShift (T : ℝ) k + glueShift (T : ℝ) k) := by
  simp only [sub_add_cancel, neg_add_cancel, sideCut_mul_sidePart 1 u W k]
  exact isShiftCut_cutPart_self h k

/-- The restriction to both pieces and the insertion give back every section. -/
theorem cut_sum_jets (h : IsNeckCut T u W)
    (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4
      (puncturedMeasure ({0, 2 * (T : ℝ)} : Finset ℝ))) :
    shiftJets (isShiftCut_cutIns h false) (shiftJets (isShiftCut_cutRes h false) ξ) +
      shiftJets (isShiftCut_cutIns h true) (shiftJets (isShiftCut_cutRes h true) ξ) = ξ := by
  rw [shiftJets_shiftJets _ _ (isShiftCut_cutProd h false),
    shiftJets_shiftJets _ _ (isShiftCut_cutProd h true)]
  have hone : (fun t => sidePart 1 u W false t + sidePart 1 u W true t) = fun _ => 1 :=
    funext fun t => by rw [add_comm]; exact partCut_add W _
  calc _ = shiftJets (isShiftCut_cutPart_self h false) ξ +
        shiftJets (isShiftCut_cutPart_self h true) ξ := by
          congr! 3
          · exact funext fun t => by
              rw [sub_add_cancel]; exact congrFun (sideCut_mul_sidePart 1 u W _) t
          · exact neg_add_cancel _
          · exact funext fun t => by
              rw [sub_add_cancel]; exact congrFun (sideCut_mul_sidePart 1 u W _) t
          · exact neg_add_cancel _
    _ = shiftJets (isShiftCut_whole _) ξ := by
          rw [shiftJets_add _ _ (hone.symm ▸ isShiftCut_whole _)]
          congr! 2
    _ = ξ := shiftJets_one (isShiftCut_whole _) ξ

/-- The same for right-hand sides. -/
theorem cut_sum_value (h : IsNeckCut T u W)
    (f : Lp (Fin d → ℂ) 4 (puncturedMeasure ({0, 2 * (T : ℝ)} : Finset ℝ))) :
    shiftValue (isShiftCut_cutIns h false) (shiftValue (isShiftCut_cutRes h false) f) +
      shiftValue (isShiftCut_cutIns h true) (shiftValue (isShiftCut_cutRes h true) f) = f := by
  rw [shiftValue_shiftValue _ _ (isShiftCut_cutProd h false),
    shiftValue_shiftValue _ _ (isShiftCut_cutProd h true)]
  have hone : (fun t => sidePart 1 u W false t + sidePart 1 u W true t) = fun _ => 1 :=
    funext fun t => by rw [add_comm]; exact partCut_add W _
  calc _ = shiftValue (isShiftCut_cutPart_self h false) f +
        shiftValue (isShiftCut_cutPart_self h true) f := by
          congr! 3
          · exact funext fun t => by
              rw [sub_add_cancel]; exact congrFun (sideCut_mul_sidePart 1 u W _) t
          · exact neg_add_cancel _
          · exact funext fun t => by
              rw [sub_add_cancel]; exact congrFun (sideCut_mul_sidePart 1 u W _) t
          · exact neg_add_cancel _
    _ = shiftValue (isShiftCut_whole _) f := by
          rw [shiftValue_add _ _ (hone.symm ▸ isShiftCut_whole _)]
          congr! 2
    _ = f := shiftValue_one (isShiftCut_whole _) f

variable (d) in
/-- **The patching of two triangles at a window of the neck.** -/
def cutPatching (h : IsNeckCut T u W) :
    Patching (TriangleW d) (TriangleW d) (RectangleW d (neckHeight_le T)) (TriangleE d)
      (TriangleE d) (RectangleE d (2 * (T : ℝ))) where
  cutW := shiftSections (isShiftCut_cutIns h false)
  cutW' := shiftSections (isShiftCut_cutIns h true)
  resW := shiftSections (isShiftCut_cutRes h false)
  resW' := shiftSections (isShiftCut_cutRes h true)
  cutE := shiftValue (isShiftCut_cutIns h false)
  cutE' := shiftValue (isShiftCut_cutIns h true)
  resE := shiftValue (isShiftCut_cutRes h false)
  resE' := shiftValue (isShiftCut_cutRes h true)
  sum_W _ := Subtype.ext (cut_sum_jets h _)
  sum_E f := cut_sum_value h f

variable (d) in
/-- **In the middle it is the patching of the neck.** -/
theorem cutPatching_self (T : NeckLength) :
    cutPatching d (isNeckCut_self T) = trianglePatching d T := by
  have e₁ : ∀ k, sideCut 1 (T : ℝ) T k = insCut (T : ℝ) k := fun k =>
    funext fun t => by simp [sideCut]
  have e₂ : ∀ k, (fun t => sidePart 1 (T : ℝ) T k (t + glueShift (T : ℝ) k)) =
      fun t => partCut (T : ℝ) k (t + glueShift (T : ℝ) k) := fun k =>
    funext fun t => by simp [sidePart]
  simp only [cutPatching, trianglePatching, neckPatching]
  congr 1 <;> first
    | exact shiftSections_congr _ _ (e₁ _) rfl
    | exact shiftSections_congr _ _ (e₂ _) rfl
    | exact shiftValue_congr _ _ (e₁ _) rfl
    | exact shiftValue_congr _ _ (e₂ _) rfl

/-- The patchings have one bound. -/
theorem exists_norm_cutPatching_le (d : ℕ) :
    ∃ c : ℝ, 100 ≤ c ∧ ∀ (T : NeckLength) {u W : ℝ} (h : IsNeckCut T u W) (k : Bool),
      ‖(shiftSections (isShiftCut_cutIns h k) :
        TriangleW d →L[ℝ] RectangleW d (neckHeight_le T))‖ ≤ c ∧
      ‖(shiftSections (isShiftCut_cutRes h k) :
        RectangleW d (neckHeight_le T) →L[ℝ] TriangleW d)‖ ≤ c := by
  obtain ⟨K, hK0, hK⟩ := exists_slope_sideCut
  refine ⟨(1 + 2 * 5 + K) * 19 + 100, by nlinarith, fun T u W h k => ?_⟩
  have hW0 : 0 < W := by linarith [h.1]
  have hKW : K / |W| ≤ K := div_le_self hK0 (by rw [abs_of_pos hW0]; linarith [h.1])
  have hn : ∀ {C C' : Finset ℝ}, C.card ≤ 2 → C'.card ≤ 2 →
      (1 + 2 * √(1 + 9 * C.card) + K) * (1 + 9 * C'.card) ≤ (1 + 2 * 5 + K) * 19 + 100 := by
    intro C C' a a'
    have a : (C.card : ℝ) ≤ 2 := by exact_mod_cast a
    have a' : (C'.card : ℝ) ≤ 2 := by exact_mod_cast a'
    have b : √(1 + 9 * (C.card : ℝ)) ≤ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have := mul_le_mul (show 1 + 2 * √(1 + 9 * (C.card : ℝ)) + K ≤ 1 + 2 * 5 + K by linarith)
      (show 1 + 9 * (C'.card : ℝ) ≤ 19 by linarith) (by positivity) (by linarith)
    linarith
  have c2 : ({0, 2 * (T : ℝ)} : Finset ℝ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  exact ⟨(FarFloer.Signs.norm_shiftSections_le _ fun t => ((hK 1 u W k t).1.trans hKW)).trans
      (hn (by simp) c2),
    (FarFloer.Signs.norm_shiftSections_le _ fun t => by
      rw [deriv_comp_add_const]; exact (hK 1 u W k _).2.trans hKW).trans (hn c2 (by simp))⟩

/-- **The patching is fine.**  Long windows commute, up to a constant over their length, with
normal forms that agree with those of the pieces where these are seen. -/
theorem exists_isPatched_cutPatching (d : ℕ) :
    ∃ c K : ℝ, 1 ≤ c ∧ 0 ≤ K ∧ ∀ (T : NeckLength) (u W : ℝ) (h : IsNeckCut T u W)
      (B S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (L : RectangleW d (neckHeight_le T) →L[ℝ] RectangleE d (2 * (T : ℝ)))
      (L₁ L₂ : TriangleW d →L[ℝ] TriangleE d),
      IsModelMap B L → IsModelMap S₁ L₁ → IsModelMap S₂ L₂ →
      (∀ x ∈ interior strip, x.2 ≤ 2 * u - W / 2 → B x = S₁ x) →
      (∀ x ∈ interior strip, 2 * u - 3 * W / 2 ≤ x.2 → B x = S₂ (moveTime (2 * (T : ℝ)) x)) →
        (cutPatching d h).IsPatched L L₁ L₂ c (K / W) := by
  obtain ⟨c, hc, hb⟩ := exists_norm_cutPatching_le d
  obtain ⟨K, hK0, hK⟩ := exists_slope_sideCut
  refine ⟨c, 19 * K, by linarith, by positivity,
    fun T u W h B S₁ S₂ L L₁ L₂ hL hL₁ hL₂ g₁ g₂ => ?_⟩
  have hW0 : 0 < W := by linarith [h.1]
  have c2 : ({0, 2 * (T : ℝ)} : Finset ℝ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hcard : ∀ {D : Finset ℝ}, D.card ≤ 2 → ∀ b : ℝ, 0 ≤ b →
      1 * (K / |W| * (1 + 9 * D.card)) * b ≤ 19 * K / W * b := fun {D} hD b hb => by
    have : (D.card : ℝ) ≤ 2 := by exact_mod_cast hD
    rw [one_mul, abs_of_pos hW0, show 19 * K / W = K / W * 19 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hb
  have hI : ∀ x : ℝ × ℝ, x ∈ interior strip → ∀ v : Fin d → ℂ,
      ‖Gauge.mulI d v‖ ≤ 1 * ‖v‖ := fun _ _ v => (norm_mulI v).trans_le (one_mul _).ge
  have hsupp : ∀ {t : ℝ}, (sideCut 1 u W false t ≠ 0 → t ≤ 2 * u - W / 2) ∧
      (sideCut 1 u W true t ≠ 0 → 2 * u - 3 * W / 2 ≤ t) ∧
      (sidePart 1 u W false t ≠ 0 → t ≤ 2 * u - W / 2) ∧
      (sidePart 1 u W true t ≠ 0 → 2 * u - 3 * W / 2 ≤ t) := fun {t} => by
    simpa using side_support (σ := 1) (U := u) (t := t) h.1
  have hmove : ∀ (τ : ℝ), ∀ y ∈ interior strip, moveTime τ y ∈ interior strip := by
    intro τ y hy
    rw [HeegaardFloer.strip, interior_prod_eq, interior_univ] at hy ⊢
    exact ⟨hy.1, mem_univ _⟩
  have e0 : ∀ y : ℝ × ℝ, moveTime (glueShift (T : ℝ) false) y = y := fun y => by
    simp [glueShift, moveTime]
  have e0' : ∀ y : ℝ × ℝ, moveTime (-glueShift (T : ℝ) false) y = y := fun y => by
    simp [glueShift, moveTime]
  have e2 : ∀ y : ℝ × ℝ, moveTime (glueShift (T : ℝ) true) y = moveTime (2 * (T : ℝ)) y :=
    fun y => by simp [glueShift]
  refine ⟨by linarith, ⟨(hb T h false).1, (hb T h true).1⟩, ⟨(hb T h false).2, (hb T h true).2⟩,
    ⟨ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun f =>
      (norm_shiftValue_le_hundred (isShiftCut_cutRes h false) c2 (by simp) f).trans
        (mul_le_mul_of_nonneg_right hc (norm_nonneg f)),
    ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun f =>
      (norm_shiftValue_le_hundred (isShiftCut_cutRes h true) c2 (by simp) f).trans
        (mul_le_mul_of_nonneg_right hc (norm_nonneg f))⟩,
    fun x => ?_, fun x => ?_, fun w => ?_, fun w => ?_⟩
  · exact (norm_shift_comm_le (isShiftCut_cutIns h false) (fun t => (hK 1 u W false t).1) hL₁ hL
      zero_le_one hI (fun y _ _ => rfl)
      (fun y hy h0 => by rw [e0]; exact g₁ y hy (hsupp.1 h0)) x).trans
      (hcard c2 _ (norm_nonneg _))
  · exact (norm_shift_comm_le (isShiftCut_cutIns h true) (fun t => (hK 1 u W true t).1) hL₂ hL
      zero_le_one hI (fun y _ _ => rfl)
      (fun y hy h0 => by rw [e2]; exact g₂ y hy (hsupp.2.1 h0)) x).trans
      (hcard c2 _ (norm_nonneg _))
  · rw [norm_sub_rev]
    exact (norm_shift_comm_le (isShiftCut_cutRes h false)
      (fun t => by rw [deriv_comp_add_const]; exact (hK 1 u W false _).2) hL hL₁
      zero_le_one hI (fun y _ _ => rfl) (fun y hy h0 => by
        rw [e0']
        exact (g₁ y hy (hsupp.2.2.1 (by simpa [glueShift] using h0))).symm) w).trans
      (hcard (by simp) _ (norm_nonneg _))
  · rw [norm_sub_rev]
    refine (norm_shift_comm_le (isShiftCut_cutRes h true)
      (fun t => by rw [deriv_comp_add_const]; exact (hK 1 u W true _).2) hL hL₂
      zero_le_one hI (fun y _ _ => rfl) (fun y hy h0 => ?_) w).trans
      (hcard (by simp) _ (norm_nonneg _))
    rw [g₂ (moveTime (-glueShift (T : ℝ) true) y) (hmove _ y hy)
      (hsupp.2.2.2 (by simpa [moveTime, glueShift] using h0)), ← e2, moveTime_moveTime_neg]

/-- **A vector seen on one side of the window is almost a block.**  If `v` is `e` where the piece
`k` is not seen alone, the restriction of the inserted vector misses `e` by a multiple of `v`, and
the other piece sees a multiple of `v`. -/
theorem norm_cutPatching_sub_le (h : IsNeckCut T u W) (k : Bool) {e v : TriangleE d}
    (hv : ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ),
      y.2 + glueShift (T : ℝ) k ∉ clearSide u W k → v y = e y) :
    ‖shiftValue (isShiftCut_cutRes h k) (shiftValue (isShiftCut_cutIns h k) e) - e‖ ≤
        10001 * ‖v‖ ∧
      ‖shiftValue (isShiftCut_cutRes h !k) (shiftValue (isShiftCut_cutIns h k) e)‖ ≤
        10000 * ‖v‖ := by
  have c2 : ({0, 2 * (T : ℝ)} : Finset ℝ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have h2 : ∀ (j : Bool), ‖shiftValue (isShiftCut_cutRes h j)
      (shiftValue (isShiftCut_cutIns h k) v)‖ ≤ 10000 * ‖v‖ := fun j =>
    ((norm_shiftValue_le_hundred _ c2 (by simp) _).trans (mul_le_mul_of_nonneg_left
      (norm_shiftValue_le_hundred _ (by simp) c2 v) (by norm_num))).trans_eq (by ring)
  have hone := isShiftCut_whole ({0} : Finset ℝ)
  have key := shiftValue_shiftValue_sub_eq (d := d) (p := 4) (isShiftCut_cutIns h k)
    (isShiftCut_cutRes h k) hone hone
    (show glueShift (T : ℝ) k + -glueShift (T : ℝ) k = 0 + 0 by ring) (e := e) (u := v)
    (hv.mono fun y hy h0 => hy fun h1 => h0 (by
      simp [(h.of_mem h1 k).1, (h.of_mem h1 k).2]))
  simp only [shiftValue_one hone] at key
  refine ⟨?_, ?_⟩
  · rw [key]
    exact (norm_sub_le _ _).trans (by linarith [h2 k])
  · rw [shiftValue_shiftValue_congr (isShiftCut_cutIns h k) (isShiftCut_cutRes h !k)
      (u := v) (hv.mono fun y hy h0 => hy fun h1 => h0 ?_)]
    · exact h2 _
    · rw [show y.2 + (glueShift (T : ℝ) k + -glueShift (T : ℝ) (!k)) + glueShift (T : ℝ) (!k) =
          y.2 + glueShift (T : ℝ) k by ring, (h.of_mem h1 (!k)).2]
      simp

/-- Where a piece is seen alone an evaluation of the restriction reads the section of the whole,
that of an insertion the piece. -/
theorem rep_cutPatching (h : IsNeckCut T u W) {k : Bool} {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip ({0} : Finset ℝ))
    (hxk : x.2 + glueShift (T : ℝ) k ∈ clearSide u W k) :
    (∀ j (ξ : TriangleW d),
      rep (shiftSections (hC' := isSpaced_zero) (isShiftCut_cutRes h k)
        (shiftSections (hC' := isSpaced_pair (neckHeight_le T)) (isShiftCut_cutIns h j) ξ)) x =
        if j = k then rep ξ x else 0) ∧
      ∀ w : RectangleW d (neckHeight_le T),
        rep (shiftSections (hC' := isSpaced_zero) (isShiftCut_cutRes h k) w) x =
          rep w (x.1, x.2 + glueShift (T : ℝ) k) := by
  have hz : (x.1, x.2 + glueShift (T : ℝ) k) ∈ puncturedStrip ({0, 2 * (T : ℝ)} : Finset ℝ) := by
    obtain ⟨hxs, hxc⟩ := FarFloer.Signs.mem_puncturedStrip_iff.1 hx
    refine FarFloer.Signs.mem_puncturedStrip_iff.2 ⟨⟨hxs.1, mem_univ _⟩, fun c hc heq => ?_⟩
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 heq
    simp only at e₁ e₂
    have hne : x.2 ≠ 0 := fun h0 => hxc 0 (by simp) (Prod.ext e₁ h0)
    rw [e₂] at hxk
    have := h.2.1
    have := h.2.2
    have := h.1
    rcases Finset.mem_insert.1 hc with rfl | hc
    · cases k
      · exact hne (by simpa [glueShift] using e₂)
      · simp [clearSide] at hxk
        linarith
    · obtain rfl := Finset.mem_singleton.1 hc
      cases k
      · simp [clearSide] at hxk
        linarith
      · exact hne (by simp [glueShift] at e₂; linarith)
  have hres : ∀ w : RectangleW d (neckHeight_le T),
      rep (shiftSections (hC' := isSpaced_zero) (isShiftCut_cutRes h k) w) x =
        rep w (x.1, x.2 + glueShift (T : ℝ) k) := fun w => by
    rw [rep_shiftSections _ _ hx, (h.of_mem hxk k).2, if_pos rfl, one_smul]
    simp [moveTime]
  refine ⟨fun j ξ => ?_, hres⟩
  rw [hres, rep_shiftSections _ _ hz, (h.of_mem hxk j).1]
  split_ifs with hj
  · subst hj
    simp [moveTime]
  · rw [zero_smul]

end FloerTheory.RectangleSigns

end
