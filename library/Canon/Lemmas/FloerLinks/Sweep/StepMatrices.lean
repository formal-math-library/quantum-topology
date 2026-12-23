/-
The differential of a diagram of strands of colour one on its coloured resolutions.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.ColourSpecialise
import Canon.Lemmas.LinkPoly.FoamEvaluation.CrossingRoundTrip
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstPigments
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneEntries

/-!
# The steps as matrices on coloured resolutions

Over the rational functions of the roots the chains of a diagram have a coordinate at each
coloured resolution, and the steps at one crossing act by a matrix with at most one entry in each
row and in each column.  These matrices square to zero and anticommute.

* `FloerLinks.Sweep.Coloured`: the coloured resolutions.
* `FloerLinks.Sweep.stepEntries`: the steps at a crossing.
* `FloerLinks.Sweep.stepEntries_ne_zero_iff`: their entries that are not zero.
* `FloerLinks.Sweep.stepEntries_anticomm`: those of two crossings anticommute.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3

/-- The coloured resolutions. -/
abbrev Coloured (N : ℕ) (D : DrawnDiagram) : Type :=
  Σ r : D.State, {γ // γ ∈ (D.resolution r).colourings N}

variable {N : ℕ} {D : DrawnDiagram}

/-- The pigments on the pieces of a coloured resolution. -/
def pigments (x : Coloured N D) : D.Piece → Finset (Fin N) := D.pieceColour x.1 x.2.1

/-- They are a colouring on the pieces. -/
theorem isPieceColouring_pigments (x : Coloured N D) :
    D.IsPieceColouring (D.pieceThickness x.1) (pigments x) :=
  (D.colouringsEquiv N x.1 x.2).2

/-- A colouring on the pieces is that of a coloured resolution. -/
theorem exists_pigments_eq {r : D.State} {κ : D.Piece → Finset (Fin N)}
    (h : D.IsPieceColouring (D.pieceThickness r) κ) :
    ∃ γ : {γ // γ ∈ (D.resolution r).colourings N}, pigments (⟨r, γ⟩ : Coloured N D) = κ :=
  ⟨(D.colouringsEquiv N r).symm ⟨κ, h⟩,
    congrArg Subtype.val ((D.colouringsEquiv N r).apply_symm_apply ⟨κ, h⟩)⟩

/-- A coloured resolution is given by its choices and its pigments. -/
theorem coloured_ext {x y : Coloured N D} (h₁ : x.1 = y.1) (h₂ : pigments x = pigments y) :
    x = y := by
  obtain ⟨r, γ⟩ := x
  obtain ⟨r', γ'⟩ := y
  obtain rfl : r = r' := h₁
  exact congrArg _ (Subtype.ext (D.pieceColour_injective h₂))

open Classical in
/-- The steps at one crossing, with their signs, on coloured resolutions. -/
def stepEntries (N : ℕ) (D : DrawnDiagram) (c : Fin D.numCrossings) :
    Matrix (Coloured N D) (Coloured N D) (RatFunInt N) := fun x y =>
  if h : D.IsStepAt c x.1 y.1 then
    (D.stepSign c x.1 : RatFunInt N) * colourMatrix N (D.stepFoam h) x.2.1 y.2.1
  else 0

variable {c d : Fin D.numCrossings}

/-- In a diagram of strands of colour one a choice is zero or one. -/
theorem choice_le_one (hD : D.IsUncoloured) (r : D.State) (c : Fin D.numCrossings) :
    (r c : ℕ) ≤ 1 := by
  have := (r c).isLt
  simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _] at this
  omega

/-- The two ends of a step at the crossing. -/
theorem choices_of_step (hD : D.IsUncoloured) {r r' : D.State} (h : D.IsStepAt c r r') :
    (r c : ℕ) = 0 ∧ (r' c : ℕ) = 1 ∨ (r c : ℕ) = 1 ∧ (r' c : ℕ) = 0 := by
  have := choice_le_one hD r c
  have := choice_le_one hD r' c
  have h2 := h.2
  split_ifs at h2 <;> omega

/-- A step changes the thickness of a piece of its crossing. -/
theorem thickness_ne_of_step (hD : D.IsUncoloured) {r r' : D.State} (h : D.IsStepAt c r r') :
    D.pieceThickness r' (.inr (c, 4)) ≠ D.pieceThickness r (.inr (c, 4)) := by
  rcases choices_of_step hD h with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩ <;>
    simp [pieceThickness_smooth hD h₀, pieceThickness_crossing hD h₁]

/-- **The entries that are not zero**: a step and a change by one pigment. -/
theorem stepEntries_ne_zero_iff (hD : D.IsUncoloured) {x y : Coloured N D} :
    stepEntries N D c x y ≠ 0 ↔ D.IsStepAt c x.1 y.1 ∧ ∃ a, D.IsPigmentChange a
      (D.pieceThickness x.1) (D.pieceThickness y.1) (pigments x) (pigments y) := by
  classical
  by_cases h : D.IsStepAt c x.1 y.1
  · obtain ⟨P, hs, he, -⟩ := D.exists_stepFoam_eq h
    have hne := thickness_ne_of_step hD h
    have hsgn : (D.stepSign c x.1 : RatFunInt N) ≠ 0 := by
      rw [Int.cast_ne_zero]
      unfold DrawnDiagram.stepSign
      exact Units.ne_zero _
    rw [stepEntries, dif_pos h, he, mul_ne_zero_iff, and_iff_right hsgn, and_iff_right h]
    refine ⟨fun hm => (exists_change_of_colourMatrix_ne_zero hs hne hm).2.2, fun ⟨a, ha⟩ => ?_⟩
    exact colourMatrix_membrane_ne_zero hs hne (Finset.mem_filter.1 x.2.2).2
      (Finset.mem_filter.1 y.2.2).2 ha
  · simp [stepEntries, h]

/-- A step at a crossing of strands of colour one has one end. -/
theorem step_right_unique (hD : D.IsUncoloured) {r s s' : D.State} (h : D.IsStepAt c r s)
    (h' : D.IsStepAt c r s') : s = s' :=
  funext fun e => by
    rcases eq_or_ne e c with rfl | he
    · refine Fin.ext ?_
      rcases choices_of_step hD h with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases choices_of_step hD h' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [h.1 e he, h'.1 e he]

/-- A step at a crossing of strands of colour one has one start. -/
theorem step_left_unique (hD : D.IsUncoloured) {r r' s : D.State} (h : D.IsStepAt c r s)
    (h' : D.IsStepAt c r' s) : r = r' :=
  funext fun e => by
    rcases eq_or_ne e c with rfl | he
    · refine Fin.ext ?_
      rcases choices_of_step hD h with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases choices_of_step hD h' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [← h.1 e he, ← h'.1 e he]

/-- Changes along one change of the choice at a crossing agree. -/
theorem eq_of_changes (hD : D.IsUncoloured) {r r' : D.State}
    (h : (r c : ℕ) = 0 ∧ (r' c : ℕ) = 1 ∨ (r c : ℕ) = 1 ∧ (r' c : ℕ) = 0) {a b : Fin N}
    {κ κ' κ'' : D.Piece → Finset (Fin N)} (hκ : D.IsPieceColouring (D.pieceThickness r) κ)
    (ha : D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') κ κ')
    (hb : D.IsPigmentChange b (D.pieceThickness r) (D.pieceThickness r') κ κ'') : κ' = κ'' := by
  rcases h with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · exact ha.eq_of_one_zero hκ hb (x := .inr (c, 3)) (by simp [pieceThickness_smooth hD h₀])
      (by simp [pieceThickness_crossing hD h₁])
  · exact ha.eq_of_one_zero hκ hb (x := .inr (c, 4)) (by simp [pieceThickness_crossing hD h₁])
      (by simp [pieceThickness_smooth hD h₀])

/-- **One entry in each row.** -/
theorem stepEntries_row (hD : D.IsUncoloured) {x y y' : Coloured N D}
    (h : stepEntries N D c x y ≠ 0) (h' : stepEntries N D c x y' ≠ 0) : y = y' := by
  obtain ⟨hs, a, ha⟩ := (stepEntries_ne_zero_iff hD).1 h
  obtain ⟨hs', b, hb⟩ := (stepEntries_ne_zero_iff hD).1 h'
  have e := step_right_unique hD hs hs'
  exact coloured_ext e
    (eq_of_changes hD (choices_of_step hD hs) (isPieceColouring_pigments x) ha (e ▸ hb))

/-- **One entry in each column.** -/
theorem stepEntries_col (hD : D.IsUncoloured) {x x' y : Coloured N D}
    (h : stepEntries N D c x y ≠ 0) (h' : stepEntries N D c x' y ≠ 0) : x = x' := by
  obtain ⟨hs, a, ha⟩ := (stepEntries_ne_zero_iff hD).1 h
  obtain ⟨hs', b, hb⟩ := (stepEntries_ne_zero_iff hD).1 h'
  have e := step_left_unique hD hs hs'
  refine coloured_ext e (eq_of_changes hD (c := c) ?_ (isPieceColouring_pigments y) ha.symm
    (e ▸ hb.symm))
  rcases choices_of_step hD hs with h | h
  · exact Or.inr h.symm
  · exact Or.inl h.symm

/-- **The steps at one crossing square to zero.** -/
theorem stepEntries_mul_self (hD : D.IsUncoloured) :
    stepEntries N D c * stepEntries N D c = 0 := by
  classical
  ext x z
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun y _ => by_contra fun h => ?_
  have h₁ := ((stepEntries_ne_zero_iff hD).1 (left_ne_zero_of_mul h)).1
  have h₂ := ((stepEntries_ne_zero_iff hD).1 (right_ne_zero_of_mul h)).1
  have := choice_le_one hD x.1 c
  have := choice_le_one hD z.1 c
  have e₁ := h₁.2
  have e₂ := h₂.2
  split_ifs at e₁ e₂ <;> omega

open Classical in
/-- The entries of two steps at different crossings are those of the product of their colour
matrices. -/
theorem stepEntries_mul_apply (hcd : c ≠ d) {x z : Coloured N D} {r₁ : D.State}
    (h : D.IsStepAt c x.1 r₁) (h' : D.IsStepAt d r₁ z.1) :
    (stepEntries N D c * stepEntries N D d) x z =
      (D.stepSign c x.1 * D.stepSign d r₁ : ℤ) *
        (colourMatrix N (D.stepFoam h) * colourMatrix N (D.stepFoam h')) x.2.1 z.2.1 := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single r₁ (fun s _ hs => ?_) (by simp)]
  · simp only [stepEntries, dif_pos h, dif_pos h', Matrix.mul_apply, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ ((D.resolution r₁).colourings N)) fun γ _ hγ => ?_]
    · rw [← Finset.sum_coe_sort ((D.resolution r₁).colourings N)]
      refine Finset.sum_congr rfl fun γ _ => ?_
      push_cast
      exact mul_mul_mul_comm _ _ _ _
    · have : colourMatrix N (D.stepFoam h') γ z.2.1 = 0 := by_contra fun hne => hγ <| by
        obtain ⟨y, hy, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 hy).2.1 ▸ (D.stepFoam h').isColouring_bottomPigments y⟩
      rw [this, mul_zero, mul_zero]
  · refine Finset.sum_eq_zero fun γ _ => ?_
    simp only [stepEntries]
    split_ifs with h₁ h₂ <;> try simp
    refine absurd (funext fun e => ?_) hs
    rcases eq_or_ne e c with rfl | he
    · rw [← h₂.1 e hcd, h'.1 e hcd]
    · rw [h₁.1 e he, h.1 e he]

/-- **Steps at different crossings anticommute.** -/
theorem stepEntries_anticomm (hcd : c ≠ d) :
    stepEntries N D c * stepEntries N D d + stepEntries N D d * stepEntries N D c = 0 := by
  classical
  have vanish : ∀ {c d : Fin D.numCrossings} {x z : Coloured N D},
      (¬∃ r₁, D.IsStepAt c x.1 r₁ ∧ D.IsStepAt d r₁ z.1) →
        (stepEntries N D c * stepEntries N D d) x z = 0 := fun {c d x z} h => by
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [stepEntries]
    split_ifs with h₁ h₂ <;> try simp
    exact absurd ⟨y.1, h₁, h₂⟩ h
  ext x z
  rw [Matrix.add_apply, Matrix.zero_apply]
  by_cases hex : ∃ r₁, D.IsStepAt c x.1 r₁ ∧ D.IsStepAt d r₁ z.1
  · obtain ⟨r₁, h, h'⟩ := hex
    obtain ⟨h₂, h₂', -⟩ := D.isStepAt_exchange hcd h h'
    rw [stepEntries_mul_apply hcd h h', stepEntries_mul_apply hcd.symm h₂ h₂']
    have unit : ∀ {e : Fin D.numCrossings} {s s' : D.State}, D.IsStepAt e s s' →
        (s' e : ℕ) = s e + 1 ∨ (s e : ℕ) = s' e + 1 := fun {e s s'} h => by
      by_cases hp : D.IsPositive e
      · exact Or.inr ((if_pos hp).mp h.2)
      · exact Or.inl ((if_neg hp).mp h.2)
    obtain ⟨P, u₁, e₁, hP⟩ := D.exists_stepFoam_eq h
    obtain ⟨Q, u₂, e₂, hQ⟩ := D.exists_stepFoam_eq h'
    obtain ⟨Q', v₁, f₁, hQ'⟩ := D.exists_stepFoam_eq h₂
    obtain ⟨P', v₂, f₂, hP'⟩ := D.exists_stepFoam_eq h₂'
    have hM := D.colourMatrix_exchange (N := N) (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂)
      hcd h.1 h'.1 h₂.1 h₂'.1 (unit h) (unit h') (unit h₂') (unit h₂) (h'.1 c hcd).symm
      (h₂'.1 d hcd.symm).symm hP hQ hQ' hP'
    rw [e₁, e₂, f₁, f₂, hM, ← add_mul]
    refine mul_eq_zero_of_left ?_ _
    rw [← Int.cast_add, Int.cast_eq_zero, D.stepSign_step h d, D.stepSign_step h₂ c]
    rcases hcd.lt_or_gt with hl | hl
    · rw [if_pos hl, if_neg hl.not_gt]; ring
    · rw [if_neg hl.not_gt, if_pos hl]; ring
  · have hex' : ¬∃ r₂, D.IsStepAt d x.1 r₂ ∧ D.IsStepAt c r₂ z.1 := fun ⟨r₂, h, h'⟩ =>
      hex ⟨_, (D.isStepAt_exchange hcd.symm h h').1, (D.isStepAt_exchange hcd.symm h h').2.1⟩
    rw [vanish hex, vanish hex', add_zero]

end FloerLinks.Sweep
