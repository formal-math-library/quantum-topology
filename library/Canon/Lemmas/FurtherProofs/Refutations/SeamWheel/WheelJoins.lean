/-
The joins of three vertices and three boundary fields by the edges of all kinds.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.WheelOrder
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.WheelPoint

/-!
# The joins that contribute

The edges of all kinds together join three vertices and three boundary fields in many ways.  At each
configuration only wheels contribute.

## Main definitions

* `FurtherProofs.SeamWheel.edgeForm`: the forms of the edges, by their kinds.
* `FurtherProofs.SeamWheel.joinForms`: the factors of a join.

## Main results

* `FurtherProofs.SeamWheel.exists_wheel`: **only wheels contribute.**
* `FurtherProofs.SeamWheel.wedgeValue_joinForms`: their products of forms.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV Function
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

variable {P : ConfigurationVector 3 3 3}

variable (P) in
/-- The forms of the edges of the six kinds from a bulk point to an end. -/
def edgeForm (u : Fin 3) : Fin 3 ⊕ Fin 3 → Fin 6 → ConfigurationVector 3 3 3 [⋀^Fin 3]→L[ℝ] ℝ :=
  Sum.elim
    (fun v => ![0, 0, coordinateDet (pairFactor middleLowMap (Sum.inl u) (Sum.inl v) P),
      coordinateDet (pairFactor highMiddleMap (Sum.inl u) (Sum.inl v) P),
      coordinateDet (pairFactor highLowMap (Sum.inl v) (Sum.inl u) P), 0])
    fun j => ![coordinateDet (pairFactor (leafMap 0) (Sum.inl u) (Sum.inr j) P),
      coordinateDet (pairFactor (leafMap 1) (Sum.inl u) (Sum.inr j) P), 0, 0, 0,
      coordinateDet (pairFactor lastMap (Sum.inl u) (Sum.inr j) P)]

theorem middleLow_of_ne_zero {u v : Fin 3} (hv : 0 < P.1 v 0)
    (h : edgeForm P u (Sum.inl v) 2 ≠ 0) :
    (9 / 5 * P.1 v 0 < P.1 u 0 ∧ P.1 u 0 < 11 / 5 * P.1 v 0) ∧
      3 / 5 * P.1 v 0 < P.1 u 1 - P.1 v 1 := by
  have h1 := bounds_middleLow hv fun h0 => h (coordinateDet_pairFactor_eq_zero
    (cornerMap_nonneg fun _ => zero_le_one) h0)
  exact ⟨h1.1, h1.2.1.1⟩

theorem highMiddle_of_ne_zero {u v : Fin 3} (hv : 0 < P.1 v 0)
    (h : edgeForm P u (Sum.inl v) 3 ≠ 0) : (7 * P.1 v 0 < P.1 u 0 ∧ P.1 u 0 < 9 * P.1 v 0) ∧
      -(1 / 50) * P.1 v 0 < P.1 u 1 - P.1 v 1 := by
  have h1 := bounds_highMiddle hv fun h0 => h (coordinateDet_pairFactor_eq_zero
    (cornerMap_nonneg fun _ => zero_le_one) h0)
  exact ⟨h1.1, h1.2.1.1⟩

theorem highLow_of_ne_zero {u v : Fin 3} (hu : 0 < P.1 u 0)
    (h : edgeForm P u (Sum.inl v) 4 ≠ 0) :
    (173 / 10 * P.1 u 0 < P.1 v 0 ∧ P.1 v 0 < 177 / 10 * P.1 u 0) ∧
      P.1 v 1 - P.1 u 1 < 11 / 10 * P.1 u 0 := by
  have h1 := bounds_highLow hu fun h0 => h (coordinateDet_pairFactor_eq_zero
    (cornerMap_nonneg fun u => Real.smoothTransition.nonneg (u 1)) h0)
  exact ⟨h1.1, h1.2.1.2⟩

/-- Two bulk points are joined by an edge of one kind at most. -/
theorem sum_edgeForm_inl (u v : Fin 3) : ∑ i, edgeForm P u (Sum.inl v) i =
    edgeForm P u (Sum.inl v) 2 + edgeForm P u (Sum.inl v) 3 + edgeForm P u (Sum.inl v) 4 := by
  rw [Fin.sum_univ_six]
  simp [edgeForm]

/-! ### The edges to the boundary fields -/

theorem outerBox_bounds {j : Fin 3} {w : E₄} (h : outerBox j w ≠ 0) :
    10 * (j : ℕ) - 2 < w 1 ∧ w 1 < 10 * (j : ℕ) + 2 := by
  have h1 : |(1 : ℝ) * (w 1 - 10 * (j : ℕ))| < 2 :=
    boxPlateau_pos_iff.1 ((boxPlateau_nonneg _).lt_of_ne' h) 1
  rw [one_mul, abs_lt] at h1
  exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩

theorem slopeBox_bounds {j : Fin 3} {w : E₄} (h : slopeBox j w ≠ 0) :
    10 * (j : ℕ) < w 1 ∧ w 1 < 10 * (j : ℕ) + 4 := by
  have h1 : |(1 : ℝ) * (w 1 - (10 * (j : ℕ) + 2))| < 2 :=
    boxPlateau_pos_iff.1 ((boxPlateau_nonneg _).lt_of_ne' h) 1
  rw [one_mul, abs_lt] at h1
  exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩

theorem coordinateDet_leafMap_eq_zero {i : Fin 3} {u j : Fin 3}
    (h : outerBox i (horizontalLift 3 (P.2 j)) = 0) :
    coordinateDet (pairFactor (leafMap i) (Sum.inl u) (Sum.inr j) P) = 0 := by
  refine coordinateDet_pairFactor_eq_zero (fun z => mul_nonneg (window_nonneg _)
    (boxPlateau_nonneg _)) ?_
  show _ * outerBox i (horizontalLift 3 (P.2 j)) = 0
  rw [h, mul_zero]

theorem coordinateDet_lastMap_eq_zero {u j : Fin 3}
    (h : slopeBox 2 (horizontalLift 3 (P.2 j)) = 0) :
    coordinateDet (pairFactor lastMap (Sum.inl u) (Sum.inr j) P) = 0 := by
  refine coordinateDet_pairFactor_eq_zero lastMap_nonneg ?_
  show _ * slopeBox 2 (horizontalLift 3 (P.2 j)) = 0
  rw [h, mul_zero]

theorem sum_edgeForm_inr (u j : Fin 3) : ∑ i, edgeForm P u (Sum.inr j) i =
    coordinateDet (pairFactor (leafMap 0) (Sum.inl u) (Sum.inr j) P) +
      coordinateDet (pairFactor (leafMap 1) (Sum.inl u) (Sum.inr j) P) +
        coordinateDet (pairFactor lastMap (Sum.inl u) (Sum.inr j) P) := by
  rw [Fin.sum_univ_six]
  simp [edgeForm]

/-- The three boundary fields at different places. -/
def AtPlaces (P : ConfigurationVector 3 3 3) : Prop :=
  slopeBox 0 (horizontalLift 3 (P.2 0)) ≠ 0 ∧ slopeBox 1 (horizontalLift 3 (P.2 1)) ≠ 0 ∧
    outerBox 2 (horizontalLift 3 (P.2 2)) ≠ 0

/-- An edge to a boundary field has the kind of this field. -/
theorem sum_edgeForm_inr_eq (h : AtPlaces P) (ρ r : Equiv.Perm (Fin 3)) (j : Fin 3) :
    ∑ i, edgeForm P (r j) (Sum.inr j) i =
      coordinateDet (wheelFactor ρ r P (edgeKey ρ (Sum.inr j))) := by
  obtain ⟨h0, h1, h2⟩ := h
  have b0 := slopeBox_bounds h0
  have b1 := slopeBox_bounds h1
  have b2 := outerBox_bounds h2
  norm_num at b0 b1 b2
  have ho : ∀ {i : Fin 3} {w : E₄}, ¬ (10 * (i : ℕ) - 2 < w 1 ∧ w 1 < 10 * (i : ℕ) + 2) →
      outerBox i w = 0 := fun h => by_contra fun h' => h (outerBox_bounds h')
  have hs : ∀ {i : Fin 3} {w : E₄}, ¬ (10 * (i : ℕ) < w 1 ∧ w 1 < 10 * (i : ℕ) + 4) →
      slopeBox i w = 0 := fun h => by_contra fun h' => h (slopeBox_bounds h')
  rw [sum_edgeForm_inr]
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
  · rw [coordinateDet_leafMap_eq_zero (i := 1) (ho fun h => by norm_num at h; linarith),
      coordinateDet_lastMap_eq_zero (hs fun h => by norm_num at h; linarith), add_zero, add_zero]
    rfl
  · rw [coordinateDet_leafMap_eq_zero (i := 0) (ho fun h => by norm_num at h; linarith),
      coordinateDet_lastMap_eq_zero (hs fun h => by norm_num at h; linarith), zero_add, add_zero]
    rfl
  · rw [coordinateDet_leafMap_eq_zero (i := 0) (ho fun h => by norm_num at h; linarith),
      coordinateDet_leafMap_eq_zero (i := 1) (ho fun h => by norm_num at h; linarith), zero_add,
      zero_add]
    rfl

/-- The edges of a wheel have the kinds of the wheel. -/
theorem sum_edgeForm_wheelEnd (hpos : ∀ v, 0 < P.1 v 0) (h : AtPlaces P)
    {ρ : Equiv.Perm (Fin 3)} (h1 : 9 / 5 * P.1 (ρ 0) 0 < P.1 (ρ 1) 0)
    (h2 : P.1 (ρ 1) 0 < 11 / 5 * P.1 (ρ 0) 0) (h3 : 173 / 10 * P.1 (ρ 0) 0 < P.1 (ρ 2) 0)
    (ℓ : Equiv.Perm (Fin 3)) (w : Fin 3 → Fin 2)
    (s : Fin 3 × Fin 2) : ∑ i, edgeForm P s.1 (wheelEnd ρ ℓ w s) i =
      coordinateDet (wheelFactor ρ ℓ.symm P (edgeKey ρ (wheelEnd ρ ℓ w s))) := by
  rw [wheelEnd]
  split_ifs with hs
  · obtain ⟨i, hi⟩ : ∃ i, s.1 = ρ (i + 1) := ⟨ρ.symm s.1 - 1, by
      rw [sub_add_cancel, Equiv.apply_symm_apply]⟩
    rw [hi, Equiv.symm_apply_apply, add_sub_cancel_right, sum_edgeForm_inl]
    have p0 := hpos (ρ 0)
    have p1 := hpos (ρ 1)
    have p2 := hpos (ρ 2)
    have n2 : ∀ {u v : Fin 3}, ¬ (9 / 5 * P.1 v 0 < P.1 u 0 ∧ P.1 u 0 < 11 / 5 * P.1 v 0) →
        edgeForm P u (Sum.inl v) 2 = 0 := fun h =>
      by_contra fun h' => h (middleLow_of_ne_zero (hpos _) h').1
    have n3 : ∀ {u v : Fin 3}, ¬ (7 * P.1 v 0 < P.1 u 0 ∧ P.1 u 0 < 9 * P.1 v 0) →
        edgeForm P u (Sum.inl v) 3 = 0 := fun h =>
      by_contra fun h' => h (highMiddle_of_ne_zero (hpos _) h').1
    have n4 : ∀ {u v : Fin 3}, ¬ (173 / 10 * P.1 u 0 < P.1 v 0 ∧ P.1 v 0 < 177 / 10 * P.1 u 0) →
        edgeForm P u (Sum.inl v) 4 = 0 := fun h =>
      by_contra fun h' => h (highLow_of_ne_zero (hpos _) h').1
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl
    · rw [show (0 : Fin 3) + 1 = 1 from rfl, n3 fun h => by linarith, n4 fun h => by linarith,
        add_zero, add_zero]
      simp [edgeKey]
      rfl
    · rw [show (1 : Fin 3) + 1 = 2 from rfl, n2 fun h => by linarith, n4 fun h => by linarith,
        zero_add, add_zero]
      simp [edgeKey]
      rfl
    · rw [show (2 : Fin 3) + 1 = 0 from rfl, n2 fun h => by linarith, n3 fun h => by linarith,
        zero_add, zero_add]
      simp [edgeKey]
      rfl
  · rw [← sum_edgeForm_inr_eq h ρ ℓ.symm, Equiv.symm_apply_apply]

/-- **Joins with edges that do not vanish are wheels.** -/
theorem exists_wheel (hpos : ∀ v, 0 < P.1 v 0) (h : AtPlaces P)
    {T : Fin 3 × Fin 2 ≃ Fin 3 ⊕ Fin 3} (hT : ∀ s, T s ≠ Sum.inl s.1)
    (hE : ∀ s, ∑ i, edgeForm P s.1 (T s) i ≠ 0) :
    ∃ (ρ ℓ : Equiv.Perm (Fin 3)) (w : Fin 3 → Fin 2), (∀ s, T s = wheelEnd ρ ℓ w s) ∧
      ∀ s, ∑ i, edgeForm P s.1 (T s) i =
        coordinateDet (wheelFactor ρ ℓ.symm P (edgeKey ρ (T s))) := by
  obtain ⟨ρ, hρ, h1, h2, h3⟩ := exists_order (H := fun v => P.1 v 0) (X := fun v => P.1 v 1)
    hpos (f := fun v => (T.symm (Sum.inl v)).1) (fun v hv => hT (T.symm (Sum.inl v)) (by
      rw [Equiv.apply_symm_apply, hv])) fun v => by
    have h0 := hE (T.symm (Sum.inl v))
    rw [Equiv.apply_symm_apply, sum_edgeForm_inl] at h0
    by_cases e2 : edgeForm P (T.symm (Sum.inl v)).1 (Sum.inl v) 2 = 0
    · by_cases e3 : edgeForm P (T.symm (Sum.inl v)).1 (Sum.inl v) 3 = 0
      · rw [e2, e3, zero_add, zero_add] at h0
        have := highLow_of_ne_zero (hpos _) h0
        exact Or.inr (Or.inr ⟨this.1.1, this.1.2, this.2⟩)
      · have := highMiddle_of_ne_zero (hpos _) e3
        exact Or.inr (Or.inl ⟨this.1.1, this.1.2, this.2⟩)
    · have := middleLow_of_ne_zero (hpos _) e2
      exact Or.inl ⟨this.1.1, this.1.2, this.2⟩
  obtain ⟨ℓ, w, hℓ⟩ := exists_eq_wheelEnd hρ
  refine ⟨ρ, ℓ, w, hℓ, fun s => ?_⟩
  rw [hℓ]
  exact sum_edgeForm_wheelEnd hpos h h1 h2 h3 ℓ w s

/-! ### The sign -/

variable (P) in
/-- The factors of a join: the last boundary field and the edges. -/
def joinForms (T : Fin 3 × Fin 2 → Fin 3 ⊕ Fin 3) : List (HomForm (ConfigurationVector 3 3 3)) :=
  ⟨3, coordinateDet ((fderiv ℝ fieldMap (configurationPosition (Sum.inr 2) P)).comp
      (configurationPosition (Sum.inr 2)))⟩ ::
    edgeList.map fun s => ⟨3, ∑ i, edgeForm P s.1 (T s) i⟩

/-- The factors of a wheel in its order. -/
theorem wedgeValue_joinForms {ρ ℓ : Equiv.Perm (Fin 3)} {w : Fin 3 → Fin 2}
    (h : ∀ s, ∑ i, edgeForm P s.1 (wheelEnd ρ ℓ w s) i =
      coordinateDet (wheelFactor ρ ℓ.symm P (edgeKey ρ (wheelEnd ρ ℓ w s)))) {N : ℕ}
    (v : Fin N → ConfigurationVector 3 3 3) : wedgeValue (joinForms P (wheelEnd ρ ℓ w)) v =
      (-1) ^ inversions (wheelOrder ρ ℓ w) * wedgeValue (wheelForm ρ ℓ.symm P) v := by
  have h0 : wheelFactor ρ ℓ.symm P 0 = (fderiv ℝ fieldMap (configurationPosition (Sum.inr 2)
      P)).comp (configurationPosition (Sum.inr 2)) := Matrix.cons_val_zero _ _
  have e : joinForms P (wheelEnd ρ ℓ w) = (wheelOrder ρ ℓ w).map fun t =>
      ⟨3, coordinateDet (wheelFactor ρ ℓ.symm P t)⟩ := by
    rw [joinForms, wheelOrder, List.map_cons, List.map_map, h0]
    refine congrArg (List.cons _) (List.map_congr_left fun s _ => ?_)
    rw [h, comp_apply]
  rw [e]
  exact wedgeValue_map_eq _ (wheelOrder_perm ρ ℓ w) v

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
