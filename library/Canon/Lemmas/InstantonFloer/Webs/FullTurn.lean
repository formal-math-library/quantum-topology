/-
Turns of space-time about an axis of space, and squares of linear maps with a full turn on one side.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.InstantonFloer.Webs.FoamSphere
import Canon.Lemmas.Published5.Cerf.PlaneTurn

/-!
# The full turn

Space-time turns about the first axis of space by an angle.  The loop of the turns is not
null-homotopic among the injective linear maps, so a square of injective linear maps has no full
turn on one side if on the other three sides one can go straight to the identity.

## Main definitions

* `InstantonWeb.FullTurn.turn`: the turn by an angle.
* `InstantonWeb.FullTurn.fullTurn`: the diffeomorphism of space-time that turns space once between
  the times `1/4` and `3/4`.

## Main results

* `InstantonWeb.FullTurn.false_of_square`: squares with a full turn on one side.
-/

noncomputable section

open Set Function Published5.Cerf
open scoped unitInterval ContDiff

namespace InstantonWeb.FullTurn

open FoamSphere

/-- Space-time as a product of two complex planes: the second and third coordinates of space, and
the time with the first one. -/
def coords : (ℝ × Space) ≃L[ℝ] ℂ × ℂ := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun q => (⟨q.2 1, q.2 2⟩, ⟨q.1, q.2 0⟩)
    map_add' := fun _ _ => Prod.ext (Complex.ext (by simp) (by simp))
      (Complex.ext (by simp) (by simp))
    map_smul' := fun _ _ => Prod.ext (Complex.ext (by simp) (by simp))
      (Complex.ext (by simp) (by simp))
    invFun := fun z => (z.2.re, vec z.2.im z.1.re z.1.im)
    left_inv := fun _ => event_ext rfl rfl rfl rfl
    right_inv := fun _ => rfl }

/-- The two planes of a point of space-time. -/
theorem coords_apply (q : ℝ × Space) : coords q = (⟨q.2 1, q.2 2⟩, ⟨q.1, q.2 0⟩) := rfl

/-- The point of space-time of two complex numbers. -/
theorem coords_symm_apply (z : ℂ × ℂ) : coords.symm z = (z.2.re, vec z.2.im z.1.re z.1.im) := rfl

/-- The turn of space-time about the first axis of space by the angle `a`. -/
def turn (a : ℝ) : ℝ × Space →L[ℝ] ℝ × Space :=
  (coords.symm : ℂ × ℂ →L[ℝ] ℝ × Space) ∘L
    (PlaneTurn.loop (.id Circle) 1 (Circle.exp a) : ℂ × ℂ →L[ℝ] ℂ × ℂ) ∘L
      (coords : ℝ × Space →L[ℝ] ℂ × ℂ)

/-- A turn in coordinates. -/
theorem turn_apply (a : ℝ) (q : ℝ × Space) :
    turn a q = (q.1, vec (q.2 0) (Real.cos a * q.2 1 - Real.sin a * q.2 2)
      (Real.cos a * q.2 2 + Real.sin a * q.2 1)) := by
  refine event_ext ?_ ?_ ?_ ?_ <;>
    simp [turn, coords_apply, coords_symm_apply, PlaneTurn.loop_apply,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- A turn does not change the time. -/
theorem turn_fst (a : ℝ) (q : ℝ × Space) : (turn a q).1 = q.1 := by rw [turn_apply]

/-- The turns depend continuously on the angle. -/
theorem continuous_turn : Continuous turn := by
  have h : Continuous fun a : ℝ => ((PlaneTurn.loop (.id Circle) 1 (Circle.exp a) :
      PlaneTurn.injEndo) : ℂ × ℂ →L[ℝ] ℂ × ℂ) :=
    continuous_subtype_val.comp ((ContinuousMap.continuous _).comp Circle.exp.continuous)
  exact continuous_const.clm_comp (h.clm_comp continuous_const)

/-- The turn by the angle zero is the identity. -/
theorem turn_zero : turn 0 = .id ℝ (ℝ × Space) :=
  ContinuousLinearMap.ext fun q => by
    refine event_ext ?_ ?_ ?_ ?_ <;> simp [turn_apply]

/-- The angles of turns add up. -/
theorem turn_add (a b : ℝ) : turn (a + b) = turn a ∘L turn b :=
  ContinuousLinearMap.ext fun q => by
    refine event_ext ?_ ?_ ?_ ?_ <;> simp [turn_apply, Real.cos_add, Real.sin_add] <;> ring

/-- A whole turn is the identity. -/
theorem turn_two_pi : turn (2 * Real.pi) = .id ℝ (ℝ × Space) := by
  rw [turn, Circle.exp_two_pi, ← Circle.exp_zero]
  exact turn_zero

/-- Opposite turns undo each other. -/
theorem turn_neg_turn (a : ℝ) (q : ℝ × Space) : turn (-a) (turn a q) = q := by
  rw [← ContinuousLinearMap.comp_apply, ← turn_add, neg_add_cancel, turn_zero]
  rfl

/-- Turns by an angle that depends smoothly on the time are smooth. -/
theorem contDiff_turn {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ fun q : ℝ × Space => turn (α q.1) q := by
  have ha : ContDiff ℝ ∞ fun q : ℝ × Space => α q.1 := hα.comp contDiff_fst
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
    contDiffOn_univ.1 (contDiffOn_coord i univ)
  simp only [turn_apply]
  exact contDiffOn_univ.1 (contDiffOn_event contDiff_fst.contDiffOn (hc 0).contDiffOn
    ((ha.cos.mul (hc 1)).sub (ha.sin.mul (hc 2))).contDiffOn
    ((ha.cos.mul (hc 2)).add (ha.sin.mul (hc 1))).contDiffOn)

/-! ### The full turn between two times -/

/-- The angle of a whole turn that is made between the times `1/4` and `3/4`. -/
def angle (t : ℝ) : ℝ := 2 * Real.pi * Real.smoothTransition (2 * t - 1 / 2)

/-- The angle is a smooth function of the time. -/
theorem contDiff_angle : ContDiff ℝ ∞ angle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Up to the time `1/4` the angle is zero. -/
theorem angle_of_le {t : ℝ} (h : t ≤ 1 / 4) : angle t = 0 := by
  rw [angle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- From the time `3/4` on the turn is a whole one. -/
theorem angle_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : angle t = 2 * Real.pi := by
  rw [angle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The diffeomorphism of space-time that turns space once about its first axis between the times
`1/4` and `3/4`. -/
def fullTurn : (ℝ × Space) ≃ₜ (ℝ × Space) where
  toFun q := turn (angle q.1) q
  invFun q := turn (-angle q.1) q
  left_inv q := by
    change turn (-angle (turn (angle q.1) q).1) (turn (angle q.1) q) = q
    rw [turn_fst, turn_neg_turn]
  right_inv q := by
    have h := turn_neg_turn (-angle q.1) q
    rw [neg_neg] at h
    change turn (angle (turn (-angle q.1) q).1) (turn (-angle q.1) q) = q
    rwa [turn_fst]
  continuous_toFun := (contDiff_turn contDiff_angle).continuous
  continuous_invFun := (contDiff_turn contDiff_angle.neg).continuous

/-- The full turn keeps the time. -/
theorem fullTurn_fst (q : ℝ × Space) : (fullTurn q).1 = q.1 := turn_fst _ _

/-- The full turn at a point. -/
theorem fullTurn_apply (q : ℝ × Space) : fullTurn q = turn (angle q.1) q := rfl

/-- The inverse of the full turn at a point. -/
theorem fullTurn_symm_apply (q : ℝ × Space) : fullTurn.symm q = turn (-angle q.1) q := rfl

/-- The full turn is smooth. -/
theorem contDiff_fullTurn : ContDiff ℝ ∞ fullTurn := by
  rw [funext fullTurn_apply]
  exact contDiff_turn contDiff_angle

/-- The inverse of the full turn is smooth. -/
theorem contDiff_fullTurn_symm : ContDiff ℝ ∞ fullTurn.symm := by
  rw [funext fullTurn_symm_apply]
  exact contDiff_turn (α := fun t => -angle t) contDiff_angle.neg

/-- The points that the full turn carries into a product with a set of times. -/
theorem mem_preimage_fullTurn {T : Set ℝ} {K : Set Space} {q : ℝ × Space} :
    q ∈ fullTurn ⁻¹' (T ×ˢ K) ↔ q.1 ∈ T ∧ (fullTurn q).2 ∈ K := by
  rw [mem_preimage, mem_prod, fullTurn_fst]

/-- The full turn does nothing before the time `1/4` and after the time `3/4`. -/
theorem fullTurn_of_end {q : ℝ × Space} (h : q.1 ≤ 1 / 4 ∨ 3 / 4 ≤ q.1) : fullTurn q = q := by
  change turn (angle q.1) q = q
  rcases h with h | h
  · rw [angle_of_le h, turn_zero]
    rfl
  · rw [angle_of_ge h, turn_two_pi]
    rfl

/-! ### Squares of linear maps -/

/-- The way from a linear map of space-time straight to the identity. -/
def toId (A : ℝ × Space →L[ℝ] ℝ × Space) (b : ℝ) : ℝ × Space →L[ℝ] ℝ × Space :=
  (1 - b) • A + b • ContinuousLinearMap.id ℝ (ℝ × Space)

/-- A point on the way to the identity. -/
theorem toId_apply (A : ℝ × Space →L[ℝ] ℝ × Space) (b : ℝ) (q : ℝ × Space) :
    toId A b q = (1 - b) • A q + b • q := rfl

/-- The way starts at the map. -/
theorem toId_zero (A : ℝ × Space →L[ℝ] ℝ × Space) : toId A 0 = A :=
  ContinuousLinearMap.ext fun q => by simp [toId_apply]

/-- The way ends at the identity. -/
theorem toId_one (A : ℝ × Space →L[ℝ] ℝ × Space) : toId A 1 = .id ℝ _ :=
  ContinuousLinearMap.ext fun q => by simp [toId_apply]

/-- The way from the identity to itself is constant. -/
theorem toId_id (b : ℝ) : toId (.id ℝ _) b = .id ℝ _ :=
  ContinuousLinearMap.ext fun q => by simp [toId_apply, ← add_smul]

/-- A square of injective maps has no full turn on one side if on the other sides one can go
straight to the identity. -/
theorem false_of_square (A : C(I × I, ℝ × Space →L[ℝ] ℝ × Space)) (α : C(I, ℝ)) (h0 : α 0 = 0)
    (h1 : α 1 = 2 * Real.pi) (hi : ∀ p, Injective (A p)) (hA : ∀ t, A (0, t) = turn (α t))
    (hc : ∀ s t : I, s = 1 ∨ t = 0 ∨ t = 1 → ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      Injective (toId (A (s, t)) b)) : False := by
  let c : I → I := fun r => projIcc 0 1 zero_le_one (3 * r - 1)
  have hcc : Continuous c := continuous_projIcc.comp (by fun_prop)
  let d : I → ℝ := fun r => 3 * r - 1 - c r
  have hd : Continuous d := by fun_prop
  have hcd : ∀ r : I, (d r = 0 ∨ d r < 0 ∧ c r = 0 ∨ 0 < d r ∧ c r = 1) ∧ |d r| ≤ 1 := fun r => by
    rcases le_total (3 * (r : ℝ) - 1) 0 with h | h
    · have e : c r = 0 := projIcc_of_le_left zero_le_one h
      have e' : d r = 3 * r - 1 := by simp [d, e]
      refine ⟨h.eq_or_lt.imp (fun h => e'.trans h) fun h => Or.inl ⟨e'.trans_lt h, e⟩, ?_⟩
      rw [e', abs_le]
      constructor <;> linarith [r.2.1]
    · rcases le_total 1 (3 * (r : ℝ) - 1) with h' | h'
      · have e : c r = 1 := projIcc_of_right_le zero_le_one h'
        have e' : d r = 3 * r - 1 - 1 := by simp [d, e]
        refine ⟨h'.eq_or_lt.imp (fun h => by rw [e', ← h, sub_self]) fun h =>
          Or.inr ⟨by rw [e']; linarith, e⟩, ?_⟩
        rw [e', abs_le]
        constructor <;> linarith [r.2.2]
      · have e : (c r : ℝ) = 3 * r - 1 := by simp [c, projIcc_of_mem zero_le_one ⟨h, h'⟩]
        have e' : d r = 0 := by simp [d, e]
        exact ⟨Or.inl e', by simp [e']⟩
  have c0 : c 0 = 0 := projIcc_of_le_left zero_le_one (by norm_num)
  have c1 : c 1 = 1 := projIcc_of_right_le zero_le_one (by norm_num)
  have d0 : d 0 = -1 := by simp [d, c0]
  have d1 : d 1 = 1 := by simp [d, c1]; norm_num
  let b : I × I → ℝ := fun p => max (d p.1) |d p.2|
  let Γ : I × I → (ℝ × Space →L[ℝ] ℝ × Space) := fun p =>
    toId (A (c p.1, c p.2)) (b p) ∘L turn (max (-d p.1) 0 * (2 * Real.pi * p.2 - α (c p.2)))
  have hΓ : Continuous Γ := by
    have hb : Continuous b := by fun_prop
    have h1 : Continuous fun p : I × I => A (c p.1, c p.2) := by fun_prop
    have h2 : Continuous fun p : I × I => turn (max (-d p.1) 0 * (2 * Real.pi * p.2 - α (c p.2))) :=
      continuous_turn.comp (by fun_prop)
    exact (((continuous_const.sub hb).smul h1).add (hb.smul continuous_const)).clm_comp h2
  have hΓi : ∀ p, Injective (Γ p) := fun p => by
    suffices h : Injective (toId (A (c p.1, c p.2)) (b p)) from
      h.comp (LeftInverse.injective (turn_neg_turn _))
    have hb0 : 0 ≤ b p := (abs_nonneg _).trans (le_max_right _ _)
    have hb1 : b p ≤ 1 := max_le ((le_abs_self _).trans (hcd p.1).2) (hcd p.2).2
    rcases hb0.eq_or_lt with h | h
    · rw [← h, toId_zero]
      exact hi _
    · refine hc _ _ ?_ _ hb0 hb1
      rcases lt_max_iff.1 h with h | h
      · rcases (hcd p.1).1 with h' | h' | h'
        exacts [(h.ne' h').elim, (lt_asymm h h'.1).elim, Or.inl h'.2]
      · rcases (hcd p.2).1 with h' | h' | h'
        exacts [(abs_pos.1 h h').elim, Or.inr (Or.inl h'.2), Or.inr (Or.inr h'.2)]
  have hΓ0 : ∀ t, Γ (0, t) = turn (2 * Real.pi * t) := fun t => by
    have e : b (0, t) = |d t| :=
      max_eq_right (d0.trans_le (neg_one_lt_zero.le.trans (abs_nonneg _)))
    simp only [Γ, e, d0, c0, hA, neg_neg, max_eq_left zero_le_one, one_mul]
    rcases (hcd t).1 with h | h | h
    · rw [h, abs_zero, toId_zero, ← turn_add, add_sub_cancel]
    · rw [h.2, h0, turn_zero, toId_id, sub_zero]
      rfl
    · rw [h.2, h1, turn_two_pi, toId_id, ← turn_two_pi, ← turn_add, add_sub_cancel]
  have hΓ1 : ∀ t, Γ (1, t) = .id ℝ _ := fun t => by
    have e : b (1, t) = 1 := (max_eq_left (d1.symm ▸ (hcd t).2)).trans d1
    simp [Γ, e, d1, toId_one, turn_zero]
  have hΓ2 : ∀ s, Γ (s, 0) = .id ℝ _ ∧ Γ (s, 1) = .id ℝ _ := fun s => by
    have e0 : b (s, 0) = 1 := by simp [b, d0, (le_abs_self _).trans (hcd s).2]
    have e1 : b (s, 1) = 1 := by simp [b, d1, (le_abs_self _).trans (hcd s).2]
    simp [Γ, e0, e1, c0, c1, h0, h1, toId_one, turn_zero]
  refine PlaneTurn.not_nullhomotopic_loop_id_one
    ((FundamentalGroup.circleLoop_homotopic_refl_iff _).1 ?_)
  let C : (ℝ × Space →L[ℝ] ℝ × Space) → (ℂ × ℂ →L[ℝ] ℂ × ℂ) := fun B =>
    (coords : ℝ × Space →L[ℝ] ℂ × ℂ) ∘L B ∘L (coords.symm : ℂ × ℂ →L[ℝ] ℝ × Space)
  have hC : ∀ a : ℝ, C (turn a) = PlaneTurn.loop (.id Circle) 1 (Circle.exp a) := fun a => by
    refine ContinuousLinearMap.ext fun z => ?_
    simp [C, turn]
  have hC1 : C (.id ℝ _) = PlaneTurn.loop (.id Circle) 1 1 := by
    rw [← turn_zero, hC, Circle.exp_zero]
  refine ⟨⟨⟨⟨fun p => ⟨C (Γ p), coords.injective.comp ((hΓi p).comp coords.symm.injective)⟩, ?_⟩,
    ?_, ?_⟩, ?_⟩⟩
  · exact Continuous.subtype_mk (continuous_const.clm_comp (hΓ.clm_comp continuous_const)) _
  · exact fun t => Subtype.ext ((congrArg C (hΓ0 t)).trans (hC _))
  · exact fun t => Subtype.ext ((congrArg C (hΓ1 t)).trans hC1)
  · rintro s t (rfl | rfl)
    · exact Subtype.ext ((congrArg C (hΓ2 s).1).trans (hC1.trans (by simp)))
    · exact Subtype.ext ((congrArg C (hΓ2 s).2).trans (hC1.trans (by simp)))

/-! ### Linear maps that go straight to the identity -/

/-- A linear map with a positive part in the direction of time that is the identity on space. -/
theorem injective_toId_of_space {D : ℝ × Space →L[ℝ] ℝ × Space} (h : ∀ x, D (0, x) = (0, x))
    (ha : 0 < (D (1, 0)).1) {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) : Injective (toId D b) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  have hD : D q = q.1 • D (1, 0) + (0, q.2) := by
    rw [← h, ← map_smul, ← map_add]
    exact congrArg D (Prod.ext (by simp) (by simp))
  rw [toId_apply, hD] at hq
  have e1 : ((1 - b) * (D (1, 0)).1 + b) * q.1 = 0 := by
    have := congrArg Prod.fst hq
    simp at this
    linear_combination this
  have hpos : 0 < (1 - b) * (D (1, 0)).1 + b := by
    rcases b0.eq_or_lt with rfl | hb
    · simpa using ha
    · nlinarith
  have e2 : q.1 = 0 := (mul_eq_zero.1 e1).resolve_left hpos.ne'
  refine Prod.ext e2 ?_
  have := congrArg Prod.snd hq
  simpa [e2, ← add_smul] using this

/-- A weighted mean of a positive number and one is positive. -/
theorem mean_pos {a b : ℝ} (ha : 0 < a) (b0 : 0 ≤ b) (b1 : b ≤ 1) : 0 < (1 - b) * a + b := by
  rcases b0.eq_or_lt with rfl | hb
  · simpa using ha
  · nlinarith

end InstantonWeb.FullTurn
