import Canon.Braid.Homological.HalfTwist
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisHalfTurns

/-!
# Half turns of the punctured plane and half twists of the punctured disc

A proof of the library exchanges two neighbouring ones of the punctures `0, …, n - 1` of the plane
by a smooth half turn supported in a disc round them. The affine map that carries these punctures
to the standard punctures of the unit disc carries the half turn to a homeomorphism of the disc
with the isotopy class of the official half twist; outside the disc the half turn is the identity.

## Main definitions

* `Published3.Links.HalfTurn.toDisc n`: the affine map.

## Main results

* `Published3.Links.HalfTurn.mem_complement_iff`: the punctures correspond.
* `Published3.Links.HalfTurn.exists_conj_halfTurnMap`: the half turns correspond.
-/

noncomputable section

open Metric Braid

namespace Published3.Links.HalfTurn

/-- The affine map of the plane that carries the points `0, …, n - 1` to the standard punctures of
the unit disc. -/
def toDisc (n : ℕ) (z : ℂ) : ℂ := (2 * z + 1 - n) / (n + 1)

/-- The points `0, …, n - 1` go to the standard punctures. -/
theorem toDisc_natCast (n k : ℕ) : toDisc n k = standardCoord n k := by
  rw [toDisc, standardCoord]
  push_cast
  rfl

/-- A difference of images is the difference of the points, scaled. -/
theorem toDisc_sub_toDisc (n : ℕ) (z w : ℂ) :
    toDisc n z - toDisc n w = ((2 / ((n : ℝ) + 1) : ℝ) : ℂ) * (z - w) := by
  rw [toDisc, toDisc]
  push_cast
  ring

/-- The affine map is injective. -/
theorem toDisc_injective (n : ℕ) : Function.Injective (toDisc n) := fun z w h => by
  have hn : ((2 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have := toDisc_sub_toDisc n z w
  rw [h, sub_self, eq_comm, mul_eq_zero] at this
  exact sub_eq_zero.1 (this.resolve_left hn)

/-- A point is off the points `0, …, n - 1` exactly when its image is off the standard
punctures. -/
theorem mem_complement_iff {n : ℕ} {z : ℂ} :
    z ∈ Canon.AxisPunctures.complement n ↔ toDisc n z ∉ punctures (standardPunctures n) := by
  rw [mem_punctures_standardPunctures, not_exists]
  refine forall_congr' fun k => not_congr ?_
  rw [← toDisc_natCast, eq_comm]
  exact (toDisc_injective n).eq_iff.symm

/-- The plane turned about `c`, by the angle `α r` on the circle of radius `r`. -/
def turn (c : ℂ) (α : ℝ → ℝ) (z : ℂ) : ℂ := c + (z - c) * Complex.exp (α ‖z - c‖ * Complex.I)

/-- Turning preserves the distance to the centre. -/
theorem norm_turn_sub (c : ℂ) (α : ℝ → ℝ) (z : ℂ) : ‖turn c α z - c‖ = ‖z - c‖ := by
  rw [turn, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Turning back undoes turning. -/
theorem turn_neg_turn (c : ℂ) (α : ℝ → ℝ) (z : ℂ) : turn c (-α) (turn c α z) = z := by
  have h := norm_turn_sub c α z
  rw [turn, h, turn, add_sub_cancel_left, mul_assoc, ← Complex.exp_add]
  simp

/-- The angles of a turn of the plane about the midpoint of two neighbouring standard punctures, by
`a` on the circle through the two and by zero from the next punctures on. -/
structure IsTurnAngle (n : ℕ) (a : ℝ) (α : ℝ → ℝ) : Prop where
  continuous : Continuous α
  apply_eq : α (1 / ((n : ℝ) + 1)) = a
  eq_zero : ∀ r, 2 / ((n : ℝ) + 1) ≤ r → α r = 0

namespace IsTurnAngle

variable {n : ℕ} {a : ℝ} {α β : ℝ → ℝ}

/-- The opposite angles. -/
theorem neg (h : IsTurnAngle n a α) : IsTurnAngle n (-a) (-α) :=
  ⟨h.continuous.neg, congrArg Neg.neg h.apply_eq, fun r hr => neg_eq_zero.2 (h.eq_zero r hr)⟩

/-- Angles between two families. -/
theorem combo (h : IsTurnAngle n a α) (h' : IsTurnAngle n a β) (t : ℝ) :
    IsTurnAngle n a fun r => (1 - t) * α r + t * β r :=
  ⟨(continuous_const.mul h.continuous).add (continuous_const.mul h'.continuous), by
    rw [h.apply_eq, h'.apply_eq]; ring, fun r hr => by rw [h.eq_zero r hr, h'.eq_zero r hr]; ring⟩

/-- Points far from the centre stay. -/
theorem turn_of_le (h : IsTurnAngle n a α) {c z : ℂ} (hz : 2 / ((n : ℝ) + 1) ≤ ‖z - c‖) :
    turn c α z = z := by
  simp [turn, h.eq_zero _ hz]

/-- The closed unit disc is kept. -/
theorem norm_turn_le (h : IsTurnAngle n a α) {i : ℕ} (hi : i < n - 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖turn (standardMid n i) α z‖ ≤ 1 := by
  by_cases hz' : 2 / ((n : ℝ) + 1) ≤ ‖z - standardMid n i‖
  · rwa [h.turn_of_le hz']
  · have h1 := norm_turn_sub (standardMid n i) α z
    have h2 := norm_add_le (turn (standardMid n i) α z - standardMid n i) (standardMid n i)
    have h3 := norm_standardMid_add_le hi (two_div_le_three_div n)
    rw [sub_add_cancel] at h2
    linarith

/-- The unit circle stays. -/
theorem turn_of_norm_eq_one (h : IsTurnAngle n a α) {i : ℕ} (hi : i < n - 1) {z : ℂ}
    (hz : ‖z‖ = 1) : turn (standardMid n i) α z = z := by
  refine h.turn_of_le ?_
  have h1 := norm_sub_norm_le z (standardMid n i)
  have h2 := norm_standardMid_add_le hi (two_div_le_three_div n)
  linarith

/-- A half turn moves the standard punctures as a half twist does. -/
theorem turn_standardCoord (h : IsTurnAngle n a α) {i : ℕ} (j : Fin n) :
    turn (standardMid n i) α (standardCoord n j) =
      DiscTwist.rotate (standardMid n i) (2 / ((n : ℝ) + 1)) a (standardCoord n j) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd := norm_standardCoord_sub_standardMid n j i
  have hρ : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  by_cases hj : (j : ℕ) = i ∨ (j : ℕ) = i + 1
  · have h1 : |2 * ((j : ℝ) - i) - 1| = 1 := by
      rcases hj with hj | hj <;> rw [hj] <;> norm_num
    rw [h1] at hd
    rw [DiscTwist.rotate_of_le_half hρ a (hd.le.trans_eq (by ring)), turn, hd, h.apply_eq]
  · have h1 : 2 ≤ |2 * ((j : ℝ) - i) - 1| := by
      rcases Nat.lt_or_ge j i with h' | h'
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h2 : i + 2 ≤ j := by omega
        have : (i : ℝ) + 2 ≤ (j : ℕ) := by exact_mod_cast h2
        rw [abs_of_nonneg (by linarith)]
        linarith
    have h2 : 2 / ((n : ℝ) + 1) ≤ ‖(standardCoord n j : ℂ) - standardMid n i‖ := by
      rw [hd]
      exact div_le_div_of_nonneg_right h1 hn.le
    rw [h.turn_of_le h2, DiscTwist.rotate_of_le hρ a h2]

/-- A turn is continuous. -/
theorem continuous_turn (h : IsTurnAngle n a α) (c : ℂ) : Continuous (turn c α) :=
  continuous_const.add <| (continuous_id.sub continuous_const).mul <| Complex.continuous_exp.comp <|
    (Complex.continuous_ofReal.comp (h.continuous.comp (by fun_prop))).mul continuous_const

/-- A turn as a homeomorphism of the closed unit disc. -/
def homeo (h : IsTurnAngle n a α) {i : ℕ} (hi : i < n - 1) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun z := ⟨turn (standardMid n i) α z, mem_closedBall_zero_iff.2
    (h.norm_turn_le hi (mem_closedBall_zero_iff.1 z.2))⟩
  invFun z := ⟨turn (standardMid n i) (-α) z, mem_closedBall_zero_iff.2
    (h.neg.norm_turn_le hi (mem_closedBall_zero_iff.1 z.2))⟩
  left_inv z := Subtype.ext (turn_neg_turn _ _ _)
  right_inv z := Subtype.ext (by simpa using turn_neg_turn (standardMid n i) (-α) z)
  continuous_toFun := ((h.continuous_turn _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((h.neg.continuous_turn _).comp continuous_subtype_val).subtype_mk _

/-- A half turn is a homeomorphism of the punctured disc. -/
theorem homeo_mem (h : IsTurnAngle n a α) (ha : Complex.exp (a * Complex.I) = -1) {i : ℕ}
    (hi : i < n - 1) : h.homeo hi ∈ discHomeoGroup (standardPunctures n) := by
  have hneg : Complex.exp ((-a : ℝ) * Complex.I) = -1 := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, ha, inv_neg_one]
  have key {b : ℝ} {β : ℝ → ℝ} (h' : IsTurnAngle n b β) (hb : Complex.exp (b * Complex.I) = -1)
      {w : ℂ} (hw : w ∈ punctures (standardPunctures n)) :
      turn (standardMid n i) β w ∈ punctures (standardPunctures n) := by
    rw [mem_punctures_standardPunctures] at hw ⊢
    obtain ⟨j, rfl⟩ := hw
    obtain ⟨k, hk⟩ := exists_rotate_standardCoord hi le_rfl (two_div_le_three_div n) hb j
    exact ⟨k, by rw [h'.turn_standardCoord, hk]⟩
  refine ⟨fun z hz => Subtype.ext (h.turn_of_norm_eq_one hi hz), fun z => ⟨fun hz => ?_, key h ha⟩⟩
  have := key h.neg hneg hz
  rwa [show ((h.homeo hi z : closedBall (0 : ℂ) 1) : ℂ) = turn (standardMid n i) α z from rfl,
    turn_neg_turn] at this

/-- The isotopy class of a half turn does not depend on the angles between the two punctures and
the next ones. -/
theorem isotopicThrough (h : IsTurnAngle n a α) (h' : IsTurnAngle n a β)
    (ha : Complex.exp (a * Complex.I) = -1) {i : ℕ} (hi : i < n - 1) :
    Homeomorph.IsotopicThrough (discHomeoGroup (standardPunctures n)) (h.homeo hi)
      (h'.homeo hi) := by
  have hc : Continuous fun x : unitInterval × closedBall (0 : ℂ) 1 =>
      turn (standardMid n i) (fun r => (1 - (x.1 : ℝ)) * α r + x.1 * β r) (x.2 : ℂ) := by
    have h1 := h.continuous
    have h2 := h'.continuous
    unfold turn
    fun_prop
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun x => ⟨_, mem_closedBall_zero_iff.2
    ((h.combo h' x.1).norm_turn_le hi (mem_closedBall_zero_iff.1 x.2.2))⟩, hc.subtype_mk _⟩,
    fun z => Subtype.ext ?_, fun z => Subtype.ext ?_,
    fun t => ⟨_, (h.combo h' t).homeo_mem ha hi, fun z => rfl⟩⟩
  · show turn _ (fun r => (1 - ((0 : unitInterval) : ℝ)) * α r + ((0 : unitInterval) : ℝ) * β r) _ =
      turn _ α _
    simp
  · show turn _ (fun r => (1 - ((1 : unitInterval) : ℝ)) * α r + ((1 : unitInterval) : ℝ) * β r) _ =
      turn _ β _
    simp

end IsTurnAngle

/-- The angles of the official half twist. -/
theorem isTurnAngle_profile (n : ℕ) :
    IsTurnAngle n Real.pi fun r => Real.pi * DiscTwist.profile (2 / ((n : ℝ) + 1)) r where
  continuous := by
    unfold DiscTwist.profile
    fun_prop
  apply_eq := by
    rw [DiscTwist.profile_of_le_half (by positivity) (by rw [div_div, mul_comm, ← div_div]; norm_num),
      mul_one]
  eq_zero r hr := by rw [DiscTwist.profile_of_le (by positivity) hr, mul_zero]

/-- The angles of the half turn of the plane, carried to the disc. -/
theorem isTurnAngle_halfProfile (n : ℕ) :
    IsTurnAngle n Real.pi fun r => Real.pi *
      Canon.AxisPunctures.halfProfile ((((n : ℝ) + 1) / 2 * r) ^ 2) where
  continuous := continuous_const.mul
    (Canon.AxisPunctures.contDiff_halfProfile.continuous.comp (by fun_prop))
  apply_eq := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Canon.AxisPunctures.halfProfile_of_le (by field_simp; norm_num), mul_one]
  eq_zero r hr := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hn] at hr
    rw [Canon.AxisPunctures.halfProfile_of_ge (by nlinarith), mul_zero]

/-- The affine map carries the half turn of the plane to a turn of the disc. -/
theorem toDisc_halfTurn (n i : ℕ) (z : ℂ) :
    toDisc n (Canon.AxisPunctures.halfTurn i z) = turn (standardMid n i)
      (fun r => Real.pi * Canon.AxisPunctures.halfProfile ((((n : ℝ) + 1) / 2 * r) ^ 2))
      (toDisc n z) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hc : toDisc n (Canon.AxisPunctures.centre i) = standardMid n i := by
    rw [toDisc, standardMid, Canon.AxisPunctures.centre]
    push_cast
    ring
  have hr : (((n : ℝ) + 1) / 2 * ‖toDisc n z - standardMid n i‖) ^ 2 =
      Complex.normSq (z - Canon.AxisPunctures.centre i) := by
    rw [← hc, toDisc_sub_toDisc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), ← mul_assoc, div_mul_div_cancel₀ (by norm_num), div_self hn,
      one_mul, Complex.normSq_eq_norm_sq]
  rw [turn, hr, ← sub_eq_iff_eq_add', ← hc, toDisc_sub_toDisc, toDisc_sub_toDisc, mul_assoc]
  congr 1
  show Canon.AxisPunctures.centre i + _ * _ - _ = _
  rw [add_sub_cancel_left, Canon.FourPuncturedSphere.phase]
  congr 4
  ring

/-- The half turn that exchanges the punctures `i` and `i + 1` of the plane is, in the unit disc, a
homeomorphism of the punctured disc with the isotopy class of the official half twist, and the
identity outside the disc. -/
theorem exists_conj_halfTurnMap {n i : ℕ} (hi : i + 1 < n) :
    ∃ g : discHomeoGroup (standardPunctures n),
      (QuotientGroup.mk g : DiscBraidGroup (standardPunctures n)) =
        QuotientGroup.mk (halfTwist n ⟨i, by omega⟩) ∧
      (∀ (z : Canon.AxisPunctures.complement n) (hz : toDisc n z ∈ closedBall (0 : ℂ) 1),
        toDisc n (Canon.AxisPunctures.halfTurnMap hi z) =
          (g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) ⟨toDisc n z, hz⟩) ∧
      ∀ z : Canon.AxisPunctures.complement n, toDisc n z ∉ closedBall (0 : ℂ) 1 →
        Canon.AxisPunctures.halfTurnMap hi z = z := by
  have hi' : i < n - 1 := by omega
  have h := isTurnAngle_halfProfile n
  refine ⟨⟨_, h.homeo_mem Complex.exp_pi_mul_I hi'⟩, ?_, fun z hz => toDisc_halfTurn n i z,
    fun z hz => Subtype.ext (toDisc_injective n ?_)⟩
  · rw [Homeomorph.mk_eq_mk_iff_isotopicThrough]
    refine (h.isotopicThrough (isTurnAngle_profile n) Complex.exp_pi_mul_I hi').trans ?_
    have e : (isTurnAngle_profile n).homeo hi' = (halfTwist n ⟨i, hi'⟩).1 :=
      Homeomorph.ext fun z => Subtype.ext rfl
    rw [e]
    exact .refl (halfTwist n ⟨i, hi'⟩).2
  · refine (toDisc_halfTurn n i z).trans (h.turn_of_le ?_)
    rw [mem_closedBall_zero_iff, not_le] at hz
    have h1 := norm_sub_norm_le (toDisc n z) (standardMid n i)
    have h2 := norm_standardMid_add_le hi' (two_div_le_three_div n)
    linarith

end Published3.Links.HalfTurn
