import Canon.Braid.Homological.HalfTwist
import Canon.Lemmas.Links2.Proofs.PuncturedPlane.Complement
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisHalfTurns

/-!
# The half turns of the punctured plane are the half twists of the punctured disc

The proofs turn the neighbouring points `i` and `i + 1` of the axis by a half turn of the whole
plane with a smooth profile. The official half twist is a homeomorphism of the unit disc with `n`
equally spaced punctures, with a piecewise affine profile. The affine map that carries these
punctures to `0, …, n - 1` carries the unit disc to a disc outside of which the half turn of the
proofs is the identity, and inside of which it is isotopic to the half twist, through homeomorphisms
that fix the boundary and preserve the punctures.

## Main definitions

* `Published2.Links.PuncturedPlane.discChart`: the affine map from the disc to the plane.
* `Published2.Links.PuncturedPlane.discHalfTurn`: the half turn of the proofs, on the disc.

## Main results

* `Published2.Links.PuncturedPlane.discChart_discHalfTurn`,
  `Published2.Links.PuncturedPlane.halfTurn_discChart`: the half turn of the proofs is that of the
  disc inside of the disc and the identity outside.
* `Published2.Links.PuncturedPlane.mk_discHalfTurn`: it represents the official half twist in the
  braid group of the punctured disc.
-/

noncomputable section

open Metric Complex

namespace Published2.Links.PuncturedPlane

open Braid (standardCoord standardMid standardPunctures punctures discHomeoGroup halfTwist)
open Canon.AxisPunctures (complement halfTurn halfProfile centre)

/-! ### Rotations with a profile -/

/-- The rotation of each circle of radius `r` about `c` by the angle `ψ r`. -/
def turn (c : ℂ) (ψ : ℝ → ℝ) (z : ℂ) : ℂ :=
  c + (z - c) * exp ((ψ ‖z - c‖ : ℝ) * I)

variable {c : ℂ} {ψ φ : ℝ → ℝ} {z : ℂ}

/-- A rotation keeps the distance from its centre. -/
theorem norm_turn_sub (c : ℂ) (ψ : ℝ → ℝ) (z : ℂ) : ‖turn c ψ z - c‖ = ‖z - c‖ := by
  rw [turn, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- The rotation by the opposite angles is the inverse. -/
theorem turn_neg_turn (c : ℂ) (ψ : ℝ → ℝ) (z : ℂ) : turn c (-ψ) (turn c ψ z) = z := by
  have h := norm_turn_sub c ψ z
  rw [turn, h, turn, add_sub_cancel_left, mul_assoc, ← exp_add]
  simp

/-- A rotation fixes the points where its angle vanishes. -/
theorem turn_eq_self (h : ψ ‖z - c‖ = 0) : turn c ψ z = z := by
  simp [turn, h]

/-- A rotation is continuous in the point and a parameter of the angle. -/
theorem continuous_turn {T : Type*} [TopologicalSpace T] {Ψ : T → ℝ → ℝ} {w : T → ℂ}
    (hΨ : Continuous fun p : T × ℝ => Ψ p.1 p.2) (hw : Continuous w) :
    Continuous fun t => turn c (Ψ t) (w t) := by
  have h : Continuous fun t => Ψ t ‖w t - c‖ :=
    hΨ.comp (continuous_id.prodMk (hw.sub continuous_const).norm)
  unfold turn
  fun_prop

/-! ### Half turns of the punctured disc -/

variable {n : ℕ}

/-- The angles of a half turn about the middle of two neighbouring standard punctures: `π` up to
the two punctures, and `0` before the next ones. -/
structure IsHalfTurnAngle (n : ℕ) (ψ : ℝ → ℝ) : Prop where
  continuous : Continuous ψ
  near : ∀ r, 0 ≤ r → r ≤ 1 / ((n : ℝ) + 1) → ψ r = Real.pi
  far : ∀ r ≥ 2 / ((n : ℝ) + 1), ψ r = 0

namespace IsHalfTurnAngle

/-- The angles between those of two half turns are those of a half turn. -/
theorem lineMap (h : IsHalfTurnAngle n ψ) (h' : IsHalfTurnAngle n φ) (t : ℝ) :
    IsHalfTurnAngle n fun r => (1 - t) * ψ r + t * φ r where
  continuous := by
    have := h.continuous
    have := h'.continuous
    fun_prop
  near r hr hr' := by
    rw [h.near r hr hr', h'.near r hr hr']
    ring
  far r hr := by
    rw [h.far r hr, h'.far r hr]
    ring

/-- A rotation by angles which vanish where those of a half turn do keeps the closed unit disc. -/
theorem norm_turn_le (h : IsHalfTurnAngle n ψ) (i : Fin (n - 1)) (hφ : ∀ r, ψ r = 0 → φ r = 0)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖turn (standardMid n i) φ z‖ ≤ 1 := by
  by_cases hr : 2 / ((n : ℝ) + 1) ≤ ‖z - standardMid n i‖
  · rwa [turn_eq_self (hφ _ (h.far _ hr))]
  · have h₁ := Braid.norm_standardMid_add_le i.isLt (Braid.two_div_le_three_div n)
    have h₂ := norm_turn_sub (standardMid n i) φ z
    have h₃ := norm_le_norm_sub_add (turn (standardMid n i) φ z) (standardMid n i)
    linarith [not_le.1 hr]

/-- The half turn of the disc with such an angle. -/
def homeo (h : IsHalfTurnAngle n ψ) (i : Fin (n - 1)) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun z := ⟨turn (standardMid n i) ψ z, mem_closedBall_zero_iff.2 <|
    h.norm_turn_le i (fun _ h => h) (mem_closedBall_zero_iff.1 z.2)⟩
  invFun z := ⟨turn (standardMid n i) (-ψ) z, mem_closedBall_zero_iff.2 <|
    h.norm_turn_le i (fun r h => neg_eq_zero.2 h) (mem_closedBall_zero_iff.1 z.2)⟩
  left_inv z := Subtype.ext (turn_neg_turn _ _ _)
  right_inv z := Subtype.ext (by simpa using turn_neg_turn (standardMid n i : ℂ) (-ψ) z)
  continuous_toFun := (continuous_turn (Ψ := fun _ => ψ) (h.continuous.comp continuous_snd)
    continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_turn (Ψ := fun _ => -ψ) (h.continuous.neg.comp continuous_snd)
    continuous_subtype_val).subtype_mk _

/-- On the standard punctures all half turns agree with the official half twist. -/
theorem turn_standardCoord (h : IsHalfTurnAngle n ψ) (i : Fin (n - 1)) (j : ℕ) :
    turn (standardMid n i) ψ (standardCoord n j) =
      DiscTwist.rotate (standardMid n i) (2 / ((n : ℝ) + 1)) Real.pi (standardCoord n j) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd := Braid.norm_standardCoord_sub_standardMid n j i
  by_cases hj : j = i ∨ j = i + 1
  · have hr : ‖(standardCoord n j : ℂ) - standardMid n i‖ = 1 / ((n : ℝ) + 1) := by
      rw [hd]
      congr 1
      rcases hj with rfl | rfl <;> norm_num
    rw [turn, hr, h.near _ (by positivity) le_rfl, DiscTwist.rotate_of_le_half (by positivity) _ (by
      rw [hr]; apply le_of_eq; ring)]
  · have hr : 2 / ((n : ℝ) + 1) ≤ ‖(standardCoord n j : ℂ) - standardMid n i‖ := by
      rw [hd, div_le_div_iff_of_pos_right hn]
      push Not at hj
      rcases lt_or_gt_of_ne hj.1 with hlt | hgt
      · have : (j : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have : ((i : ℕ) : ℝ) + 2 ≤ j := by exact_mod_cast (show (i : ℕ) + 2 ≤ j by omega)
        rw [abs_of_nonneg (by linarith)]
        linarith
    rw [turn_eq_self (h.far _ hr), DiscTwist.rotate_of_le (by positivity) _ hr]

/-- The half turns of the disc fix its boundary and preserve the punctures. -/
theorem homeo_mem (h : IsHalfTurnAngle n ψ) (i : Fin (n - 1)) :
    h.homeo i ∈ discHomeoGroup (standardPunctures n) := by
  have hmaps : ∀ w ∈ punctures (standardPunctures n),
      turn (standardMid n i) ψ w ∈ punctures (standardPunctures n) := by
    intro w hw
    obtain ⟨j, rfl⟩ := Braid.mem_punctures_standardPunctures.1 hw
    rw [h.turn_standardCoord]
    obtain ⟨k, hk⟩ := Braid.exists_rotate_standardCoord i.isLt le_rfl
      (Braid.two_div_le_three_div n) exp_pi_mul_I j
    exact Braid.mem_punctures_standardPunctures.2 ⟨k, hk.symm⟩
  refine ⟨fun z hz => Subtype.ext ?_, fun z => ⟨fun hz => ?_, fun hz => hmaps z hz⟩⟩
  · show turn (standardMid n i) ψ z = z
    refine turn_eq_self (h.far _ ?_)
    have h₁ := Braid.norm_standardMid_add_le i.isLt (Braid.two_div_le_three_div n)
    have h₂ := norm_sub_norm_le (z : ℂ) (standardMid n i)
    rw [ge_iff_le]
    linarith
  · have hfin : (punctures (standardPunctures n)).Finite :=
      (standardPunctures n).finite_toSet.image _
    have hinj : Function.Injective (turn (standardMid n i) ψ) := fun a b hab => by
      rw [← turn_neg_turn (standardMid n i) ψ a, hab, turn_neg_turn]
    obtain ⟨w, hw, hwz⟩ := Set.surj_on_of_inj_on_of_ncard_le (fun w _ => turn (standardMid n i) ψ w)
      hmaps (fun a b _ _ h => hinj h) le_rfl hfin _ hz
    rwa [hinj hwz]

/-- The half turn of the disc, as a member of the group of homeomorphisms. -/
def twist (h : IsHalfTurnAngle n ψ) (i : Fin (n - 1)) : discHomeoGroup (standardPunctures n) :=
  ⟨h.homeo i, h.homeo_mem i⟩

/-- All half turns about the middle of two neighbouring punctures are isotopic: turn by the
angles in between. -/
theorem isotopicThrough (h : IsHalfTurnAngle n ψ) (h' : IsHalfTurnAngle n φ) (i : Fin (n - 1)) :
    Homeomorph.IsotopicThrough (discHomeoGroup (standardPunctures n)) (h.homeo i)
      (h'.homeo i) := by
  refine Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => (h.lineMap h' p.1).homeo i p.2, ?_⟩, fun z => ?_, fun z => ?_,
      fun t => ⟨_, (h.lineMap h' t).homeo_mem i, fun _ => rfl⟩⟩
  · refine Continuous.subtype_mk (continuous_turn
      (Ψ := fun (p : unitInterval × closedBall (0 : ℂ) 1) r => (1 - (p.1 : ℝ)) * ψ r + p.1 * φ r)
      ?_ (continuous_subtype_val.comp continuous_snd)) _
    have := h.continuous
    have := h'.continuous
    fun_prop
  · refine Subtype.ext ?_
    change turn (standardMid n i) (fun r => (1 - (0 : ℝ)) * ψ r + 0 * φ r) z =
      turn (standardMid n i) ψ z
    simp
  · refine Subtype.ext ?_
    change turn (standardMid n i) (fun r => (1 - (1 : ℝ)) * ψ r + 1 * φ r) z =
      turn (standardMid n i) φ z
    simp

end IsHalfTurnAngle

/-! ### The half turn of the plane on the disc -/

/-- The affine map `z ↦ ((n + 1) z + n - 1) / 2`, which carries the standard punctures to the points
`0, …, n - 1` of the axis. -/
def discChart (n : ℕ) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) (ofReal_ne_zero.2 (by positivity))).trans
    (Homeomorph.addRight ((((n : ℝ) - 1) / 2 : ℝ) : ℂ))

/-- The values of the affine map. -/
theorem discChart_apply (n : ℕ) (z : ℂ) :
    discChart n z = (((n : ℝ) + 1) / 2 : ℝ) * z + (((n : ℝ) - 1) / 2 : ℝ) := rfl

/-- The affine map carries the standard punctures to the first points of the axis. -/
theorem discChart_standardCoord (n j : ℕ) : discChart n (standardCoord n j) = j := by
  rw [discChart_apply, ← ofReal_mul, ← ofReal_add, ← ofReal_natCast, ofReal_inj, standardCoord]
  field_simp
  ring

/-- The affine map carries the middle of two neighbouring punctures to the centre of the half
turn. -/
theorem discChart_standardMid (n i : ℕ) : discChart n (standardMid n i) = centre i := by
  rw [discChart_apply, ← ofReal_mul, ← ofReal_add, centre, ofReal_inj, standardMid]
  field_simp
  ring

/-- The affine map multiplies differences by `(n + 1) / 2`. -/
theorem discChart_sub (n : ℕ) (z w : ℂ) :
    discChart n z - discChart n w = (((n : ℝ) + 1) / 2 : ℝ) * (z - w) := by
  rw [discChart_apply, discChart_apply]
  ring

/-- A point of the plane is removed from it exactly when it is a puncture of the disc. -/
theorem discChart_mem_complement {z : ℂ} :
    discChart n z ∈ complement n ↔ z ∉ punctures (standardPunctures n) := by
  rw [Braid.mem_punctures_standardPunctures, not_exists]
  refine forall_congr' fun k => ?_
  rw [← discChart_standardCoord n k, (discChart n).injective.ne_iff, ne_comm]

/-- The angles of the half turn of the proofs, read on the disc. -/
def halfTurnAngle (n : ℕ) (r : ℝ) : ℝ :=
  Real.pi * halfProfile ((((n : ℝ) + 1) / 2 * r) ^ 2)

/-- The half turn of the proofs is a half turn of the punctured disc. -/
theorem isHalfTurnAngle_halfTurnAngle (n : ℕ) : IsHalfTurnAngle n (halfTurnAngle n) where
  continuous := continuous_const.mul
    (Canon.AxisPunctures.contDiff_halfProfile.continuous.comp (by fun_prop))
  near r hr hr' := by
    rw [le_div_iff₀ (by positivity)] at hr'
    rw [halfTurnAngle, Canon.AxisPunctures.halfProfile_of_le, mul_one]
    nlinarith [mul_nonneg hr (by positivity : (0 : ℝ) ≤ n + 1)]
  far r hr := by
    rw [ge_iff_le, div_le_iff₀ (by positivity)] at hr
    rw [halfTurnAngle, Canon.AxisPunctures.halfProfile_of_ge, mul_zero]
    nlinarith

/-- The official half twist is a half turn of the punctured disc. -/
theorem isHalfTurnAngle_profile (n : ℕ) :
    IsHalfTurnAngle n fun r => Real.pi * DiscTwist.profile (2 / ((n : ℝ) + 1)) r where
  continuous := by
    unfold DiscTwist.profile
    fun_prop
  near r _ hr := by
    rw [DiscTwist.profile_of_le_half (by positivity) (hr.trans_eq (by ring)), mul_one]
  far r hr := by
    rw [DiscTwist.profile_of_le (by positivity) hr, mul_zero]

/-- The half turn of the proofs under the affine map is the rotation with its angles. -/
theorem halfTurn_discChart_eq (n i : ℕ) (z : ℂ) :
    halfTurn i (discChart n z) = discChart n (turn (standardMid n i) (halfTurnAngle n) z) := by
  have hd : discChart n z - centre i = (((n : ℝ) + 1) / 2 : ℝ) * (z - standardMid n i) := by
    rw [← discChart_standardMid n i, discChart_sub]
  have hn : normSq (discChart n z - centre i) =
      (((n : ℝ) + 1) / 2 * ‖z - standardMid n i‖) ^ 2 := by
    rw [hd, normSq_eq_norm_sq, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  have hc := discChart_sub n (turn (standardMid n i) (halfTurnAngle n) z) (standardMid n i)
  rw [turn, add_sub_cancel_left, discChart_standardMid, sub_eq_iff_eq_add', ← mul_assoc, ← hd] at hc
  refine Eq.trans ?_ hc.symm
  change centre i + (discChart n z - centre i) * exp _ = _
  rw [hn, halfTurnAngle, show 2 * Real.pi * (1 / 2) = Real.pi by ring]

/-- The half turn of the proofs, as a homeomorphism of the punctured disc. -/
def discHalfTurn (n : ℕ) (i : Fin (n - 1)) : discHomeoGroup (standardPunctures n) :=
  (isHalfTurnAngle_halfTurnAngle n).twist i

/-- Inside of the disc the half turn of the proofs is that of the disc. -/
theorem discChart_discHalfTurn (i : Fin (n - 1)) (z : closedBall (0 : ℂ) 1) :
    discChart n ((discHalfTurn n i).1 z) = halfTurn i (discChart n z) :=
  (halfTurn_discChart_eq n i z).symm

/-- Outside of the disc the half turn of the proofs is the identity. -/
theorem halfTurn_discChart (i : Fin (n - 1)) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    halfTurn i (discChart n z) = discChart n z := by
  rw [halfTurn_discChart_eq, turn_eq_self]
  refine (isHalfTurnAngle_halfTurnAngle n).far _ ?_
  have h₁ := Braid.norm_standardMid_add_le i.isLt (Braid.two_div_le_three_div n)
  have h₂ := norm_sub_norm_le z (standardMid n i)
  rw [ge_iff_le]
  linarith

/-- The half turn of the neighbouring points `i` and `i + 1`, as the proofs use it, and the official
half twist are isotopic in the punctured disc, relative to the boundary and the punctures: they are
one element of its braid group. -/
theorem mk_discHalfTurn (n : ℕ) (i : Fin (n - 1)) :
    (QuotientGroup.mk (discHalfTurn n i) :
      discHomeoGroup (standardPunctures n) ⧸ Homeomorph.isotopicToOne _) =
        QuotientGroup.mk (halfTwist n i) :=
  Homeomorph.mk_eq_mk_iff_isotopicThrough.2
    ((isHalfTurnAngle_halfTurnAngle n).isotopicThrough (isHalfTurnAngle_profile n) i)

end Published2.Links.PuncturedPlane
