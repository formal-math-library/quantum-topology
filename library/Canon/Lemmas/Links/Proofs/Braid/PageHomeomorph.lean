import Canon.Lemmas.Braid.ClosedBraidGluing
import Canon.Published.Braid.WordHomeomorph

/-!
# The homeomorphism of the page of a closed braid and the braid as a mapping class

A braid word gives a homeomorphism of a punctured surface in two ways. `Braid.Straighten` follows
the strands of the closed braid once around the axis, which gives a homeomorphism
`Braid.Straighten.pageHomeomorph` of the page, an open half-plane without the points `0, …, n - 1`.
The library also has the product `Published.Braid.wordHomeomorph` of half twists of the unit disc
with its standard punctures. Both are composites of half turns of neighbouring punctures, damped to
the identity in slightly different rings, so they agree up to isotopy. The page follows the strands
downwards, where a generator turns clockwise, and therefore gives the inverse.

## Main results

* `Published.Links.PageHomeomorph.pageHomeomorph_isotopic_wordHomeomorph`: the homeomorphism of the
  page is the identity outside an affine image of the unit disc, and on the disc it is isotopic to
  the inverse of the homeomorphism of the word, relative to the boundary and the punctures.
* `Published.Links.PageHomeomorph.discHomeo_singleton_ne`: for one letter the two are not equal.
-/

noncomputable section

open Set Metric
open Braid Braid.Straighten

namespace Published.Links.PageHomeomorph

variable {n : ℕ}

/-! ### Turns about a point by an angle that depends on the distance -/

/-- The map of the plane that turns the circle of radius `r` about `c` by the angle `f r`. -/
def turn (c : ℂ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  c + (z - c) * Complex.exp ((f ‖z - c‖ : ℝ) * Complex.I)

/-- A turn preserves the distance to its centre. -/
theorem norm_turn_sub (c : ℂ) (f : ℝ → ℝ) (z : ℂ) : ‖turn c f z - c‖ = ‖z - c‖ := by
  rw [turn, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The turn by the opposite angles undoes a turn. -/
theorem turn_neg_turn (c : ℂ) (f : ℝ → ℝ) (z : ℂ) : turn c (-f) (turn c f z) = z := by
  have h := norm_turn_sub c f z
  rw [turn, h, turn, add_sub_cancel_left, mul_assoc, ← Complex.exp_add, Pi.neg_apply]
  simp

/-- A turn fixes the points at a distance with angle `0`. -/
theorem turn_of_eq_zero {c z : ℂ} {f : ℝ → ℝ} (h : f ‖z - c‖ = 0) : turn c f z = z := by
  simp [turn, h]

/-- A turn that does not move the points at distance at least `ρ` maps the unit disc to itself, if
the disc of radius `ρ` about the centre lies in the unit disc. -/
theorem norm_turn_le {c z : ℂ} {f : ℝ → ℝ} {ρ : ℝ} (hc : ‖c‖ + ρ ≤ 1) (hf : ∀ r, ρ ≤ r → f r = 0)
    (hz : ‖z‖ ≤ 1) : ‖turn c f z‖ ≤ 1 := by
  by_cases h : ρ ≤ ‖z - c‖
  · rwa [turn_of_eq_zero (hf _ h)]
  · have h1 : ‖turn c f z - c‖ < ρ := by
      rw [norm_turn_sub]
      exact not_le.1 h
    have h2 : ‖turn c f z‖ ≤ ‖turn c f z - c‖ + ‖c‖ := by
      simpa using norm_add_le (turn c f z - c) c
    linarith

/-- Turns by angles that depend continuously on a parameter and on the distance are continuous in
the parameter and the point. -/
theorem continuous_turn_prod (c : ℂ) {T : Type*} [TopologicalSpace T] {f : T → ℝ → ℝ}
    (hf : Continuous fun x : T × ℝ => f x.1 x.2) :
    Continuous fun x : T × ℂ => turn c (f x.1) x.2 := by
  have h : Continuous fun x : T × ℂ => f x.1 ‖x.2 - c‖ :=
    hf.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const).norm)
  unfold turn
  fun_prop

/-- Turns by angles that depend continuously on the distance are continuous. -/
theorem continuous_turn (c : ℂ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (turn c f) := by
  unfold turn
  fun_prop

/-- A turn as a homeomorphism of the closed unit disc. -/
def turnHomeo (c : ℂ) {ρ : ℝ} (hc : ‖c‖ + ρ ≤ 1) {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ r, ρ ≤ r → f r = 0) : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun z := ⟨turn c f z, mem_closedBall_zero_iff.2
    (norm_turn_le hc h0 (mem_closedBall_zero_iff.1 z.2))⟩
  invFun z := ⟨turn c (-f) z, mem_closedBall_zero_iff.2
    (norm_turn_le hc (fun r hr => neg_eq_zero.2 (h0 r hr)) (mem_closedBall_zero_iff.1 z.2))⟩
  left_inv z := Subtype.ext (turn_neg_turn c f z)
  right_inv z := Subtype.ext (by simpa using turn_neg_turn c (-f) z)
  continuous_toFun := ((continuous_turn c hf).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_turn c hf.neg).comp continuous_subtype_val).subtype_mk _

/-! ### Half turns about the midpoint of two punctures -/

/-- The angles of a half turn of two neighbouring standard punctures: a continuous function of the
distance that is `a`, a half turn in one of the two directions, at the two punctures and vanishes
outside the disc of the standard half twist. -/
structure IsHalfTurn (n : ℕ) (a : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  apply_puncture : f (1 / (n + 1)) = a
  eq_zero : ∀ r, 2 / ((n : ℝ) + 1) ≤ r → f r = 0

/-- A half turn moves the standard punctures as the standard half twist does. -/
theorem turn_standardCoord {a : ℝ} {f : ℝ → ℝ} (hf : IsHalfTurn n a f) (i : Fin (n - 1))
    (j : Fin n) : turn (standardMid n i) f (standardCoord n j) =
      DiscTwist.rotate (standardMid n i) (2 / ((n : ℝ) + 1)) a (standardCoord n j) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnorm := norm_standardCoord_sub_standardMid n j i
  by_cases h : (j : ℕ) = i ∨ (j : ℕ) = i + 1
  · have h1 : |2 * ((j : ℝ) - i) - 1| = 1 := by
      rcases h with h | h <;> rw [h]
      · norm_num
      · push_cast
        norm_num
    rw [h1] at hnorm
    rw [turn, DiscTwist.rotate_of_le_half (by positivity) a (by rw [hnorm]; ring_nf; rfl), hnorm,
      hf.apply_puncture]
  · push Not at h
    rw [rotate_standardCoord_of_ne n h.1 h.2 (by positivity) (two_div_le_three_div n)]
    refine turn_of_eq_zero (hf.eq_zero _ ?_)
    rw [hnorm, div_le_div_iff_of_pos_right hn]
    rcases Nat.lt_or_ge j i with h2 | h2
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h2
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h3 : (i : ℕ) + 2 ≤ j := by omega
      have h' : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast h3
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- The opposite angles are those of the half turn in the other direction. -/
theorem IsHalfTurn.neg {a : ℝ} {f : ℝ → ℝ} (hf : IsHalfTurn n a f) : IsHalfTurn n (-a) (-f) where
  continuous := hf.continuous.neg
  apply_puncture := congrArg Neg.neg hf.apply_puncture
  eq_zero r hr := neg_eq_zero.2 (hf.eq_zero r hr)

/-- The half turn of two neighbouring punctures as a homeomorphism of the closed unit disc. -/
def halfTurnHomeo {a : ℝ} {f : ℝ → ℝ} (hf : IsHalfTurn n a f) (i : Fin (n - 1)) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  turnHomeo (standardMid n i) (norm_standardMid_add_le i.isLt (two_div_le_three_div n))
    hf.continuous hf.eq_zero

/-- Half turns of neighbouring punctures are homeomorphisms of the punctured disc. -/
theorem halfTurnHomeo_mem {a : ℝ} (ha : Complex.exp ((a : ℂ) * Complex.I) = -1) {f : ℝ → ℝ}
    (hf : IsHalfTurn n a f) (i : Fin (n - 1)) :
    halfTurnHomeo hf i ∈ discHomeoGroup (standardPunctures n) := by
  have hneg : Complex.exp (((-a : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, ha, inv_neg_one]
  refine ⟨fun z hz => Subtype.ext (turn_of_eq_zero (hf.eq_zero _ ?_)), fun z => ?_⟩
  · have h1 := norm_standardMid_add_le i.isLt (two_div_le_three_div n)
    have h2 := norm_sub_norm_le (z : ℂ) (standardMid n i)
    linarith
  · change turn (standardMid n i) f z ∈ _ ↔ _
    rw [mem_punctures_standardPunctures, mem_punctures_standardPunctures]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ := exists_rotate_standardCoord i.isLt le_rfl (two_div_le_three_div n) hneg j
      exact ⟨k, by rw [← hk, ← turn_standardCoord hf.neg, hj, turn_neg_turn]⟩
    · rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ := exists_rotate_standardCoord i.isLt le_rfl (two_div_le_three_div n) ha j
      exact ⟨k, by rw [← hj, turn_standardCoord hf, hk]⟩

/-- Two half turns of the same punctures in the same direction are isotopic as homeomorphisms of the
punctured disc: the angles are joined by the segment. -/
theorem isotopicThrough_halfTurnHomeo {a : ℝ} (ha : Complex.exp ((a : ℂ) * Complex.I) = -1)
    {f g : ℝ → ℝ} (hf : IsHalfTurn n a f) (hg : IsHalfTurn n a g) (i : Fin (n - 1)) :
    Homeomorph.IsotopicThrough (discHomeoGroup (standardPunctures n)) (halfTurnHomeo hf i)
      (halfTurnHomeo hg i) := by
  have hfg (t : unitInterval) : IsHalfTurn n a fun r => (1 - (t : ℝ)) * f r + t * g r :=
    { continuous := (continuous_const.mul hf.continuous).add (continuous_const.mul hg.continuous)
      apply_puncture := by rw [hf.apply_puncture, hg.apply_puncture]; ring
      eq_zero := fun r hr => by rw [hf.eq_zero r hr, hg.eq_zero r hr]; ring }
  refine Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun x => halfTurnHomeo (hfg x.1) i x.2, Continuous.subtype_mk ?_ _⟩, fun x => ?_, fun x => ?_,
      fun t => ⟨halfTurnHomeo (hfg t) i, halfTurnHomeo_mem ha (hfg t) i, fun x => rfl⟩⟩
  · refine (continuous_turn_prod (standardMid n i) (f := fun (t : unitInterval) r =>
      (1 - (t : ℝ)) * f r + t * g r) ?_).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have h1 := hf.continuous
    have h2 := hg.continuous
    fun_prop
  · have h : (fun r => (1 - ((0 : unitInterval) : ℝ)) * f r + ((0 : unitInterval) : ℝ) * g r) = f :=
      funext fun r => by simp
    exact Subtype.ext (congrArg (fun k => turn (standardMid n i) k x) h)
  · have h : (fun r => (1 - ((1 : unitInterval) : ℝ)) * f r + ((1 : unitInterval) : ℝ) * g r) = g :=
      funext fun r => by simp
    exact Subtype.ext (congrArg (fun k => turn (standardMid n i) k x) h)

/-! ### The page and the punctured disc -/

/-- The affine map from the plane of the unit disc to the plane of the page that carries the
standard punctures to the points `0, …, n - 1`. -/
def toPage (n : ℕ) (z : ℂ) : ℂ :=
  ((n + 1) * z + (n - 1)) / 2

/-- The standard puncture `p_j` goes to the point `j`. -/
theorem toPage_standardCoord (j : ℕ) : toPage n (standardCoord n j) = j := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [toPage, standardCoord]
  push_cast
  field_simp
  ring

/-- The half turn that a letter of a word makes on the page, in the plane of the unit disc. -/
def letterAngle (n : ℕ) (b : Bool) (r : ℝ) : ℝ :=
  turnAngle b 1 * cutoff ((n + 1) / 2 * r)

/-- The map of the page of a letter is a half turn of the two punctures of the letter. -/
theorem letterMap_toPage (a : Fin (n - 1) × Bool) (z : ℂ) :
    letterMap a 1 (toPage n z) =
      toPage n (turn (standardMid n a.1) (letterAngle n a.2) z) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h0 : centre a = toPage n (standardMid n a.1) := by
    rw [toPage, centre, standardMid]
    push_cast
    field_simp
    ring
  have h1 : toPage n z - centre a = (n + 1) / 2 * (z - standardMid n a.1) := by
    rw [h0, toPage, toPage]
    ring
  have h2 : ‖toPage n z - centre a‖ = (n + 1) / 2 * ‖z - standardMid n a.1‖ := by
    rw [h1, norm_mul, norm_div, RCLike.norm_ofNat]
    congr 2
    exact_mod_cast Complex.norm_natCast (n + 1)
  rw [letterMap, twist, h2, h1, h0, turn, toPage, toPage, letterAngle]
  ring

/-- The angles of the half turn of a letter: a half turn clockwise for a generator and
counterclockwise for the inverse of a generator. -/
theorem isHalfTurn_letterAngle (n : ℕ) (b : Bool) :
    IsHalfTurn n (bif b then -Real.pi else Real.pi) (letterAngle n b) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hb : turnAngle b 1 = bif b then -Real.pi else Real.pi := by
    rw [turnAngle, Real.smoothTransition.one, mul_one]
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · unfold letterAngle cutoff
    fun_prop
  · rw [letterAngle, hb, cutoff_of_ge, mul_one]
    field_simp
    norm_num
  · rw [letterAngle, cutoff_of_le, mul_zero]
    rw [div_le_iff₀ hn] at hr
    linarith

/-- The homeomorphism of the page of a word, read in the punctured disc: the composite of the half
turns of its letters, the first letter first. -/
def discHomeo : List (Fin (n - 1) × Bool) → (closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
  | [] => 1
  | a :: w => discHomeo w * halfTurnHomeo (isHalfTurn_letterAngle n a.2) a.1

/-- On the image of the disc the homeomorphism of the page is the homeomorphism of the disc. -/
theorem wordMap_toPage (w : List (Fin (n - 1) × Bool)) (z : closedBall (0 : ℂ) 1) :
    wordMap w w.length (toPage n z) = toPage n (discHomeo w z) := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    rw [wordMap_cons_length, letterMap_toPage]
    exact ih (halfTurnHomeo (isHalfTurn_letterAngle n a.2) a.1 z)

/-- The angles of the standard half twist, for the angle `π`, and of its inverse, for `-π`. -/
theorem isHalfTurn_halfTwist (n : ℕ) (a : ℝ) :
    IsHalfTurn n a fun r => a * DiscTwist.profile (2 / (n + 1)) r where
  continuous := by
    unfold DiscTwist.profile
    fun_prop
  apply_puncture := by
    rw [DiscTwist.profile_of_le_half (by positivity)
      (by rw [div_div_cancel_left' two_ne_zero, one_div]), mul_one]
  eq_zero r hr := by rw [DiscTwist.profile_of_le (by positivity) hr, mul_zero]

/-- The inverse of the homeomorphism of a letter is a half turn. -/
theorem coe_inv_wordHomeomorph_singleton (a : Fin (n - 1) × Bool) :
    ((Published.Braid.wordHomeomorph n (FreeGroup.mk [a]))⁻¹ : discHomeoGroup _) =
      halfTurnHomeo (isHalfTurn_halfTwist n (bif a.2 then -Real.pi else Real.pi)) a.1 := by
  obtain ⟨i, b⟩ := a
  rw [Published.Braid.wordHomeomorph, FreeGroup.lift_mk]
  cases b
  · simp only [List.map_cons, List.map_nil, List.prod_singleton, cond_false, inv_inv]
    exact Homeomorph.ext fun _ => rfl
  · simp only [List.map_cons, List.map_nil, List.prod_singleton, cond_true]
    exact Homeomorph.ext fun _ => rfl

/-- The half turn of a letter is isotopic to the inverse of the half twist of the letter. -/
theorem isotopicThrough_letter (a : Fin (n - 1) × Bool) :
    Homeomorph.IsotopicThrough (discHomeoGroup (standardPunctures n))
      (halfTurnHomeo (isHalfTurn_letterAngle n a.2) a.1)
      ↑(Published.Braid.wordHomeomorph n (FreeGroup.mk [a]))⁻¹ := by
  rw [coe_inv_wordHomeomorph_singleton]
  refine isotopicThrough_halfTurnHomeo ?_ _ _ a.1
  cases a.2
  · exact Complex.exp_pi_mul_I
  · rw [cond_true, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]

/-- The homeomorphism of the disc of a word is isotopic to the inverse of
`Published.Braid.wordHomeomorph`. -/
theorem isotopicThrough_discHomeo (w : List (Fin (n - 1) × Bool)) :
    Homeomorph.IsotopicThrough (discHomeoGroup (standardPunctures n)) (discHomeo w)
      ↑(Published.Braid.wordHomeomorph n (FreeGroup.mk w))⁻¹ := by
  induction w with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one, inv_one]
    exact .refl (one_mem _)
  | cons a w ih =>
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, mul_inv_rev]
    exact ih.mul (isotopicThrough_letter a)

/-- The homeomorphism of the page fixes the points outside the image of the open disc. -/
theorem wordMap_toPage_of_one_le (w : List (Fin (n - 1) × Bool)) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    wordMap w w.length (toPage n z) = toPage n z := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [wordMap_cons_length, letterMap_toPage, turn_of_eq_zero, ih]
    refine (isHalfTurn_letterAngle n a.2).eq_zero _ ?_
    have h1 := norm_standardMid_add_le a.1.isLt (two_div_le_three_div n)
    have h2 := norm_sub_norm_le z (standardMid n a.1)
    linarith

/-- The homeomorphism `Braid.Straighten.pageHomeomorph` of the page of a closed braid and the
homeomorphism `Published.Braid.wordHomeomorph` of the punctured disc represent the same braid, up to
the direction. The affine map `toPage` carries the disc with its standard punctures into the page
with the points `0, …, n - 1`; the homeomorphism of the page is the identity outside the disc, and
on the disc it is isotopic, through homeomorphisms that fix the boundary circle and permute the
punctures, to the inverse of that of the word. -/
theorem pageHomeomorph_isotopic_wordHomeomorph (w : List (Fin (n - 1) × Bool)) :
    ∃ g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ (z : closedBall (0 : ℂ) 1) (hz : toPage n z ∈ page n),
        (pageHomeomorph w ⟨toPage n z, hz⟩ : ℂ) = toPage n (g z)) ∧
      (∀ q : page n, (q : ℂ) ∉ toPage n '' closedBall 0 1 → pageHomeomorph w q = q) ∧
      Homeomorph.IsotopicThrough (discHomeoGroup (standardPunctures n)) g
        ↑(Published.Braid.wordHomeomorph n (FreeGroup.mk w))⁻¹ := by
  refine ⟨discHomeo w, fun z _ => wordMap_toPage w z, fun q hq => Subtype.ext ?_,
    isotopicThrough_discHomeo w⟩
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  obtain ⟨z, hz⟩ : ∃ z, toPage n z = q := ⟨(2 * q - (n - 1)) / (n + 1), by
    rw [toPage]
    field_simp
    ring⟩
  change wordMap w w.length q = q
  rw [← hz] at hq ⊢
  refine wordMap_toPage_of_one_le w (le_of_lt (not_le.1 fun h => hq ⟨z, ?_, rfl⟩))
  exact mem_closedBall_zero_iff.2 h

/-- An isotopy is needed: the half turn of a letter on the page is damped later than the half twist
of the letter, so that the two homeomorphisms of the disc are not equal. -/
theorem discHomeo_singleton_ne (a : Fin (n - 1) × Bool) :
    discHomeo [a] ≠ ↑(Published.Braid.wordHomeomorph n (FreeGroup.mk [a]))⁻¹ := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [coe_inv_wordHomeomorph_singleton]
  intro h
  -- compare the images of a point between the two radii
  set r : ℝ := 9 / 8 / (n + 1) with hr
  have hr0 : 0 < r := by positivity
  have hnorm : ‖(standardMid n a.1 : ℂ) + r - standardMid n a.1‖ = r := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hz : (standardMid n a.1 : ℂ) + r ∈ closedBall (0 : ℂ) 1 := by
    have h1 := norm_standardMid_add_le a.1.isLt (two_div_le_three_div n)
    have h2 := norm_add_le (standardMid n a.1 : ℂ) r
    have h3 : r ≤ 2 / (n + 1) := div_le_div_of_nonneg_right (by norm_num) hn.le
    rw [Complex.norm_real r, Real.norm_of_nonneg hr0.le] at h2
    exact mem_closedBall_zero_iff.2 (by linarith)
  have h1 := congrArg (fun k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 => (k ⟨_, hz⟩ : ℂ)) h
  change turn (standardMid n a.1) (letterAngle n a.2) (standardMid n a.1 + r) =
    turn (standardMid n a.1) (fun r => (bif a.2 then -Real.pi else Real.pi) *
      DiscTwist.profile (2 / (n + 1)) r) (standardMid n a.1 + r) at h1
  have h2 : letterAngle n a.2 r = bif a.2 then -Real.pi else Real.pi := by
    rw [letterAngle, turnAngle, Real.smoothTransition.one, mul_one, cutoff_of_ge, mul_one]
    rw [hr]
    field_simp
    norm_num
  have h3 : DiscTwist.profile (2 / ((n : ℝ) + 1)) r = 7 / 8 := by
    rw [DiscTwist.profile_of_le_of_le (by positivity), hr]
    · field_simp
      norm_num
    · rw [hr]
      field_simp
      norm_num
    · exact div_le_div_of_nonneg_right (by norm_num) hn.le
  rw [turn, turn, hnorm, add_sub_cancel_left, add_right_inj, h2, h3] at h1
  have h4 := congrArg Complex.re
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') h1)
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h4
  have h5 : Real.cos Real.pi = Real.cos (Real.pi * (7 / 8)) := by
    cases hb : a.2
    · simpa [hb] using h4
    · simpa [hb] using h4
  have hpi := Real.pi_pos
  have h6 := Real.injOn_cos (Set.mem_Icc.2 ⟨hpi.le, le_rfl⟩)
    (Set.mem_Icc.2 ⟨by positivity, by linarith⟩) h5
  linarith

end Published.Links.PageHomeomorph
