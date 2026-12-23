/-
The quaternions at the walls of the marked ball anticommute.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.RoomFrames
import Canon.Lemmas.GaugeAnalysis.Marking.OpenPart

/-!
# Monodromy round the arc

The four rooms of the marked ball meet at the arc, where both components are positive.  If the two
quaternions at the walls commuted, then the frames over the rooms times their products would give
one frame near a point of the arc, and the lift would extend across it.  So for a marking they
anticommute.

## Main result

* `GaugeAnalysis.EmptyWebValue.IsRoomFrame.mul_eq_neg`: the quaternions at the walls anticommute.
-/

open scoped Manifold Topology Quaternion ComplexConjugate
open Set Filter InstantonWeb GaugeAnalysis.EmptyWebFlat GaugeAnalysis.WebAtlas InstantonWeb.FlatModel
open GaugeAnalysis.Marking hiding entry
open FarTopology.Excision (CircleModel.eq_or_neg_of_lifts)
open FarTopology.Excision.ParallelFrame
open FurtherTheorems.DottedFoams (exists_patch)

noncomputable section

namespace GaugeAnalysis.EmptyWebValue

variable {r : ℝ}

/-! ### The rooms of a point -/

/-- The half planes of a point. -/
def roomOf (r : ℝ) (m : ThreeSphere) (k : Bool) : Bool := lowerHalf (entry k (linkPair r m))

theorem mem_room_roomOf {m : ThreeSphere} (hm : m ∈ offArc r) : m ∈ room r (roomOf r m) := by
  refine ⟨hm, fun k => ?_⟩
  unfold roomOf lowerHalf halfPlane
  by_cases h : (entry k (linkPair r m)).im < 0 <;> simp [h]
  · exact h.le
  · exact not_lt.1 h

theorem entry_ne_zero_of_mem_offArc (hr : 0 < r) {m : ThreeSphere} (hm : m ∈ offArc r) (k : Bool) :
    entry k (linkPair r m) ≠ 0 := fun h =>
  hm.2 (Or.inl ((mem_sharpSet_iff hr m).2 (by cases k; exacts [Or.inl h, Or.inr h])))

/-- A quantity that does not change at the walls through a point is the same for all its rooms. -/
theorem eq_of_mem_room (hr : 0 < r) {α : Type*} {f : (Bool → Bool) → α} {m : ThreeSphere}
    (h : ∀ k t s, m ∈ wall r k t s → f (pick k true t) = f (pick k false t)) {v v' : Bool → Bool}
    (hv : m ∈ room r v) (hv' : m ∈ room r v') : f v = f v' := by
  have key : ∀ k t, entry k (linkPair r m) ∈ halfPlane true →
      entry k (linkPair r m) ∈ halfPlane false → entry (!k) (linkPair r m) ∈ halfPlane t →
        f (pick k true t) = f (pick k false t) := fun k t h1 h2 h3 => by
    have him : (entry k (linkPair r m)).im = 0 := le_antisymm h1 h2
    have hre : (entry k (linkPair r m)).re ≠ 0 := fun h0 =>
      entry_ne_zero_of_mem_offArc hr hv.1 k (Complex.ext h0 him)
    refine h k t (decide (0 < (entry k (linkPair r m)).re)) ⟨hv.1, him, ?_, h3⟩
    rcases lt_or_gt_of_ne hre with h0 | h0 <;> simp [h0, h0.not_gt]
  have step : ∀ k a a' t, entry k (linkPair r m) ∈ halfPlane a →
      entry k (linkPair r m) ∈ halfPlane a' → entry (!k) (linkPair r m) ∈ halfPlane t →
        f (pick k a t) = f (pick k a' t) := fun k a a' t h1 h2 h3 => by
    cases a <;> cases a'
    · rfl
    · exact (key k t h2 h1 h3).symm
    · exact key k t h1 h2 h3
    · rfl
  have e : ∀ u : Bool → Bool, u = pick false (u false) (u true) := fun u => by
    funext l
    cases l <;> rfl
  rw [e v, e v', step false (v false) (v' false) (v true) (hv.2 false) (hv'.2 false) (hv.2 true),
    pick_comm, pick_comm false (v' false) (v' true)]
  exact step true (v true) (v' true) (v' false) (hv.2 true) (hv'.2 true) (hv'.2 false)

/-- The points of a chart off a room form an open set. -/
theorem eventually_notMem_room (hr : 0 < r) {i : Bool × Bool} {x : E3} {v : Bool → Bool}
    (hx : coverPoint r i x ∈ offArc r) (hv : coverPoint r i x ∉ room r v) :
    ∀ᶠ y in 𝓝 x, coverPoint r i y ∉ room r v := by
  obtain ⟨k, hk⟩ : ∃ k, entry k (linkPair r (coverPoint r i x)) ∉ halfPlane (v k) := by
    by_contra h
    push Not at h
    exact hv ⟨hx, h⟩
  have hc : Continuous fun y => (entry k (linkPair r (coverPoint r i y))).im :=
    Complex.continuous_im.comp ((continuous_entry k).comp ((contDiff_linkPair r).continuous.comp
      (contDiff_coe_coverPoint hr i).continuous))
  have hcl : IsClosed {y | entry k (linkPair r (coverPoint r i y)) ∈ halfPlane (v k)} := by
    cases h : v k <;> simp only [halfPlane, mem_ofPred_eq, if_true, if_false, Bool.false_eq_true]
    · exact isClosed_le continuous_const hc
    · exact isClosed_le hc continuous_const
  filter_upwards [hcl.isOpen_compl.mem_nhds hk] with y hy h
  exact hy (h.2 k)

/-! ### The arc -/

/-- Near the positive reals a root has the sign of its real part and of the half plane. -/
theorem opposite_guide_of_re_pos {w : ℂ} (hw : 0 < (w ^ 2).re) {t : ℝ} (ht : 0 < w.re * t)
    (a : Bool) : opposite w (guide a) = Bool.xor a (decide (t < 0)) := by
  obtain ⟨x, y⟩ := w
  have e1 : ((⟨x, y⟩ : ℂ) * conj (guide true)).re = y - x := by
    simp [guide]
    ring
  have e2 : ((⟨x, y⟩ : ℂ) * conj (guide false)).re = x + y := by simp [guide]
  have h1 : y ^ 2 < x ^ 2 := by
    simp [pow_two] at hw ⊢
    linarith
  have h2 := sq_lt_sq.1 h1
  replace ht : 0 < x * t := ht
  rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at ht) with hx | hx
  · have h3 : t < 0 := by
      by_contra h
      nlinarith
    rw [abs_of_neg hx, abs_lt] at h2
    cases a
    · rw [opposite, e2, decide_eq_true (by linarith), decide_eq_true h3, Bool.false_xor]
    · rw [opposite, e1, decide_eq_false (by linarith), decide_eq_true h3, Bool.true_xor]
      rfl
  · have h3 : ¬ t < 0 := fun h => by nlinarith
    rw [abs_of_pos hx, abs_lt] at h2
    cases a
    · rw [opposite, e2, decide_eq_false (by linarith), decide_eq_false h3, Bool.false_xor]
    · rw [opposite, e1, decide_eq_true (by linarith), decide_eq_false h3, Bool.true_xor]
      rfl

/-- There is a point of the arc off the link. -/
theorem exists_mem_hopfArc (hr : 0 < r) :
    ∃ m, m ∈ (hopfArc r ∩ markedBall r) \ sharpSet Web.empty r ∧
      ∀ k, (entry k (linkPair r m)).im = 0 ∧ 0 < (entry k (linkPair r m)).re := by
  let y : Space := WithLp.toLp 2 ![-(r / 4), 0, 0]
  have hy : ‖y‖ < r := by
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, SphereModel.norm_sq_space]
    simp [y]
    nlinarith
  have hk : ∀ k, (entry k (linkPair r (fromInfinity y))).im = 0 ∧
      0 < (entry k (linkPair r (fromInfinity y))).re := fun k => by
    refine ⟨?_, by
      have := (entry_sign_iff r y k true).2 (by
        cases k <;> simp [y, halfSign, compSign] <;> nlinarith [sq_pos_of_pos hr])
      simpa using this⟩
    obtain ⟨c, d, -, -, he⟩ := exists_entry_fromInfinity r y
    rw [(he k).1]
    cases k <;> simp [y, compAxis]
  have hS : fromInfinity y ∉ sharpSet Web.empty r := fun h => by
    rcases (mem_sharpSet_iff hr _).1 h with h | h
    · exact (hk false).2.ne' (congrArg Complex.re h)
    · exact (hk true).2.ne' (congrArg Complex.re h)
  exact ⟨fromInfinity y, ⟨⟨(mem_hopfArc_iff hr hS).2 ⟨rfl, rfl, (hk false).2, (hk true).2⟩,
    y, mem_ball_zero_iff.2 hy, rfl⟩, hS⟩, hk⟩

variable {hr : 0 < r} {P : BifoldBundle (flatAtlas hr)} {G : Bool × Bool → E3 → ℍ[ℝ]}
  {ρ : (Bool → Bool) → End3} {L : SpinLift P (offArc r)} {g : Bool → ℍ[ℝ]}
  {Φ : (Bool → Bool) → (Bool × Bool) × Set E3 → E3 → ℍ[ℝ]}

/-- The conjugates of the frames lie over the gauges followed by the rotations of the signs. -/
theorem IsRoomFrame.liftsRotation_star (hF : IsRoomFrame L G ρ g Φ) (h : IsRootGauge P G ρ)
    (v : Bool → Bool) {p : (Bool × Bool) × Set E3} (hp : p ∈ L.pieces) {x : E3} (hx : x ∈ p.2)
    (hv : coverPoint r p.1 x ∈ room r v) :
    LiftsRotation (star (Φ v p x)) (ρ (roomSigns v p.1 x) * conjTurn (G p.1 x)) := by
  have hG := h.norm_eq_one p.1 x ((L.isOpen_piece p hp).2 x hx).1.1
  have h1 := lifts_mul (lifts_star (hF.liftsRotation v p hp x hx hv)).1 (liftsRotation_conjTurn hG)
  rwa [star_mul, mul_assoc, (unit_mul_star hG).2, mul_one, h.star_turn] at h1

/-- If the quaternions at the walls commute, their products lie over all rotations of signs. -/
theorem IsRoomFrame.exists_wallProd (hF : IsRoomFrame L G ρ g Φ) (h : IsRootGauge P G ρ)
    (hg : g false * g true = g true * g false) :
    ∃ K : (Bool → Bool) → ℍ[ℝ], (∀ v, LiftsRotation (K v) (ρ v)) ∧
      ∀ k t, K (pick k true t) = K (pick k false t) * g k := by
  have h1 : ∀ k a, LiftsRotation (if a then g k else 1) (ρ (onlyAt k a)) := fun k a => by
    cases a
    · rw [onlyAt_false, h.turn_zero]
      exact liftsRotation_one
    · exact hF.liftsRotation_jump k
  refine ⟨fun v => (if v false then g false else 1) * if v true then g true else 1, fun v => ?_,
    fun k t => ?_⟩
  · have h2 := lifts_mul (h1 false (v false)) (h1 true (v true))
    rwa [h.turn_mul, xor_onlyAt] at h2
  · cases k <;> cases t <;> simp [pick, hg]

/-- **The quaternions at the walls anticommute**, as the marking has monodromy `-1` round the
arc. -/
theorem IsRoomFrame.mul_eq_neg (hF : IsRoomFrame L G ρ g Φ) (h : IsRootGauge P G ρ)
    (hL : L.IsMarking (markedBall r) (hopfArc r)) : g false * g true = -(g true * g false) := by
  by_contra hneg
  obtain ⟨K, hK, hKm⟩ := hF.exists_wallProd h <| by
    have h1 := lifts_mul (hF.liftsRotation_jump false) (hF.liftsRotation_jump true)
    have h2 := lifts_mul (hF.liftsRotation_jump true) (hF.liftsRotation_jump false)
    rw [h.turn_mul] at h1 h2
    simp only [Bool.xor_comm (onlyAt true true _)] at h2
    exact (CircleModel.eq_or_neg_of_lifts h1 h2).resolve_right hneg
  obtain ⟨m₀, hm₀, hk₀⟩ := exists_mem_hopfArc hr
  obtain ⟨i, x₀, hx₀, e₀⟩ := exists_isRegularPoint (flatAtlas hr) hm₀.2
  -- near a point of the arc the roots are near the real axis and keep their signs
  have hsq : ∀ y k, 0 < (entry k (linkPair r (coverPoint r i y))).re ↔
      0 < (entry k (rootPair i y) ^ 2).re := fun y k => by
    obtain ⟨l, hl, e⟩ := exists_entry_sq hr i y
    rw [e k, Complex.re_ofReal_mul, mul_pos_iff_of_pos_left hl]
  have h₀ : ∀ k, 0 < (entry k (rootPair i x₀) ^ 2).re := fun k =>
    (hsq x₀ k).1 (by rw [show coverPoint r i x₀ = m₀ from e₀]; exact (hk₀ k).2)
  have hW : {y | ∀ k, 0 < (entry k (rootPair i y) ^ 2).re ∧
      0 < (entry k (rootPair i y)).re * (entry k (rootPair i x₀)).re} ∈ 𝓝 x₀ := by
    have h1 : ∀ k, ∀ᶠ y in 𝓝 x₀, 0 < (entry k (rootPair i y) ^ 2).re ∧
        0 < (entry k (rootPair i y)).re * (entry k (rootPair i x₀)).re := fun k => by
      have hc := continuous_entry_rootPair i k
      have h2 : (entry k (rootPair i x₀)).re ≠ 0 := fun h2 => by
        have := h₀ k
        simp [pow_two, h2] at this
        nlinarith [mul_self_nonneg (entry k (rootPair i x₀)).im]
      exact ((Complex.continuous_re.comp (hc.pow 2)).continuousAt.eventually
        (lt_mem_nhds (h₀ k))).and (((Complex.continuous_re.comp hc).mul
          continuous_const).continuousAt.eventually (lt_mem_nhds (mul_self_pos.2 h2)))
    filter_upwards [h1 false, h1 true] with y h2 h3 k
    cases k
    exacts [h2, h3]
  obtain ⟨a, rfl, hxa, haW⟩ := exists_patch (O := ⟨markedBall r \ sharpSet Web.empty r,
    (isOpen_markedBall r).sdiff (isClosed_sharpSet hr)⟩) hx₀ (e₀ ▸ ⟨hm₀.1.2, hm₀.2⟩) hW
  let c : Bool → Bool := fun k => decide ((entry k (rootPair a.index x₀)).re < 0)
  obtain ⟨κ, hκ⟩ := h.exists_lifts c
  have hsigns : ∀ v, ∀ y ∈ a.dom, roomSigns v a.index y = fun k => Bool.xor (c k) (v k) :=
    fun v y hy => funext fun k => by
      rw [Bool.xor_comm]
      exact opposite_guide_of_re_pos (haW hy k).1 (haW hy k).2 (v k)
  -- the frames times the products of the quaternions at the walls give a frame over the arc
  let Ψ : (Bool → Bool) → (Bool × Bool) × Set E3 → E3 → ℍ[ℝ] := fun v p x => K v * star (Φ v p x)
  let N : Set ThreeSphere := coverPoint r a.index '' a.dom
  have hΨ : ∀ p ∈ L.pieces, ∀ x ∈ p.2, coverPoint r p.1 x ∈ N → ∀ v,
      coverPoint r p.1 x ∈ room r v → Ψ (roomOf r (coverPoint r p.1 x)) p x = Ψ v p x := by
    rintro p hp x hx ⟨y, hy, e⟩ v hv
    refine eq_of_mem_room hr (f := fun v => Ψ v p x) (fun k t s hm => ?_)
      (mem_room_roomOf ((L.isOpen_piece p hp).2 x hx).2) hv
    have hs : s = true := by
      by_contra hs
      have h1 := hm.2.2.1
      rw [if_neg hs, ← e] at h1
      exact h1.not_gt ((hsq y k).2 (haW hy k).1)
    subst hs
    show K _ * star (Φ _ p x) = K _ * star (Φ _ p x)
    rw [hF.eq_mul k t true p hp x hx hm, if_pos rfl, hKm, star_mul, mul_assoc,
      ← mul_assoc (g k), (unit_mul_star (hF.liftsRotation_jump k).1).1, one_mul]
  have hΦ := hF.isSpinFrame
  refine (hL.2 m₀ hm₀).2 N ((flatAtlas hr).isOpen_image _ _ a.isOpen_dom fun y hy =>
    (a.mem_dom y hy).1.1) ⟨x₀, hxa, e₀⟩ (by rintro _ ⟨y, hy, rfl⟩; exact (a.mem_dom y hy).2)
    (patchLift P a) ⟨fun p q x y => star (G a.index y) * κ *
      Ψ (roomOf r (coverPoint r p.1 x)) p x, ?_, ?_, ?_⟩
  · rintro p hp _ rfl x hx y hy e -
    have hxr := (L.isOpen_piece p hp).2 x hx
    have hyr := (a.mem_dom y hy).1
    have hv := mem_room_roomOf (r := r) (m := coverPoint r p.1 x) hxr.2
    have h1 := lifts_mul (lifts_mul (lifts_star
      (liftsRotation_conjTurn (h.norm_eq_one _ y hyr.1))).1 hκ)
        (lifts_mul (hK (roomOf r (coverPoint r p.1 x))) (hF.liftsRotation_star h _ hp hx hv))
    rw [mul_one, h.transition_eq hxr.1 hyr e, rootSigns_eq_xor hr hxr.1 e hv, ← h.turn_mul,
      hsigns _ y hy, ← h.turn_mul]
    simpa only [mul_assoc] using h1
  · rintro p hp p' hp' _ rfl _ rfl x hx x' hx' y hy y' hy' e1 e2 e3 -
    obtain rfl : y' = y := a.injOn_chart hy' hy (e3.symm.trans e2)
    have h1 := (hΦ _).lift_mul p hp p' hp' x hx x' hx' e1
      (mem_room_roomOf (r := r) (m := coverPoint r p.1 x) ((L.isOpen_piece p hp).2 x hx).2)
    have h2 := (unit_mul_star (L.liftsRotation p hp p' hp' x hx x' hx' e1).1).2
    show _ * (K _ * star (Φ _ p' x')) * _ = 1 * (_ * (K _ * star (Φ _ p x)))
    rw [show coverPoint r p'.1 x' = coverPoint r p.1 x from e1.symm, ← h1]
    simp only [one_mul, star_mul, mul_assoc, h2, mul_one]
  · rintro p hp _ rfl U ψ hψ
    refine ContinuousOn.mul (.mul (.star (.comp (h.continuousOn a.index)
      (hψ.2.2.2.1.continuousOn.mono fun y hy => hy.1.1) fun y hy => (a.mem_dom _ hy.2.1).1.1))
        continuousOn_const) ?_
    refine continuousOn_of_finite_cover (K := fun v => {y | coverPoint r p.1 y ∈ room r v})
      (fun y hy => ⟨_, mem_room_roomOf ((L.isOpen_piece p hp).2 y hy.1.2).2⟩)
      (fun v y hy hv => (eventually_notMem_room hr ((L.isOpen_piece p hp).2 y hy.1.2).2
        hv).filter_mono nhdsWithin_le_nhds) fun v => ?_
    refine ContinuousOn.congr (f := Ψ v p) (continuousOn_const.mul
      (((hΦ v).continuousOn p hp).mono fun y hy => ⟨hy.1.1.2, hy.2⟩).star) fun y hy => ?_
    exact hΨ p hp y hy.1.1.2 hy.1.2.2.1 v hy.2

end GaugeAnalysis.EmptyWebValue

end
