/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PictureReplace
import Canon.Lemmas.FurtherTheorems.SLnInjective.StarReversal
import Canon.Lemmas.SLnSkein.ReversedCap
import Canon.Lemmas.SLnSkein.TurnWebs
import Canon.Lemmas.Skein.SLnCut.FanTangle

/-!
# The standard pictures at a wall may be replaced by one another

A trivial arc at a wall may take the place of the empty picture, and an arc that turns back in front
of the wall the place of two strands that end on it.

## Main definitions

* `FurtherTheorems.SLnInjective.wallCore`: the part of the half-ball in which the pictures differ.

## Main results

* `FurtherTheorems.SLnInjective.isWallPicture_capAtWall`,
  `FurtherTheorems.SLnInjective.isWallPicture_capNearWall`: the two arcs.
-/

open Set Filter Skein Skein.WebPicture Real
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ}

/-- The part of the standard half-ball in which the standard pictures at a wall differ. -/
def wallCore : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | (∀ l, |p.1.1 l| ≤ 5 / 2) ∧ |p.2| ≤ 5 / 2}

/-- The core is in the open half-ball. -/
theorem wallCore_subset : wallCore ⊆ openHalfBall := fun _ hp =>
  ⟨fun l => (hp.1 l).trans_lt (by norm_num), hp.2.trans_lt (by norm_num)⟩

/-- The core in coordinates. -/
theorem mem_wallCore_iff {x y z : ℝ} (hx : 0 ≤ x) :
    ((halfPoint x y, z) : EuclideanHalfSpace 2 × ℝ) ∈ wallCore ↔
      x ≤ 5 / 2 ∧ |y| ≤ 5 / 2 ∧ |z| ≤ 5 / 2 := by
  show (∀ l, |(halfPoint x y).1 l| ≤ 5 / 2) ∧ |z| ≤ 5 / 2 ↔ _
  rw [WebPicture.coe_halfPoint hx, Fin.forall_fin_two, and_assoc]
  simp [abs_of_nonneg hx]

/-- The core is compact. -/
theorem isCompact_wallCore : IsCompact wallCore := by
  have h1 : Continuous fun q : ℝ × ℝ × ℝ => ((halfPoint q.1 q.2.1, q.2.2) :
      EuclideanHalfSpace 2 × ℝ) := by
    refine ((𝓡∂ 2).continuous_symm.comp ?_).prodMk (by fun_prop)
    fun_prop
  have h2 : wallCore = (fun q : ℝ × ℝ × ℝ => ((halfPoint q.1 q.2.1, q.2.2) :
      EuclideanHalfSpace 2 × ℝ)) '' (Icc 0 (5 / 2) ×ˢ Icc (-(5 / 2)) (5 / 2) ×ˢ
        Icc (-(5 / 2)) (5 / 2)) := by
    ext ⟨p, z⟩
    constructor
    · intro hp
      have h3 : halfPoint (p.1 0) (p.1 1) = p := Subtype.ext (by
        rw [WebPicture.coe_halfPoint p.2]
        ext l
        fin_cases l <;> rfl)
      rw [← h3, mem_wallCore_iff p.2, abs_le, abs_le] at hp
      exact ⟨(p.1 0, p.1 1, z), ⟨⟨p.2, hp.1⟩, hp.2.1, hp.2.2⟩, Prod.ext h3 rfl⟩
    · rintro ⟨⟨x, y, z⟩, ⟨hx, hy, hz⟩, h⟩
      rw [← h]
      exact (mem_wallCore_iff hx.1).2 ⟨hx.2, abs_le.2 hy, abs_le.2 hz⟩
  rw [h2]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image h1

/-- The half-ball is closed. -/
theorem isClosed_standardHalfBall : IsClosed standardHalfBall := by
  have h1 : ∀ l, Continuous fun p : EuclideanHalfSpace 2 × ℝ => |p.1.1 l| := fun l =>
    continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp
      (continuous_subtype_val.comp continuous_fst))
  have h2 : standardHalfBall = (⋂ l, {p : EuclideanHalfSpace 2 × ℝ | |p.1.1 l| ≤ 3}) ∩
      Prod.snd ⁻¹' Icc (-3) 3 := by
    ext p
    simp
  rw [h2]
  exact (isClosed_iInter fun l => isClosed_le (h1 l) continuous_const).inter
    (isClosed_Icc.preimage continuous_snd)

variable {A A' : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
  {V V' : Set (EuclideanHalfSpace 2 × ℝ)} {T T' : Fin n → Set (EuclideanHalfSpace 2 × ℝ)}

/-- The picture that a web shows in the half-ball, with the same sides as another picture. -/
theorem isWallPicture_of_web (U : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)
    (hf : U.frames ∩ pairsOver standardHalfBall = A' ∩ pairsOver standardHalfBall)
    (hv : ∀ q ∈ standardHalfBall, (q ∈ U.vertices ↔ q ∈ V'))
    (hs : ∀ k, ∀ q ∈ standardHalfBall, (q ∈ U.states k ↔ q ∈ T' k))
    (frames : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ),
      x.1 ∈ standardHalfBall → x.1 ∉ wallCore → (x ∈ A' ↔ x ∈ A))
    (vertices : ∀ q ∈ standardHalfBall, q ∉ wallCore → (q ∈ V' ↔ q ∈ V))
    (states : ∀ k, ∀ q ∈ standardHalfBall, q ∉ wallCore → (q ∈ T' k ↔ q ∈ T k)) :
    IsWallPicture wallCore A V T A' V' T' := by
  have : T2Space (EuclideanHalfSpace 2) := inferInstanceAs (T2Space (Subtype _))
  have hsub := wallCore_subset.trans openHalfBall_subset
  have h1 : ∀ p ∈ standardHalfBall, (p ∈ Sigma.fst '' A' ↔ p ∈ U.carrier) := fun p hp =>
    ⟨fun ⟨x, hx, hxp⟩ => ⟨x, (hf.superset ⟨hx, show x.1 ∈ standardHalfBall from hxp ▸ hp⟩).1, hxp⟩,
      fun ⟨x, hx, hxp⟩ => ⟨x, (hf.subset ⟨hx, show x.1 ∈ standardHalfBall from hxp ▸ hp⟩).1, hxp⟩⟩
  refine ⟨isCompact_wallCore, wallCore_subset, frames, vertices, states, ?_, fun p hp hA => ?_,
    ⟨?_, fun p hp => (h1 p (hsub hp.2)).2 ?_⟩, fun k => ⟨?_, fun p hp => (h1 p (hsub hp.2)).2 ?_⟩⟩
  · have h2 : Sigma.fst '' A' ∩ standardHalfBall = U.carrier ∩ standardHalfBall :=
      ext fun p => and_congr_left fun hp => h1 p hp
    rw [h2]
    exact (isCompact_carrier U).inter_right isClosed_standardHalfBall
  · have hp' := hsub hp
    refine (isWebAt_framedWeb U ((h1 p hp').1 hA)).congr ?_ (hv p hp') fun k => hs k p hp'
    exact AgreeNear.of_inter_eq (mem_of_superset (isOpen_openHalfBall.mem_nhds (wallCore_subset hp))
      openHalfBall_subset) hf
  · exact U.finite_vertices.subset fun p hp => (hv p (hsub hp.2)).2 hp.1
  · exact U.vertices_subset_carrier ((hv p (hsub hp.2)).2 hp.1)
  · exact (U.finite_states k).subset fun p hp => (hs k p (hsub hp.2)).2 hp.1
  · exact U.states_subset_carrier k ((hs k p (hsub hp.2)).2 hp.1)

/-- The pictures with the directions reversed may replace one another, too. -/
theorem IsWallPicture.reversed {K : Set (EuclideanHalfSpace 2 × ℝ)}
    (h : IsWallPicture K A V T A' V' T') :
    IsWallPicture K (reverseDirection A) V T (reverseDirection A') V' T' := by
  have h1 : Sigma.fst '' reverseDirection A' = Sigma.fst '' A' := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← reverseDirection_reverseDirection A'] at hx
      exact ⟨_, hx, rfl⟩
  exact ⟨h.isCompact, h.subset, fun x => h.frames ⟨x.1, -x.2.1, x.2.2⟩, h.vertices, h.states,
    h1 ▸ h.points, fun p hp hA => (h.isWebAt p hp (h1 ▸ hA)).reversed, h1 ▸ h.finite_vertices,
    h1 ▸ h.finite_states⟩

/-- The ends of the standard pictures are in the core. -/
theorem wallPoint_mem_wallCore {m : ℕ} (i : Fin m) : wallPoint (strandPos m i) ∈ wallCore := by
  have h1 : |strandPos m i| ≤ 5 / 2 := (abs_strandPos_lt_one i).le.trans (by norm_num)
  exact (mem_wallCore_iff le_rfl).2 ⟨by norm_num, h1, h1⟩

/-- **A trivial arc at a wall may take the place of the empty picture.** -/
theorem isWallPicture_capAtWall (b : Bool) (s : Fin 2 → Fin n) :
    IsWallPicture wallCore ∅ ∅ (fun _ => ∅) (capAtWall b) ∅ (wallStates s) := by
  have h1 : IsWallPicture wallCore ∅ ∅ (fun _ => ∅) (capAtWall true) ∅ (wallStates s) := by
    have h2 : s = ![s 0, s 1] := by
      ext i
      fin_cases i <;> rfl
    refine isWallPicture_of_web (capWeb (s 0) (s 1)) (by rw [frames_capWeb]) (fun q _ => by
      rw [vertices_capWeb]) (fun k q _ => by rw [states_capWeb, ← h2])
      (fun x _ hx => iff_of_false (fun h3 => hx ?_) id) (fun _ _ _ => Iff.rfl)
      fun k q _ hq => iff_of_false (fun h3 => hq ?_) id
    · obtain ⟨t, ht, a, b, c, -, -, rfl⟩ := h3
      refine (mem_wallCore_iff ?_).2 ⟨?_, ?_, ?_⟩
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1, ht.2]
      · exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · obtain ⟨i, -, rfl⟩ := h3
      exact wallPoint_mem_wallCore i
  cases b
  · exact h1.reversed
  · exact h1

/-- A point of the arc that turns back is in the core if its time is at most `3/2`. -/
theorem turn_mem_wallCore {t : ℝ} (ht : |t| ≤ 3 / 2) :
    ((halfPoint (turnX t) (turnY t), turnZ t) : EuclideanHalfSpace 2 × ℝ) ∈ wallCore := by
  obtain ⟨hy, hz, hx⟩ := turn_middle (ht.trans (by norm_num))
  have h1 := smoothTransition.nonneg ((t + 1) / 2)
  have h2 := smoothTransition.le_one ((t + 1) / 2)
  obtain ⟨h3, h4⟩ := abs_le.1 ht
  refine (mem_wallCore_iff ?_).2 ⟨?_, ?_, ?_⟩
  · rw [hx]
    linarith [turn_mul_nonneg t]
  · rw [hx]
    rcases le_total 0 t with h | h <;> nlinarith
  · rw [hy, abs_le]
    constructor <;> linarith
  · rw [hz]
    norm_num

/-- A point of a leg is in the core if its time is at most `3/2`. -/
theorem leg_mem_wallCore {t : ℝ} (ht : t ∈ Icc (-1) (3 / 2)) (ε : ℝ) (hε : |ε| = 1) :
    ((halfPoint (legX t) (ε * legY t), ε * legZ t) : EuclideanHalfSpace 2 × ℝ) ∈ wallCore := by
  have h1 : bend t = 0 := bend_eq_zero (by linarith [ht.2])
  have h2 : legX t = 1 + t := by
    rw [legX, closing_eq_one (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩), mul_one]
  have h3 := smoothTransition.nonneg (3 / 2 - t)
  have h4 := smoothTransition.le_one (3 / 2 - t)
  rw [mem_wallCore_iff (by rw [h2]; linarith [ht.1]), abs_mul, abs_mul, hε, one_mul, one_mul, h2,
    legY, legZ, h1, abs_le, abs_le]
  refine ⟨by linarith [ht.2], ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Outside the core the arc that turns back and the two legs are the same. -/
theorem mem_turnWeb_iff (k : Fin n) (s : Fin 2 → Fin n)
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} (hx : x.1 ∉ wallCore) :
    x ∈ (turnWeb k).frames ↔ x ∈ (legsWeb k s).frames := by
  have h1 : ∀ t : ℝ, 3 / 2 < t → ∀ a b c,
      arcPair turnX turnY turnZ t a b c = arcPair legX legY legZ t a b c := fun t ht a b c => by
    have hn := eventually_gt_nhds ht
    exact arcPair_congr (hn.mono fun v hv => (turn_eq_leg (by linarith)).1)
      (hn.mono fun v hv => (turn_eq_leg (by linarith)).2.1)
      (hn.mono fun v hv => (turn_eq_leg (by linarith)).2.2.1 hv.le) a b c
  have h2 : ∀ t : ℝ, t < -(3 / 2) → ∀ a b c, arcPair turnX turnY turnZ t a b c =
      arcPair (fun v => legX (-v)) (fun v => -legY (-v)) (fun v => -legZ (-v)) t a b c :=
    fun t ht a b c => by
    have hn := eventually_lt_nhds ht
    refine arcPair_congr (hn.mono fun v hv => ?_) (hn.mono fun v hv => ?_)
      (hn.mono fun v hv => ?_) a b c
    · simpa using (turn_eq_leg (t := -v) (by linarith)).2.2.2.1
    · simpa using (turn_eq_leg (t := -v) (by linarith)).2.2.2.2.1
    · simpa using (turn_eq_leg (t := -v) (by linarith)).2.2.2.2.2 (by linarith)
  rw [frames_turnWeb, frames_legsWeb]
  constructor
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    rcases lt_abs.1 (not_le.1 fun h => hx (turn_mem_wallCore h)) with h | h
    · exact ⟨1, t, ⟨show (-1 : ℝ) ≤ t by linarith, ht.2⟩, a, b, c, ha, hb, h1 t h a b c⟩
    · exact ⟨0, t, ⟨ht.1, show t ≤ 1 by linarith⟩, a, b, c, ha, hb, h2 t (by linarith) a b c⟩
  · rintro ⟨i, t, ht, a, b, c, ha, hb, rfl⟩
    fin_cases i
    · have ht' : t ∈ Icc (-5 : ℝ) 1 := ht
      have h : 3 / 2 < -t := not_le.1 fun h => hx (by
        have := leg_mem_wallCore (t := -t) ⟨by linarith [ht'.2], h⟩ (-1) (by simp)
        rwa [neg_one_mul, neg_one_mul] at this)
      exact ⟨t, ⟨ht'.1, by linarith⟩, a, b, c, ha, hb, (h2 t (by linarith) a b c).symm⟩
    · have ht' : t ∈ Icc (-1 : ℝ) 5 := ht
      have h : 3 / 2 < t := not_le.1 fun h => hx (by
        have := leg_mem_wallCore ⟨ht'.1, h⟩ 1 (by simp)
        rwa [one_mul, one_mul] at this)
      exact ⟨t, ⟨by linarith, ht'.2⟩, a, b, c, ha, hb, (h1 t h a b c).symm⟩

/-- **An arc that turns back in front of a wall may take the place of two strands ending there.** -/
theorem isWallPicture_capNearWall (b : Bool) (s : Fin 2 → Fin n) :
    IsWallPicture wallCore (twoAtWall (!b) b) ∅ (wallStates s) (capNearWall b) ∅ fun _ => ∅ := by
  have h1 : IsWallPicture wallCore (twoAtWall false true) ∅ (wallStates s) (capNearWall true) ∅
      fun _ => ∅ := by
    have h2 := fun k => states_turn_legs (s 0) s k
    refine isWallPicture_of_web (turnWeb (s 0)) (frames_inter_turn _) (fun q _ => by
      rw [(h2 (s 0)).1]) (fun k q hq => iff_of_false (fun h3 => ?_) id) (fun x hx hx' => ?_)
      (fun _ _ _ => Iff.rfl) fun k q _ hq => iff_of_false id fun h3 => hq ?_
    · rw [← (h2 k).2.2.1] at h3
      exact h3.2 hq
    · have h4 := Set.ext_iff.1 (frames_inter_turn (s 0)) x
      have h5 := Set.ext_iff.1 (frames_inter_legs (s 0) s) x
      simp only [mem_inter_iff, show x ∈ pairsOver standardHalfBall from hx, and_true] at h4 h5
      rw [← h4, ← h5]
      exact mem_turnWeb_iff (s 0) s hx'
    · obtain ⟨i, -, rfl⟩ := h3
      exact wallPoint_mem_wallCore i
  cases b
  · have h2 : reverseDirection (twoAtWall false true) = twoAtWall true false :=
      congrArg (· ∪ reverseDirection (wallStrand (1 / 2) (1 / 2) (1 / 2)))
        (reverseDirection_reverseDirection (wallStrand (-1 / 2) (-1 / 2) (-1 / 2)))
    exact h2 ▸ h1.reversed
  · exact h1

end FurtherTheorems.SLnInjective
