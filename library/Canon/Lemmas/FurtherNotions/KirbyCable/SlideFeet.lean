/-
The thin boxes along a component near the feet.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.CrossingOrder
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideZones

/-!
# The thin boxes at the feet

The arcs of a component end in small shells round the feet and in the box of the slide.  Thin boxes
along the arcs meet the balls of the feet only near their ends, where they have the coordinates of
the coupons.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.IsArcs.eventually_endPart`:
  thin boxes meet a closed set only near their ends if this holds for the parallels of the core.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.exists_foot`: the balls of
  the feet.
-/

open Set Function Filter Metric Topology RibbonGraphB FurtherNotions.KirbySlide FurtherNotions.KirbyCable
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyCable

/-- The heights near an end of a box form a compact set. -/
theorem isCompact_endHeights (e : Bool) : IsCompact (endHeights e) := by
  cases e <;> exact isCompact_Icc

/-- The heights near an end of a box are those at a distance of at most `169 / 500` from it. -/
theorem mem_endHeights_iff {e : Bool} {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    z ∈ endHeights e ↔ outward (!e) * (z - level e) ≤ 169 / 500 := by
  cases e
  · simp [endHeights, outward, level, hz.1]
  · simp only [endHeights, outward, level, if_true, Bool.not_true, mem_Icc, hz.2, and_true]
    constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

end FurtherNotions.KirbyCable

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide} {C : S.Crossings}
  {r a b : AttachingMap → Bool → ℝ} {L : Fin (C.count + 1) → ℝ × ℝ × ℝ → ℝ}

/-- The tube along an arc, drawn in space, is continuous at the core. -/
theorem IsArcs.continuousAt (h : C.IsArcs r a b L) (k : Fin (C.count + 1)) {y z : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ => S.drawn (q.1, q.2.1, L k q)) (0, y, z) := by
  have h1 : ContinuousAt S.drawn (0, y, L k (0, y, z)) :=
    contDiffOn_drawn.continuousOn.continuousAt (isOpen_free.mem_nhds (h.mem_free k y hy z hz))
  have h2 : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, L k q) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (h.contDiff k).continuous)
  exact ContinuousAt.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, L k q)) (x := (0, y, z)) h1
    h2.continuousAt

/-- Thin boxes meet a closed set only near their ends if the parallels of the core do. -/
theorem IsArcs.eventually_endPart (h : C.IsArcs r a b L) (k : Fin (C.count + 1)) {F : Set Space}
    (hF : IsClosed F) {c : Bool → CouponSide}
    (hmid : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, S.drawn (0, y, L k (0, y, z)) ∈ F →
      ∃ d, outward (!d) * (z - level d) ≤ 1 / 3 ∧ C.side (k, d) = c d)
    (hend : ∀ d, C.side (k, d) = c d → ∀ q : ℝ × ℝ × ℝ, q.2.2 ∈ endHeights d →
      C.endChart r a b (k, d) q ∈ toCube V.height '' F → outward (!d) * (q.2.2 - level d) ≤ 1 / 3) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ Ψ, C.IsThin L ε Ψ → ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      Ψ k q ∈ toCube V.height '' F → ∃ d, q ∈ endPart d ∧ C.side (k, d) = c d := by
  set K : Set ℝ := Icc 0 1 ∩ ⋂ d, ⋂ (_ : C.side (k, d) = c d),
    {z | 169 / 500 ≤ outward (!d) * (z - level d)} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right <| isClosed_iInter fun d =>
    isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  have h1 : ∀ᶠ q in 𝓝ˢ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ K), S.drawn (q.1, q.2.1, L k q) ∉ F := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨t, y, z⟩ ⟨ht, hy, hz⟩
    obtain rfl : t = 0 := ht
    refine (h.continuousAt k hy hz.1).eventually (hF.isOpen_compl.mem_nhds fun hF' => ?_)
    obtain ⟨d, hd, hs⟩ := hmid y hy z hz.1 hF'
    have : 169 / 500 ≤ outward (!d) * (z - level d) := mem_iInter₂.1 hz.2 d hs
    linarith
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ d, ∀ x ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ endHeights d,
      toCube V.height (S.drawn (ε * (x - 1 / 2), w.1, L k (ε * (x - 1 / 2), w))) =
        C.endChart r a b (k, d) (ε * (x - 1 / 2), w) :=
    eventually_all.2 fun d =>
      eventually_thin (isCompact_Icc.prod (isCompact_endHeights d)) (h.eq_end (k, d))
  filter_upwards [eventually_thin (isCompact_Icc.prod hKc) h1, h2] with ε h3 h4 Ψ hΨ q hq hF'
  rw [(hΨ.eq k q hq).self_of_nhds] at hF'
  have hy : q.2.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.2.1, hq.2.2.1⟩
  have hz : q.2.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.2.2, hq.2.2.2⟩
  by_cases hzK : q.2.2 ∈ K
  · exact absurd (V.injective_toCube.mem_set_image.1 hF') (h3 q.1 ⟨hq.1.1, hq.2.1⟩ q.2 ⟨hy, hzK⟩)
  · obtain ⟨d, hs, hd⟩ : ∃ d, C.side (k, d) = c d ∧
        ¬169 / 500 ≤ outward (!d) * (q.2.2 - level d) := by
      by_contra! h5
      exact hzK ⟨hz, mem_iInter₂.2 h5⟩
    have hzd := (mem_endHeights_iff hz).2 (not_le.1 hd).le
    refine ⟨d, ⟨hq, hend d hs (ε * (q.1 - 1 / 2), q.2) hzd ?_⟩, hs⟩
    rw [← h4 d q.1 ⟨hq.1.1, hq.2.1⟩ q.2 ⟨hy, hzd⟩]
    exact hF'

/-- The coordinates near the end of an arc at a foot. -/
theorem exists_endChart_eq (hr : ∀ φ ∈ V.region.feet, ∀ e, IsUprightFoot φ e (r φ e))
    {x : Fin (C.count + 1) × Bool} {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {e : Bool}
    (hx : C.side x = .inl (φ, e)) {q : ℝ × ℝ × ℝ}
    (h2 : boxRadius (a φ e) (b φ e) (1 / 6 + 5 / 2 * (outward (!x.2) * (q.2.2 - level x.2))) ≤ 2) :
    ∃ v, ‖v‖ = boxRadius (a φ e) (b φ e)
        (1 / 6 + 5 / 2 * (outward (!x.2) * (q.2.2 - level x.2))) ∧
      C.endChart r a b x q = toCube V.height (φ e v) := by
  set w := shellBox (V.legSide φ) (a φ e) (b φ e) (endMap x.2 (V.legSide φ) (C.endPlace x)
    (C.endWidth x) (depthScale (C.side x)) (q.1 + 1 / 2, q.2.1, q.2.2)) with hw
  have hn : ‖w‖ = boxRadius (a φ e) (b φ e)
      (1 / 6 + 5 / 2 * (outward (!x.2) * (q.2.2 - level x.2))) := by
    rw [hw, norm_shellBox]
    cases V.legSide φ
    · rw [if_neg (by simp), boxRadius_comm]
      congr 1
      simp [endMap, outward, level]
    · rw [if_pos rfl]
      congr 1
      simp [endMap, outward, level]
  refine ⟨mirror e w, (norm_mirror e w).trans hn, ?_⟩
  rw [(hr φ hφ e).2 _ (mem_closedBall_zero_iff.2 ((norm_mirror e w).trans_le (hn.trans_le h2))),
    mirror_mirror, endChart]
  nth_rw 1 [hx]
  nth_rw 1 [hx]
  rfl

/-- The radii in the coordinates near the ends are at most `2`. -/
theorem exists_boxRadius_le (S : V.StraightSlide) : ∃ δ > 0, ∀ a b, S.IsNear δ a b →
    ∀ φ ∈ V.region.feet, ∀ e, ∀ z ≤ 2, boxRadius (a φ e) (b φ e) z ≤ 2 := by
  let ρ : Bool → ℝ := cutRadius (fun _ => S.radius) (standardFoot 0 0)
  have h0 : ∀ e, ρ e ∈ Ioo (1 / 2 : ℝ) 2 := cutRadius_mem S.radius_mem
  obtain ⟨δ, hδ, h⟩ : ∃ δ > (0 : ℝ), ∀ e, (ρ e + δ) ^ 2 < 2 * ρ e := by
    refine (eventually_all.2 fun e => ?_ : ∀ᶠ δ in 𝓝 (0 : ℝ), _).exists_gt
    have h1 : Continuous fun δ : ℝ => (ρ e + δ) ^ 2 := by fun_prop
    refine h1.continuousAt.eventually_lt continuousAt_const ?_
    nlinarith [(h0 e).1, (h0 e).2]
  refine ⟨δ, hδ, fun a b hab φ hφ e z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ : ρ e < a φ e ∧ a φ e < b φ e ∧ b φ e < ρ e + δ := hab φ hφ e
  have ha : 0 < a φ e := by linarith [(h0 e).1]
  have hb : boxRadius (a φ e) (b φ e) 2 = b φ e ^ 2 / a φ e := by
    rw [boxRadius, add_comm, show (1 - 2 : ℝ) * Real.log (a φ e) = -Real.log (a φ e) by ring,
      ← sub_eq_add_neg, Real.exp_sub, Real.exp_log ha, two_mul, Real.exp_add,
      Real.exp_log (ha.trans h2), sq]
  refine ((strictMono_boxRadius ha h2).monotone hz).trans ?_
  rw [hb, div_le_iff₀ ha]
  nlinarith [h e, pow_le_pow_left₀ (ha.trans h2).le h3.le 2]

/-- The thin boxes meet the balls of the feet only near their ends. -/
theorem exists_foot (C : S.Crossings) (hr : ∀ φ ∈ V.region.feet, ∀ e, IsUprightFoot φ e (r φ e)) :
    ∃ δ > 0, ∀ a b, S.IsNear δ a b → ∀ L, C.IsArcs r a b L → ∀ᶠ ε in 𝓝[>] 0, ∀ Ψ,
      C.IsThin L ε Ψ → ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ φ ∈ V.region.feet, ∀ e v, ‖v‖ ≤ b φ e →
        toCube V.height (φ e v) = Ψ k q → ∃ d, q ∈ endPart d ∧ C.side (k, d) = .inl (φ, e) := by
  obtain ⟨δ₁, hδ₁, hball⟩ := C.exists_zone
  obtain ⟨δ₂, hδ₂, hrad⟩ := exists_boxRadius_le S
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a b hab L hL => ?_⟩
  have hab1 : ∀ φ ∈ V.region.feet, ∀ e, b φ e < cutRadius (fun _ => S.radius) φ e + δ₁ :=
    fun φ hφ e => (hab φ hφ e).2.2.trans_le (by gcongr; exact min_le_left _ _)
  have hrad := hrad a b fun φ hφ e => ⟨(hab φ hφ e).1, (hab φ hφ e).2.1,
    (hab φ hφ e).2.2.trans_le (by gcongr; exact min_le_right _ _)⟩
  suffices h : ∀ᶠ ε in 𝓝[>] 0, ∀ k, ∀ φ ∈ V.region.feet, ∀ e, ∀ Ψ, C.IsThin L ε Ψ →
      ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ψ k q ∈ toCube V.height '' (φ e '' closedBall 0 (b φ e)) →
        ∃ d, q ∈ endPart d ∧ C.side (k, d) = .inl (φ, e) by
    filter_upwards [h] with ε h Ψ hΨ k q hq φ hφ e v hv hvq
    exact h k φ hφ e Ψ hΨ q hq ⟨_, ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩, hvq⟩
  refine eventually_all.2 fun k => (eventually_all_finite V.region.isFeet.finite).2 fun φ hφ =>
    eventually_all.2 fun e => ?_
  obtain ⟨hρa, hlt, -⟩ := hab φ hφ e
  have ha : 0 < a φ e := by
    linarith [(cutRadius_mem (c := fun _ => S.radius) (φ := φ) S.radius_mem e).1]
  refine hL.eventually_endPart k (c := fun _ => .inl (φ, e))
    ((isCompact_closedBall 0 _).image (V.region.isFeet.contDiff φ hφ e).continuous).isClosed ?_ ?_
  · have hball' : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ b φ e →
        φ e v = S.drawn (0, y, L k (0, y, z)) → cutRadius (fun _ => S.radius) φ e < ‖v‖ ∧
          ∃ i, L k (0, y, z) ∈ Ioo (C.lower i) (C.upper i) ∧ C.handle i = φ ∧
            ‖v‖ = if e = C.foot i then C.dist i (0, y, L k (0, y, z))
              else (C.dist i (0, y, L k (0, y, z)))⁻¹ := fun y hy z hz v hv hvz => by
      have hfree := hL.mem_free k y hy z hz
      have hv0 := (OneHandlebody.mem_cut.1 (drawn_mem hfree)).2 φ hφ e v hvz
      exact ⟨hv0, hball y hy _ (Ioo_subset_Icc_self hfree.2.2.1) φ hφ e v
        ⟨hv0.le, hv.trans_lt (hab1 φ hφ e)⟩ (hvz ▸ drawn_mem_trace hfree)⟩
    have key : ∀ d, C.side (k, d) = .inl (φ, e) → ∀ y ∈ Icc (0 : ℝ) 1, ∀ z,
        z = level d + outward (!d) * (1 / 3) → ∃ i,
          L k (0, y, z) ∈ Ioo (C.lower i) (C.upper i) ∧ b φ e = if e = C.foot i
            then C.dist i (0, y, L k (0, y, z)) else (C.dist i (0, y, L k (0, y, z)))⁻¹ := by
      intro d hs y hy z hz
      have hz1 : z ∈ endHeights d := by
        subst hz
        cases d <;> norm_num [endHeights, outward, level]
      have hz2 : z ∈ Icc (0 : ℝ) 1 := by
        subst hz
        cases d <;> norm_num [outward, level]
      have h1 : 1 / 6 + 5 / 2 * (outward (!d) * (z - level d)) = 1 := by
        subst hz
        linear_combination 5 / 6 * outward_mul_self (!d)
      obtain ⟨v, hv, he⟩ := exists_endChart_eq (a := a) (b := b) hr hφ hs (q := (0, y, z))
        (hrad φ hφ e _ (h1.trans_le one_le_two))
      have hv : ‖v‖ = b φ e := by
        rw [hv, h1, boxRadius_one _ (ha.trans hlt)]
      obtain ⟨-, i, hi, -, hn⟩ := hball' y hy z hz2 v hv.le (V.injective_toCube
        (he.symm.trans ((hL.eq_end (k, d)).self_of_nhdsSet (0, y, z) ⟨rfl, hy, hz1⟩).symm))
      exact ⟨i, hi, hv.symm.trans hn⟩
    rintro y hy z hz ⟨v, hv, hvz⟩
    rw [mem_closedBall_zero_iff] at hv
    obtain ⟨hv0, i, hi, rfl, hn⟩ := hball' y hy z hz v hv hvz
    obtain ⟨hc, hc'⟩ := C.crossing_mem i hy
    have hmono := C.strictMonoOn_dist i hy
    have hz3 : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hz3' : (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    by_cases he : e = C.foot i
    · subst he
      rw [if_pos rfl] at hn
      obtain rfl := hL.eq_succ hy hz hi.2 ((hmono.lt_iff_lt (Ioo_subset_Icc_self hc)
        (Ioo_subset_Icc_self hi)).1 (by rw [hc', ← hn]; exact hv0))
      refine ⟨false, ?_, by simp [side]⟩
      by_contra! h3
      have h3 : 1 / 3 < z := by simpa [outward, level] using h3
      obtain ⟨j, hj, hbj⟩ := key false (by simp [side]) y hy (1 / 3) (by norm_num [outward, level])
      have h4 := hL.mem_range (i.succ, false) y hy (1 / 3) (by norm_num [endHeights])
      simp only [range, Fin.cases_succ] at h4
      obtain rfl := C.eq_of_mem_Ioo hj ⟨hc.1.trans h4.1, h4.2⟩
      rw [if_pos rfl] at hbj
      have h5 := hmono (Ioo_subset_Icc_self hj) (Ioo_subset_Icc_self hi)
        (hL.strictMonoOn _ hy hz3 hz h3)
      simp only at h5
      linarith
    · obtain rfl : e = !C.foot i := Bool.eq_not_of_ne he
      rw [if_neg he] at hn
      rw [cutRadius_not, ← hc', hn] at hv0
      have h0 : ∀ x ∈ Ioo (C.lower i) (C.upper i), 0 < C.dist i (0, y, x) := fun x hx => by
        linarith [((C.isCrossing i).mem_trace.self_of_nhdsSet (0, y, x)
          ⟨rfl, hy, Ioo_subset_Icc_self hx⟩).2.1.1]
      obtain rfl := hL.eq_castSucc hy hz hi.1 ((hmono.lt_iff_lt (Ioo_subset_Icc_self hi)
        (Ioo_subset_Icc_self hc)).1 ((inv_lt_inv₀ (h0 _ hc) (h0 _ hi)).1 hv0))
      refine ⟨true, ?_, by simp [side]⟩
      by_contra! h3
      have h3 : z < 2 / 3 := by
        norm_num [outward, level] at h3
        linarith
      obtain ⟨j, hj, hbj⟩ := key true (by simp [side]) y hy (2 / 3) (by norm_num [outward, level])
      have h4 := hL.mem_range (i.castSucc, true) y hy (2 / 3) (by norm_num [endHeights])
      simp only [range, Fin.lastCases_castSucc] at h4
      obtain rfl := C.eq_of_mem_Ioo hj ⟨h4.1, h4.2.trans hc.2⟩
      rw [if_neg he] at hbj
      have h5 := (inv_lt_inv₀ (h0 _ hj) (h0 _ hi)).2 (hmono (Ioo_subset_Icc_self hi)
        (Ioo_subset_Icc_self hj) (hL.strictMonoOn _ hy hz hz3' h3))
      linarith
  · rintro d hs q hq ⟨_, ⟨w, hw, rfl⟩, hwq⟩
    have h1 : outward (!d) * (q.2.2 - level d) ≤ 169 / 500 := by
      cases d <;> simp [endHeights] at hq <;> norm_num [outward, level] <;> linarith [hq.1, hq.2]
    obtain ⟨v, hv, he⟩ := exists_endChart_eq (a := a) (b := b) hr hφ hs (q := q)
      (hrad φ hφ e _ (by dsimp only; linarith))
    have hv2 : ‖v‖ ≤ 2 := hv.trans_le (hrad φ hφ e _ (by dsimp only; linarith))
    have hb2 : b φ e ≤ 2 := by
      rw [← boxRadius_one (a φ e) (ha.trans hlt)]
      exact hrad φ hφ e 1 one_le_two
    obtain ⟨-, -, rfl⟩ := V.region.isFeet.injective φ hφ φ hφ e e w
      (closedBall_subset_closedBall hb2 hw) v (mem_closedBall_zero_iff.2 hv2)
      (V.injective_toCube (hwq.trans he))
    rw [mem_closedBall_zero_iff, hv] at hw
    have h2 := (strictMono_boxRadius ha hlt).le_iff_le.1
      (hw.trans_eq (boxRadius_one (a φ e) (ha.trans hlt)).symm)
    dsimp only at h2
    linarith

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings

end
