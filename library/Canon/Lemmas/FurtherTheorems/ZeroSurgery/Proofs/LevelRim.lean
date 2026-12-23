/-
The rim of the moved level sheet of a tight pair.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelMove

/-!
# The rim of the moved level sheet

The moved level sheet of a tight pair is off the bands minus one, and its rim runs in them as copies
of the sutures, one for each level.

## Main results

* `FurtherTheorems.ZeroSurgery.isStraight_const`
* `FurtherTheorems.ZeroSurgery.IsTightPair.isBanded`
* `FurtherTheorems.ZeroSurgery.IsTightPair.isShifted`
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- The exponential of a whole number of turns. -/
private theorem levelMap_intCast {N : Type} {W : N → ℝ} {x : N} {m : ℤ} (h : W x = m) :
    levelMap W x = -1 := by
  rw [levelMap, h, Circle.exp_two_pi_mul_int, Circle.coe_one]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N} {k l : ℕ} {ζ η : ℝ} {φ₀ ψ₀ φ ψ : N → ℂ}
  {U u v : N → ℝ} {V : Set N} {Φ : ℝ → N → ℂ}

/-- For a constant map every band of width at most one is straight. -/
theorem isStraight_const [IsManifold (𝓡 3) ∞ N] [T2Space N] (P : Piece N) (c : ℂ)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) : P.IsStraight (fun _ => c) δ := by
  obtain ⟨Φ, V, h0, hadd, hΦ, -, hBV, hlin⟩ := P.exists_bandFlow
  have key : ∀ x ∈ P.edge, |P.sign x| ≤ 1 → ∀ t ∈ Icc (-1 - P.sign x) (1 - P.sign x),
      P.height (Φ t x) = 0 ∧ P.sign (Φ t x) = P.sign x + t := fun x hx hs t ht => by
    obtain ⟨hs₁, hs₂⟩ := abs_le.1 hs
    obtain ⟨h1, h2⟩ := hlin x _ _ ⟨by linarith, by linarith⟩ (fun s hs ⟨he₁, he₂⟩ => hBV
      ⟨he₁.trans hx, abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩) t ht
    exact ⟨h1.trans hx, h2⟩
  have hsut : ∀ x ∈ P.sutures, ∀ t ∈ Icc (-δ) δ, P.height (Φ t x) = 0 ∧ P.sign (Φ t x) = t :=
    fun x hx t ht => by
      have hs : P.sign x = 0 := hx.2
      have := key x hx.1 (by simp [hs]) t ⟨by linarith [ht.1, hδ.2], by linarith [ht.2, hδ.2]⟩
      rwa [hs, zero_add] at this
  refine ⟨hδ.1, hδ.2, univ, fun p => Φ p.2 p.1, isOpen_univ, subset_univ _,
    (hΦ.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffOn, ⟨?_, ?_, ?_⟩,
    fun x hx t ht => ⟨(hsut x hx t ht).2, rfl⟩⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨e1, e2⟩ := hsut x hx t ht
    exact ⟨e1, by rw [e2]; exact abs_le.2 ht⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨x', t'⟩ ⟨hx', ht'⟩ (he : Φ t x = Φ t' x')
    obtain rfl : t = t' := by rw [← (hsut x hx t ht).2, he, (hsut x' hx' t' ht').2]
    have := congrArg (Φ (-t)) he
    rw [← hadd, ← hadd, neg_add_cancel, h0, h0] at this
    rw [this]
  · rintro y ⟨h1, h2⟩
    obtain ⟨e1, e2⟩ := key y h1 (h2.trans hδ.2) (-P.sign y) ⟨by linarith, by linarith⟩
    refine ⟨(Φ (-P.sign y) y, P.sign y), ⟨⟨e1, by rw [e2, add_neg_cancel]⟩, abs_le.1 h2⟩, ?_⟩
    show Φ (P.sign y) (Φ (-P.sign y) y) = y
    rw [← hadd, add_neg_cancel, h0]

/-- The clipped lift off the climb. -/
private theorem IsTightPair.clip_eq (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) {c t : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) :
    (t ≤ -(δ / 4) → levelClip (k + l) (edgeLift δ ζ η k l c t) = 0) ∧
      (δ / 4 ≤ t → levelClip (k + l) (edgeLift δ ζ η k l c t) = (k + l : ℕ)) := by
  have hδ := h.isCountPair.left.isBanded.pos
  refine ⟨fun ht => levelClip_of_nonpos _ ?_, fun ht => levelClip_of_le ?_⟩
  · linarith [edgeLift_le_neg hδ h.turn_mem.1.le k l hc ht (η := η), h.shift_mem.2]
  · push_cast
    linarith [add_le_edgeLift hδ h.turn_mem.1.le k l hc ht (η := η), h.shift_mem.1]

/-- The clipped lift on the sides away from the climb. -/
private theorem IsTightPair.clip_eq_side (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) {t : ℝ} :
    (t ≤ 0 → levelClip (k + l) (edgeLift δ ζ η k l 0 t) = 0) ∧
      (0 ≤ t → levelClip (k + l) (edgeLift δ ζ η k l 1 t) = (k + l : ℕ)) := by
  have hδ := h.isCountPair.left.isBanded.pos
  refine ⟨fun ht => levelClip_of_nonpos _ ?_, fun ht => levelClip_of_le ?_⟩
  · exact edgeLift_nonpos hδ h.turn_mem.1.le h.shift_mem.2.le k l (.inl rfl) (by simpa)
  · push_cast
    exact le_edgeLift hδ h.turn_mem.1.le h.shift_mem.1.le k l (.inr rfl) (by simpa)

/-- On the edge the lift of the moved level sheet is the clipped climb. -/
theorem IsTightPair.eq_levelClip (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V)
    (hΦ : IsLevelPath P (k + l) U v Φ u) {x : N} (hx : x ∈ P.edge) :
    u x = levelClip (k + l) (edgeLift δ ζ η k l (o x) (P.sign x)) := by
  rw [hΦ.edge_eq x hx, h.isTurnedEdge.lift x hx]

/-- On the side of a suture away from the climb the lift of the moved level sheet is constant. -/
theorem IsTightPair.eq_of_side (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V)
    (hΦ : IsLevelPath P (k + l) U v Φ u) {x : N} (hx : x ∈ P.edge) :
    (o x = 0 → P.sign x ≤ 0 → u x = 0) ∧ (o x = 1 → 0 ≤ P.sign x → u x = (k + l : ℕ)) :=
  ⟨fun h0 hs => by rw [h.eq_levelClip hΦ hx, h0, h.clip_eq_side.1 hs],
    fun h1 hs => by rw [h.eq_levelClip hΦ hx, h1, h.clip_eq_side.2 hs]⟩

/-- The moved level sheet is minus one on the sutures. -/
theorem IsTightPair.eq_neg_one_of_suture (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V)
    (hΦ : IsLevelPath P (k + l) U v Φ u) {x : N} (hx : x ∈ P.sutures) : Φ 1 x = -1 := by
  rw [hΦ.one_eq x (show P.height x = 0 from hx.1).ge]
  obtain ⟨h0, h1⟩ := h.eq_of_side hΦ hx.1
  have hs : P.sign x = 0 := hx.2
  rcases h.isCountPair.isSideChoice.eq_zero_or_one hx.1
    (by rw [hs, abs_zero]; exact h.isCountPair.left.isBanded.pos.le) with ho | ho
  · exact levelMap_intCast (m := 0) (by rw [h0 ho hs.le, Int.cast_zero])
  · exact levelMap_intCast (m := (k + l : ℕ)) (by rw [h1 ho hs.ge, Int.cast_natCast])

/-- The moved level sheet is banded. -/
theorem IsTightPair.isBanded (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V)
    (hΦ : IsLevelPath P (k + l) U v Φ u) : P.IsBanded δ o e (Φ 1) := by
  have hb := h.isCountPair.left.isBanded
  have hδ := hb.pos
  have ho := h.isCountPair.isSideChoice
  have hux : ∀ x ∈ P.edge, u x = levelClip (k + l) (edgeLift δ ζ η k l (o x) (P.sign x)) :=
    fun x hx => h.eq_levelClip hΦ hx
  have hedge : ∀ x ∈ P.edge, Φ 1 x = levelMap u x := fun x hx =>
    hΦ.one_eq x (show P.height x = 0 from hx).ge
  have hsut : ∀ x ∈ P.sutures, Φ 1 x = -1 := fun x hx => h.eq_neg_one_of_suture hΦ hx
  have hoff : ∀ x ∈ P.edge, δ / 4 ≤ |P.sign x| → Φ 1 x = -1 := fun x hx hs => by
    rw [hedge x hx]
    rcases le_abs'.1 hs with hs | hs
    · exact levelMap_intCast (m := 0) (by
        rw [hux x hx, (h.clip_eq (ho.mem_Icc x)).1 hs, Int.cast_zero])
    · exact levelMap_intCast (m := (k + l : ℕ)) (by
        rw [hux x hx, (h.clip_eq (ho.mem_Icc x)).2 hs, Int.cast_natCast])
  refine ⟨hδ, hb.le_one, hb.chart, fun x hx => ?_, fun x hx => ?_, fun W hW s _ hne _ hall => ?_⟩
  · have hcs := connectedComponentIn_subset P.sutures x
    obtain ⟨c, -⟩ := (hb.turning x hx).2
    exact ⟨fun _ y hy => hsut y (hcs hy), c, fun _ => π, continuous_const, monotone_const,
      fun t => by rw [hsut _ (hcs (c.symm _).2)]; simp⟩
  · have hox := ho.eq_zero_or_one hx.1 (by rw [hx.2, abs_zero]; exact hδ.le)
    have hoI := ho.mem_Icc x
    have hn : ((k + l : ℕ) : ℝ) * o x = 0 ∨ ((k + l : ℕ) : ℝ) * o x = (k + l : ℕ) :=
      hox.imp (fun h0 => by simp [h0]) fun h0 => by simp [h0]
    refine ⟨fun t => levelClip (k + l) (edgeLift δ ζ η k l (o x) t) - (k + l : ℕ) * o x,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (((contDiff_levelClip _).comp ((contDiff_edgeLift δ ζ η k l).comp
        (contDiff_const.prodMk contDiff_id))).continuous.sub continuous_const).continuousOn
    · exact fun s _ t _ hst => sub_le_sub_right (monotone_levelClip _
        (monotone_edgeLift hδ h.turn_mem.1.le η k l hoI hst)) _
    · rcases hox with h0 | h0
      · simp [h0, h.clip_eq_side.1 le_rfl]
      · simp [h0, h.clip_eq_side.2 le_rfl]
    · exact fun h0 t ht => by simp [h0, h.clip_eq_side.1 ht.2]
    · exact fun h0 t ht => by simp [h0, h.clip_eq_side.2 ht.1]
    · intro t ht hs
      obtain ⟨m, hm⟩ : ∃ m : ℤ, levelClip (k + l) (edgeLift δ ζ η k l (o x) t) = m := by
        rcases le_abs'.1 hs with hs | hs
        · exact ⟨0, by rw [(h.clip_eq hoI).1 hs, Int.cast_zero]⟩
        · exact ⟨(k + l : ℕ), by rw [(h.clip_eq hoI).2 hs, Int.cast_natCast]⟩
      rcases hn with h0 | h0
      · exact ⟨m, by simp only [hm, h0, sub_zero]⟩
      · exact ⟨m - (k + l : ℕ), by simp only [hm, h0, Int.cast_sub, Int.cast_natCast]⟩
    · intro y hy t ht
      have hys := connectedComponentIn_subset P.sutures x hy
      have hye := hb.chart.mem_edge hys ht
      rw [hsut y hys, hedge _ hye, levelMap, hux _ hye, hb.chart.sign y hys t ht,
        sideChoice_apply_band hδ.le hb.chart ho hx hy ht, neg_one_mul]
      rcases hox with h0 | h0
      · simp [h0]
      · rw [h0, mul_one, mul_sub, Circle.exp_sub, show (2 * π * ((k + l : ℕ) : ℝ)) =
          2 * π * (((k + l : ℕ) : ℤ) : ℝ) by push_cast; rfl, Circle.exp_two_pi_mul_int, div_one]
  · obtain ⟨x, hx⟩ := hne
    have hx' := closure_minimal hW ((isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_le continuous_const P.continuous_sign.abs)) hx.1
    have := (hall x hx).1
    rw [hoff x hx'.1 hx'.2] at this
    norm_num at this

/-- The moved level sheet consists of copies of `R₊`, one for each level. -/
theorem IsTightPair.isShifted (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V)
    (hΦ : IsLevelPath P (k + l) U v Φ u) : P.IsShifted (fun _ => -1) δ o (k + l) (Φ 1) := by
  have hδ := h.isCountPair.left.isBanded.pos
  have ho := h.isCountPair.isSideChoice
  have hs : ∀ c ∈ Icc (0 : ℝ) 1,
      ContDiff ℝ ∞ (fun t => levelClip (k + l) (edgeLift δ ζ η k l c t)) ∧
      Monotone fun t => levelClip (k + l) (edgeLift δ ζ η k l c t) := fun c hc =>
    ⟨(contDiff_levelClip _).comp ((contDiff_edgeLift δ ζ η k l).comp
      (contDiff_const.prodMk contDiff_id)),
      (monotone_levelClip _).comp (monotone_edgeLift hδ h.turn_mem.1.le η k l hc)⟩
  obtain ⟨h0, h0'⟩ := hs 0 (by simp)
  obtain ⟨h1, h1'⟩ := hs 1 (by simp)
  refine ⟨fun t => levelClip (k + l) (edgeLift δ ζ η k l 0 t),
    fun t => levelClip (k + l) (edgeLift δ ζ η k l 1 (t - δ)), u,
    ⟨h0, h0', fun t ht => h.clip_eq_side.1 ht, fun t ht => (h.clip_eq (by simp)).2 (by linarith)⟩,
    ⟨h1.comp (contDiff_id.sub contDiff_const), fun s t hst => h1' (sub_le_sub_right hst _),
      fun t ht => (h.clip_eq (by simp)).1 (by linarith),
      fun t ht => h.clip_eq_side.2 (by linarith)⟩,
    hΦ.continuousOn, fun x hx => by rw [hΦ.one_eq x hx, levelMap, neg_one_mul], fun x hx => ?_⟩
  rw [hΦ.edge_eq x hx, h.isTurnedEdge.lift x hx]
  simp only [add_sub_cancel_right]
  rcases le_or_gt |P.sign x| δ with hs | hs
  · rcases ho.eq_zero_or_one hx hs with h0 | h0 <;> simp [h0]
  · rcases lt_abs.1 hs with hs | hs
    · rw [(h.clip_eq (ho.mem_Icc x)).2 (by linarith), (h.clip_eq (by simp)).2 (by linarith),
        (h.clip_eq (by simp)).2 (by linarith)]
      ring
    · rw [(h.clip_eq (ho.mem_Icc x)).1 (by linarith), (h.clip_eq (by simp)).1 (by linarith),
        (h.clip_eq (by simp)).1 (by linarith)]
      ring

end FurtherTheorems.ZeroSurgery

end
