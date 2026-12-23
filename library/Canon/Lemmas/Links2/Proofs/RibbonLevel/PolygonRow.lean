import Canon.Lemmas.Links2.Proofs.RibbonLevel.Rows
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Across

/-!
# Rows of polygonal ribbon graphs

The proofs read off the ends of a polygonal ribbon graph above a height: the segments that pass it,
from left to right.  When the height is not that of a vertex, of a coupon or of the upper ends,
these are the ends in the row in which the horizontal plane of this height officially cuts the
graph.  The row exists when no point of the graph in the plane lies behind another one.

## Main statement

* `Published2.Links.RibbonLevel.isRowAt_iff_endsAt`
-/

open CategoryTheory RibbonGraphB Set Canon Canon.Skein.RibbonLevel Published2.RibbonSlices

universe w v u

namespace Published2.Links.RibbonLevel

variable {V : Type u} {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type w}
  {S : Shape V Coupon} {L : Layout S}

/-- The ribbons of a polygonal ribbon graph: its points with their colours, with the positive
multiples of the direction of the segment and with the vectors on the side of the framing. -/
def ribbons (L : Layout S) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V) :=
  {z | ∃ k, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (turn (L.point k t), a • turn (L.dir k), b • turn (L.frameAt k t) + c • turn (L.dir k),
      S.colour k)}

/-- A segment reaches a height between its ends, if there are no vertices and coupons. -/
theorem across_of_point (hL : L.IsAdmissible) {p : ℝ} (hp : ∀ a, L.height a ≠ p) (hp1 : p ≠ 1)
    {k : Fin S.numSegments} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : L.point k t 1 = p) :
    (L.pos (L.lowNode k) 1 ≤ p ∧ p < L.pos (L.highNode k) 1) ∧ t = L.paramAt k p := by
  have h0 : L.pos (S.node k false) 1 + t * L.dir k 1 = p := by simpa [Layout.point] using h
  have h1 := L.dir_apply_one k
  have hne : ∀ n, L.pos n 1 = p → p = -1 ∧ ∃ i, n = .inr (.inr (.inl i)) := fun n hn => by
    obtain ⟨a, ha⟩ | ⟨i | j, rfl⟩ := S.exists_eventNode_or_end n
    · exact absurd (by rw [L.height_eq, ha, hn]) (hp a)
    · exact ⟨by simpa [Layout.pos] using hn.symm, i, rfl⟩
    · exact absurd (by simpa [Layout.pos] using hn.symm) hp1
  have hge : ∀ n, -1 ≤ L.pos n 1 := fun n => by
    obtain ⟨a, ha⟩ | ⟨i | j, rfl⟩ := S.exists_eventNode_or_end n
    · rw [← ha, ← L.height_eq]
      exact (hL.height_mem a).1.le
    all_goals simp [Layout.pos]
  have hd : L.dir k 1 ≠ 0 := fun hd => by
    obtain ⟨-, i, hi⟩ := hne (S.node k true) (by rw [hd] at h0 h1; linarith)
    obtain ⟨a, ha, hs, hb⟩ := S.exists_stop_of_node (k := k) (b := true) (by simp [hi])
    have ho : L.outward a 1 = 0 := by rw [L.outward_eq, hb, if_pos rfl, hs]; simp [hd]
    rcases a with q | i₀ | j₀
    · simp [Shape.stopNode, hi] at ha
    exacts [(hL.outward_start i₀).ne' ho, (hL.outward_finish j₀).ne ho]
  obtain ⟨h2, h3⟩ := (L.reaches_iff hd).1 ⟨show (L.pos (S.node k false) 1 - p) *
    (L.pos (S.node k true) 1 - p) ≤ 0 by
      rw [show L.pos (S.node k false) 1 - p = -(t * L.dir k 1) by linarith,
        show L.pos (S.node k true) 1 - p = (1 - t) * L.dir k 1 by linarith]
      nlinarith [mul_nonneg ht.1 (sub_nonneg.2 ht.2), sq_nonneg (L.dir k 1),
        mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg (L.dir k 1))], hd⟩
  refine ⟨⟨h2, h3.lt_of_ne fun e => ?_⟩, ?_⟩
  · have := L.pos_lowNode_lt_highNode hd
    linarith [hge (L.lowNode k), (hne _ e.symm).1]
  · rw [Layout.paramAt, eq_div_iff hd]
    linarith

/-- A segment that passes a height is not horizontal, and its colour has the direction in which it
runs. -/
theorem outward_segmentEnd {p : ℝ} (k : L.Across p) {a : ℝ} (ha : 0 < a) (ε : Bool) :
    0 < outward ε * (a * L.dir k.1 1) ↔ ε = (L.segmentEnd k.1).2 := by
  have hd := Layout.dir_ne_zero_across k
  rcases hd.lt_or_gt with h | h
  · have := mul_neg_of_pos_of_neg ha h
    cases ε <;> simp [Layout.segmentEnd, outward, h.not_gt, this, this.le]
  · have := mul_pos ha h
    cases ε <;> simp [Layout.segmentEnd, outward, h, this, this.le]

/-- The place in space of a segment at a height. -/
theorem turn_point {p : ℝ} (k : L.Across p) : turn (L.point k.1 (L.paramAt k.1 p)) =
    ((L.acrossLevel p k).1.2, (L.acrossLevel p k).1.1, p) := by
  rw [turn, L.point_paramAt_one (Layout.dir_ne_zero_across k)]
  rfl

/-- **The ends above a height are the row at this height**: a horizontal plane officially cuts a
polygonal ribbon graph in the row `w` if and only if its points in the plane have different places
from left to right and `w` lists the ends `Layout.endsAt` above the height of the plane.  This holds
for all heights other than those of the vertices, of the coupons and of the upper ends, and whatever
squares off the plane are put in for the coupons. -/
theorem isRowAt_iff_endsAt [Category.{v} V] (hL : L.IsAdmissible) {p : ℝ}
    (hp : ∀ a, L.height a ≠ p) (hp1 : p ≠ 1) {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V)}
    (hK : ∀ κ ∈ K, ∀ q, (κ.1 q).2.2 ≠ p) (w : List (V × Bool)) :
    IsRowAt (ribbons L, K) p w ↔
      (Function.Injective fun k : L.Across p => (L.acrossLevel p k).1.1) ∧ w = L.endsAt p := by
  have hmem : ∀ k : L.Across p, (turn (L.point k.1 (L.paramAt k.1 p)), turn (L.dir k.1),
      turn (L.frameAt k.1 (L.paramAt k.1 p)), S.colour k.1) ∈ ribbons L := fun k =>
    ⟨k.1, _, L.paramAt_mem (Layout.reaches_across k), 1, one_pos, 1, one_pos, 0, by simp⟩
  have hrow : (Function.Injective fun k : L.Across p => (L.acrossLevel p k).1.1) →
      IsRowAt (ribbons L, K) p (L.endsAt p) := fun hx => by
    refine isRowAt_iff_exists.2 ⟨⟨?_, hK⟩, (listing (L.acrossLevel p)).map fun k =>
      (((L.acrossLevel p k).1.2, (L.acrossLevel p k).1.1), L.segmentEnd k.1), ?_, ?_, ?_⟩
    · rintro z ⟨k, t, ht, a, ha, b, hb, c, rfl⟩ h
      obtain ⟨hk, -⟩ := across_of_point hL hp hp1 ht h
      exact mul_ne_zero ha.ne' (Layout.dir_ne_zero_across ⟨k, hk⟩)
    · rw [List.map_map]
      rfl
    · rw [List.pairwise_map]
      refine ((pairwise_listing _).and (nodup_listing _)).imp fun {k k'} h => ?_
      obtain h' | ⟨h', -⟩ := of_decide_eq_true h.1
      exacts [h', absurd (hx h') h.2]
    · intro q X ε
      rw [List.mem_map]
      constructor
      · rintro ⟨k, -, hk⟩
        obtain ⟨rfl, hX⟩ := Prod.mk.inj hk
        refine ⟨turn (L.dir k.1), turn (L.frameAt k.1 (L.paramAt k.1 p)), ?_, ?_⟩
        · have h := hmem k
          rwa [turn_point, show S.colour k.1 = X from congrArg Prod.fst hX] at h
        · have h := (outward_segmentEnd k one_pos ε).2 (congrArg Prod.snd hX).symm
          rwa [one_mul] at h
      · rintro ⟨τ, n, ⟨k, t, ht, a, ha, b, hb, c, hz⟩, ho⟩
        obtain ⟨hq, hz⟩ := Prod.mk.inj hz
        obtain ⟨rfl, hz⟩ := Prod.mk.inj hz
        obtain ⟨hk, rfl⟩ := across_of_point hL hp hp1 ht
          (congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) hq).symm
        rw [turn_point ⟨k, hk⟩] at hq
        refine ⟨⟨k, hk⟩, mem_listing _ _, Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)⟩
        · exact (congrArg Prod.fst hq).symm
        · exact (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) hq).symm
        · exact (Prod.mk.inj (Prod.mk.inj hz).2).2.symm
        · exact ((outward_segmentEnd ⟨k, hk⟩ ha ε).1 ho).symm
  refine ⟨fun H => ?_, fun ⟨hx, hw⟩ => hw ▸ hrow hx⟩
  have hx : Function.Injective fun k : L.Across p => (L.acrossLevel p k).1.1 := fun k k' h => by
    have h1 := (H.eq_of_snd_eq (hmem k) (hmem k') (by rw [turn_point]) (by rw [turn_point])
      (by rw [turn_point, turn_point]; exact h)).1
    simp only [turn_point] at h1
    exact Subtype.ext (hL.levelPoint_injective (Layout.reaches_across k)
      (Layout.reaches_across k') hp (Prod.ext h (congrArg Prod.fst h1)))
  exact ⟨hx, H.unique (hrow hx)⟩

end Published2.Links.RibbonLevel
