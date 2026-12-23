import Canon.Lemmas.Links2.Proofs.RibbonLevel.Rows
import Canon.Lemmas.Links2.RibbonSlices.Slices
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Elementary pieces of the ribbon graph drawn in a chart

In a slab without coupons, two strands of a chart that change places draw a crossing, and two that
start or end at a common point a minimum or a maximum.  Between strands on its left and on its right
such a piece is a slice.

## Main definitions

* `Published2.Links.RibbonLevel.IsGeneral C a b`: the strands of the chart are in general position
  between the heights `a` and `b`.
-/

open CategoryTheory RibbonGraphB Set Topology Canon Canon.Skein.RibbonLevel
open Published2.RibbonSlices hiding Slice

universe v u

namespace Published2.Links.RibbonLevel

section Strands

variable {κ : Type u} {C : Chart κ} {a b : ℝ}

/-- In the slab between the heights `a` and `b` the strands of the chart are in general position:
none ends at the heights `a` and `b`, and two that pass one another do so only once and in different
directions. -/
structure IsGeneral (C : Chart κ) (a b : ℝ) : Prop where
  /-- No strand ends at the height `a`. -/
  ne_left : ∀ i, C.lo i ≠ a ∧ C.hi i ≠ a
  /-- No strand ends at the height `b`. -/
  ne_right : ∀ i, C.lo i ≠ b ∧ C.hi i ≠ b
  /-- Two strands pass one another only once and in different directions. -/
  cross : ∀ i j, i ≠ j → ∀ t ∈ Icc a b, t ∈ Ioo (C.lo i) (C.hi i) → t ∈ Ioo (C.lo j) (C.hi j) →
    C.place i t 0 = C.place j t 0 → deriv (C.place i) t 0 ≠ deriv (C.place j) t 0 ∧
      ∀ s ∈ Icc a b, s ∈ Ioo (C.lo i) (C.hi i) → s ∈ Ioo (C.lo j) (C.hi j) →
        C.place i s 0 = C.place j s 0 → s = t

/-- Where two functions agree, the steeper one crosses the other from below. -/
theorem eventually_lt_of_deriv_lt {u v : ℝ → ℝ} {u' v' c : ℝ} (hu : HasDerivAt u u' c)
    (hv : HasDerivAt v v' c) (he : u c = v c) (h : v' < u') :
    (∀ᶠ t in 𝓝[<] c, u t < v t) ∧ ∀ᶠ t in 𝓝[>] c, v t < u t := by
  have key := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := u - v) (x₀ := c)
    (by rw [(hu.sub hv).deriv]; exact sub_pos.2 h) (sub_eq_zero.2 he)
  simp only [Pi.sub_apply] at key
  refine ⟨?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds key, self_mem_nhdsWithin] with t ht (htc : t < c)
    rwa [sign_neg (sub_neg.2 htc), sign_eq_neg_one_iff, sub_neg] at ht
  · filter_upwards [nhdsWithin_le_nhds key, self_mem_nhdsWithin] with t ht (htc : c < t)
    rwa [sign_pos (sub_pos.2 htc), sign_eq_one_iff, sub_pos] at ht

/-- Walls between three groups of strands of a slab, the first on the left of the second and the
third on its right. -/
theorem IsSmooth.exists_walls (hC : IsSmooth C) {A M B : List (Fin C.size)}
    (hM : ∀ k ∈ M, ∀ t ∈ Icc a b, t ∈ Icc (C.lo k) (C.hi k) → C.IsOrdered t (A ++ k :: B))
    (hAB : ∀ t ∈ Icc a b, C.IsOrdered t (A ++ B)) :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧ (∀ t ∈ Icc a b, f t < g t) ∧
      ∀ k, ∀ t ∈ Icc a b, t ∈ Icc (C.lo k) (C.hi k) → (k ∈ A → C.place k t 0 < f t) ∧
        (k ∈ M → f t < C.place k t 0 ∧ C.place k t 0 < g t) ∧ (k ∈ B → g t < C.place k t 0) := by
  set K : List (Fin C.size) → Set (ℝ × ℝ) := fun l =>
    ⋃ i ∈ {i | i ∈ l}, (fun t => (t, C.place i t 0)) '' (Icc a b ∩ Icc (C.lo i) (C.hi i))
  have hK : ∀ l, IsCompact (K l) := fun l => (List.finite_toSet l).isCompact_biUnion fun i _ =>
    (isCompact_Icc.inter isCompact_Icc).image_of_continuousOn
      (continuousOn_id.prodMk ((hC.continuousOn_place i).mono inter_subset_right))
  have hmem : ∀ l, ∀ i ∈ l, ∀ t ∈ Icc a b, t ∈ Icc (C.lo i) (C.hi i) → (t, C.place i t 0) ∈ K l :=
    fun l i hi t ht hti => mem_biUnion (x := i) hi ⟨t, ⟨ht, hti⟩, rfl⟩
  have hof : ∀ l, ∀ p ∈ K l, ∃ i ∈ l, p.1 ∈ Icc a b ∧ p.1 ∈ Icc (C.lo i) (C.hi i) ∧
      p.2 = C.place i p.1 0 := by
    intro l p hp
    obtain ⟨i, hi, t, ⟨ht, hti⟩, rfl⟩ := mem_iUnion₂.1 hp
    exact ⟨i, hi, ht, hti, rfl⟩
  obtain ⟨f, hf, hf1, hf2⟩ := exists_wall (hK A) ((hK M).union (hK B)) (by
    rintro p hp q (hq | hq) he
    · obtain ⟨i, hi, ht, -, h1⟩ := hof _ p hp
      obtain ⟨k, hk, -, htk, h2⟩ := hof _ q hq
      rw [h1, h2, ← he]
      exact (List.pairwise_append.1 (hM k hk p.1 ht (he ▸ htk))).2.2 i hi k (by simp)
    · obtain ⟨i, hi, ht, -, h1⟩ := hof _ p hp
      obtain ⟨k, hk, -, -, h2⟩ := hof _ q hq
      rw [h1, h2, ← he]
      exact (List.pairwise_append.1 (hAB p.1 ht)).2.2 i hi k hk)
  obtain ⟨g, hg, hg1, hg2⟩ := exists_wall ((hK M).union
      (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hf.continuousOn) :
        IsCompact ((fun t => (t, f t)) '' Icc a b))) (hK B) (by
    rintro p (hp | ⟨t, ht, rfl⟩) q hq he
    on_goal 2 => have hf2' := hf2 q (Or.inr hq)
    · obtain ⟨k, hk, ht, htk, h1⟩ := hof _ p hp
      obtain ⟨i, hi, -, -, h2⟩ := hof _ q hq
      rw [h1, h2, ← he]
      exact (List.pairwise_cons.1 (List.pairwise_append.1 (hM k hk p.1 ht htk)).2.1).1 i hi
    · rw [show q.1 = t from he.symm] at hf2'
      exact hf2')
  refine ⟨f, g, hf, hg, fun t ht => hg1 _ (Or.inr ⟨t, ht, rfl⟩), fun k t ht htk => ⟨fun hk => ?_,
    fun hk => ⟨?_, ?_⟩, fun hk => ?_⟩⟩
  · exact hf1 _ (hmem A k hk t ht htk)
  · exact hf2 _ (Or.inl (hmem M k hk t ht htk))
  · exact hg1 _ (Or.inl (hmem M k hk t ht htk))
  · exact hg2 _ (hmem B k hk t ht htk)

end Strands

variable {V : Type u} [Category.{v} V] {C : Chart V} {a b : ℝ}

/-- In a region with just the strands of the list, from left to right and without ends, the graph is
vertical. -/
theorem IsSmooth.isVertical_region (hC : IsSmooth C) {P : ℝ → ℝ → Prop} (hab : a ≤ b)
    {l : List (Fin C.size)} (hl : ∀ i ∈ l, Icc a b ⊆ Ioo (C.lo i) (C.hi i))
    (hP : ∀ i, ∀ t ∈ Icc a b, t ∈ Icc (C.lo i) (C.hi i) → (P t (C.place i t 0) ↔ i ∈ l))
    (ho : ∀ t ∈ Icc a b, C.IsOrdered t l) :
    IsVertical (part (graph C) {p | p.2.2 ∈ Icc a b ∧ P p.2.2 p.2.1}) a b (l.map C.strandEnd) :=
  ⟨hab, fun h hh => hC.isRowAt_region hh (fun i hi => ⟨hl i hi hh,
    (hP i h hh (Ioo_subset_Icc_self (hl i hi hh))).2 hi⟩) (fun i hi => (hP i h hh hi).1) (ho h hh),
    fun _ hz _ => flat_graph hz⟩

variable [MonoidalCategory V] [RightRigidCategory V]

/-- An elementary layer between strands on its left and on its right is a slice. -/
theorem IsSmooth.isSlice_of_isPiece (hC : IsSmooth C) (hab : a < b) (hg : IsGeneral C a b)
    {A M B : List (Fin C.size)} {l m : List (V × Bool)} {p : Piece V l m}
    (hspan : C.IsSpanning a b (A ++ B)) (hAB : ∀ t ∈ Icc a b, C.IsOrdered t (A ++ B))
    (hlist : C.IsListed a b (A ++ M ++ B))
    (hM : ∀ k ∈ M, ∀ t ∈ Icc a b, t ∈ Icc (C.lo k) (C.hi k) → C.IsOrdered t (A ++ k :: B))
    (hp : ∀ P : ℝ → ℝ → Prop, (∀ k, ∀ t ∈ Icc a b, t ∈ Icc (C.lo k) (C.hi k) →
      (P t (C.place k t 0) ↔ k ∈ M)) →
      IsPiece (part (graph C) {p | p.2.2 ∈ Icc a b ∧ P p.2.2 p.2.1}) a b p) :
    IsSlice (graph C) a b ⟨A.map C.strandEnd, l, m, p, B.map C.strandEnd⟩ := by
  obtain ⟨f, g, hf, hg', hfg, hw⟩ := hC.exists_walls hM hAB
  have hcover : ∀ k, ∀ t ∈ Icc a b, t ∈ Icc (C.lo k) (C.hi k) → k ∈ A ∨ k ∈ M ∨ k ∈ B :=
    fun k t ht htk => by simpa [or_assoc] using hlist.2 k (htk.1.trans ht.2) (ht.1.trans htk.2)
  have hin : ∀ k ∈ A ++ B, Icc a b ⊆ Ioo (C.lo k) (C.hi k) := fun k hk t ht =>
    ⟨((hspan k hk).1.lt_of_ne (hg.ne_left k).1).trans_le ht.1,
      ht.2.trans_lt ((hspan k hk).2.lt_of_ne (hg.ne_right k).2.symm)⟩
  refine ⟨f, g, hf.continuousOn, hg'.continuousOn, hfg, fun p hp hy => ⟨?_, fun κ hκ => hκ.elim⟩,
    hC.isVertical_region (P := fun t y => y < f t) hab.le (fun i hi => hin i (by simp [hi]))
      (fun i t ht hti => ⟨fun h => ?_, (hw i t ht hti).1⟩)
      fun t ht => (List.pairwise_append.1 (hAB t ht)).1,
    hp (fun t y => f t < y ∧ y < g t) fun k t ht htk => ⟨fun h => ?_, (hw k t ht htk).2.1⟩,
    hC.isVertical_region (P := fun t y => g t < y) hab.le (fun i hi => hin i (by simp [hi]))
      (fun i t ht hti => ⟨fun h => ?_, (hw i t ht hti).2.2⟩)
      fun t ht => (List.pairwise_append.1 (hAB t ht)).2.1⟩
  · rintro z hz rfl
    obtain ⟨k, hk, he⟩ := hC.exists_strand hz
    have h0 : z.1.2.1 = C.place k z.1.2.2 0 := by
      conv_lhs => rw [he]
      rfl
    rw [h0] at hy
    have hfg' := hfg _ hp
    obtain ⟨h1, h2, h3⟩ := hw k _ hp hk
    rcases hcover k _ hp hk with h | h | h
    · rcases hy with hy | hy
      exacts [(h1 h).ne hy, ((h1 h).trans hfg').ne hy]
    · rcases hy with hy | hy
      exacts [(h2 h).1.ne' hy, (h2 h).2.ne hy]
    · rcases hy with hy | hy
      exacts [(hfg'.trans (h3 h)).ne' hy, (h3 h).ne' hy]
  · obtain ⟨h1, h2, h3⟩ := hw i t ht hti
    rcases hcover i t ht hti with h' | h' | h'
    exacts [h', absurd h (h2 h').1.not_gt, absurd h ((hfg t ht).trans (h3 h')).not_gt]
  · obtain ⟨h1, h2, h3⟩ := hw k t ht htk
    rcases hcover k t ht htk with h' | h' | h'
    exacts [absurd h.1 (h1 h').not_gt, h', absurd h.2 (h3 h').not_gt]
  · obtain ⟨h1, h2, h3⟩ := hw i t ht hti
    rcases hcover i t ht hti with h' | h' | h'
    exacts [absurd h ((h1 h').trans (hfg t ht)).not_gt, absurd h (h2 h').2.not_gt, h']

/-- Two strands that change places form a crossing. -/
theorem IsSmooth.isPiece_crossing (hC : IsSmooth C) (hab : a < b) (hg : IsGeneral C a b)
    {i j : Fin C.size} {P : ℝ → ℝ → Prop} {o : Bool}
    (hP : ∀ k, ∀ t ∈ Icc a b, t ∈ Icc (C.lo k) (C.hi k) → (P t (C.place k t 0) ↔ k ∈ [i, j]))
    (hi : Icc a b ⊆ Ioo (C.lo i) (C.hi i)) (hj : Icc a b ⊆ Ioo (C.lo j) (C.hi j))
    (h1 : C.place i a 0 < C.place j a 0) (h2 : C.place j b 0 < C.place i b 0)
    (h3 : ∀ t ∈ Icc a b, C.place i t 0 = C.place j t 0 →
      bif o then C.place j t 2 < C.place i t 2 else C.place i t 2 < C.place j t 2) :
    IsPiece (part (graph C) {p | p.2.2 ∈ Icc a b ∧ P p.2.2 p.2.1}) a b
      (Piece.crossing (C.strandEnd i) (C.strandEnd j) o) := by
  have hij : i ≠ j := fun h => (h ▸ h1).ne rfl
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hci := (hC.continuousOn_place i).mono fun t ht => Ioo_subset_Icc_self (hi ht)
  have hcj := (hC.continuousOn_place j).mono fun t ht => Ioo_subset_Icc_self (hj ht)
  obtain ⟨c, hc, he⟩ := isPreconnected_Icc.intermediate_value₂ haI hbI hci hcj h1.le h2.le
  obtain ⟨hslope, huniq⟩ := hg.cross i j hij c hc (hi hc) (hj hc) he
  have hac : a < c := hc.1.lt_of_ne fun h => h1.ne (h ▸ he)
  have hcb : c < b := hc.2.lt_of_ne fun h => h2.ne' (h ▸ he)
  have hJ1 : Ico a c ⊆ Icc a b := fun t ht => ⟨ht.1, (ht.2.trans hcb).le⟩
  have hJ2 : Ioc c b ⊆ Icc a b := fun t ht => ⟨(hac.trans ht.1).le, ht.2⟩
  have hne : ∀ t ∈ Icc a b, t ≠ c → C.place i t 0 ≠ C.place j t 0 := fun t ht hn h =>
    hn (huniq t ht (hi ht) (hj ht) h)
  have hbelow : ∀ t ∈ Ico a c, C.place i t 0 < C.place j t 0 := fun t ht =>
    lt_of_forall_ne isPreconnected_Ico (hci.mono hJ1) (hcj.mono hJ1)
      (fun s hs => hne s (hJ1 hs) hs.2.ne) ⟨le_rfl, hac⟩ ht h1
  have habove : ∀ t ∈ Ioc c b, C.place j t 0 < C.place i t 0 := fun t ht =>
    lt_of_forall_ne isPreconnected_Ioc (hcj.mono hJ2) (hci.mono hJ2)
      (fun s hs => (hne s (hJ2 hs) hs.1.ne').symm) ⟨hcb, le_rfl⟩ ht h2
  have hslope' : deriv (C.place j) c 0 < deriv (C.place i) c 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) hslope.symm
    obtain ⟨t, ht, ht'⟩ := ((eventually_lt_of_deriv_lt (hC.hasDerivAt (hj hc) 0)
      (hC.hasDerivAt (hi hc) 0) he.symm h).1.and
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hac) fun _ => id)).exists
    exact (hbelow t (Ioo_subset_Ico_self ht')).not_gt ht
  have hin : ∀ k ∈ [i, j], Icc a b ⊆ Ioo (C.lo k) (C.hi k) := by
    simpa using ⟨hi, hj⟩
  have hrow : ∀ l : List (Fin C.size), (∀ k, k ∈ l ↔ k ∈ [i, j]) → ∀ t ∈ Icc a b, C.IsOrdered t l →
      IsRowAt (part (graph C) {p | p.2.2 ∈ Icc a b ∧ P p.2.2 p.2.1}) t (l.map C.strandEnd) :=
    fun l hl t ht ho => hC.isRowAt_region ht (fun k hk => ⟨hin k ((hl k).1 hk) ht,
      (hP k t ht (Ioo_subset_Icc_self (hin k ((hl k).1 hk) ht))).2 ((hl k).1 hk)⟩)
      (fun k hk hPk => (hl k).2 ((hP k t ht hk).1 hPk)) ho
  have hz : ∀ k ∈ [i, j], (turn (C.place k c), tangent C k c, (1, 0, 0), (C.strandEnd k).1) ∈
      (part (graph C) {p | p.2.2 ∈ Icc a b ∧ P p.2.2 p.2.1}).1 := fun k hk =>
    have hkc := Ioo_subset_Icc_self (hin k hk hc)
    ⟨⟨k, c, hkc, rfl⟩, (hC.turn_mem_iff hkc).2 ⟨hc, (hP k c hc hkc).2 hk⟩⟩
  have hheight : ∀ k ∈ [i, j], (turn (C.place k c)).2.2 = c := fun k hk =>
    hC.height k c (Ioo_subset_Icc_self (hin k hk hc))
  refine ⟨fun _ hz _ => flat_graph hz, c, c, hac, le_rfl, hcb,
    fun t ht => hrow [i, j] (fun k => Iff.rfl) t (hJ1 ht)
      (by simpa [Chart.IsOrdered] using hbelow t ht),
    fun t ht => hrow [j, i] (fun k => by simp [or_comm]) t (hJ2 ht)
      (by simpa [Chart.IsOrdered] using habove t ht), rfl, fun κ hκ => hκ.1.elim,
    _, hz i (by simp), _, hz j (by simp), fun w hw => ⟨fun hwc => ?_, ?_⟩, he, ?_, ?_,
    ⟨rfl, (hC.outward_tangent (hi hc) _).2 rfl⟩, rfl, (hC.outward_tangent (hj hc) _).2 rfl⟩
  · obtain ⟨k, hk, -, hwk⟩ := hC.exists_strand_region hP hw
    rw [hwc] at hwk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    exacts [Or.inl hwk, Or.inr hwk]
  · rintro (h | h)
    · rw [h]
      exact hheight i (by simp)
    · rw [h]
      exact hheight j (by simp)
  · have := h3 c hc he
    cases o <;> simpa [turn] using this
  · rw [hC.slope_tangent (hi hc), hC.slope_tangent (hj hc)]
    exact hslope'

/-- Two strands that start at a common point form a minimum. -/
theorem IsSmooth.isPiece_cup (hC : IsSmooth C) {i j : Fin C.size} {P : ℝ → ℝ → Prop}
    {x : TangleEnd V} {c : ℝ} (hc : c ∈ Ioo a b)
    (hP : ∀ k, ∀ t ∈ Icc a b, t ∈ Icc (C.lo k) (C.hi k) → (P t (C.place k t 0) ↔ k ∈ [i, j]))
    (hx : C.strandEnd i = x) (hx' : C.strandEnd j = x.flip)
    (hlo : ∀ k ∈ [i, j], C.lo k = c) (hhi : ∀ k ∈ [i, j], b < C.hi k)
    (h1 : C.place i c = C.place j c) (h2 : ∀ t ∈ Ioc c b, C.place i t 0 < C.place j t 0) :
    IsPiece (part (graph C) {p | p.2.2 ∈ Icc a b ∧ P p.2.2 p.2.1}) a b (Piece.cup x.1 x.2) := by
  have hcI := Ioo_subset_Icc_self hc
  have hin : ∀ k ∈ [i, j], c ∈ Icc (C.lo k) (C.hi k) := fun k hk =>
    ⟨(hlo k hk).le, hc.2.le.trans (hhi k hk).le⟩
  have hJ1 : Ico a c ⊆ Icc a b := fun t ht => ⟨ht.1, (ht.2.trans hc.2).le⟩
  have hJ2 : Ioc c b ⊆ Icc a b := fun t ht => ⟨(hc.1.trans ht.1).le, ht.2⟩
  have hJ2' : ∀ k ∈ [i, j], Ioc c b ⊆ Ioo (C.lo k) (C.hi k) := fun k hk t ht =>
    ⟨(hlo k hk).trans_lt ht.1, ht.2.trans_lt (hhi k hk)⟩
  have hpt : ∀ k ∈ [i, j], turn (C.place k c) = turn (C.place i c) := by
    simp [h1]
  refine ⟨fun _ hz _ => flat_graph hz, c, c, hc.1, le_rfl, hc.2, fun t ht => ?_, fun t ht => ?_,
    rfl, fun κ hκ => hκ.1.elim, (turn (C.place i c), tangent C i c, (1, 0, 0), (C.strandEnd i).1),
    ⟨⟨i, c, hin i (by simp), rfl⟩, (hC.turn_mem_iff (hin i (by simp))).2 ⟨hcI,
      (hP i c hcI (hin i (by simp))).2 (by simp)⟩⟩, fun w hw => ⟨fun hwc => ?_, fun h => ?_⟩⟩
  · refine hC.isRowAt_region (l := []) (hJ1 ht) (by simp) (fun k hk hPk => ?_) .nil
    have hk' := (hP k t (hJ1 ht) hk).1 hPk
    exact absurd hk.1 (not_le.2 (ht.2.trans_eq (hlo k hk').symm))
  · have : [(x.1, x.2), (x.1, !x.2)] = [i, j].map C.strandEnd := by
      simp [hx, hx', TangleEnd.flip]
    rw [this]
    exact hC.isRowAt_region (hJ2 ht) (fun k hk => ⟨hJ2' k hk ht,
      (hP k t (hJ2 ht) (Ioo_subset_Icc_self (hJ2' k hk ht))).2 hk⟩)
      (fun k hk hPk => (hP k t (hJ2 ht) hk).1 hPk) (by simpa [Chart.IsOrdered] using h2 t ht)
  · obtain ⟨k, hk, -, hwk⟩ := hC.exists_strand_region hP hw
    rw [hwc] at hwk
    exact hwk.trans (hpt k hk)
  · rw [h]
    exact hC.height i c (hin i (by simp))

/-- Two strands that end at a common point form a maximum. -/
theorem IsSmooth.isPiece_cap (hC : IsSmooth C) {i j : Fin C.size} {P : ℝ → ℝ → Prop}
    {x : TangleEnd V} {c : ℝ} (hc : c ∈ Ioo a b)
    (hP : ∀ k, ∀ t ∈ Icc a b, t ∈ Icc (C.lo k) (C.hi k) → (P t (C.place k t 0) ↔ k ∈ [i, j]))
    (hx : C.strandEnd i = x) (hx' : C.strandEnd j = x.flip)
    (hhi : ∀ k ∈ [i, j], C.hi k = c) (hlo : ∀ k ∈ [i, j], C.lo k < a)
    (h1 : C.place i c = C.place j c) (h2 : ∀ t ∈ Ico a c, C.place i t 0 < C.place j t 0) :
    IsPiece (part (graph C) {p | p.2.2 ∈ Icc a b ∧ P p.2.2 p.2.1}) a b (Piece.cap x.1 x.2) := by
  have hcI := Ioo_subset_Icc_self hc
  have hin : ∀ k ∈ [i, j], c ∈ Icc (C.lo k) (C.hi k) := fun k hk =>
    ⟨(hlo k hk).le.trans hc.1.le, (hhi k hk).ge⟩
  have hJ1 : Ico a c ⊆ Icc a b := fun t ht => ⟨ht.1, (ht.2.trans hc.2).le⟩
  have hJ2 : Ioc c b ⊆ Icc a b := fun t ht => ⟨(hc.1.trans ht.1).le, ht.2⟩
  have hJ1' : ∀ k ∈ [i, j], Ico a c ⊆ Ioo (C.lo k) (C.hi k) := fun k hk t ht =>
    ⟨(hlo k hk).trans_le ht.1, ht.2.trans_eq (hhi k hk).symm⟩
  have hpt : ∀ k ∈ [i, j], turn (C.place k c) = turn (C.place i c) := by
    simp [h1]
  refine ⟨fun _ hz _ => flat_graph hz, c, c, hc.1, le_rfl, hc.2, fun t ht => ?_, fun t ht => ?_,
    rfl, fun κ hκ => hκ.1.elim, (turn (C.place i c), tangent C i c, (1, 0, 0), (C.strandEnd i).1),
    ⟨⟨i, c, hin i (by simp), rfl⟩, (hC.turn_mem_iff (hin i (by simp))).2 ⟨hcI,
      (hP i c hcI (hin i (by simp))).2 (by simp)⟩⟩, fun w hw => ⟨fun hwc => ?_, fun h => ?_⟩⟩
  · have : [(x.1, x.2), (x.1, !x.2)] = [i, j].map C.strandEnd := by
      simp [hx, hx', TangleEnd.flip]
    rw [this]
    exact hC.isRowAt_region (hJ1 ht) (fun k hk => ⟨hJ1' k hk ht,
      (hP k t (hJ1 ht) (Ioo_subset_Icc_self (hJ1' k hk ht))).2 hk⟩)
      (fun k hk hPk => (hP k t (hJ1 ht) hk).1 hPk) (by simpa [Chart.IsOrdered] using h2 t ht)
  · refine hC.isRowAt_region (l := []) (hJ2 ht) (by simp) (fun k hk hPk => ?_) .nil
    have hk' := (hP k t (hJ2 ht) hk).1 hPk
    exact absurd hk.2 (not_le.2 ((hhi k hk').trans_lt ht.1))
  · obtain ⟨k, hk, -, hwk⟩ := hC.exists_strand_region hP hw
    rw [hwc] at hwk
    exact hwk.trans (hpt k hk)
  · rw [h]
    exact hC.height i c (hin i (by simp))

end Published2.Links.RibbonLevel
