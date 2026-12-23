/-
The class of the framed braid in which the first pairs of strands pass in front of the last ones.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Cube
import Canon.Lemmas.Tangle.Ribbon.CablePass
import Canon.Lemmas.Tangle.Ribbon.GraphBraidSets
import Canon.Tangle.FramedRibbon

/-!
# The class of the exchange braid

Of `s + t` pairs of vertical strands the first `s` come forward, move to the right past the last
`t`, which move to the left, and go back (`FurtherTheory.exchangeStrand`). The framed tangle of
these strands with the blackboard framing is a member of the braiding of the two words. It is
deformed into a braid in which the last pairs stand still and the first ones are parallel; the class
of such a braid is known.

## Main result

* `FurtherTheory.isMember_braiding_of_exchangeStrand`
-/

open CategoryTheory MonoidalCategory TangleB FiniteTypeFoundations Set
open scoped ContDiff

noncomputable section

namespace FurtherTheory

/-- Three smooth times that run from `0` to `1` one after the other between the heights `0` and
`ζ`. -/
structure AreStages (ζ : ℝ) (σ : Fin 3 → ℝ → ℝ) : Prop where
  contDiff : ∀ k, ContDiff ℝ ∞ (σ k)
  mem : ∀ k z, σ k z ∈ Icc (0 : ℝ) 1
  bot : ∀ k, ∀ z ≤ 0, σ k z = 0
  top : ∀ k, ∀ z, ζ ≤ z → σ k z = 1
  next : ∀ (k : Fin 2) z, σ k.succ z ≠ 0 → σ k.castSucc z = 1

/-- The path, over the height, of the left (`e = false`) or right strand of the pair `i` of `s + t`
pairs, when the first `s` pairs pass in front of the last `t`, in the box of width `2`. -/
def exchangeStrand (s t : ℕ) (σ : Fin 3 → ℝ → ℝ) (i : Fin (s + t)) (e : Bool) (z : ℝ) : ℝ × ℝ :=
  (1 + pairPoint (s + t) i e +
      2 / (((s + t : ℕ) : ℝ) + 1) * (if (i : ℕ) < s then t * σ 1 z else -(s * σ 1 z)),
    if (i : ℕ) < s then (σ 2 z - σ 0 z) / 2 else 0)

namespace ExchangeBraid

variable {s t : ℕ} {σ : Fin 3 → ℝ → ℝ} {ζ : ℝ}

/-- The places of the strands of `n` pairs in the unit interval. -/
def place (n i : ℕ) (e : Bool) : ℝ :=
  ((i : ℝ) + 1 + if e then 1 / 4 else -(1 / 4)) / ((n : ℝ) + 1)

theorem place_pos (n i : ℕ) (e : Bool) : 0 < place n i e := by
  unfold place
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  refine div_pos ?_ (by positivity)
  cases e <;> simp <;> linarith

theorem place_lt_one {n i : ℕ} (hi : i < n) (e : Bool) : place n i e < 1 := by
  unfold place
  have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  rw [div_lt_one (by positivity)]
  cases e <;> simp <;> linarith

/-- The strands of a pair on the left are on the left. -/
theorem place_lt {n i k : ℕ} (hik : i < k) (e f : Bool) : place n i e < place n k f := by
  unfold place
  have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
  refine div_lt_div_of_pos_right ?_ (by positivity)
  cases e <;> cases f <;> simp <;> linarith

theorem place_false_lt_true (n i : ℕ) : place n i false < place n i true := by
  unfold place
  refine div_lt_div_of_pos_right ?_ (by positivity)
  simp only [Bool.false_eq_true, if_false, if_true]
  linarith

theorem place_injective {n i k : ℕ} {e f : Bool} (h : place n i e = place n k f) :
    i = k ∧ e = f := by
  rcases lt_trichotomy i k with hik | rfl | hik
  · exact absurd h (place_lt hik e f).ne
  · refine ⟨rfl, ?_⟩
    cases e <;> cases f
    · rfl
    · exact absurd h (place_false_lt_true n i).ne
    · exact absurd h (place_false_lt_true n i).ne'
    · rfl
  · exact absurd h (place_lt hik f e).ne'

/-- The end places of two strands of different groups: the exchange puts the first pairs on the
right. -/
theorem place_sub_lt {n i k : ℕ} (hk : k < n) (e f : Bool) :
    place n k f - place n i e < (n : ℝ) / ((n : ℝ) + 1) := by
  unfold place
  have h1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [← sub_div]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  cases e <;> cases f <;> simp <;> linarith

/-- A path of braids from the exchange (`u = 0`) to a braid in which the last pairs stand still
and the first ones are parallel (`u = 1`). -/
def slide (s t : ℕ) (σ : Fin 3 → ℝ → ℝ) (u : ℝ) (i : ℕ) (e : Bool) (z : ℝ) : ℝ × ℝ :=
  ((2 - 4 / 3 * u) * place (s + t) i e + (if i < s then
        ((1 - u) * (2 * (t / (((s + t : ℕ) : ℝ) + 1))) + 4 / 3 * u) * σ 1 z
      else 2 / 3 * u - (1 - u) * (2 * (s / (((s + t : ℕ) : ℝ) + 1))) * σ 1 z),
    if i < s then (σ 2 z - σ 0 z) / 2 else 0)

theorem slide_zero (i : Fin (s + t)) (e : Bool) : slide s t σ 0 i e = exchangeStrand s t σ i e := by
  funext z
  refine Prod.ext ?_ rfl
  simp only [slide, exchangeStrand, place, pairPoint]
  split_ifs <;> ring

/-- A mean of positive numbers is positive. -/
theorem mean_pos {u x y : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - u) * x + u * y := by
  rcases hu.1.eq_or_lt with rfl | h
  · simpa using hx
  · have := mul_pos h hy
    have := mul_nonneg (sub_nonneg.2 hu.2) hx.le
    linarith

/-- The second time runs only while the first strands are in front. -/
theorem middle_eq (hσ : AreStages ζ σ) {z : ℝ} (h : σ 2 z = σ 0 z) : σ 1 z = 0 ∨ σ 1 z = 1 := by
  by_cases h2 : σ 2 z = 0
  · refine Or.inl (by_contra fun h1 => ?_)
    have h0 : σ 0 z = 1 := hσ.next 0 z h1
    exact zero_ne_one (h2.symm.trans (h.trans h0))
  · exact Or.inr (hσ.next 1 z h2)

/-- The strands of the path of braids do not meet. -/
theorem slide_injective (hσ : AreStages ζ σ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {i k : ℕ}
    {e f : Bool} (hi : i < s + t) (hk : k < s + t) {z : ℝ}
    (h : slide s t σ u i e z = slide s t σ u k f z) : i = k ∧ e = f := by
  have hc : 0 < 2 - 4 / 3 * u := by linarith [hu.2]
  have key : ∀ {i k : ℕ} {e f : Bool}, i < s → s ≤ k → k < s + t →
      slide s t σ u i e z ≠ slide s t σ u k f z := by
    intro i k e f hi hk hk' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [slide, if_pos hi, if_neg hk.not_gt] at h1 h2
    have hik := place_lt (n := s + t) (hi.trans_le hk) e f
    have hki := place_sub_lt (n := s + t) (i := i) hk' e f
    have hD : (0 : ℝ) < ((s + t : ℕ) : ℝ) + 1 := by positivity
    have hst : ((s + t : ℕ) : ℝ) / (((s + t : ℕ) : ℝ) + 1) =
        s / (((s + t : ℕ) : ℝ) + 1) + t / (((s + t : ℕ) : ℝ) + 1) := by
      rw [← add_div, Nat.cast_add]
    rcases middle_eq hσ (z := z) (by linarith) with h0 | h0
    · rw [h0] at h1
      nlinarith [hu.1, hu.2]
    · rw [h0] at h1
      have h3 := place_lt_one hk' f
      have h4 := place_pos (s + t) i e
      have h5 := mean_pos hu (mul_pos three_pos (sub_pos.2 hki))
        (by linarith : 0 < 1 - (place (s + t) k f - place (s + t) i e))
      rw [hst] at h5
      linarith
  rcases lt_or_ge i s with his | his <;> rcases lt_or_ge k s with hks | hks
  · have h1 := congrArg Prod.fst h
    simp only [slide, if_pos his, if_pos hks, add_left_inj] at h1
    exact place_injective (mul_left_cancel₀ hc.ne' h1)
  · exact absurd h (key his hks hk)
  · exact absurd h.symm (key hks his hi)
  · have h1 := congrArg Prod.fst h
    simp only [slide, if_neg his.not_gt, if_neg hks.not_gt, add_left_inj] at h1
    exact place_injective (mul_left_cancel₀ hc.ne' h1)

/-- The strands of the path of braids depend smoothly on the parameter and on the height. -/
theorem contDiff_slide (hσ : AreStages ζ σ) (i : ℕ) (e : Bool) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => slide s t σ q.1 i e q.2 := by
  have h : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => σ k q.2 := fun k => (hσ.contDiff k).comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 := contDiff_fst
  unfold slide
  split_ifs
  · exact (((contDiff_const.sub (contDiff_const.mul hu)).mul contDiff_const).add
      ((((contDiff_const.sub hu).mul contDiff_const).add (contDiff_const.mul hu)).mul (h 1))).prodMk
      (((h 2).sub (h 0)).div_const 2)
  · exact (((contDiff_const.sub (contDiff_const.mul hu)).mul contDiff_const).add
      ((contDiff_const.mul hu).sub (((contDiff_const.sub hu).mul contDiff_const).mul (h 1)))).prodMk
      contDiff_const

/-- The strands of the path of braids stay in the box. -/
theorem slide_mem (hσ : AreStages ζ σ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {i : ℕ} (e : Bool)
    (hi : i < s + t) (z : ℝ) : 0 < (slide s t σ u i e z).1 ∧ (slide s t σ u i e z).1 < 2 ∧
      -1 < (slide s t σ u i e z).2 ∧ (slide s t σ u i e z).2 < 1 := by
  have h0 := hσ.mem 0 z
  have h1 := hσ.mem 1 z
  have h2 := hσ.mem 2 z
  have hu' : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have hc : 0 < 2 - 4 / 3 * u := by linarith [hu.2]
  have hp := place_pos (s + t) i e
  have hp' := place_lt_one hi e
  have hD : (0 : ℝ) < ((s + t : ℕ) : ℝ) + 1 := by positivity
  by_cases his : i < s
  · simp only [slide, if_pos his]
    have h3 : place (s + t) i e + t / (((s + t : ℕ) : ℝ) + 1) < 1 := by
      have : (i : ℝ) + 1 ≤ s := by exact_mod_cast his
      rw [place, ← add_div, div_lt_one hD]
      push_cast
      cases e <;> simp <;> linarith
    have h4 : 0 ≤ t / (((s + t : ℕ) : ℝ) + 1) := by positivity
    have h5 : 0 ≤ (1 - u) * (2 * (t / (((s + t : ℕ) : ℝ) + 1))) + 4 / 3 * u :=
      add_nonneg (mul_nonneg hu' (by linarith)) (by linarith [hu.1])
    refine ⟨?_, ?_, by linarith [h0.2, h2.1], by linarith [h0.1, h2.2]⟩
    · linarith [mul_pos hc hp, mul_nonneg h5 h1.1]
    · linarith [mul_le_mul_of_nonneg_left h1.2 h5, mean_pos hu (sub_pos.2 h3)
        (by linarith : 0 < (1 - place (s + t) i e) / 3)]
  · simp only [slide, if_neg his]
    have h3 : 0 < place (s + t) i e - s / (((s + t : ℕ) : ℝ) + 1) := by
      have : (s : ℝ) ≤ i := by exact_mod_cast not_lt.1 his
      rw [place, ← sub_div]
      refine div_pos ?_ hD
      cases e <;> simp <;> linarith
    have h4 : 0 ≤ s / (((s + t : ℕ) : ℝ) + 1) := by positivity
    have h5 : 0 ≤ (1 - u) * (2 * (s / (((s + t : ℕ) : ℝ) + 1))) := mul_nonneg hu' (by linarith)
    refine ⟨?_, ?_, by norm_num, by norm_num⟩
    · linarith [mul_le_mul_of_nonneg_left h1.2 h5, mean_pos hu h3
        (by linarith : 0 < (1 + place (s + t) i e) / 3)]
    · linarith [mul_nonneg h5 h1.1, mul_lt_mul_of_pos_left hp' hc, hu.1]

/-- The numbering of the strands. -/
def strandEquiv (s t : ℕ) :
    Fin (Fintype.card (Fin (s + t) × Bool)) ≃ Fin (s + t) × Bool :=
  (Fintype.equivFin _).symm

/-- The strands of the path of braids form a braid of graphs. -/
theorem isGraphBraid_slide (hζ : 0 < ζ) (hσ : AreStages ζ σ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsGraphBraid 2 ζ fun j => slide s t σ u (strandEquiv s t j).1 (strandEquiv s t j).2 where
  width_pos := two_pos
  height_pos := hζ
  contDiff j := (contDiff_slide hσ _ _).comp (contDiff_const.prodMk contDiff_id)
  mem j z _ := slide_mem hσ hu _ (strandEquiv s t j).1.2 z
  bot j := by
    simp only [slide, hσ.bot 2 0 le_rfl, hσ.bot 0 0 le_rfl]
    simp
  top j := by
    simp only [slide, hσ.top 2 ζ le_rfl, hσ.top 0 ζ le_rfl]
    simp
  inj j k z _ h := by
    obtain ⟨h1, h2⟩ := slide_injective hσ hu (strandEquiv s t j).1.2 (strandEquiv s t k).1.2 h
    exact (strandEquiv s t).injective (Prod.ext (Fin.ext h1) h2)

/-- The strands of the pairs `l` of `n` pairs, with their directions. -/
def strandList (l : List ℕ) (n : ℕ) (c : ℝ) : List (ℝ × Bool) :=
  l.flatMap fun i => [(2 / 3 * place n i false + c, true), (2 / 3 * place n i true + c, false)]

theorem mem_strandList {l : List ℕ} {n : ℕ} {c : ℝ} {p : ℝ × Bool} :
    p ∈ strandList l n c ↔ ∃ i ∈ l, ∃ e, p = (2 / 3 * place n i e + c, !e) := by
  simp [strandList]

theorem pairwise_strandList {l : List ℕ} (hl : l.Pairwise (· < ·)) (n : ℕ) (c : ℝ) :
    (strandList l n c).Pairwise fun a b => a.1 < b.1 := by
  refine List.pairwise_flatMap.2 ⟨fun i _ => ?_, hl.imp fun {i k} hik a ha b hb => ?_⟩
  · simp [place_false_lt_true]
  · have h1 := place_lt (n := n) hik
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h1]

theorem map_snd_strandList (l : List ℕ) (n : ℕ) (c : ℝ) :
    (strandList l n c).map Prod.snd = (List.replicate l.length [true, false]).flatten := by
  rw [strandList, List.map_flatMap, List.flatMap_def]
  simp [List.map_const']

/-- At the end of the path of braids a cable of parallel strands passes a block of vertical
ones. -/
theorem isCablePass (hζ : 0 < ζ) (hσ : AreStages ζ σ) :
    IsCablePass 2 ζ ([] ++ strandList (List.range' s t) (s + t) (2 / 3) ++ [])
      (strandList (List.range s) (s + t) 0)
      fun z => (4 / 3 * σ 1 z, (σ 2 z - σ 0 z) / 2) where
  width_pos := two_pos
  height_pos := hζ
  sorted := by
    rw [List.nil_append, List.append_nil]
    exact pairwise_strandList (List.pairwise_lt_range' ..) _ _
  strand_mem a ha := by
    rw [List.nil_append, List.append_nil] at ha
    obtain ⟨i, hi, e, rfl⟩ := mem_strandList.1 ha
    have h1 := place_pos (s + t) i e
    have h2 := place_lt_one (List.mem_range'_1.1 hi).2 e
    constructor <;> dsimp only <;> linarith
  cable_sorted := pairwise_strandList List.pairwise_lt_range _ _
  contDiff := (contDiff_const.mul (hσ.contDiff 1)).prodMk
    (((hσ.contDiff 2).sub (hσ.contDiff 0)).div_const 2)
  mem z _ o ho := by
    obtain ⟨i, hi, e, rfl⟩ := mem_strandList.1 ho
    have h1 := place_pos (s + t) i e
    have h2 := place_lt_one (n := s + t) ((List.mem_range.1 hi).trans_le le_self_add) e
    have h3 := hσ.mem 0 z
    have h4 := hσ.mem 1 z
    have h5 := hσ.mem 2 z
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  bot := by simp [hσ.bot 2 0 le_rfl, hσ.bot 0 0 le_rfl]
  top := by simp [hσ.top 2 ζ le_rfl, hσ.top 0 ζ le_rfl]
  front z _ a ha o ho h := by
    rw [List.nil_append, List.append_nil] at ha
    obtain ⟨i, hi, e, rfl⟩ := mem_strandList.1 ha
    obtain ⟨k, hk, f, rfl⟩ := mem_strandList.1 ho
    have h1 := place_lt_one (List.mem_range'_1.1 hi).2 e
    have h2 := place_lt (n := s + t) ((List.mem_range.1 hk).trans_le (List.mem_range'_1.1 hi).1) f e
    have h3 := place_pos (s + t) k f
    dsimp only at h ⊢
    have h4 : σ 0 z = 1 := hσ.next 0 z fun h0 => by
      have h0' : σ 1 z = 0 := h0
      rw [h0'] at h
      linarith
    have h5 : σ 2 z = 0 := by_contra fun h0 => by
      have h0' : σ 1 z = 1 := hσ.next 1 z h0
      rw [h0'] at h
      linarith
    rw [h4, h5]
    norm_num

/-- The strands at the end of the path of braids, as a cable and a block. -/
theorem exists_slide_one_iff {z : ℝ} {p : ℝ × ℝ} :
    (∃ j, p = slide s t σ 1 (strandEquiv s t j).1 (strandEquiv s t j).2 z) ↔
      (∃ a ∈ [] ++ strandList (List.range' s t) (s + t) (2 / 3) ++ [], p.1 = a.1 ∧ p.2 = 0) ∨
        ∃ o ∈ strandList (List.range s) (s + t) 0,
          p.1 = 4 / 3 * σ 1 z + o.1 ∧ p.2 = (σ 2 z - σ 0 z) / 2 := by
  rw [List.nil_append, List.append_nil]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨⟨i, hi⟩, e⟩ := strandEquiv s t j
    by_cases his : i < s
    · refine Or.inr ⟨_, mem_strandList.2 ⟨i, List.mem_range.2 his, e, rfl⟩, ?_, ?_⟩
      · simp only [slide, if_pos his]
        ring
      · simp only [slide, if_pos his]
    · refine Or.inl ⟨_, mem_strandList.2 ⟨i, List.mem_range'_1.2 ⟨not_lt.1 his, hi⟩, e, rfl⟩,
        ?_, ?_⟩
      · simp only [slide, if_neg his]
        ring
      · simp only [slide, if_neg his]
  · rintro (⟨a, ha, h1, h2⟩ | ⟨a, ha, h1, h2⟩)
    · obtain ⟨i, hi, e, rfl⟩ := mem_strandList.1 ha
      obtain ⟨his, hi⟩ := List.mem_range'_1.1 hi
      refine ⟨(strandEquiv s t).symm (⟨i, hi⟩, e), ?_⟩
      rw [Equiv.apply_symm_apply]
      refine Prod.ext (h1.trans ?_) (h2.trans ?_)
      · simp only [slide, if_neg his.not_gt]
        ring
      · simp only [slide, if_neg his.not_gt]
    · obtain ⟨i, hi, e, rfl⟩ := mem_strandList.1 ha
      have his := List.mem_range.1 hi
      refine ⟨(strandEquiv s t).symm (⟨i, his.trans_le le_self_add⟩, e), ?_⟩
      rw [Equiv.apply_symm_apply]
      refine Prod.ext (h1.trans ?_) (h2.trans ?_)
      · simp only [slide, if_pos his]
        ring
      · simp only [slide, if_pos his]

/-- The abscissas and directions of the strands at the end of the path of braids. -/
theorem mem_strandList_or_iff {z c : ℝ} (hc : 4 / 3 * σ 1 z = c) {a : ℝ × Bool} :
    a ∈ strandList (List.range s) (s + t) c ∨ a ∈ strandList (List.range' s t) (s + t) (2 / 3) ↔
      ∃ j, a = ((slide s t σ 1 (strandEquiv s t j).1 (strandEquiv s t j).2 z).1,
        !(strandEquiv s t j).2) := by
  constructor
  · rintro (ha | ha)
    · obtain ⟨i, hi, e, rfl⟩ := mem_strandList.1 ha
      have his := List.mem_range.1 hi
      refine ⟨(strandEquiv s t).symm (⟨i, his.trans_le le_self_add⟩, e), ?_⟩
      rw [Equiv.apply_symm_apply, ← hc]
      simp only [slide, if_pos his]
      refine Prod.ext ?_ rfl
      dsimp only
      ring
    · obtain ⟨i, hi, e, rfl⟩ := mem_strandList.1 ha
      obtain ⟨his, hi⟩ := List.mem_range'_1.1 hi
      refine ⟨(strandEquiv s t).symm (⟨i, hi⟩, e), ?_⟩
      rw [Equiv.apply_symm_apply]
      simp only [slide, if_neg his.not_gt]
      refine Prod.ext ?_ rfl
      dsimp only
      ring
  · rintro ⟨j, rfl⟩
    obtain ⟨⟨i, hi⟩, e⟩ := strandEquiv s t j
    by_cases his : i < s
    · refine Or.inl (mem_strandList.2 ⟨i, List.mem_range.2 his, e, ?_⟩)
      simp only [slide, if_pos his, ← hc]
      refine Prod.ext ?_ rfl
      dsimp only
      ring
    · refine Or.inr (mem_strandList.2 ⟨i, List.mem_range'_1.2 ⟨not_lt.1 his, hi⟩, e, ?_⟩)
      simp only [slide, if_neg his]
      refine Prod.ext ?_ rfl
      dsimp only
      ring

/-- The class of the braid at the end of the path. -/
theorem isClassOf_slide_one (hζ : 0 < ζ) (hσ : AreStages ζ σ) :
    (FramedHom.stacking.wordClass (RibbonCat.braidSlabs []
      (List.replicate s [true, false]).flatten (List.replicate t [true, false]).flatten [])
      (RibbonCat.isPath_braidSlabs _ _ _ _)).IsClassOf
      (FramedTangleB.graphBraid (isGraphBraid_slide (s := s) (t := t) hζ hσ ⟨zero_le_one, le_rfl⟩)
        (isGraphFraming_zero ζ) fun j => !(strandEquiv s t j).2) := by
  have hK := map_snd_strandList (List.range s) (s + t) 0
  have hB := map_snd_strandList (List.range' s t) (s + t) (2 / 3)
  rw [List.length_range] at hK
  rw [List.length_range'] at hB
  have hY := isGraphBraid_slide (s := s) (t := t) hζ hσ (u := 1) ⟨zero_le_one, le_rfl⟩
  have h0 : σ 1 0 = 0 := hσ.bot 1 0 le_rfl
  have h1 : σ 1 ζ = 1 := hσ.top 1 ζ le_rfl
  have key := FramedHom.stacking.isClassOf_braidSlabs (L := []) (R := [])
    (FramedTangleB.graphBraid_isBlackboard hY fun j => !(strandEquiv s t j).2)
    (isCablePass (s := s) (t := t) hζ hσ) (fun P => ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · exact FramedHom.stacking.isClassOf_wordClass_cast _ _ (by rw [hK, hB]; rfl)
      (by rw [hK, hB]; rfl) (by rw [hK, hB]; rfl) key
  · rw [FramedTangleB.graphBraid_toTangleB, hY.mem_carrier_tangle]
    refine Iff.trans ?_ (and_congr_right fun _ => exists_slide_one_iff (p := (P.1, P.2.1)))
    constructor
    · rintro ⟨j, z, hz, rfl⟩
      exact ⟨hz, j, rfl⟩
    · rintro ⟨hz, j, h⟩
      exact ⟨j, P.2.2, hz, by rw [← h]⟩
  · show 4 / 3 * σ 1 0 < 4 / 3 * σ 1 ζ
    rw [h0, h1]
    norm_num
  · exact fun a ha => absurd ha List.not_mem_nil
  · intro a ha o ho
    show 4 / 3 * σ 1 0 + o.1 < a.1 ∧ a.1 < 4 / 3 * σ 1 ζ + o.1
    rw [h0, h1]
    obtain ⟨i, hi, e, rfl⟩ := mem_strandList.1 ha
    obtain ⟨k, hk, f, rfl⟩ := mem_strandList.1 ho
    have h2 := place_lt_one (List.mem_range'_1.1 hi).2 e
    have h3 := place_lt (n := s + t) ((List.mem_range.1 hk).trans_le (List.mem_range'_1.1 hi).1) f e
    have h4 := place_pos (s + t) k f
    constructor <;> dsimp only <;> linarith
  · exact fun a ha => absurd ha List.not_mem_nil
  · have hl : (strandList (List.range s) (s + t) 0 ++
        strandList (List.range' s t) (s + t) (2 / 3)).Pairwise fun a b => a.1 < b.1 := by
      refine List.pairwise_append.2 ⟨pairwise_strandList List.pairwise_lt_range _ _,
        pairwise_strandList (List.pairwise_lt_range' ..) _ _, fun a ha b hb => ?_⟩
      obtain ⟨i, hi, e, rfl⟩ := mem_strandList.1 ha
      obtain ⟨k, hk, f, rfl⟩ := mem_strandList.1 hb
      have := place_lt (n := s + t) ((List.mem_range.1 hi).trans_le (List.mem_range'_1.1 hk).1) e f
      dsimp only
      linarith
    refine (IsLevelWord.eq_botWord (hY.isLevelWord_tangle_of_list
      (fun j => !(strandEquiv s t j).2) ⟨le_rfl, hζ.le⟩ (fun i k e => hY.inj i k 0 ⟨le_rfl, hζ.le⟩
        (Prod.ext e ((hY.bot i).trans (hY.bot k).symm))) hl fun a => ?_)).symm.trans (by simp)
    rw [List.mem_append]
    exact mem_strandList_or_iff (by rw [h0, mul_zero])
  · have hl : (strandList (List.range' s t) (s + t) (2 / 3) ++
        strandList (List.range s) (s + t) (4 / 3)).Pairwise fun a b => a.1 < b.1 := by
      refine List.pairwise_append.2 ⟨pairwise_strandList (List.pairwise_lt_range' ..) _ _,
        pairwise_strandList List.pairwise_lt_range _ _, fun a ha b hb => ?_⟩
      obtain ⟨i, hi, e, rfl⟩ := mem_strandList.1 ha
      obtain ⟨k, hk, f, rfl⟩ := mem_strandList.1 hb
      have h2 := place_lt_one (List.mem_range'_1.1 hi).2 e
      have h3 := place_pos (s + t) k f
      dsimp only
      linarith
    refine (IsLevelWord.eq_topWord (hY.isLevelWord_tangle_of_list
      (fun j => !(strandEquiv s t j).2) ⟨hζ.le, le_rfl⟩ (fun i k e => hY.inj i k ζ ⟨hζ.le, le_rfl⟩
        (Prod.ext e ((hY.top i).trans (hY.top k).symm))) hl fun a => ?_)).symm.trans ?_
    · rw [List.mem_append, or_comm]
      exact mem_strandList_or_iff (by rw [h1, mul_one])
    · simp only [List.map_append, map_snd_strandList, List.map_nil, List.nil_append,
        List.append_nil]

end ExchangeBraid

open ExchangeBraid in
/-- **The class of the exchange braid.** The framed braid in which the first `s` pairs of strands
pass in front of the last `t` is a member of the braiding of the two words. -/
theorem isMember_braiding_of_exchangeStrand {s t a k : ℕ} {ζ : ℝ} (hζ : 0 < ζ)
    {σ : Fin 3 → ℝ → ℝ} (hσ : AreStages ζ σ) {X : FramedTangleB a k} (hw : X.width = 2)
    (hh : X.height = ζ)
    (hoc : X.toTangleB.orientedCarrier =
      ⋃ (i : Fin (s + t)) (e : Bool), Curve.graphRays ζ (exchangeStrand s t σ i e) (!e))
    (hfr : X.framing =
      ⋃ (i : Fin (s + t)) (e : Bool), Curve.graphFrames ζ (exchangeStrand s t σ i e) fun _ => 0) :
    FT.IsMember (β_ (FT.of (List.replicate s [true, false]).flatten)
      (FT.of (List.replicate t [true, false]).flatten)).hom X := by
  have h0 := isGraphBraid_slide (s := s) (t := t) hζ hσ (u := 0) ⟨le_rfl, zero_le_one⟩
  have h1 := isGraphBraid_slide (s := s) (t := t) hζ hσ (u := 1) ⟨zero_le_one, le_rfl⟩
  have hiso := FramedTangleB.freeEndIsotopic_graphBraid
    (fun u j => slide s t σ u (strandEquiv s t j).1 (strandEquiv s t j).2) (fun _ _ _ => 0)
    (fun j => contDiff_slide hσ _ _) (fun _ => contDiff_const)
    (fun u hu => isGraphBraid_slide hζ hσ hu) (fun _ _ => isGraphFraming_zero ζ)
    (fun j => !(strandEquiv s t j).2) h0 (isGraphFraming_zero ζ) h1 (isGraphFraming_zero ζ)
  have hcl := (isClassOf_slide_one (s := s) (t := t) hζ hσ).of_freeEndIsotopic hiso.symm
  have hX := hcl.of_graphBraid_sets hw hh (hoc.trans ?_) (hfr.trans ?_)
  · have hp : Autonomous.WordCat.IsPath
        ((List.replicate s [true, false]).flatten ++ (List.replicate t [true, false]).flatten)
        (RibbonCat.braidSlabs [] (List.replicate s [true, false]).flatten
          (List.replicate t [true, false]).flatten [])
        ((List.replicate t [true, false]).flatten ++ (List.replicate s [true, false]).flatten) :=
      RibbonCat.isPath_cast (RibbonCat.isPath_braidSlabs _ _ _ _) (by simp) (by simp)
    have hb : FT.braid true (List.replicate s [true, false]).flatten
        (List.replicate t [true, false]).flatten = FramedHom.stacking.wordClass _ hp :=
      (FT.classFunctor_map_braiding_hom _ _).symm.trans (FramedHom.stacking.real_ofWord _ hp)
    show FramedHom.IsClassOf (FT.braid true _ _) X
    rw [hb]
    exact FramedHom.stacking.isClassOf_wordClass_cast _ _ rfl
      (by rw [List.nil_append, List.append_nil]; rfl)
      (by rw [List.nil_append, List.append_nil]; rfl) hX
  · simp only [slide_zero]
    exact (iUnion_prod' _).symm.trans ((strandEquiv s t).iSup_comp
      (g := fun p : Fin (s + t) × Bool =>
        Curve.graphRays ζ (exchangeStrand s t σ p.1 p.2) !p.2)).symm
  · simp only [slide_zero]
    exact (iUnion_prod' _).symm.trans ((strandEquiv s t).iSup_comp
      (g := fun p : Fin (s + t) × Bool => Curve.graphFrames ζ (exchangeStrand s t σ p.1 p.2)
        fun _ => 0)).symm

end FurtherTheory
