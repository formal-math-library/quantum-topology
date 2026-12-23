/-
The directed segments of a drawn web whose ends go on for ever.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.CarriedStrands
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Signature
import Canon.Lemmas.Skein.Spider.PlaneGraph.PlaneDrawing

/-!
# The segments of a drawn web

A web drawn by layers consists of straight strands.  They are cut in the middle of every layer, so
that every segment goes from a line between two layers to the middle of a layer.  The ends go on
for ever.

* `FoamCat.Sl2.webSegments`: the segments of a drawn web.
* `FoamCat.Sl2.isEmbedded_webSegments`: they meet only in common ends.
-/

open Set Skein Skein.WebDrawing Skein.PlanarWebSignature

noncomputable section

namespace FoamCat.Sl2

/-! ### Half layers -/

/-- The place in the middle of a layer to which the strand number `i` of one side goes. On this side
the piece has `m` legs and on the other side `n`, and there are `a` strands on its left. -/
def middle (a m n i : ℕ) : ℝ :=
  if i < a then i else if i < a + m then a + (m + n - 1) / 2 else i + (n - m) / 2

variable {a m n r i i' : ℕ}

/-- The strands keep their order, and only legs come together. -/
theorem middle_le (h : i < i') :
    middle a m n i ≤ middle a m n i' ∧ (middle a m n i = middle a m n i' → a ≤ i ∧ i' < a + m) := by
  have h₀ : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold middle
  rcases lt_or_ge i a with h₁ | h₁
  · have h₂ : (i : ℝ) + 1 ≤ a := by exact_mod_cast h₁
    rw [if_pos h₁]
    split_ifs with h₃ h₄
    · exact ⟨by linarith, fun h => by linarith⟩
    · have h₅ : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      exact ⟨by linarith, fun h => by linarith⟩
    · have h₅ : (a + m : ℝ) ≤ i' := by exact_mod_cast not_lt.1 h₄
      exact ⟨by linarith, fun h => by linarith⟩
  · rw [if_neg h₁.not_gt, if_neg (show ¬i' < a by omega)]
    split_ifs with h₂ h₃ h₃
    · exact ⟨le_rfl, fun _ => ⟨h₁, h₃⟩⟩
    · have h₅ : (a + m : ℝ) ≤ i' := by exact_mod_cast not_lt.1 h₃
      exact ⟨by linarith, fun h => by linarith⟩
    · omega
    · exact ⟨by linarith, fun h => by linarith⟩

/-- A drawn layer in two halves. -/
theorem mem_slab_iff_middle (h : 0 < m + n) {z : ℂ} : z ∈ slab a m n r ↔
    (z.im ∈ Icc (-2 : ℝ) (-1) ∧ ∃ i < a + m + r,
      z.re = (-1 - z.im) * i + (z.im + 2) * middle a m n i) ∨
    z.im ∈ Icc (-1 : ℝ) 0 ∧ ∃ i < a + n + r,
      z.re = (z.im + 1) * i - z.im * middle a n m i := by
  have hl {m n i : ℕ} (h : i < a) : middle a m n i = i := if_pos h
  have hc {m n i : ℕ} (h : i < m) : middle a m n (a + i) = a + (m + n - 1) / 2 := by
    rw [middle, if_neg (by omega), if_pos (by omega)]
  have hr {m n i : ℕ} : middle a m n (a + m + i) = (a + m + i : ℕ) + (n - m) / 2 := by
    rw [middle, if_neg (by omega), if_neg (by omega)]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨i, hi, e⟩ | ⟨i, hi, e⟩ | ⟨i, hi, h₃, e⟩ | ⟨i, hi, h₃, e⟩ | ⟨h₃, e⟩⟩
    · rcases le_total z.im (-1) with h | h
      · exact .inl ⟨⟨h₁, h⟩, i, by omega, by rw [hl hi, e]; ring⟩
      · exact .inr ⟨⟨h, h₂⟩, i, by omega, by rw [hl hi, e]; ring⟩
    · rcases le_total z.im (-1) with h | h
      · exact .inl ⟨⟨h₁, h⟩, a + m + i, by omega, by rw [hr, e]; push_cast; ring⟩
      · exact .inr ⟨⟨h, h₂⟩, a + n + i, by omega, by rw [hr, e]; push_cast; ring⟩
    · exact .inl ⟨⟨h₁, h₃⟩, a + i, by omega, by rw [hc hi, e]; push_cast; ring⟩
    · exact .inr ⟨⟨h₃, h₂⟩, a + i, by omega, by rw [hc hi, e]; push_cast; ring⟩
    · rcases m.eq_zero_or_pos with rfl | hm
      · exact .inr ⟨⟨h₃.ge, h₂⟩, a + 0, by omega, by rw [hc (by omega), e, h₃]; push_cast; ring⟩
      · exact .inl ⟨⟨h₁, h₃.le⟩, a + 0, by omega, by rw [hc hm, e, h₃]; push_cast; ring⟩
  · rintro (⟨⟨h₁, h₂⟩, i, hi, e⟩ | ⟨⟨h₁, h₂⟩, i, hi, e⟩)
    · refine ⟨⟨h₁, by linarith⟩, ?_⟩
      rcases lt_or_ge i a with h₃ | h₃
      · exact .inl ⟨i, h₃, by rw [e, hl h₃]; ring⟩
      rcases lt_or_ge i (a + m) with h₄ | h₄
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₃
        exact .inr (.inr (.inl ⟨i, by omega, h₂, by rw [e, hc (by omega)]; push_cast; ring⟩))
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₄
        exact .inr (.inl ⟨i, by omega, by rw [e, hr]; push_cast; ring⟩)
    · refine ⟨⟨by linarith, h₂⟩, ?_⟩
      rcases lt_or_ge i a with h₃ | h₃
      · exact .inl ⟨i, h₃, by rw [e, hl h₃]; ring⟩
      rcases lt_or_ge i (a + n) with h₄ | h₄
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₃
        exact .inr (.inr (.inr (.inl ⟨i, by omega, h₁, by rw [e, hc (by omega)]; push_cast; ring⟩)))
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₄
        exact .inr (.inl ⟨i, by omega, by rw [e, hr]; push_cast; ring⟩)

/-! ### The segments -/

variable (s : List webSignature.Colour) (d : List webSignature.Layer)

/-- The colour of the strand number `i` at the level number `L`, or `0` if there is none. Below the
first layer and above the last one the strands go on. -/
def strandColour (L : ℤ) (i : ℕ) : ℤ :=
  (wordLabels (levelWord s d (min L.toNat d.length))).getD i 0

/-- The number of strands on the left of the piece of a layer, and the numbers of its lower and
upper legs. They are zero if there is no such layer. -/
def layerShape (L : ℤ) : ℕ × ℕ × ℕ :=
  if 0 ≤ L then d[L.toNat]?.elim 0 fun x => (x.1.length, x.2.1.dom.length, x.2.1.cod.length) else 0

/-- The place of the strand number `i` of the level number `L` in the middle of the layer above or
below. -/
def layerMiddle (L : ℤ) (i : ℕ) : Bool → ℝ
  | true => middle (layerShape d L).1 (layerShape d L).2.1 (layerShape d L).2.2 i
  | false => middle (layerShape d (L - 1)).1 (layerShape d (L - 1)).2.2 (layerShape d (L - 1)).2.1 i

/-- The strand number `i` of the level number `L`, from its level to the middle of the layer above
or below. -/
def halfStrand (e : ℤ × ℕ × Bool) (y : ℝ) : ℝ × ℝ :=
  ((1 - y) * e.2.1 + y * layerMiddle d e.1 e.2.1 e.2.2,
    2 * (e.1 - d.length) + bif e.2.2 then y else -y)

/-- The segments of a drawn web, from a level to the middle of the layer above or below. A segment
with a positive colour is directed down. -/
def webSegments : ThickSegments where
  Index := {e : ℤ × ℕ × Bool // strandColour s d e.1 e.2.1 ≠ 0}
  tail e := halfStrand d e.1
    (if decide (0 < strandColour s d e.1.1 e.1.2.1) = e.1.2.2 then 1 else 0)
  head e := halfStrand d e.1
    (if decide (0 < strandColour s d e.1.1 e.1.2.1) = e.1.2.2 then 0 else 1)
  thickness e := (strandColour s d e.1.1 e.1.2.1).natAbs

variable {s d} {e f : (webSegments s d).Index}

/-- A label in a word. -/
theorem getD_wordLabels_ne_zero_iff {w : List webSignature.Colour} {i : ℕ} :
    (wordLabels w).getD i 0 ≠ 0 ↔ i < w.length := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge i w.length with h | h
  · refine iff_of_true ?_ h
    rw [List.getElem?_eq_getElem (by rwa [length_wordLabels]), Option.getD_some]
    exact wordLabels_ne_zero _ (List.getElem_mem _)
  · rw [List.getElem?_eq_none (by rwa [length_wordLabels])]
    simpa using h

/-- The strands of a level. -/
theorem strandColour_ne_zero_iff {L : ℤ} {i : ℕ} :
    strandColour s d L i ≠ 0 ↔ i < (levelWord s d (min L.toNat d.length)).length :=
  getD_wordLabels_ne_zero_iff

/-- The points of a segment. -/
theorem point_webSegments (t : ℝ) : (webSegments s d).point e t = halfStrand d e.1
    (if decide (0 < strandColour s d e.1.1 e.1.2.1) = e.1.2.2 then 1 - t else t) := by
  have h (a b : ℝ) : AffineMap.lineMap (halfStrand d e.1 a) (halfStrand d e.1 b) t =
      halfStrand d e.1 ((1 - t) * a + t * b) := by
    obtain ⟨⟨L, i, σ⟩, -⟩ := e
    refine Prod.ext ?_ ?_
    · simp only [halfStrand, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst,
        smul_eq_mul]
      ring
    · cases σ <;>
        simp only [halfStrand, AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul, cond_true, cond_false] <;> ring
  refine (h _ _).trans (congrArg _ ?_)
  split_ifs <;> ring

/-- The points of a segment. -/
theorem mem_carrier_webSegments {p : ℝ × ℝ} : p ∈ (webSegments s d).carrier e ↔
    ∃ y ∈ Icc (0 : ℝ) 1, halfStrand d e.1 y = p := by
  rw [ThickSegments.mem_carrier]
  simp only [point_webSegments]
  split_ifs
  · constructor <;> rintro ⟨t, ⟨h₀, h₁⟩, rfl⟩
    · exact ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩
    · exact ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [sub_sub_cancel]⟩
  · rfl

/-- Inside a segment the heights are no integers. -/
theorem snd_point_ne_intCast {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (N : ℤ) :
    ((webSegments s d).point e u).2 ≠ N := by
  obtain ⟨y, ⟨h0, h1⟩, hy⟩ : ∃ y ∈ Ioo (0 : ℝ) 1,
      (webSegments s d).point e u = halfStrand d e.1 y := by
    rw [point_webSegments]
    split_ifs
    exacts [⟨_, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩, ⟨u, hu, rfl⟩]
  rw [hy]
  intro hN
  rcases hσ : e.1.2.2 <;> simp only [halfStrand, hσ, cond_true, cond_false] at hN
  · have h₁ : (0 : ℝ) < 2 * (e.1.1 - d.length) - N ∧ (2 * (e.1.1 - d.length) - N : ℝ) < 1 := by
      constructor <;> linarith
    have h₂ : 0 < 2 * (e.1.1 - d.length) - N ∧ 2 * (e.1.1 - d.length) - N < 1 := by
      exact_mod_cast h₁
    omega
  · have h₁ : (0 : ℝ) < N - 2 * (e.1.1 - d.length) ∧ (N - 2 * (e.1.1 - d.length) : ℝ) < 1 := by
      constructor <;> linarith
    have h₂ : 0 < N - 2 * (e.1.1 - d.length) ∧ N - 2 * (e.1.1 - d.length) < 1 := by
      exact_mod_cast h₁
    omega

/-- The strands of one level on one side of it keep their order, and only legs come together. -/
theorem layerMiddle_le (d : List webSignature.Layer) (L : ℤ) {i i' : ℕ} (h : i < i') (σ : Bool) :
    layerMiddle d L i σ ≤ layerMiddle d L i' σ := by
  cases σ <;> exact (middle_le h).1

/-- Different segments meet in common ends. -/
theorem eq_of_halfStrand_eq {e f : ℤ × ℕ × Bool} (hef : e ≠ f) {y y' : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) (h : halfStrand d e y = halfStrand d f y') :
    y = 0 ∧ y' = 0 ∨ y = 1 ∧ y' = 1 := by
  obtain ⟨L, i, σ⟩ := e
  obtain ⟨L', i', σ'⟩ := f
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  simp only [halfStrand] at h₁ h₂
  obtain ⟨h₀, h₃⟩ := hy
  obtain ⟨h₀', h₃'⟩ := hy'
  have hlt {M M' : ℤ} (h : M < M') : (M : ℝ) + 1 ≤ M' := by exact_mod_cast h
  have key {M M' : ℤ} {x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (h₃ : x ≤ 1) (h₃' : x' ≤ 1)
      (h : (2 * M + x : ℝ) = 2 * M' - x') : x = 0 ∧ x' = 0 ∨ x = 1 ∧ x' = 1 := by
    rcases lt_or_ge M M' with h₄ | h₄
    · have := hlt h₄
      exact .inr ⟨by linarith, by linarith⟩
    · have : (M' : ℝ) ≤ M := by exact_mod_cast h₄
      exact .inl ⟨by linarith, by linarith⟩
  by_cases hs : σ = σ'
  swap
  · cases σ <;> cases σ' <;> simp only [cond_true, cond_false, not_true_eq_false] at hs h₂
    · exact (key h₀' h₀ h₃' h₃ (M := L') (M' := L) (by linarith)).imp And.symm And.symm
    · exact key h₀ h₀' h₃ h₃' (M := L) (M' := L') (by linarith)
  subst hs
  obtain rfl : L = L' := by
    rcases lt_trichotomy L L' with h₄ | h₄ | h₄
    · have := hlt h₄
      cases σ <;> simp only [cond_true, cond_false] at h₂ <;> linarith
    · exact h₄
    · have := hlt h₄
      cases σ <;> simp only [cond_true, cond_false] at h₂ <;> linarith
  obtain rfl : y = y' := by
    cases σ <;> simp only [cond_true, cond_false] at h₂ <;> linarith
  have key' {i i' : ℕ} (h : i < i') (h₁ : (1 - y) * i + y * layerMiddle d L i σ =
      (1 - y) * i' + y * layerMiddle d L i' σ) : y = 1 := by
    have h₄ := mul_le_mul_of_nonneg_left (layerMiddle_le d L h σ) h₀
    have h₅ : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
    nlinarith
  have hne : i ≠ i' := fun h => hef (by rw [h])
  have : y = 1 := hne.lt_or_gt.elim (fun h => key' h h₁) fun h => key' h h₁.symm
  exact .inr ⟨this, this⟩

/-- The two ends of a segment. -/
theorem ends_webSegments (e : (webSegments s d).Index) :
    ({(webSegments s d).tail e, (webSegments s d).head e} : Set (ℝ × ℝ)) =
      {halfStrand d e.1 0, halfStrand d e.1 1} := by
  unfold webSegments
  dsimp only
  split_ifs
  exacts [pair_comm .., rfl]

/-- **The segments of a drawn web meet only in common ends.** -/
theorem isEmbedded_webSegments (s : List webSignature.Colour) (d : List webSignature.Layer) :
    (webSegments s d).IsEmbedded where
  locallyFinite := by
    intro z
    refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, (((finite_Icc
      ⌊z.2 / 2 + d.length - 1⌋ ⌈z.2 / 2 + d.length + 1⌉).biUnion fun L _ => ((finite_Iio
        (levelWord s d (min L.toNat d.length)).length).prod finite_univ).image
          (Prod.mk L)).preimage Subtype.val_injective.injOn).subset fun e ⟨w, hw, hwz⟩ => ?_⟩
    obtain ⟨y, ⟨h₀, h₁⟩, rfl⟩ := mem_carrier_webSegments.1 hw
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt,
      abs_lt] at hwz
    obtain ⟨⟨L, i, σ⟩, he⟩ := e
    obtain ⟨-, h₂, h₃⟩ := hwz
    have h₄ : z.2 - 2 < 2 * (L - d.length) ∧ 2 * (L - d.length) < z.2 + 2 := by
      cases σ <;> simp only [halfStrand, cond_true, cond_false] at h₂ h₃ <;>
        constructor <;> linarith
    simp only [mem_preimage, mem_iUnion]
    exact ⟨L, ⟨Int.floor_le_iff.2 (by linarith), Int.le_ceil_iff.2 (by linarith)⟩, (i, σ),
      ⟨strandColour_ne_zero_iff.1 he, trivial⟩, rfl⟩
  tail_ne_head e h := by
    have := congrArg Prod.snd h
    obtain ⟨⟨L, i, σ⟩, he⟩ := e
    unfold webSegments at this
    dsimp only [halfStrand] at this
    cases σ <;> split_ifs at this <;> simp at this
  meet e f hef := by
    rintro _ ⟨h, h'⟩
    obtain ⟨y, hy, rfl⟩ := mem_carrier_webSegments.1 h
    obtain ⟨y', hy', h''⟩ := mem_carrier_webSegments.1 h'
    rw [ends_webSegments, ends_webSegments]
    rcases eq_of_halfStrand_eq (fun h => hef (Subtype.ext h)) hy hy' h''.symm with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.inl rfl, .inl h''.symm⟩
    · exact ⟨.inr rfl, .inr h''.symm⟩

/-! ### The drawing -/

variable {t : List webSignature.Colour}

/-- The points of the segments, layer by layer. -/
theorem mem_support_webSegments {p : ℝ × ℝ} : p ∈ (webSegments s d).support ↔
    ∃ (N : ℤ) (y : ℝ), p.2 = 2 * (N + 1 - d.length) + y ∧
      (y ∈ Icc (-2 : ℝ) (-1) ∧ (∃ i, strandColour s d N i ≠ 0 ∧ p.1 = (-1 - y) * i + (y + 2) *
          middle (layerShape d N).1 (layerShape d N).2.1 (layerShape d N).2.2 i) ∨
        y ∈ Icc (-1 : ℝ) 0 ∧ ∃ i, strandColour s d (N + 1) i ≠ 0 ∧ p.1 = (y + 1) * i - y *
          middle (layerShape d N).1 (layerShape d N).2.2 (layerShape d N).2.1 i) := by
  rw [ThickSegments.support, mem_iUnion]
  simp only [mem_carrier_webSegments]
  constructor
  · rintro ⟨⟨⟨L, i, σ⟩, he⟩, y, ⟨h₀, h₁⟩, rfl⟩
    cases σ
    · refine ⟨L - 1, -y, ?_, .inr ⟨⟨by linarith, by linarith⟩, i, by rwa [sub_add_cancel], ?_⟩⟩
      · simp [halfStrand]
      · simp only [halfStrand, layerMiddle]
        ring
    · refine ⟨L, y - 2, ?_, .inl ⟨⟨by linarith, by linarith⟩, i, he, ?_⟩⟩
      · simp [halfStrand]
        ring
      · simp only [halfStrand, layerMiddle]
        ring
  · rintro ⟨N, y, h, ⟨⟨h₀, h₁⟩, i, hi, h'⟩ | ⟨⟨h₀, h₁⟩, i, hi, h'⟩⟩
    · refine ⟨⟨(N, i, true), hi⟩, y + 2, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
      · rw [h']
        simp only [halfStrand, layerMiddle]
        ring
      · rw [h]
        simp only [halfStrand, cond_true]
        ring
    · refine ⟨⟨(N + 1, i, false), hi⟩, -y, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
      · rw [h']
        simp only [halfStrand, layerMiddle, add_sub_cancel_right]
        ring
      · rw [h]
        simp only [halfStrand, cond_false]
        push_cast
        ring

/-- The shape of a layer. -/
theorem layerShape_natCast {j : ℕ} {x : webSignature.Layer} (hx : d[j]? = some x) :
    layerShape d j = (x.1.length, x.2.1.dom.length, x.2.1.cod.length) := by
  rw [layerShape, if_pos (by omega), Int.toNat_natCast, hx]
  rfl

/-- There are no other layers. -/
theorem layerShape_eq_zero {L : ℤ} (h : L < 0 ∨ d.length ≤ L) : layerShape d L = 0 := by
  rw [layerShape]
  split_ifs with h₀
  · rw [List.getElem?_eq_none (by omega)]
    rfl
  · rfl

/-- The strands at the levels of a layer. -/
theorem strandColour_layer (hd : webSignature.IsWeb s t d) {j : ℕ} {x : webSignature.Layer}
    (hx : d[j]? = some x) {i : ℕ} :
    strandColour s d j i = (wordLabels (x.1 ++ x.2.1.dom ++ x.2.2)).getD i 0 ∧
      strandColour s d (j + 1) i = (wordLabels (x.1 ++ x.2.1.cod ++ x.2.2)).getD i 0 := by
  have hj := (List.getElem?_eq_some_iff.1 hx).1
  constructor
  · rw [strandColour, Int.toNat_natCast, min_eq_left hj.le, levelWord_eq hd hx]
  · rw [strandColour, ← Nat.cast_succ, Int.toNat_natCast, min_eq_left hj, levelWord, hx]
    rfl

/-- The strands below all layers. -/
theorem strandColour_of_nonpos {L : ℤ} (h : L ≤ 0) {i : ℕ} :
    strandColour s d L i = (wordLabels s).getD i 0 := by
  rw [strandColour, Int.toNat_of_nonpos h, Nat.zero_min]
  rfl

/-- The strands above all layers. -/
theorem strandColour_of_ge (hd : webSignature.IsWeb s t d) {L : ℤ} (h : d.length ≤ L) {i : ℕ} :
    strandColour s d L i = (wordLabels t).getD i 0 := by
  rw [strandColour, min_eq_right (by omega), levelWord_length hd]

/-- The place of a strand that goes on. -/
theorem middle_zero (i : ℕ) : middle 0 0 0 i = i := by
  simp [middle]

/-- A piece has legs. -/
theorem length_legs_pos (p : webSignature.Piece) : 0 < p.dom.length + p.cod.length := by
  cases p with
  | cup c => simp [Piece.cod]
  | cap c => simp [Piece.dom]
  | vertex v =>
    obtain ⟨c₀, c₁, c₂, h, -⟩ := exists_legs v
    simp [Piece.cod, h]

/-- **The segments draw the web.** -/
theorem mem_planeDrawing_iff_mem_support (hd : webSignature.IsWeb s t d) {z : ℂ} :
    z ∈ planeDrawing s t d ↔ (z.re, z.im) ∈ (webSegments s d).support := by
  have hlayer {j : ℕ} {x : webSignature.Layer} (hx : d[j]? = some x) (y : ℝ)
      (hy : z.im = 2 * ((j : ℤ) + 1 - d.length) + y) :
      z - (2 * (j + 1) - 2 * d.length) * Complex.I ∈ drawLayer x ↔
        (y ∈ Icc (-2 : ℝ) (-1) ∧ (∃ i, strandColour s d j i ≠ 0 ∧ z.re = (-1 - y) * i + (y + 2) *
            middle (layerShape d j).1 (layerShape d j).2.1 (layerShape d j).2.2 i) ∨
          y ∈ Icc (-1 : ℝ) 0 ∧ ∃ i, strandColour s d (j + 1) i ≠ 0 ∧ z.re = (y + 1) * i - y *
            middle (layerShape d j).1 (layerShape d j).2.2 (layerShape d j).2.1 i) := by
    have e : (z - (2 * (j + 1) - 2 * d.length) * Complex.I).im = y := by
      simp [hy]
      ring
    have e' : (z - (2 * (j + 1) - 2 * d.length) * Complex.I).re = z.re := by simp
    have h := fun i => strandColour_layer hd hx (i := i)
    simp only [drawLayer_eq, mem_slab_iff_middle (length_legs_pos x.2.1), e, e',
      layerShape_natCast hx, (h _).1, (h _).2, getD_wordLabels_ne_zero_iff, List.length_append]
  have hray {N : ℤ} {w : List webSignature.Colour} (hN : N < 0 ∨ d.length ≤ N)
      (h₁ : ∀ i, strandColour s d N i = (wordLabels w).getD i 0)
      (h₂ : ∀ i, strandColour s d (N + 1) i = (wordLabels w).getD i 0) (y : ℝ) :
        (y ∈ Icc (-2 : ℝ) (-1) ∧ (∃ i, strandColour s d N i ≠ 0 ∧ z.re = (-1 - y) * i + (y + 2) *
            middle (layerShape d N).1 (layerShape d N).2.1 (layerShape d N).2.2 i) ∨
          y ∈ Icc (-1 : ℝ) 0 ∧ ∃ i, strandColour s d (N + 1) i ≠ 0 ∧ z.re = (y + 1) * i - y *
            middle (layerShape d N).1 (layerShape d N).2.2 (layerShape d N).2.1 i) ↔
        y ∈ Icc (-2 : ℝ) 0 ∧ ∃ k < w.length, z.re = k := by
    have e (i : ℕ) : (-1 - y) * i + (y + 2) * i = i := by ring
    have e' (i : ℕ) : (y + 1) * i - y * i = i := by ring
    simp only [layerShape_eq_zero hN, Prod.fst_zero, Prod.snd_zero, middle_zero, h₁, h₂,
      getD_wordLabels_ne_zero_iff, e, e', ← or_and_right]
    refine and_congr_left fun _ => ⟨?_, fun h => ?_⟩
    · rintro (h | h)
      exacts [⟨h.1, by linarith [h.2]⟩, ⟨by linarith [h.1], h.2⟩]
    · exact (le_total y (-1)).imp (fun h' => ⟨h.1, h'⟩) fun h' => ⟨h', h.2⟩
  rw [mem_support_webSegments, planeDrawing, mem_ofPred_eq, drawing, mem_foldl_iff]
  constructor
  · rintro (⟨j, x, hx, h⟩ | ⟨h₀, h⟩ | ⟨h₀, h⟩)
    · exact ⟨j, z.im - 2 * ((j : ℤ) + 1 - d.length), by ring, (hlayer hx _ (by ring)).1 h⟩
    · have h₁ := Int.floor_le (z.im / 2)
      have h₂ := Int.lt_floor_add_one (z.im / 2)
      have h₃ : 0 ≤ ⌊z.im / 2⌋ := Int.floor_nonneg.2 (by linarith)
      refine ⟨d.length + ⌊z.im / 2⌋, z.im - 2 * (⌊z.im / 2⌋ + 1), by push_cast; ring, ?_⟩
      exact (hray (.inr (by omega)) (fun i => strandColour_of_ge hd (by omega))
        (fun i => strandColour_of_ge hd (by omega)) _).2 ⟨⟨by linarith, by linarith⟩, h⟩
    · have h₁ := Int.ceil_lt_add_one (z.im / 2 + d.length)
      have h₂ := Int.le_ceil (z.im / 2 + d.length)
      have h₃ : ⌈z.im / 2 + d.length⌉ ≤ 0 := Int.ceil_le.2 (by push_cast; linarith)
      refine ⟨⌈z.im / 2 + d.length⌉ - 1, z.im - 2 * (⌈z.im / 2 + d.length⌉ - d.length),
        by push_cast; ring, ?_⟩
      exact (hray (.inl (by omega)) (fun i => strandColour_of_nonpos (by omega))
        (fun i => strandColour_of_nonpos (by omega)) _).2 ⟨⟨by linarith, by linarith⟩, h⟩
  · rintro ⟨N, y, hy, h⟩
    rcases lt_or_ge N 0 with hN | hN
    · obtain ⟨h₁, h₂⟩ := (hray (.inl hN) (fun i => strandColour_of_nonpos hN.le)
        (fun i => strandColour_of_nonpos (by omega)) _).1 h
      have : (N : ℝ) + 1 ≤ 0 := by exact_mod_cast hN
      exact .inr (.inr ⟨by linarith [h₁.2], h₂⟩)
    rcases le_or_gt (d.length : ℤ) N with hN' | hN'
    · obtain ⟨h₁, h₂⟩ := (hray (.inr hN') (fun i => strandColour_of_ge hd hN')
        (fun i => strandColour_of_ge hd (by omega)) _).1 h
      have : (d.length : ℝ) ≤ N := by exact_mod_cast hN'
      exact .inr (.inl ⟨by linarith [h₁.1], h₂⟩)
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hN
      have hx := List.getElem?_eq_getElem (show j < d.length by omega)
      exact .inl ⟨j, _, hx, (hlayer hx y hy).2 h⟩

end FoamCat.Sl2
