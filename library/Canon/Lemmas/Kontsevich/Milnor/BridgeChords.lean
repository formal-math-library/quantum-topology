/-
The chords of a tangle at a regular level are the pairs of the points of two edges of a string
picture that presents the tangle.
-/
import Canon.Lemmas.Kontsevich.Milnor.BridgeArcs
import Canon.Lemmas.Kontsevich.Milnor.WordFeet

/-!
# The chords of a presented tangle at a regular level

Let the string picture `M` present the tangle `T` with the arcs `(a e, b e)`, the edges being
numbered string after string.  At a height `t`, every edge `e` that has this height carries one
point of the tangle, `edgePoint M T a b e t`.  The points of the edges come in the order of the
edges, and on one edge in the order of their heights, or against it if the edge is descending.
Hence the horizontal chords of the tangle at a regular level are exactly the pairs of the points
of two edges `e < f` that have this height, each pair of edges giving a different chord.

A word of pairs of edges at decreasing heights gives a pairing of the Kontsevich integral; the
words of feet that record its chord diagram on the strings are the words `M.wordFeet w` of the
feet of the word along the strings.

## Main results

* `StringPicture.PresentsBy.toLex_edgePoint_lt_iff`: the order of the points of two edges.
* `StringPicture.PresentsBy.isChord_edgePoint`: the points of two edges form a chord.
* `StringPicture.PresentsBy.exists_edgePoint_of_isChord`: at a regular level every chord is one
  of them.
* `StringPicture.PresentsBy.edgePoint_injective`: different edges have different points at a
  height.
* `StringPicture.PresentsBy.isFeetOf_iff`: the feet of the pairing of a word.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

variable {m : ℕ}

namespace StringPicture

namespace PresentsBy

variable {M : StringPicture m} {T : TangleB m 0} {a b : Fin M.c → ℝ}

/-! ### The order of the points of the edges -/

/-- The order of the points of two edges at two of their heights: the point of the earlier edge
comes first, and on one edge the points come in the order of their heights if the edge is
ascending, and against it if the edge is descending. -/
theorem toLex_edgePoint_lt_iff (hP : M.PresentsBy T a b) (hmono : Monotone M.strand)
    {e e' : Fin M.c} {t t' : ℝ} (he : M.Alive e t) (he' : M.Alive e' t') :
    toLex (edgePoint M T a b e t) < toLex (edgePoint M T a b e' t') ↔
      e < e' ∨ (e = e' ∧ if M.up e then t < t' else t' < t) := by
  have hx := hP.edgeParam_mem he
  have hx' := hP.edgeParam_mem he'
  rw [Prod.Lex.toLex_lt_toLex]
  change M.strand e < M.strand e' ∨
    M.strand e = M.strand e' ∧ edgeParam M T a b e t < edgeParam M T a b e' t' ↔ _
  rcases lt_trichotomy e e' with h | h | h
  · simp only [h, true_or, iff_true]
    rcases (hmono h.le).lt_or_eq with hs | hs
    · exact Or.inl hs
    · exact Or.inr ⟨hs, hx.2.trans_le ((hP.le_of_lt hmono h hs).trans hx'.1.le)⟩
  · subst h
    simp only [lt_irrefl, false_or, true_and]
    have h1 := hP.arcHeight_edgeParam he
    have h2 := hP.arcHeight_edgeParam he'
    by_cases hu : M.up e = true
    · rw [if_pos hu, ← (hP.strictMonoOn_arcHeight hu).lt_iff_lt (Ioo_subset_Icc_self hx)
        (Ioo_subset_Icc_self hx'), h1, h2]
    · rw [if_neg hu, ← (hP.strictAntiOn_arcHeight (by simpa using hu)).lt_iff_gt
        (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hx), h1, h2]
  · have h3 : ¬ e < e' := not_lt.2 h.le
    simp only [h3, h.ne', false_and, or_self, iff_false, not_or, not_and, not_lt]
    refine ⟨hmono h.le, fun hs => ?_⟩
    exact (hx'.2.trans_le ((hP.le_of_lt hmono h hs.symm).trans hx.1.le)).le

/-- At one height the points of the edges come in the order of the edges. -/
theorem toLex_edgePoint_lt_iff_lt (hP : M.PresentsBy T a b) (hmono : Monotone M.strand)
    {e e' : Fin M.c} {t : ℝ} (he : M.Alive e t) (he' : M.Alive e' t) :
    toLex (edgePoint M T a b e t) < toLex (edgePoint M T a b e' t) ↔ e < e' := by
  rw [hP.toLex_edgePoint_lt_iff hmono he he']
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact h
    · split_ifs at h <;> exact absurd h (lt_irrefl _)
  · exact Or.inl

/-! ### The chords of the tangle at a regular level -/

/-- The point of an edge at one of its heights lies on the tangle. -/
theorem edgePoint_mem (hP : M.PresentsBy T a b) {e : Fin M.c} {t : ℝ} (he : M.Alive e t) :
    (edgePoint M T a b e t).2 ∈ Icc (0 : ℝ) 1 :=
  hP.mem_Icc_of_mem_Ioo (hP.edgeParam_mem he)

/-- The point of an edge at one of its heights has that height. -/
theorem arcHeight_edgePoint (hP : M.PresentsBy T a b) {e : Fin M.c} {t : ℝ} (he : M.Alive e t) :
    T.arcHeight (edgePoint M T a b e t).1 (edgePoint M T a b e t).2 = t :=
  hP.arcHeight_edgeParam he

/-- The points of two edges at a common height are the same only if the edges are. -/
theorem edgePoint_injective (hP : M.PresentsBy T a b) (hmono : Monotone M.strand)
    {e f : Fin M.c} {t : ℝ} (he : M.Alive e t) (hf : M.Alive f t)
    (h : edgePoint M T a b e t = edgePoint M T a b f t) : e = f := by
  have hs : M.strand e = M.strand f := congrArg Prod.fst h
  have hp : edgeParam M T a b e t = edgeParam M T a b f t := congrArg Prod.snd h
  exact hP.eq_of_mem_Ioo hmono hs (hP.edgeParam_mem he) (hp ▸ hP.edgeParam_mem hf)

/-- The points of two edges `e < f` at a common height are joined by a chord of the tangle. -/
theorem isChord_edgePoint (hP : M.PresentsBy T a b) (hmono : Monotone M.strand)
    {e f : Fin M.c} (hef : e < f) {t : ℝ} (he : M.Alive e t) (hf : M.Alive f t) :
    stringLinkIntegral.IsChord T t (edgePoint M T a b e t, edgePoint M T a b f t) :=
  ⟨hP.edgePoint_mem he, hP.edgePoint_mem hf, hP.arcHeight_edgePoint he,
    hP.arcHeight_edgePoint hf, (hP.toLex_edgePoint_lt_iff_lt hmono he hf).2 hef⟩

/-- A point of the tangle at a regular level is the point of an edge that has this height. -/
theorem exists_edgePoint_eq (hP : M.PresentsBy T a b) (hsurj : Function.Surjective M.strand)
    {t : ℝ} (ht : stringLinkIntegral.IsRegularLevel T t) {p : Fin m × ℝ}
    (hp : p.2 ∈ Icc (0 : ℝ) 1) (hh : T.arcHeight p.1 p.2 = t) :
    ∃ e : Fin M.c, M.Alive e t ∧ edgePoint M T a b e t = p := by
  obtain ⟨i, s⟩ := p
  have hs : s ∈ Ioo (0 : ℝ) 1 :=
    T.mem_Ioo_of_arcHeight_mem_Ioo i hp (by rw [hh]; exact ⟨ht.1, ht.2.1⟩)
  obtain ⟨e, rfl, hse⟩ := hP.exists_mem_Ioo_of_deriv_ne_zero hsurj i hs (ht.2.2 i s hp hh)
  have hal : M.Alive e t := hh ▸ hP.alive_arcHeight hse
  refine ⟨e, hal, ?_⟩
  have h1 : edgeParam M T a b e t = s := hh ▸ hP.edgeParam_arcHeight hse
  rw [edgePoint, h1]

/-- Every chord of the tangle at a regular level joins the points of two edges. -/
theorem exists_edgePoint_of_isChord (hP : M.PresentsBy T a b) (hmono : Monotone M.strand)
    (hsurj : Function.Surjective M.strand) {t : ℝ} (ht : stringLinkIntegral.IsRegularLevel T t)
    {q : (Fin m × ℝ) × (Fin m × ℝ)} (hq : stringLinkIntegral.IsChord T t q) :
    ∃ e f : Fin M.c, e < f ∧ M.Alive e t ∧ M.Alive f t ∧
      q = (edgePoint M T a b e t, edgePoint M T a b f t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  obtain ⟨e, he, hpe⟩ := hP.exists_edgePoint_eq hsurj ht h1 h3
  obtain ⟨f, hf, hpf⟩ := hP.exists_edgePoint_eq hsurj ht h2 h4
  rw [← hpe, ← hpf] at h5
  exact ⟨e, f, (hP.toLex_edgePoint_lt_iff_lt hmono he hf).1 h5, he, hf,
    Prod.ext hpe.symm hpf.symm⟩

/-! ### The feet of the pairing of a word -/

/-- The feet of the pairing of a word are the points of the edges of the feet of the word. -/
theorem foot_edgePoint (M : StringPicture m) (T : TangleB m 0) (a b : Fin M.c → ℝ) {d : ℕ}
    (w : Fin d → Fin M.c × Fin M.c) (τ : Fin d → ℝ) (f : Fin d × Bool) :
    stringLinkIntegral.foot
        (fun j => (edgePoint M T a b (w j).1 (τ j), edgePoint M T a b (w j).2 (τ j))) f =
      edgePoint M T a b (M.footEdge w f) (τ f.1) := by
  obtain ⟨j, c⟩ := f
  cases c <;> rfl

/-- The edge of a foot of a word has the height of the chord of the foot. -/
theorem alive_footEdge {d : ℕ} {w : Fin d → Fin M.c × Fin M.c} {τ : Fin d → ℝ}
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) (f : Fin d × Bool) :
    M.Alive (M.footEdge w f) (τ f.1) := by
  obtain ⟨j, c⟩ := f
  cases c
  · exact (ha j).1
  · exact (ha j).2

/-- The words of feet that record the chord diagram of the pairing of a word of pairs of
different edges, at decreasing heights of its edges, are the words of the feet of the word along
the strings. -/
theorem isFeetOf_iff (hP : M.PresentsBy T a b) (hmono : Monotone M.strand) {d : ℕ}
    {τ : Fin d → ℝ} (hτ : StrictAnti τ) {w : Fin d → Fin M.c × Fin M.c}
    (hw : ∀ j, (w j).1 ≠ (w j).2)
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j))
    (W : Fin m → List (Fin d × Bool)) :
    stringLinkIntegral.IsFeetOf
        (fun j => (edgePoint M T a b (w j).1 (τ j), edgePoint M T a b (w j).2 (τ j))) W ↔
      M.wordFeet w = W := by
  have hstr : ∀ f : Fin d × Bool, (stringLinkIntegral.foot
      (fun j => (edgePoint M T a b (w j).1 (τ j), edgePoint M T a b (w j).2 (τ j))) f).1 =
      M.strand (M.footEdge w f) := fun f => by rw [foot_edgePoint]; rfl
  -- on one string, the order of the parameters is the order of the feet of the word
  have key : ∀ f g : Fin d × Bool, M.strand (M.footEdge w f) = M.strand (M.footEdge w g) →
      ((stringLinkIntegral.foot
        (fun j => (edgePoint M T a b (w j).1 (τ j), edgePoint M T a b (w j).2 (τ j))) f).2 <
        (stringLinkIntegral.foot
          (fun j => (edgePoint M T a b (w j).1 (τ j), edgePoint M T a b (w j).2 (τ j))) g).2 ↔
        M.FootLT w f g) := by
    intro f g hfg
    have h1 := hP.toLex_edgePoint_lt_iff hmono (alive_footEdge ha f) (alive_footEdge ha g)
    rw [Prod.Lex.toLex_lt_toLex] at h1
    rw [foot_edgePoint, foot_edgePoint]
    have h2 : (edgePoint M T a b (M.footEdge w f) (τ f.1)).1 =
        (edgePoint M T a b (M.footEdge w g) (τ g.1)).1 := hfg
    have h3 : (edgePoint M T a b (M.footEdge w f) (τ f.1)).2 <
          (edgePoint M T a b (M.footEdge w g) (τ g.1)).2 ↔
        (edgePoint M T a b (M.footEdge w f) (τ f.1)).1 <
            (edgePoint M T a b (M.footEdge w g) (τ g.1)).1 ∨
          (edgePoint M T a b (M.footEdge w f) (τ f.1)).1 =
              (edgePoint M T a b (M.footEdge w g) (τ g.1)).1 ∧
            (edgePoint M T a b (M.footEdge w f) (τ f.1)).2 <
              (edgePoint M T a b (M.footEdge w g) (τ g.1)).2 :=
      ⟨fun h => Or.inr ⟨h2, h⟩, fun h => h.elim (fun h' => absurd h' (h2 ▸ lt_irrefl _))
        fun h' => h'.2⟩
    rw [h3, h1, StringPicture.FootLT, hτ.lt_iff_gt, hτ.lt_iff_gt]
  constructor
  · intro hW
    have hmem : ∀ i f, f ∈ W i ↔ M.strand (M.footEdge w f) = i := fun i f => by
      rw [(hW i).2 f, hstr]
    refine (StringPicture.eq_wordFeet hw hmem fun i => ?_).symm
    exact (hW i).1.imp_of_mem fun {f g} hf hg h =>
      (key f g (((hmem i f).1 hf).trans ((hmem i g).1 hg).symm)).1 h
  · rintro rfl i
    refine ⟨?_, fun f => by rw [StringPicture.mem_wordFeet, hstr]⟩
    exact (StringPicture.pairwise_wordFeet hw i).imp_of_mem fun {f g} hf hg h =>
      (key f g ((StringPicture.mem_wordFeet.1 hf).trans (StringPicture.mem_wordFeet.1 hg).symm)).2 h

end PresentsBy

end StringPicture

end Milnor

end Kontsevich

end
