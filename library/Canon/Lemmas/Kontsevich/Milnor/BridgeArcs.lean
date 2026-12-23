/-
The height of a tangle on the arcs of the edges of a string picture that presents it.
-/
import Canon.Lemmas.Kontsevich.Milnor.StringPicture
import Canon.Lemmas.Tangle.MorsePieces.Levels
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# The height on the arcs of the edges of a string picture

A string picture presents a tangle made of strings through a choice of parameters `a e < b e`:
the edge `e` is the arc of its string between these parameters.  The open arc of an edge
contains no critical point of the height, so the height is strictly monotone on it, in the
direction recorded by the picture, and every height of the edge is the height of exactly one
point of its arc.  The arcs of the edges of one string follow each other from the start of the
string to its end, so every point of the tangle at a regular level lies on the open arc of
exactly one edge.

## Main definitions

* `StringPicture.PresentsBy`: the string picture presents the tangle with the arcs `(a e, b e)`.
* `Kontsevich.Milnor.edgeParam`: the parameter in the arc of an edge of the point of a height.
* `Kontsevich.Milnor.edgePoint`: this point, as a point of the strings of the tangle.

## Main statements

* `StringPicture.PresentsBy.deriv_arcHeight_pos`, `StringPicture.PresentsBy.deriv_arcHeight_neg`:
  the sign of the derivative of the height on the open arc of an edge.
* `StringPicture.PresentsBy.alive_arcHeight`: the heights of the points of the open arc of an
  edge are heights of the edge.
* `StringPicture.PresentsBy.edgeParam_mem`, `StringPicture.PresentsBy.arcHeight_edgeParam`,
  `StringPicture.PresentsBy.edgeParam_arcHeight`: the point of an edge at a height is the point
  of its open arc with that height.
* `StringPicture.PresentsBy.le_of_lt`: the arc of an edge ends before the arc of a later edge of
  the same string begins.
* `StringPicture.PresentsBy.exists_mem_Ioo_or_tip`: an interior point of a string lies on the open
  arc of an edge or is the critical point at the end of an edge.
* `StringPicture.PresentsBy.isRegularLevel_iff`: the regular levels of the tangle.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

variable {m : ℕ}

/-- The string picture `M` presents the tangle `T` with the arcs `(a e, b e)`: the edge `e` is
the arc of the string `strand e` between the parameters `a e < b e`, the arcs of a string follow
each other from the parameter `0` to the parameter `1` and meet at critical points of the
height, the height has no critical point inside an arc, and the direction, the interval of
heights and the positions of an edge are those of its arc. -/
structure StringPicture.PresentsBy (M : StringPicture m) (T : TangleB m 0)
    (a b : Fin M.c → ℝ) : Prop where
  /-- The arcs lie in the interval of the parameters. -/
  mem : ∀ e, 0 ≤ a e ∧ a e < b e ∧ b e ≤ 1
  /-- The first arc of a string starts at the parameter `0`. -/
  first : ∀ e, M.IsFirst e → a e = 0
  /-- The last arc of a string ends at the parameter `1`. -/
  last : ∀ e, ¬ M.IsTip e → b e = 1
  /-- An arc that is not the last one of its string ends at a critical point, where the next arc
  starts. -/
  tip : ∀ e, M.IsTip e → a (M.next e) = b e ∧ deriv (T.arcHeight (M.strand e)) (b e) = 0
  /-- The height has no critical point inside an arc. -/
  deriv_ne : ∀ e, ∀ x ∈ Ioo (a e) (b e), deriv (T.arcHeight (M.strand e)) x ≠ 0
  /-- An edge is ascending when the height is larger at the end of its arc. -/
  up : ∀ e, M.up e = true ↔ T.arcHeight (M.strand e) (a e) < T.arcHeight (M.strand e) (b e)
  /-- The lowest height of an edge. -/
  lo : ∀ e, M.lo e = min (T.arcHeight (M.strand e) (a e)) (T.arcHeight (M.strand e) (b e))
  /-- The highest height of an edge. -/
  hi : ∀ e, M.hi e = max (T.arcHeight (M.strand e) (a e)) (T.arcHeight (M.strand e) (b e))
  /-- The position of an edge at the height of a point of its arc is the complex coordinate of
  the point. -/
  pos : ∀ e, ∀ x ∈ Ioo (a e) (b e),
    M.pos e (T.arcHeight (M.strand e) x) = stringLinkIntegral.planar T (M.strand e) x

/-- A string picture presents a tangle exactly when it presents it with some arcs. -/
theorem StringPicture.presents_iff {M : StringPicture m} {T : TangleB m 0} :
    M.Presents T ↔ ∃ a b, M.PresentsBy T a b := by
  constructor
  · rintro ⟨a, b, h1, h2, h3, h4, h5⟩
    exact ⟨a, b, h1, h2, h3, h4, fun e => (h5 e).1, fun e => (h5 e).2.1, fun e => (h5 e).2.2.1,
      fun e => (h5 e).2.2.2.1, fun e => (h5 e).2.2.2.2⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, h.mem, h.first, h.last, h.tip,
      fun e => ⟨h.deriv_ne e, h.up e, h.lo e, h.hi e, h.pos e⟩⟩

/-- The parameter, in the arc `(a e, b e)` of the string `strand e` of the tangle, of the point
of height `t` of that arc; a parameter without meaning if there is no such point. -/
def edgeParam (M : StringPicture m) (T : TangleB m 0) (a b : Fin M.c → ℝ) (e : Fin M.c)
    (t : ℝ) : ℝ :=
  Function.invFunOn (T.arcHeight (M.strand e)) (Ioo (a e) (b e)) t

/-- The point of height `t` of the arc of the edge `e`, as a point of the strings of the tangle:
the number of its string and its parameter. -/
def edgePoint (M : StringPicture m) (T : TangleB m 0) (a b : Fin M.c → ℝ) (e : Fin M.c)
    (t : ℝ) : Fin m × ℝ :=
  (M.strand e, edgeParam M T a b e t)

namespace StringPicture.PresentsBy

variable {M : StringPicture m} {T : TangleB m 0} {a b : Fin M.c → ℝ}

/-! ### The height on one arc -/

/-- The derivative of the height has one sign on the open arc of an edge. -/
theorem deriv_arcHeight_pos_or_neg (hP : M.PresentsBy T a b) (e : Fin M.c) :
    (∀ x ∈ Ioo (a e) (b e), 0 < deriv (T.arcHeight (M.strand e)) x) ∨
      ∀ x ∈ Ioo (a e) (b e), deriv (T.arcHeight (M.strand e)) x < 0 := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [not_forall, not_lt] at h1 h2
  obtain ⟨x₁, hx₁, hd₁⟩ := h1
  obtain ⟨x₂, hx₂, hd₂⟩ := h2
  have hc : Continuous (deriv (T.arcHeight (M.strand e))) :=
    (TangleB.contDiff_arcHeight T (M.strand e)).continuous_deriv (by simp)
  have hmem : (0 : ℝ) ∈ uIcc (deriv (T.arcHeight (M.strand e)) x₁)
      (deriv (T.arcHeight (M.strand e)) x₂) :=
    mem_uIcc.2 (Or.inl ⟨hd₁, hd₂⟩)
  obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hc.continuousOn hmem
  exact hP.deriv_ne e y (ordConnected_Ioo.uIcc_subset hx₁ hx₂ hy) hy0

/-- On the open arc of an ascending edge the height increases. -/
theorem deriv_arcHeight_pos (hP : M.PresentsBy T a b) {e : Fin M.c} (he : M.up e = true) {x : ℝ}
    (hx : x ∈ Ioo (a e) (b e)) : 0 < deriv (T.arcHeight (M.strand e)) x := by
  rcases hP.deriv_arcHeight_pos_or_neg e with h | h
  · exact h x hx
  · exfalso
    have hab : a e < b e := (hP.mem e).2.1
    have hanti : StrictAntiOn (T.arcHeight (M.strand e)) (Icc (a e) (b e)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (TangleB.contDiff_arcHeight T (M.strand e)).continuous.continuousOn
        fun y hy => h y (by rwa [interior_Icc] at hy)
    exact lt_asymm ((hP.up e).1 he)
      (hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab)

/-- On the open arc of a descending edge the height decreases. -/
theorem deriv_arcHeight_neg (hP : M.PresentsBy T a b) {e : Fin M.c} (he : M.up e = false)
    {x : ℝ} (hx : x ∈ Ioo (a e) (b e)) : deriv (T.arcHeight (M.strand e)) x < 0 := by
  rcases hP.deriv_arcHeight_pos_or_neg e with h | h
  · exfalso
    have hab : a e < b e := (hP.mem e).2.1
    have hmono : StrictMonoOn (T.arcHeight (M.strand e)) (Icc (a e) (b e)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (TangleB.contDiff_arcHeight T (M.strand e)).continuous.continuousOn
        fun y hy => h y (by rwa [interior_Icc] at hy)
    have hup := (hP.up e).2 (hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab)
    rw [he] at hup
    exact Bool.false_ne_true hup
  · exact h x hx

/-- On the closed arc of an ascending edge the height is strictly increasing. -/
theorem strictMonoOn_arcHeight (hP : M.PresentsBy T a b) {e : Fin M.c} (he : M.up e = true) :
    StrictMonoOn (T.arcHeight (M.strand e)) (Icc (a e) (b e)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (TangleB.contDiff_arcHeight T (M.strand e)).continuous.continuousOn
    fun _ hy => hP.deriv_arcHeight_pos he (by rwa [interior_Icc] at hy)

/-- On the closed arc of a descending edge the height is strictly decreasing. -/
theorem strictAntiOn_arcHeight (hP : M.PresentsBy T a b) {e : Fin M.c} (he : M.up e = false) :
    StrictAntiOn (T.arcHeight (M.strand e)) (Icc (a e) (b e)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (TangleB.contDiff_arcHeight T (M.strand e)).continuous.continuousOn
    fun _ hy => hP.deriv_arcHeight_neg he (by rwa [interior_Icc] at hy)

/-- Different points of the open arc of an edge have different heights. -/
theorem injOn_arcHeight (hP : M.PresentsBy T a b) (e : Fin M.c) :
    InjOn (T.arcHeight (M.strand e)) (Ioo (a e) (b e)) := by
  cases he : M.up e
  · exact ((hP.strictAntiOn_arcHeight he).mono Ioo_subset_Icc_self).injOn
  · exact ((hP.strictMonoOn_arcHeight he).mono Ioo_subset_Icc_self).injOn

/-- The height of a point of the open arc of an edge is a height of the edge. -/
theorem alive_arcHeight (hP : M.PresentsBy T a b) {e : Fin M.c} {x : ℝ}
    (hx : x ∈ Ioo (a e) (b e)) : M.Alive e (T.arcHeight (M.strand e) x) := by
  have hab : a e < b e := (hP.mem e).2.1
  have ha : a e ∈ Icc (a e) (b e) := left_mem_Icc.2 hab.le
  have hb : b e ∈ Icc (a e) (b e) := right_mem_Icc.2 hab.le
  have hxI : x ∈ Icc (a e) (b e) := Ioo_subset_Icc_self hx
  unfold Picture.Alive
  rw [hP.lo e, hP.hi e]
  cases he : M.up e
  · have hanti := hP.strictAntiOn_arcHeight he
    exact ⟨min_lt_of_right_lt (hanti hxI hb hx.2), lt_max_of_lt_left (hanti ha hxI hx.1)⟩
  · have hmono := hP.strictMonoOn_arcHeight he
    exact ⟨min_lt_of_left_lt (hmono ha hxI hx.1), lt_max_of_lt_right (hmono hxI hb hx.2)⟩

/-- At a height of an edge there is a point of the open arc of the edge. -/
theorem exists_mem_Ioo_arcHeight_eq (hP : M.PresentsBy T a b) {e : Fin M.c} {t : ℝ}
    (ht : M.Alive e t) : ∃ x ∈ Ioo (a e) (b e), T.arcHeight (M.strand e) x = t := by
  have hab : a e ≤ b e := (hP.mem e).2.1.le
  have hc : ContinuousOn (T.arcHeight (M.strand e)) (Icc (a e) (b e)) :=
    (TangleB.contDiff_arcHeight T (M.strand e)).continuous.continuousOn
  obtain ⟨h1, h2⟩ := ht
  rw [hP.lo e] at h1
  rw [hP.hi e] at h2
  rcases le_total (T.arcHeight (M.strand e) (a e)) (T.arcHeight (M.strand e) (b e)) with hle | hle
  · rw [min_eq_left hle] at h1
    rw [max_eq_right hle] at h2
    exact intermediate_value_Ioo hab hc ⟨h1, h2⟩
  · rw [min_eq_right hle] at h1
    rw [max_eq_left hle] at h2
    exact intermediate_value_Ioo' hab hc ⟨h1, h2⟩

/-- At a height of an edge, the parameter of the point of the edge lies in the open arc. -/
theorem edgeParam_mem (hP : M.PresentsBy T a b) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    edgeParam M T a b e t ∈ Ioo (a e) (b e) :=
  Function.invFunOn_mem (hP.exists_mem_Ioo_arcHeight_eq ht)

/-- At a height of an edge, the point of the edge has that height. -/
theorem arcHeight_edgeParam (hP : M.PresentsBy T a b) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    T.arcHeight (M.strand e) (edgeParam M T a b e t) = t :=
  Function.invFunOn_eq (hP.exists_mem_Ioo_arcHeight_eq ht)

/-- A point of the open arc of an edge is the point of the edge at its height. -/
theorem edgeParam_arcHeight (hP : M.PresentsBy T a b) {e : Fin M.c} {x : ℝ}
    (hx : x ∈ Ioo (a e) (b e)) : edgeParam M T a b e (T.arcHeight (M.strand e) x) = x :=
  (hP.injOn_arcHeight e).leftInvOn_invFunOn hx

/-- The open arc of an edge lies in the interval of the parameters of its string. -/
theorem mem_Icc_of_mem_Ioo (hP : M.PresentsBy T a b) {e : Fin M.c} {x : ℝ}
    (hx : x ∈ Ioo (a e) (b e)) : x ∈ Icc (0 : ℝ) 1 :=
  ⟨(hP.mem e).1.trans hx.1.le, hx.2.le.trans (hP.mem e).2.2⟩

/-! ### The arcs of one string -/

/-- An edge followed by an edge of the same string is not the last edge of its string. -/
theorem isTip_of_strand_eq (M : StringPicture m) {e f : Fin M.c} (h : (e : ℕ) + 1 = f)
    (hs : M.strand f = M.strand e) : M.IsTip e ∧ M.next e = f := by
  have hlt : (e : ℕ) + 1 < M.c := h ▸ f.2
  have hf : (⟨(e : ℕ) + 1, hlt⟩ : Fin M.c) = f := Fin.ext h
  refine ⟨⟨hlt, by rw [hf, hs]⟩, ?_⟩
  rw [StringPicture.next, dif_pos hlt, hf]

/-- The edges between two edges of one string lie on that string. -/
theorem strand_eq_of_le_of_le (hmono : Monotone M.strand) {e f g : Fin M.c} (hef : e ≤ f)
    (hfg : f ≤ g) (hs : M.strand e = M.strand g) : M.strand f = M.strand e :=
  le_antisymm (hs ▸ hmono hfg) (hmono hef)

/-- The arc of an edge ends before the arc of a later edge of the same string begins. -/
theorem le_of_lt (hP : M.PresentsBy T a b) (hmono : Monotone M.strand) {e f : Fin M.c}
    (hef : e < f) (hs : M.strand e = M.strand f) : b e ≤ a f := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (e : ℕ) + n + 1 = f := by
    have h : (e : ℕ) < f := hef
    exact ⟨(f : ℕ) - e - 1, by omega⟩
  induction n generalizing e with
  | zero =>
    obtain ⟨htip, hnext⟩ := isTip_of_strand_eq M (by omega) hs.symm
    rw [← hnext, (hP.tip e htip).1]
  | succ n ih =>
    have hlt : (e : ℕ) + 1 < M.c := by have := f.2; omega
    set g : Fin M.c := ⟨(e : ℕ) + 1, hlt⟩ with hg
    have heg : e ≤ g := by rw [Fin.le_def]; simp [hg]
    have hgf : g ≤ f := by rw [Fin.le_def]; simp only [hg]; omega
    have hsg : M.strand g = M.strand e := strand_eq_of_le_of_le hmono heg hgf hs
    obtain ⟨htip, hnext⟩ := isTip_of_strand_eq M (f := g) rfl hsg
    have h1 : a g = b e := by rw [← hnext, (hP.tip e htip).1]
    have h2 : b g ≤ a f :=
      ih (by rw [Fin.lt_def]; simp only [hg]; omega) (hsg.trans hs) (by simp only [hg]; omega)
    exact (h1 ▸ (hP.mem g).2.1.le).trans h2

/-- The open arcs of two different edges of one string have no common point. -/
theorem eq_of_mem_Ioo (hP : M.PresentsBy T a b) (hmono : Monotone M.strand) {e f : Fin M.c}
    (hs : M.strand e = M.strand f) {x : ℝ} (hx : x ∈ Ioo (a e) (b e))
    (hy : x ∈ Ioo (a f) (b f)) : e = f := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd (hx.2.trans_le (hP.le_of_lt hmono h hs)) (not_lt.2 hy.1.le)
  · exact absurd (hy.2.trans_le (hP.le_of_lt hmono h hs.symm)) (not_lt.2 hx.1.le)

/-- The first edge of a string. -/
theorem exists_isFirst (hsurj : Function.Surjective M.strand) (i : Fin m) :
    ∃ e, M.strand e = i ∧ M.IsFirst e := by
  classical
  obtain ⟨e₀, he₀⟩ := hsurj i
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun e => M.strand e = i) id
    ⟨e₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, he₀⟩⟩
  have hei : M.strand e = i := (Finset.mem_filter.1 he).2
  refine ⟨e, hei, fun f hf hfs => ?_⟩
  have hle : e ≤ f := hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hfs.trans hei⟩)
  rw [Fin.le_def] at hle
  omega

/-- A parameter of a string lies on the closed arc of one of its edges; it is not the end of
that arc unless this is the last arc of the string. -/
theorem exists_mem_Icc (hP : M.PresentsBy T a b) (hsurj : Function.Surjective M.strand)
    (i : Fin m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ e, M.strand e = i ∧ a e ≤ s ∧ s ≤ b e ∧ (M.IsTip e → s < b e) := by
  classical
  obtain ⟨e₀, he₀, hfirst⟩ := exists_isFirst hsurj i
  have hmem : e₀ ∈ Finset.univ.filter fun e => M.strand e = i ∧ a e ≤ s :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, he₀, by rw [hP.first e₀ hfirst]; exact hs.1⟩
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun e => M.strand e = i ∧ a e ≤ s) id ⟨e₀, hmem⟩
  obtain ⟨hei, hae⟩ := (Finset.mem_filter.1 he).2
  have htip : M.IsTip e → s < b e := by
    intro ht
    by_contra hcon
    obtain ⟨hlt, hst⟩ := ht
    have hnext : M.next e = ⟨(e : ℕ) + 1, hlt⟩ := by rw [StringPicture.next, dif_pos hlt]
    have h1 : a (M.next e) = b e := (hP.tip e ⟨hlt, hst⟩).1
    have h3 : M.strand (M.next e) = i := by rw [hnext, hst, hei]
    have h4 : a (M.next e) ≤ s := h1 ▸ not_lt.1 hcon
    have h2 : M.next e ≤ e := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h4⟩)
    rw [hnext, Fin.le_def] at h2
    simp at h2
  refine ⟨e, hei, hae, ?_, htip⟩
  by_cases ht : M.IsTip e
  · exact (htip ht).le
  · rw [hP.last e ht]
    exact hs.2

/-- An interior point of a string lies on the open arc of an edge, or it is the critical point
at the end of an edge that is not the last one of the string. -/
theorem exists_mem_Ioo_or_tip (hP : M.PresentsBy T a b) (hsurj : Function.Surjective M.strand)
    (i : Fin m) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ e, M.strand e = i ∧ (s ∈ Ioo (a e) (b e) ∨ (M.IsTip e ∧ s = b e)) := by
  obtain ⟨e, hei, hae, hbe, htip⟩ := hP.exists_mem_Icc hsurj i (Ioo_subset_Icc_self hs)
  have hsb : s < b e := by
    by_cases ht : M.IsTip e
    · exact htip ht
    · rw [hP.last e ht]
      exact hs.2
  rcases eq_or_lt_of_le hae with h | h
  · -- the start of the arc of `e` is the end of the arc before it
    have hnf : ¬ M.IsFirst e := fun hf => by
      rw [hP.first e hf] at h
      exact hs.1.ne h
    unfold StringPicture.IsFirst at hnf
    push Not at hnf
    obtain ⟨f, hf, hfs⟩ := hnf
    obtain ⟨hftip, hnext⟩ := isTip_of_strand_eq M hf hfs.symm
    refine ⟨f, hfs.trans hei, Or.inr ⟨hftip, ?_⟩⟩
    rw [← h, ← hnext, (hP.tip f hftip).1]
  · exact ⟨e, hei, Or.inl ⟨h, hsb⟩⟩

/-- A point of a string strictly inside the box that is not a critical point of the height lies
on the open arc of an edge of the string. -/
theorem exists_mem_Ioo_of_deriv_ne_zero (hP : M.PresentsBy T a b)
    (hsurj : Function.Surjective M.strand) (i : Fin m) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hd : deriv (T.arcHeight i) s ≠ 0) : ∃ e, M.strand e = i ∧ s ∈ Ioo (a e) (b e) := by
  obtain ⟨e, hei, h | ⟨htip, rfl⟩⟩ := hP.exists_mem_Ioo_or_tip hsurj i hs
  · exact ⟨e, hei, h⟩
  · exact absurd (hei ▸ (hP.tip e htip).2) hd

/-- The regular levels of the tangle are the heights strictly inside the box that are not the
height of the critical point at the end of an edge. -/
theorem isRegularLevel_iff (hP : M.PresentsBy T a b) (hsurj : Function.Surjective M.strand)
    (t : ℝ) :
    stringLinkIntegral.IsRegularLevel T t ↔
      t ∈ Ioo 0 T.height ∧ ∀ e, M.IsTip e → T.arcHeight (M.strand e) (b e) ≠ t := by
  constructor
  · rintro ⟨h0, h1, hreg⟩
    exact ⟨⟨h0, h1⟩, fun e he hte =>
      hreg (M.strand e) (b e) ⟨(hP.mem e).1.trans (hP.mem e).2.1.le, (hP.mem e).2.2⟩ hte
        (hP.tip e he).2⟩
  · rintro ⟨ht, hne⟩
    refine ⟨ht.1, ht.2, fun i s hs hst hd => ?_⟩
    have hs' : s ∈ Ioo (0 : ℝ) 1 := T.mem_Ioo_of_arcHeight_mem_Ioo i hs (hst ▸ ht)
    obtain ⟨e, hei, h | ⟨htip, rfl⟩⟩ := hP.exists_mem_Ioo_or_tip hsurj i hs'
    · exact hP.deriv_ne e s h (hei ▸ hd)
    · exact hne e htip (hei ▸ hst)

end StringPicture.PresentsBy

end Milnor

end Kontsevich

end
