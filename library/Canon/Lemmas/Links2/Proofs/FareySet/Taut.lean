import Canon.Lemmas.FareySet.Unicorn.Basic
import Canon.Lemmas.Links2.Proofs.FareySet.CuspLine
import Mathlib.Data.Set.Card

/-!
# Arcs with as few common points as possible

Two arcs of a punctured surface have at least as many common points as there are translates of one
pair of cusps that cross the other pair.  If they have no more, then these translates correspond to
the common points, and their order along an arc is that of the positions on straight chords.

* `Published2.Links.FareySet.encard_le_and_isTaut`: the estimate, and arcs that attain it.
* `Published2.Links.FareySet.IsTaut`: one common point for each crossing translate, and no other.
* `Published2.Links.FareySet.IsTaut.lt_iff`: the order of the common points.
-/

namespace Published2.Links.FareySet

open Filter Topology Set _root_.FareySet

/-- A chord that crosses `s` before the chord `k` does so crosses one of the two broken chords that
lead along `s` and `k` from the first end of `s` to the ends of `k`. -/
theorem cr_corner_of_lt {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]
    (P : Placement G C) {s k h : C × C} (hk : Cr s k) (hh : Cr s h) (hlt : P.pos s h < P.pos s k) :
    Cr (s.1, k.1) h ∨ Cr (s.1, k.2) h := by
  have hneg : P.side h (P.meet s k) * P.det h.1 h.2 s.1 < 0 :=
    not_le.1 fun h0 => ((P.side_meet_nonneg_iff hk hh).1 h0).not_gt hlt
  rw [P.meet_comm hk, P.side_meet, add_mul, mul_assoc, mul_assoc] at hneg
  have h1 := abs_nonneg (P.det s.1 s.2 k.2)
  have h2 := abs_nonneg (P.det s.1 s.2 k.1)
  have hcr : ∀ c, P.det h.1 h.2 c * P.det h.1 h.2 s.1 < 0 → Cr (s.1, c) h := fun c hc =>
    Crosses.symm (P.cr_iff.2 ((mul_comm _ _).trans_lt hc))
  by_contra hno
  push Not at hno
  have k1 := not_lt.1 fun h' => hno.1 (hcr _ h')
  have k2 := not_lt.1 fun h' => hno.2 (hcr _ h')
  have := mul_nonneg h1 k1
  have := mul_nonneg h2 k2
  linarith

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C ι : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {α β : ℝ → E} {s t : C × C}

/-- The lines `α` and `β` from cusp to cusp are lifts of two simple arcs of the surface that have
one common point for each translate of the cusps of `β` that crosses the cusps of `α`, and no other
common point. -/
structure IsTaut (G : Type*) [Group G] [MulAction G C] [MulAction G E] (p : E → S)
    (cusp : C → Filter E) (α β : ℝ → E) (s t : C × C) : Prop where
  /-- The first line. -/
  left : IsLine cusp α s
  /-- The second line. -/
  right : IsLine cusp β t
  /-- The first arc is simple. -/
  injective_left : Function.Injective fun r => p (α r)
  /-- The second arc is simple. -/
  injective_right : Function.Injective fun r => p (β r)
  /-- A translate that meets the first line crosses it. -/
  cr (g : G) (x y : ℝ) (h : α x = g • β y) : Cr s (g • t)
  /-- A translate meets the first line once. -/
  eq (g : G) (x y x' y' : ℝ) (h : α x = g • β y) (h' : α x' = g • β y') : x = x'

/-- **The least number of common points.** Two simple arcs of a surface have at least as many common
points as there are translates of the cusps of one that cross the cusps of the other, and if they
have no more, and finitely many, then every common point belongs to one such translate. -/
theorem encard_le_and_isTaut (T : IdealTriangulation G p cusp ι) (hα : IsLine cusp α s)
    (hβ : IsLine cusp β t) (ha : Function.Injective fun r => p (α r))
    (hb : Function.Injective fun r => p (β r)) :
    {g : G | Cr s (g • t)}.encard ≤
      (range (fun r => p (α r)) ∩ range fun r => p (β r)).encard ∧
    ((range (fun r => p (α r)) ∩ range fun r => p (β r)).Finite →
      (range (fun r => p (α r)) ∩ range fun r => p (β r)).encard ≤ {g : G | Cr s (g • t)}.encard →
        IsTaut G p cusp α β s t) := by
  classical
  have hp := T.isQuotientCoveringMap
  have := hp.isCancelSMul
  have hex : ∀ g ∈ {g : G | Cr s (g • t)}, ∃ x y, α x = g • β y := fun g hg =>
    hα.exists_eq_of_cr T (hβ.smul T g) hg
  choose! x y hxy using hex
  have hpt : ∀ {g : G} {x y : ℝ}, α x = g • β y → p (α x) = p (β y) := fun h =>
    (congrArg p h).trans (hp.map_smul _)
  -- the point on the first arc determines the translate
  have hkey : ∀ {g k : G} {x y x' y' : ℝ}, α x = g • β y → α x' = k • β y' →
      p (α x) = p (α x') → x = x' ∧ y = y' ∧ g = k := by
    intro g k x y x' y' h h' e
    obtain rfl : x = x' := ha e
    obtain rfl : y = y' := hb ((hpt h).symm.trans (hpt h'))
    exact ⟨rfl, rfl, IsCancelSMul.right_cancel _ _ (β y) (h.symm.trans h')⟩
  have hmaps : MapsTo (fun g => p (α (x g))) {g : G | Cr s (g • t)}
      (range (fun r => p (α r)) ∩ range fun r => p (β r)) := fun g hg =>
    ⟨⟨_, rfl⟩, ⟨_, (hpt (hxy g hg)).symm⟩⟩
  have hinj : InjOn (fun g => p (α (x g))) {g : G | Cr s (g • t)} := fun g hg k hk e =>
    (hkey (hxy g hg) (hxy k hk) e).2.2
  refine ⟨encard_le_encard_of_injOn hmaps hinj, fun hfin hle => ?_⟩
  have himage := (hfin.subset hmaps.image_subset).eq_of_subset_of_encard_le hmaps.image_subset
    (hle.trans_eq hinj.encard_image.symm)
  have main : ∀ {g : G} {x' y' : ℝ}, α x' = g • β y' → Cr s (g • t) ∧ x' = x g := by
    intro g x' y' h
    obtain ⟨k, hk, e⟩ := himage.ge ⟨⟨x', rfl⟩, ⟨y', (hpt h).symm⟩⟩
    obtain ⟨h1, -, rfl⟩ := hkey (hxy k hk) h e
    exact ⟨hk, h1.symm⟩
  exact ⟨hα, hβ, ha, hb, fun g x y h => (main h).1,
    fun g x y x' y' h h' => (main h).2.trans (main h').2.symm⟩

namespace IsTaut

variable (T : IdealTriangulation G p cusp ι) (hT : IsTaut G p cusp α β s t)
include T hT

/-- A common point of the arcs lies on one translate. -/
theorem eq_of_eq {g k : G} {x y x' y' : ℝ} (h : α x = g • β y) (h' : α x' = k • β y')
    (e : x = x') : y = y' ∧ g = k := by
  have hp := T.isQuotientCoveringMap
  have := hp.isCancelSMul
  subst e
  obtain rfl : y = y' := hT.injective_right (by
    have := congrArg p (h.symm.trans h')
    rwa [hp.map_smul, hp.map_smul] at this)
  exact ⟨rfl, IsCancelSMul.right_cancel _ _ (β y) (h.symm.trans h')⟩

/-- The two arcs can be exchanged. -/
theorem symm : IsTaut G p cusp β α t s := by
  have := T.isFareyAction
  have hswap : ∀ {g : G} {x y : ℝ}, β y = g • α x → α x = g⁻¹ • β y := fun h => by
    rw [h, inv_smul_smul]
  refine ⟨hT.right, hT.left, hT.injective_right, hT.injective_left, fun g y x h => ?_,
    fun g y x y' x' h h' => ?_⟩
  · have := (hT.cr _ _ _ (hswap h)).symm
    have := (cr_smul_left_iff (s := t) (t := s) (g := g⁻¹)).1 this
    rwa [inv_inv] at this
  · exact (hT.eq_of_eq T (hswap h) (hswap h') (hT.eq _ _ _ _ _ (hswap h) (hswap h'))).1

/-- A common point that is nearer to the start of the first arc has a smaller position. -/
private theorem pos_lt (P : Placement G C) (hne : t.1 ≠ t.2) {g k : G} {x y x' y' : ℝ}
    (h : α x = g • β y) (h' : α x' = k • β y') (hlt : x' < x) :
    P.pos s (k • t) < P.pos s (g • t) := by
  have hp := T.isQuotientCoveringMap
  have := hp.isCancelSMul
  have := T.isFareyAction
  have hgk : g ≠ k := fun e => hlt.ne (hT.eq _ _ _ _ _ h' (e ▸ h))
  have hg := hT.cr _ _ _ h
  have hk := hT.cr _ _ _ h'
  refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) fun e => hgk (P.eq_of_pos_eq
    (hT.right.isSimplePair T hT.injective_right hne) hk hg e).symm
  -- the translates by different elements are disjoint
  have hdis : ∀ r r', k • β r ≠ g • β r' := fun r r' e => hgk (by
    obtain rfl : r = r' := hT.injective_right (by
      have := congrArg p e
      rwa [hp.map_smul, hp.map_smul] at this)
    exact (IsCancelSMul.right_cancel _ _ (β r) e).symm)
  have hbefore : ∀ r ≤ x', ∀ r', α r ≠ g • β r' := fun r hr r' e =>
    (hr.trans_lt hlt).ne (hT.eq _ _ _ _ _ e h)
  have hline := hT.right.smul T k
  have hmeet : ∀ {γ : ℝ → E} {q : C × C} {z : ℝ}, IsLine cusp γ q → α x' = γ z →
      (∀ r, ∃ r', γ r = k • β r') → ¬ Cr (s.1, q.1) (g • t) := by
    intro γ q z hγ hz hγβ hcr
    obtain ⟨u, v, huv⟩ := (hT.left.broken hγ hz).exists_eq_of_cr T (hT.right.smul T g) hcr
    obtain ⟨r, hr, e⟩ | ⟨r, -, e⟩ := (range_broken hz).le ⟨u, rfl⟩
    · exact hbefore r hr v (e.trans huv)
    · obtain ⟨r', hr'⟩ := hγβ r
      exact hdis r' v (hr'.symm.trans (e.trans huv))
  rcases cr_corner_of_lt P hk hg hpos with hc | hc
  · exact hmeet hline h' (fun r => ⟨r, rfl⟩) hc
  · exact hmeet hline.reversed (z := -y') (by rw [neg_neg]; exact h') (fun r => ⟨-r, rfl⟩) hc

/-- **The order of the common points.** Along the first arc the common points with the second arc
are in the order of the positions at which the translates of the second chord cross the first. -/
theorem lt_iff (P : Placement G C) (hne : t.1 ≠ t.2) {g k : G} {x y x' y' : ℝ}
    (h : α x = g • β y) (h' : α x' = k • β y') :
    x' < x ↔ P.pos s (k • t) < P.pos s (g • t) := by
  refine ⟨hT.pos_lt T P hne h h', fun hpos => ?_⟩
  rcases lt_trichotomy x' x with hlt | heq | hgt
  · exact hlt
  · rw [(hT.eq_of_eq T h' h heq).2] at hpos
    exact absurd hpos (lt_irrefl _)
  · exact absurd hpos (hT.pos_lt T P hne h' h hgt).not_gt

end IsTaut

end Published2.Links.FareySet
