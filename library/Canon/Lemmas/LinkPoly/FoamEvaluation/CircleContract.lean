/-
Positive circles counted by the points of a set that they meet.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.Transposition

/-!
# Comparing the circles of two coloured foams

Two coloured closed foams in the same space have as many positive circles when they share a set
of points that all circles meet, agree on the positive circles through these points and, by maps
fixing them, carry circles to circles.

* `GlFoam.Colouring.PositiveAt`: a positive circle passes through a point.
* `GlFoam.Colouring.positiveCircleCount_eq_of_maps`: the comparison.
-/

namespace GlFoam

open Triangulation

namespace Colouring

variable {α : Type} [DecidableEq α] {N : ℕ} {F F' : Foam α} (c : Colouring N F)
  (c' : Colouring N F') {i j : Fin N}

/-- A positive circle of the pigments passes through the point. -/
def PositiveAt (i j : Fin N) (v : α) : Prop :=
  ∃ s, c.IsCircleSide i j s ∧ c.IsPositiveSide i j s ∧
    (tail F.vertex s = v ∨ head F.vertex s = v)

/-- Two circle sides along one edge are one. -/
theorem circleSide_eq_of_edge_eq {s s' : F.Side} (hs : c.IsCircleSide i j s)
    (hs' : c.IsCircleSide i j s') (he : edge F.vertex s' = edge F.vertex s) : s' = s :=
  (Foam.existsUnique_thick hs.1.1).unique ⟨hs'.1, he⟩ ⟨hs.1, rfl⟩

variable (hF : F.IsClosed) (hF' : F'.IsClosed)

include hF in
/-- Through every point of a circle two circle sides pass. -/
theorem exists_other_circleSide {s : F.Side} (hs : c.IsCircleSide i j s) {v : α}
    (hv : tail F.vertex s = v ∨ head F.vertex s = v) :
    ∃ s', c.IsCircleSide i j s' ∧ edge F.vertex s' ≠ edge F.vertex s ∧
      (tail F.vertex s' = v ∨ head F.vertex s' = v) := by
  have key : ∀ a b, c.IsCircleSide i j a → c.IsCircleSide i j b →
      head F.vertex b = tail F.vertex a → edge F.vertex b ≠ edge F.vertex a := by
    intro a b ha hb hab he
    obtain rfl := c.circleSide_eq_of_edge_eq ha hb he
    exact Foam.tail_ne_head b hab.symm
  rcases hv with rfl | rfl
  · obtain ⟨s', hs', he⟩ := c.exists_circleSide_succ hF hs
    exact ⟨s', hs', key s s' hs hs' he, Or.inr he⟩
  · obtain ⟨s', hs', he⟩ := c.exists_circleSide_pred hF hs
    exact ⟨s', hs', fun e => key s' s hs' hs he.symm e.symm, Or.inl he⟩

include hF in
/-- The circle sides at one point have one sense. -/
theorem isPositiveSide_of_point {s u : F.Side} {v : α} (hs : c.IsCircleSide i j s)
    (hu : c.IsCircleSide i j u) (hp : c.IsPositiveSide i j s)
    (hsv : tail F.vertex s = v ∨ head F.vertex s = v)
    (huv : tail F.vertex u = v ∨ head F.vertex u = v) : c.IsPositiveSide i j u := by
  have hloc := c.circlesLocal hF i j
  rcases hsv with hs1 | hs1 <;> rcases huv with hu1 | hu1
  · exact hloc.tail_inj s u hs hu (hs1.trans hu1.symm) ▸ hp
  · exact (hloc.positive s u hs hu (hu1.trans hs1.symm)).1 hp
  · exact (hloc.positive u s hu hs (hs1.trans hu1.symm)).2 hp
  · exact hloc.head_inj s u hs hu (hs1.trans hu1.symm) ▸ hp

include hF in
/-- Sense is constant along the circles. -/
theorem positiveAt_of_reachable {v w : α} (hv : c.PositiveAt i j v)
    (hr : (c.circleGraph i j).Reachable v w) : c.PositiveAt i j w := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hv
  | @tail v w _ hadj ih =>
    obtain ⟨⟨u, hu, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hadj
    obtain ⟨s, hs, hp, hsv⟩ := ih
    obtain ⟨huv, huw⟩ : (tail F.vertex u = v ∨ head F.vertex u = v) ∧
        (tail F.vertex u = w ∨ head F.vertex u = w) := by
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Or.inl h1, Or.inr h2⟩
      · exact ⟨Or.inr h2, Or.inl h1⟩
    exact ⟨u, hu, c.isPositiveSide_of_point hF hs hu hp hsv huv, huw⟩

include hF in
/-- The positive circles are the components of positive circle sides. -/
theorem positiveCircleCount_eq_ncard {A : Set α}
    (hA : ∀ s, c.IsCircleSide i j s → ∃ v ∈ A, (c.circleGraph i j).Reachable (tail F.vertex s) v) :
    c.positiveCircleCount i j =
      ((c.circleGraph i j).connectedComponentMk '' {v ∈ A | c.PositiveAt i j v}).ncard := by
  refine congrArg Set.ncard (Set.ext fun C => ⟨?_, ?_⟩)
  · rintro ⟨⟨s, hs, rfl⟩, hall⟩
    obtain ⟨v, hv, hr⟩ := hA s hs
    exact ⟨v, ⟨hv, c.positiveAt_of_reachable hF ⟨s, hs, hall s hs rfl, Or.inl rfl⟩ hr⟩,
      (SimpleGraph.ConnectedComponent.sound hr).symm⟩
  · rintro ⟨v, ⟨-, s, hs, hp, hsv⟩, rfl⟩
    have hmk : (c.circleGraph i j).connectedComponentMk (tail F.vertex s) =
        (c.circleGraph i j).connectedComponentMk v := by
      rcases hsv with rfl | rfl
      · rfl
      · exact (c.circleComponent_head hs).symm
    refine ⟨⟨s, hs, hmk⟩, fun u hu hmu => ?_⟩
    obtain ⟨u', hu', hp', hor⟩ := c.positiveAt_of_reachable hF ⟨s, hs, hp, Or.inl rfl⟩
      (SimpleGraph.ConnectedComponent.exact (hmk.trans hmu.symm))
    rcases hor with e | e
    · exact (c.circlesLocal hF i j).tail_inj u' u hu' hu e ▸ hp'
    · exact ((c.circlesLocal hF i j).positive u u' hu hu' e).2 hp'

include hF hF' in
/-- **Comparison.**  If all circles of two coloured closed foams pass through the points of a set,
these lie on the same positive circles, and maps that fix them carry circle sides to circles, the
positive circles are equal in number. -/
theorem positiveCircleCount_eq_of_maps (A : Set α) (f g : α → α)
    (hf : ∀ v ∈ A, f v = v) (hg : ∀ v ∈ A, g v = v)
    (hfs : ∀ s, c.IsCircleSide i j s →
      (c'.circleGraph i j).Reachable (f (tail F.vertex s)) (f (head F.vertex s)))
    (hgs : ∀ s, c'.IsCircleSide i j s →
      (c.circleGraph i j).Reachable (g (tail F'.vertex s)) (g (head F'.vertex s)))
    (hA : ∀ s, c.IsCircleSide i j s → ∃ v ∈ A, (c.circleGraph i j).Reachable (tail F.vertex s) v)
    (hA' : ∀ s, c'.IsCircleSide i j s →
      ∃ v ∈ A, (c'.circleGraph i j).Reachable (tail F'.vertex s) v)
    (hp : ∀ v ∈ A, c.PositiveAt i j v ↔ c'.PositiveAt i j v) :
    c.positiveCircleCount i j = c'.positiveCircleCount i j := by
  have carry : ∀ {F₁ F₂ : Foam α} (d : Colouring N F₁) (d' : Colouring N F₂) (f : α → α),
      (∀ s, d.IsCircleSide i j s →
        (d'.circleGraph i j).Reachable (f (tail F₁.vertex s)) (f (head F₁.vertex s))) →
      ∀ {v w}, (d.circleGraph i j).Reachable v w → (d'.circleGraph i j).Reachable (f v) (f w) := by
    intro F₁ F₂ d d' f hs v w hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail v w _ hadj ih =>
      obtain ⟨⟨u, hu, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hadj
      refine ih.trans ?_
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1 ▸ h2 ▸ hs u hu
      · exact h1 ▸ h2 ▸ (hs u hu).symm
  rw [c.positiveCircleCount_eq_ncard hF hA, c'.positiveCircleCount_eq_ncard hF' hA']
  refine Set.ncard_congr
    (fun C _ => C.lift (fun v => (c'.circleGraph i j).connectedComponentMk (f v)) fun v w p _ =>
      SimpleGraph.ConnectedComponent.sound (carry c c' f hfs ⟨p⟩)) ?_ ?_ ?_
  · rintro _ ⟨v, ⟨hv, hpv⟩, rfl⟩
    exact ⟨v, ⟨hv, (hp v hv).1 hpv⟩, congrArg _ (hf v hv).symm⟩
  · rintro _ _ ⟨v, ⟨hv, -⟩, rfl⟩ ⟨w, ⟨hw, -⟩, rfl⟩ e
    have := carry c' c g hgs (SimpleGraph.ConnectedComponent.exact e)
    rw [hf v hv, hf w hw, hg v hv, hg w hw] at this
    exact SimpleGraph.ConnectedComponent.sound this
  · rintro _ ⟨v, ⟨hv, hpv⟩, rfl⟩
    exact ⟨_, ⟨v, ⟨hv, (hp v hv).2 hpv⟩, rfl⟩, congrArg _ (hf v hv)⟩

end Colouring

end GlFoam
