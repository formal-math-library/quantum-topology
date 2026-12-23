/-
Lemmas only: added faces next to old ones in a split layout.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineVertex
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Finer
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitLayout

/-!
# Added faces next to old ones

In a layout split by a slab that keeps still along the free steps where old sheets cross coarse
lines, no face is added on a coarse plane inside a sector that reaches old sheets.  Off the slab
the cubes of a new sector with an added face are on one side if those of every old sector that
sees the slab are.

## Main results

* `FloerLinks.Lattice.Layout.not_onCoarse_of_added`: added faces avoid the coarse planes.
* `FloerLinks.Lattice.Layout.above_eq_of_side`: one side of the slab in a new sector.
-/

open Grid.Cubical

namespace FloerLinks.Lattice.Layout

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {v : Vertex}
  {o a b : Octant} {r s : Plane}

/-- The slab keeps still along free steps where old sheets cross coarse lines at the vertex. -/
def IsStillAt (L : Layout) (M : ℕ) (slab : Finset Vertex) (v : Vertex) : Prop :=
  ∀ o e a p q, IsExposed (L.refined M).sheets v o e →
    SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
      ¬IsExposed (L.refined M).sheets v a p →
        (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab)

/-- An added face separates a cube of the slab from one off it. -/
theorem mem_slab_flip_iff (he : IsExposed (L.split M slab above).sheets v a r)
    (hne : ¬IsExposed (L.refined M).sheets v a r) :
    octantCube v (a.flip r) ∈ slab ↔ octantCube v a ∉ slab := by
  have hd := (mem_split.1 he).resolve_left hne
  have h₁ := cubeOn_octantFace v a r
  have h₂ := cubeOn_octantFace v (a.flip r) r
  rw [octantFace_flip, Octant.side_flip_self] at h₂
  rw [← h₁, ← h₂]
  cases a.side r <;> simp only [Bool.not_false, Bool.not_true, ne_eq, decide_eq_decide] at hd ⊢ <;>
    tauto

/-- On a coarse plane with another no face is added in a sector that reaches old sheets. -/
theorem isExposed_refined_of_still (hstill : L.IsStillAt M slab v) :
    ∀ p q, p ≠ q → OnCoarse M v p → OnCoarse M v q →
      (∃ b s, SameSector (L.refined M).sheets v o b ∧ IsExposed (L.refined M).sheets v b s) →
      ∀ a, SameSector (L.refined M).sheets v o a → ∀ r, OnCoarse M v r →
        IsExposed (L.split M slab above).sheets v a r →
          IsExposed (L.refined M).sheets v a r := by
  intro p q hpq hp hq ⟨b, s, hb, hbs⟩ a ha r hr he
  by_contra hne
  obtain ⟨t, hrt, ht⟩ : ∃ t, r ≠ t ∧ OnCoarse M v t := by
    by_cases h : r = p
    · exact ⟨q, h ▸ hpq, hq⟩
    · exact ⟨p, h, hp⟩
  have h := hstill b s a r t hbs (hb.symm.trans ha) hrt hr ht hne
  have h' := mem_slab_flip_iff (above := above) he hne
  tauto

/-- Old faces lie on coarse planes. -/
theorem onCoarse_of_isExposed (hM : 0 < M) (he : IsExposed (L.refined M).sheets v a r) :
    OnCoarse M v r :=
  ((isExposed_refine_iff hM (mem_refined hM)).1 he).1

/-- **Added faces avoid the coarse planes** in a sector that reaches old sheets. -/
theorem not_onCoarse_of_added (hM : 0 < M) (hstill : L.IsStillAt M slab v)
    (hb : SameSector (L.refined M).sheets v o b) (hbs : IsExposed (L.refined M).sheets v b s)
    (ha : SameSector (L.refined M).sheets v o a)
    (he : IsExposed (L.split M slab above).sheets v a r)
    (hne : ¬IsExposed (L.refined M).sheets v a r) : ¬OnCoarse M v r := fun hr => by
  have hs := onCoarse_of_isExposed hM hbs
  by_cases h : ∃ t, t ≠ r ∧ OnCoarse M v t
  · obtain ⟨t, htr, ht⟩ := h
    exact hne (isExposed_refined_of_still hstill t r htr ht hr ⟨b, s, hb, hbs⟩ a ha r hr he)
  push Not at h
  obtain rfl : s = r := by_contra fun e => h s e hs
  rw [isExposed_refine_iff hM (mem_refined hM)] at hbs hne
  refine hne ⟨hr, ?_⟩
  by_cases hside : a.side s = b.side s
  · rw [show coarseOctant M v a = coarseOctant M v b from Octant.ext_side fun q => by
      rcases eq_or_ne q s with rfl | hq
      · rw [side_coarseOctant_of_on hr, side_coarseOctant_of_on hr, hside]
      · rw [side_coarseOctant_of_not_on (h q hq), side_coarseOctant_of_not_on (h q hq)]]
    exact hbs.2
  · rw [show coarseOctant M v a = (coarseOctant M v b).flip s from Octant.ext_side fun q => by
      rcases eq_or_ne q s with rfl | hq
      · rw [Octant.side_flip_self, side_coarseOctant_of_on hr, side_coarseOctant_of_on hr]
        exact Bool.eq_not.2 hside
      · rw [Octant.side_flip_of_ne _ hq, side_coarseOctant_of_not_on (h q hq),
          side_coarseOctant_of_not_on (h q hq)]]
    exact isExposed_flip_iff.2 hbs.2

/-- **Off the slab a new sector with an added face is on one side.** -/
theorem above_eq_of_side
    (hside : ∀ a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (ho : octantCube v o ∉ slab) (ha : SameSector (L.split M slab above).sheets v o a)
    (he : IsExposed (L.split M slab above).sheets v a r)
    (hne : ¬IsExposed (L.refined M).sheets v a r) :
    above (octantCube v a) = above (octantCube v o) := by
  have hmem : ∀ x, SameSector (L.split M slab above).sheets v o x → octantCube v x ∉ slab := by
    intro x hx
    induction hx with
    | refl => exact ho
    | @tail x y _ hxy ih =>
      obtain ⟨t, ht, rfl⟩ := hxy
      have hiff : decide ((octantFace v x t).cubeOn true ∈ slab) =
          decide ((octantFace v x t).cubeOn false ∈ slab) :=
        not_not.1 fun h => ht (mem_split.2 (.inr h))
      rw [decide_eq_decide] at hiff
      have h₁ := cubeOn_octantFace v x t
      have h₂ := cubeOn_octantFace v (x.flip t) t
      rw [octantFace_flip, Octant.side_flip_self] at h₂
      rw [← h₁] at ih
      rw [← h₂]
      cases hx' : x.side t <;> rw [hx'] at ih
      · exact fun h => ih (hiff.1 h)
      · exact fun h => ih (hiff.2 h)
  have hd : SameSector (L.refined M).sheets v a (a.flip r) := SameSector.flip hne
  exact hside a o (a.flip r) hd.symm
    (hd.symm.trans (ha.of_subset fun _ h => mem_split.2 (.inl h)).symm)
    ((mem_slab_flip_iff he hne).2 (hmem a ha)) (hmem a ha) ho

end FloerLinks.Lattice.Layout
