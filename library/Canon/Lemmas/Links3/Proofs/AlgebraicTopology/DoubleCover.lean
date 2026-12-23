import Canon.Lemmas.FurtherNotions.SimplicialCocycle
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.CoverExists

/-!
# Coboundaries and double covers of triangulated surfaces

The proofs on odd discs give a triangulated surface by the finite set of its triangles.  The
simplicial complex of these triangles, their edges and their vertices carries the official notions.

## Main results

* `Published3.Links.DoubleCover.isCoboundaryOn_iff`: functions that are coboundaries on the edges.
* `Published3.Links.DoubleCover.mem_complexOf_liftTriangles_iff`: the triangles of a double cover.
-/

open NormalSurfaces.Haken Canon.TriangleSurface Published2

namespace Published3.Links.DoubleCover

/-- The simplicial complex of the faces of the simplices in a finite set. -/
def complexOf {α : Type*} (X : Finset (Finset α)) : PreAbstractSimplicialComplex α where
  faces := {s | s.Nonempty ∧ ∃ t ∈ X, s ⊆ t}
  isRelLowerSet_faces := fun _ ⟨h0, t, ht, hst⟩ =>
    ⟨h0, fun _ hs h => ⟨h, t, ht, hs.trans hst⟩⟩

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **Coboundaries.**  A function modulo two of the pairs of vertices is a coboundary on the edges
of a set of triangles exactly when it has there the values of an official cocycle on the complex of
the triangles that is a coboundary. -/
theorem isCoboundaryOn_iff (X : Finset (Finset α)) (c : α → α → ZMod 2) :
    IsCoboundaryOn X c ↔
      ∃ g : SimplicialCocycle (complexOf X).addSingletons (Multiplicative (ZMod 2)),
        g.IsCoboundary ∧ ∀ a b, a ≠ b → {a, b} ∈ complexOf X → g a b = .ofAdd (c a b) := by
  have hX {a b : α} (hab : a ≠ b) : {a, b} ∈ edges X ↔ {a, b} ∈ complexOf X := by
    rw [mem_edges, and_iff_right (Finset.card_pair hab)]
    exact ⟨fun h => ⟨Finset.insert_nonempty _ _, h⟩, fun h => h.2⟩
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨g, hg, -⟩ := (SimplicialCocycle.existsUnique_iff (K := (complexOf X).addSingletons)
      (z := fun a b => Multiplicative.ofAdd (φ a + φ b))).2 fun _ _ a _ b _ d _ =>
        congrArg Multiplicative.ofAdd (by
          change φ a + φ b + (φ b + φ d) = φ a + φ d
          rw [add_assoc, CharTwo.add_cancel_left])
    refine ⟨g, ⟨fun a => .ofAdd (φ a), fun a b hab => (hg a b hab).trans ?_⟩, fun a b hab h => ?_⟩
    · rw [← ofAdd_neg, ← ofAdd_add, CharTwo.neg_eq]
    · rw [hg a b (Or.inl h), hφ a b hab ((hX hab).2 h)]
  · rintro ⟨g, ⟨φ, hφ⟩, hg⟩
    refine ⟨fun a => (φ a).toAdd, fun a b hab h => ?_⟩
    have h1 := (hg a b hab ((hX hab).1 h)).symm.trans (hφ a b (Or.inl ((hX hab).1 h)))
    have h2 := congrArg Multiplicative.toAdd h1
    rwa [toAdd_ofAdd, toAdd_mul, toAdd_inv, CharTwo.neg_eq] at h2

/-- **Double covers.**  Let `L v i` be the point over the vertex `v` in the sheet `i`, and let `c`
have the values of an official cocycle on the complex of a set of triangles.  The complex of the
lifted triangles is the part of the official covering over this complex. -/
theorem mem_complexOf_liftTriangles_iff (L : α → ZMod 2 → β) {c : α → α → ZMod 2}
    {S : Finset (Finset α)}
    {g : SimplicialCocycle (complexOf S).addSingletons (Multiplicative (ZMod 2))}
    (hg : ∀ a b, {a, b} ∈ complexOf S → g a b = .ofAdd (c a b)) (s : Finset β) :
    s ∈ complexOf (liftTriangles L c S) ↔ ∃ r ∈ g.cover, r.image Prod.snd ∈ complexOf S ∧
      r.image (fun p => L p.2 p.1.toAdd) = s := by
  have hval {t : Finset α} (ht : t ∈ S) {x y : α} (hx : x ∈ t) (hy : y ∈ t) :
      g x y = .ofAdd (c x y) :=
    hg x y ⟨Finset.insert_nonempty _ _, t, ht,
      Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)⟩
  have hc : ∀ t ∈ S, ∀ x ∈ t, ∀ y ∈ t, ∀ w ∈ t, c x y + c y w = c x w := by
    intro t ht x hx y hy w hw
    have h := g.mul_apply (Or.inl ⟨⟨x, hx⟩, t, ht, subset_rfl⟩) hx hy hw
    rw [hval ht hx hy, hval ht hy hw, hval ht hx hw] at h
    exact Multiplicative.ofAdd.injective h
  constructor
  · rintro ⟨⟨x, hx⟩, t', ht', hs⟩
    obtain ⟨t, ht, v, i, hv, rfl⟩ : ∃ t ∈ S, ∃ v i, v ∈ t ∧ liftSimplex L c t v i = t' := by
      simpa [liftTriangles] using ht'
    have hmem {y : β} (hy : y ∈ s) : ∃ u ∈ t, L u (i + c v u) = y := Finset.mem_image.1 (hs hy)
    let r : Finset (Multiplicative (ZMod 2) × α) :=
      {u ∈ t | L u (i + c v u) ∈ s}.image fun u => (.ofAdd (i + c v u), u)
    have hr {p : Multiplicative (ZMod 2) × α} (hp : p ∈ r) :
        p.2 ∈ t ∧ p.1 = .ofAdd (i + c v p.2) ∧ L p.2 p.1.toAdd ∈ s := by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨(Finset.mem_filter.1 hu).1, rfl, (Finset.mem_filter.1 hu).2⟩
    have hr' {y : β} (hy : y ∈ s) : ∃ p ∈ r, L p.2 p.1.toAdd = y := by
      obtain ⟨u, hu, rfl⟩ := hmem hy
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hu, hy⟩), rfl⟩
    have hS : r.image Prod.snd ∈ complexOf S := by
      refine ⟨?_, t, ht, fun u hu => ?_⟩
      · obtain ⟨p, hp, -⟩ := hr' hx
        exact ⟨p.2, Finset.mem_image_of_mem _ hp⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
        exact (hr hp).1
    refine ⟨r, ⟨Or.inl hS, fun p hp q hq => ?_⟩, hS, ?_⟩
    · rw [(hr hp).2.1, (hr hq).2.1, hval ht (hr hp).1 (hr hq).1, ← ofAdd_add, add_assoc,
        hc t ht v hv _ (hr hp).1 _ (hr hq).1]
    · ext y
      rw [Finset.mem_image]
      exact ⟨fun ⟨p, hp, h⟩ => h ▸ (hr hp).2.2, hr'⟩
  · rintro ⟨r, ⟨-, hr⟩, ⟨h0, t, ht, hrt⟩, rfl⟩
    obtain ⟨p, hp⟩ := Finset.image_nonempty.1 h0
    have hmem {q : Multiplicative (ZMod 2) × α} (hq : q ∈ r) : q.2 ∈ t :=
      hrt (Finset.mem_image_of_mem _ hq)
    refine ⟨⟨_, Finset.mem_image_of_mem _ hp⟩, liftSimplex L c t p.2 p.1.toAdd,
      Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨(p.2, p.1.toAdd),
        Finset.mem_product.2 ⟨hmem hp, Finset.mem_univ _⟩, rfl⟩⟩, fun y hy => ?_⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    refine Finset.mem_image.2 ⟨q.2, hmem hq, congrArg (L q.2) ?_⟩
    rw [hr p hp q hq, hval ht (hmem hp) (hmem hq), toAdd_mul, toAdd_ofAdd]

end Published3.Links.DoubleCover
