/-
The split product commutes with the maps of movies on the two sides of a plane.
-/
import Canon.FoamCategories.Ball.Proofs.MovieMaps
import Canon.Lemmas.KhovanovStudies.LasagnaNatural.Proofs.SideMaps
import Canon.Lemmas.KhovanovStudies.LasagnaNatural.Proofs.TurnExchange
import Canon.Lemmas.KhovanovStudies.LasagnaNatural.Proofs.Unions

/-!
# Naturality of the split product

Two cobordisms on the two sides of a plane are run one after the other: the one on the right acts
on the right factor beside the still link, and by a half turn the one on the left on the left.

## Main results

* `KhovanovStudies.LasagnaNatural.isMovieNatural_diagramMul`: **the split product is natural.**
-/

open Set GlFoam FoamCat Knot FloerLinks Lasagna.GlTwo
open FurtherProofs.LasagnaAlgebra (IsMovieNatural diagramMul)
open FurtherProofs.SplitProduct (IsBeside IsStillUnion linkOf splitMul cylinder_lt
  exists_isBeside exists_union_between isJoinOf_ends isJoinOf_join
  isUnionOf_cylinder_join movieMap_splitMul_redraw sameFrames_of_isUnionOf)
open scoped Manifold ContDiff

noncomputable section

namespace KhovanovStudies.LasagnaNatural

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]

/-- Redrawing a union of still links keeps split products. -/
theorem movieMap_splitMul_cylinders (hone : Ball.HasOneMovieMap N k) {X Y Z Z' : DrawnLink}
    (hZ : IsBeside X Y Z) (hZ' : IsBeside X Y Z') {c : ℝ} (hX : ∀ x ∈ X.link.carrier, x 0 < c)
    (hY : ∀ x ∈ Y.link.carrier, c < x 0) {C : LinkCobordism Z.link Z'.link}
    (hC : IsStillUnion X C (LinkCobordism.cylinder Y.link))
    {h : KhR N k Z.diagram →ₗ[k] KhR N k Z'.diagram} (hh : IsMovieMap N k Z Z' C h)
    (x : KhR N k X.diagram) (y : KhR N k Y.diagram) :
    h (splitMul N k hZ.sideBySide x y) = splitMul N k hZ'.sideBySide x y := by
  obtain ⟨⟨hs, hs₀⟩, -⟩ := isJoinOf_ends (L := linkOf X) (K := linkOf Y) (K' := linkOf Y) hC hX
    (fun p hp => hY _ hp)
  have e := sameFrames_of_isUnionOf (isUnionOf_cylinder_join hs) hC
    (LinkCobordism.SameFrames.refl (LinkCobordism.cylinder Y.link))
  have e₀ := LinkCobordism.sameFrames_cylinder hs₀
    (LinkCobordism.cylinder ((linkOf X).join (linkOf Y) hs).2).toSlab.slice_zero
  exact movieMap_splitMul_redraw hone hZ hZ' (LinkCobordism.SameFrames.refl _)
    (LinkCobordism.SameFrames.refl _) (e₀.trans e) (isMovieMap_cylinder k X)
    (isMovieMap_cylinder k Y) hh x y

set_option maxHeartbeats 800000 in
/-- **The split product commutes with the maps of movies on the two sides of a plane.** -/
theorem isMovieNatural_diagramMul (hN : 2 ≤ N) : IsMovieNatural (diagramMul N k) := by
  intro X X' Y Y' Z Z' hZ hZ' c S S' T hS hS' hT f g h hf hg hh x y
  have hone : Ball.HasOneMovieMap N k := TwoColours.hasOneMovieMap hN
  obtain ⟨hX, hX'⟩ := ends_subset (L := linkOf X) (L' := linkOf X') (P := fun z => z 0 < c) hS
  obtain ⟨hY, hY'⟩ := ends_subset (L := linkOf Y) (L' := linkOf Y') (P := fun z => c < z 0) hS'
  obtain ⟨hU, hU'⟩ := isJoinOf_of_isUnionOf hT hS hS'
  have h₀ : IsSeparated (linkOf X) (linkOf Y) := ⟨c, hX, hY⟩
  have hm : IsSeparated (linkOf X') (linkOf Y) := ⟨c, hX', hY⟩
  have h₁ : IsSeparated (linkOf X') (linkOf Y') := ⟨c, hX', hY'⟩
  obtain ⟨a, ha⟩ := exists_isBeside (X := X) (Y := Y) ⟨c, .inl ⟨hX, hY⟩⟩ h₀.disjoint
    hZ.sideBySide.1 hZ.sideBySide.2.1
  obtain ⟨m, hm'⟩ := exists_isBeside (X := X') (Y := Y) ⟨c, .inl ⟨hX', hY⟩⟩ hm.disjoint
    hZ'.sideBySide.1 hZ.sideBySide.2.1
  obtain ⟨a', ha'⟩ := exists_isBeside (X := X') (Y := Y') ⟨c, .inl ⟨hX', hY'⟩⟩ h₁.disjoint
    hZ'.sideBySide.1 hZ'.sideBySide.2.1
  have cX' := cylinder_lt (L := linkOf X') hX'
  have cY : ∀ p ∈ (LinkCobordism.cylinder Y.link).carrier, c < p.1 0 := fun p hp => hY _ hp
  have cY' : ∀ p ∈ (LinkCobordism.cylinder Y'.link).carrier, c < p.1 0 := fun p hp => hY' _ hp
  obtain ⟨T₁, hT₁⟩ := exists_isUnionOf_between (U' := linkOf m.toDrawnLink) (L := linkOf X)
    (L' := linkOf X') (K := linkOf Y) (K' := linkOf Y) hS cY hU (isJoinOf_join hm)
  obtain ⟨T₂, hT₂⟩ := exists_isUnionOf_between (U := linkOf m.toDrawnLink) (L := linkOf X')
    (L' := linkOf X') (K := linkOf Y) (K' := linkOf Y') cX' hS' (isJoinOf_join hm) hU'
  obtain ⟨C, hC⟩ := exists_union_between (L := linkOf X) (K := linkOf Y) (K' := linkOf Y)
    (U' := linkOf a.toDrawnLink) hX cY hU (isJoinOf_join h₀)
  obtain ⟨C', hC'⟩ := exists_union_between (L := linkOf X') (K := linkOf Y') (K' := linkOf Y')
    (U := linkOf a'.toDrawnLink) hX' cY' (isJoinOf_join h₁) hU'
  obtain ⟨A₁, hA₁⟩ := exists_isUnionOf (L := linkOf X) (L' := linkOf X') (K := linkOf Y)
    (K' := linkOf Y) S (LinkCobordism.cylinder Y.link) hS cY h₀ hm
  obtain ⟨A₂, hA₂⟩ := exists_isUnionOf (L := linkOf X') (L' := linkOf X') (K := linkOf Y)
    (K' := linkOf Y') (LinkCobordism.cylinder X'.link) S' cX' hS' hm h₁
  have i₀ := (isotopicB_union_interchange hS hS' hT).1 (h := hm) (T₁ := T₁) (T₂ := T₂) hT₁ hT₂
  have i₁ := (isotopicB_union_interchange hS cY hT₁).2 (h := h₀) (T₁ := C) (T₂ := A₁) hC hA₁
  have i₂ := (isotopicB_union_interchange cX' hS' hT₂).2 (h := h₁) (T₁ := A₂) (T₂ := C') hA₂ hC'
  obtain ⟨c₀, hc₀⟩ := (hone Z a.toDrawnLink C).exists
  obtain ⟨l, hl⟩ := (hone a.toDrawnLink m.toDrawnLink A₁).exists
  obtain ⟨r, hr⟩ := (hone m.toDrawnLink a'.toDrawnLink A₂).exists
  obtain ⟨c₁, hc₁⟩ := (hone a'.toDrawnLink Z' C').exists
  obtain rfl : h = (c₁.comp r).comp (l.comp c₀) :=
    (hone Z Z' T).unique hh (.comp (.comp hc₀ hl i₁) (.comp hr hc₁ i₂) i₀)
  show ((c₁.comp r).comp (l.comp c₀)) (splitMul N k hZ.sideBySide x y) =
    splitMul N k hZ'.sideBySide (f x) (g y)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    movieMap_splitMul_cylinders hone hZ ha hX hY hC hc₀,
    movieMap_splitMul_still_right hone (fun R => commutes hone R) hY hS ha hm' hA₁ hf hl,
    movieMap_splitMul_still hone hX' hS' (commutes hone S') hm' ha' hA₂ hg hr,
    movieMap_splitMul_cylinders hone ha' hZ' hX' hY' hC' hc₁]

end KhovanovStudies.LasagnaNatural

end
