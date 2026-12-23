import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasLocality

/-!
# Squares with an acyclic corner and the image of an atlas

Let `p : E ⟶ W` be an atlas with backward lifts and let a square of algebras have a map from its
left corner to its right corner that is bijective on homology and compatible with the apex, and
bottom leg bijective on `H₀`.  When `W` is local along the square, a point over the apex is in the
image as soon as its transport to the right corner is.  When this holds along augmentations to a
common algebra, the image is reflected along the maps compatible with them.

## Main results

* `LanglandsSpectral.mem_range_apex_of_isHomologyBijective`: the apex.
* `LanglandsSpectral.mem_range_of_augmentation`: reflection along compatible maps.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization CommDGAlgCat DerivedGeometry
open SSet (leftFibrations Edge)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {E W : Over (animatedAlgebras k : SSet.{u + 1})} {p : E ⟶ W}

/-- **Points over the apex of a square with an acyclic left corner.** When `W` is local along the
square, a point over the apex is in the image when its transport to the right corner is. -/
theorem mem_range_apex_of_isHomologyBijective (hback : HasBackLifts p)
    (hW : leftFibrations W.hom) (hp : leftFibrations p.left)
    (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom)
    (D : WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k)
    (hD : ∀ l, ∀ i < 0, (D.obj l).obj.deg i = ⊥)
    (hr : Function.Bijective
      (homologyZeroMap (D.map (WithInitial.incl.map WalkingCospan.Hom.inr))))
    (hloc : SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} WalkingCospan)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} WalkingCospan) ≫ resolvedDiagram D) ⟶
          Over.mk (resolvedDiagram D)) W)
    {c : D.obj (WithInitial.of WalkingCospan.left) ⟶ D.obj (WithInitial.of WalkingCospan.right)}
    (hac : D.map (WithInitial.homTo WalkingCospan.left) ≫ c =
      D.map (WithInitial.homTo WalkingCospan.right))
    (hc : IsHomologyBijective c) {x z : W.left _⦋0⦌} (d : Edge x z)
    (hd : W.hom.app _ d.edge =
      (resolutionEdge (D.map (WithInitial.homTo WalkingCospan.right))).edge)
    (hz : z ∈ Set.range (p.left.app (op ⦋0⦌))) : x ∈ Set.range (p.left.app (op ⦋0⦌)) := by
  have := animatedAlgebras.quasicategory k
  let ψ := resolvedDiagram D
  let t : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan))) _⦋0⦌ :=
    ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)
  have := mono_nerveMap_shapeIncl.{u} WalkingCospan
  have hx : W.hom.app _ x = ψ.app _ t := by
    rw [← d.src_eq, SSet.δ_naturality_apply, hd, (resolutionEdge _).src_eq]
    exact (resolvedDiagram_app D WithInitial.star).symm
  -- extend the point over the square
  have := leftAnodyne_const_asSmall.{u + 1} (J := WithInitial WalkingCospan)
    WithInitial.starInitial _ hW
  have sq : CommSq (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ W.left) (SSet.const t) W.hom ψ :=
    ⟨by rw [SSet.const_comp, SSet.const_comp, hx]⟩
  let ξ : Over.mk ψ ⟶ W := Over.homMk sq.lift sq.fac_right
  have hξt : ξ.left.app _ t = x := by
    have h := congrArg SSet.yonedaEquiv sq.fac_left
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    exact h
  let val : WithInitial WalkingCospan → W.left _⦋0⦌ := fun j =>
    ξ.left.app _ (ComposableArrows.mk₀ (AsSmall.up.obj j))
  have hedge : ∀ {i j : WithInitial WalkingCospan} (g : i ⟶ j), ∃ e : Edge (val i) (val j),
      W.hom.app _ e.edge = (resolutionEdge (D.map g)).edge := fun {i j} g =>
    ⟨(nerve.edgeMk (AsSmall.up.map g)).map ξ.left,
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ξ) _) _).trans
        (resolvedDiagram_edge D g)⟩
  -- the values on the cospan are in the image
  obtain ⟨er, her⟩ := hedge (WithInitial.homTo WalkingCospan.right)
  have hrt : val (WithInitial.of WalkingCospan.right) ∈ Set.range (p.left.app (op ⦋0⦌)) :=
    mem_range_of_factor p hW hp (hD _) (hD _) (Category.comp_id _)
      (isHomologyBijective_id _)
      (Edge.mk er.edge (er.src_eq.trans hξt) er.tgt_eq) her d hd hz
  obtain ⟨el, hel⟩ := hedge (WithInitial.homTo WalkingCospan.left)
  have hl : val (WithInitial.of WalkingCospan.left) ∈ Set.range (p.left.app (op ⦋0⦌)) :=
    mem_range_of_factor p hW hp (hD _) (hD _) hac hc
      (Edge.mk el.edge (el.src_eq.trans hξt) el.tgt_eq) hel d hd hz
  obtain ⟨e₁, -⟩ := hedge (WithInitial.incl.map WalkingCospan.Hom.inl)
  have ho : val (WithInitial.of WalkingCospan.one) ∈ Set.range (p.left.app (op ⦋0⦌)) :=
    hp.range_edge e₁ hl
  let i : Over.mk (nerveMap (shapeIncl.{u} WalkingCospan) ≫ ψ) ⟶ Over.mk ψ :=
    Over.homMk (nerveMap (shapeIncl.{u} WalkingCospan)) rfl
  have : Mono i.left := mono_nerveMap_shapeIncl.{u} WalkingCospan
  let D' := WithInitial.incl ⋙ D
  have hD' : resolvedDiagram D' = nerveMap (shapeIncl.{u} WalkingCospan) ≫ ψ := rfl
  let y : Over.mk (resolvedDiagram D') ⟶ W :=
    Over.homMk (i.left ≫ ξ.left) ((Category.assoc _ _ _).trans
      ((congrArg (i.left ≫ ·) (Over.w ξ)).trans hD'.symm))
  obtain ⟨e, he⟩ := exists_lift_cospanDiagram hback hW hp hE D'
    (fun j => hD (WithInitial.of j)) hr y fun v => by
      obtain ⟨⟨j⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
      show ξ.left.app _ (i.left.app _ _) ∈ _
      rw [show i.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up j)) =
        ComposableArrows.mk₀ (AsSmall.up.obj (WithInitial.of j)) from ComposableArrows.ext₀ rfl]
      match j with
      | WalkingCospan.left => exact hl
      | WalkingCospan.right => exact hrt
      | WalkingCospan.one => exact ho
  rw [← hξt]
  exact mem_range_of_restricts ((SSet.isLocalAlong_iff_restricts i hW).1 hloc) p hp hE ξ
    (Over.homMk e.left ((Over.w e).trans hD')) (Over.OverMorphism.ext
      (show e.left ≫ p.left = _ from (congrArg CommaMorphism.left he))) t

/-- **Reflection along maps compatible with augmentations.** When the transports along `a` reflect
the image and `g ≫ a' = a`, so do the transports along `g`. -/
theorem mem_range_of_augmentation (hW : leftFibrations W.hom) (hp : leftFibrations p.left)
    {P P' T : CommDGAlgCat.{u} k} {a : P ⟶ T} {a' : P' ⟶ T} {g : P ⟶ P'} (hg : g ≫ a' = a)
    (ha : ∀ {x z : W.left _⦋0⦌} (d : Edge x z), W.hom.app _ d.edge = (resolutionEdge a).edge →
      z ∈ Set.range (p.left.app (op ⦋0⦌)) → x ∈ Set.range (p.left.app (op ⦋0⦌)))
    {x y : W.left _⦋0⦌} (d : Edge x y) (hd : W.hom.app _ d.edge = (resolutionEdge g).edge)
    (hy : y ∈ Set.range (p.left.app (op ⦋0⦌))) : x ∈ Set.range (p.left.app (op ⦋0⦌)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨b, hb₁, hb⟩ := hW.exists_lift_edge y (resolutionEdge a').edge
    ((resolutionEdge a').src_eq.trans (by
      rw [← d.tgt_eq, SSet.δ_naturality_apply, hd, (resolutionEdge g).tgt_eq]))
  let d' : Edge y (W.left.δ 0 b) := Edge.mk b hb₁ rfl
  obtain ⟨s⟩ := nonempty_compStruct_resolutionEdge g a' hg
  obtain ⟨d'', hd'', -⟩ := hW.exists_composite d d'
    (b := Edge.mk (resolutionEdge a).edge
      ((resolutionEdge a).src_eq.trans (by
        rw [← d.src_eq, SSet.δ_naturality_apply, hd, (resolutionEdge g).src_eq]))
      ((resolutionEdge a).tgt_eq.trans (by
        rw [SSet.δ_naturality_apply, hb, (resolutionEdge a').tgt_eq])))
    (Edge.CompStruct.mk s.simplex (s.d₂.trans hd.symm) (s.d₀.trans hb.symm) s.d₁)
  exact ha d'' hd'' (hp.range_edge d' hy)

end LanglandsSpectral

end
