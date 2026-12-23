import Canon.Lemmas.LanglandsTheory.LoopPosition.Shape

/-!
# Two specialisations of one loop

Where a family of points of one label has a coordinate on its discs and a loop, two morphisms to one
point that take the coordinate to one function take the loop to loops with one class: they differ
on the right by an arc.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.3.6.

## Main result

* `LanglandsTheory.mem_range_of_two_homs`: the loops differ by an arc.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands LanglandsStatement
open LanglandsSpectral (graphsFunctionsIdeal)
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Specialisations of one loop at one point differ by an arc.** -/
theorem mem_range_of_two_homs {C B : RootedGrassmannianPoint k H X 0} (f g : C ⟶ B)
    {ϖ : (PuncturedDiscData.functionsFunctor.obj (C.point.chain.discOn Set.univ) : Type u)}
    (hϖ : graphsFunctionsIdeal (C.point.chain.discOn Set.univ) = Ideal.span {ϖ})
    (φ : (PuncturedDiscData.functionsFunctor.obj (C.point.chain.discOn Set.univ) : Type u) ≃ₐ[k]
      (C.point.chain.algebra : Type u)⟦X⟧)
    (hφ : φ ϖ = PowerSeries.X)
    (hφc : ∀ c, φ ((C.point.chain.discOn Set.univ).baseHom c) = PowerSeries.C c)
    (ψ : (PuncturedDiscData.functionsFunctor.obj C.offDisc : Type u) ≃ₐ[k]
      (C.point.chain.algebra : Type u)⸨X⸩)
    (hψ : ∀ r, ψ ((PuncturedDiscData.functionsFunctor.map C.offHom).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k _ (φ r))
    (hfg : (PuncturedDiscData.functionsFunctor.map (ChainPoint.pushDiscHom f.hom.chain
        (L := Set.univ) (L' := Set.univ) (Set.subset_univ _))).hom ϖ =
      (PuncturedDiscData.functionsFunctor.map (ChainPoint.pushDiscHom g.hom.chain
        (L := Set.univ) (L' := Set.univ) (Set.subset_univ _))).hom ϖ)
    {s : testScheme (PuncturedDiscData.functionsFunctor.obj (C.point.chain.discOn Set.univ)) ⟶
      (C.point.chain.torsor ((ChainPoint.endNode C.isHecke).around Set.univ)).tot}
    {hs : s ≫ (C.point.chain.torsor ((ChainPoint.endNode C.isHecke).around Set.univ)).proj = 𝟙 _}
    {b : testScheme (PuncturedDiscData.functionsFunctor.obj C.offDisc) ⟶ hopfGroup k H}
    (hb : ChainMoves.IsMove C.startNode_le_offNode
      ((ChainPoint.endNode C.isHecke).around_le_offPoints _) C.frame_proj hs b) :
    (LoopGroup.map k H f.hom.chain.map.hom (testPointsEquiv ψ b))⁻¹ *
        LoopGroup.map k H g.hom.chain.map.hom (testPointsEquiv ψ b) ∈
      (ArcGroup.toLoopGroup k H B.point.chain.algebra).range := by
  let F := ChainPoint.pushDiscHom f.hom.chain (L := Set.univ) (L' := Set.univ) (Set.subset_univ _)
  let G := ChainPoint.pushDiscHom g.hom.chain (L := Set.univ) (L' := Set.univ) (Set.subset_univ _)
  let ϖ' := (PuncturedDiscData.functionsFunctor.map F).hom ϖ
  have hϖ' : graphsFunctionsIdeal (B.point.chain.discOn Set.univ) = Ideal.span {ϖ'} := by
    rw [← map_graphsFunctionsIdeal F (card_points_eq_one C) (card_points_eq_one B), hϖ,
      Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨φ', ψ', hφ', hφc', hψ'⟩ := exists_discSeries (punctured_discOn B) (card_points_eq_one B)
    hϖ' B.offHom rfl
  have hnat : ∀ (h : C ⟶ B),
      (PuncturedDiscData.functionsFunctor.map (ChainPoint.pushDiscHom h.hom.chain (L := Set.univ)
        (L' := Set.univ) (Set.subset_univ _))).hom ϖ = ϖ' →
      testPointsEquiv ψ' (functionsTestHom X (offPush h) ≫ b) =
        LoopGroup.map k H h.hom.chain.map.hom (testPointsEquiv ψ b) := fun h hh => by
    refine testPointsEquiv_comp (g := LaurentSeries.mapAlgHom h.hom.chain.map.hom) (AlgHom.congr_fun
      (discLaurent_natural (punctured_discOn C) hϖ C.offHom rfl φ ψ hψ
        (ChainPoint.pushDiscHom h.hom.chain (L := Set.univ) (L' := Set.univ) (Set.subset_univ _))
        (offPush h) B.offHom (PuncturedDiscData.Hom.ext
          (show 𝟙 _ ≫ 𝟙 _ ≫ h.hom.chain.map = h.hom.chain.map ≫ 𝟙 _ by simp)) φ' ψ' hψ'
        (discSeries_natural (punctured_discOn C) (card_points_eq_one C) hϖ φ hφ hφc _ φ'
          (hh ▸ hφ') hφc'))) b
  obtain ⟨sf, hsf, hbf⟩ := exists_isMove_push hb f
  obtain ⟨sg, hsg, hbg⟩ := exists_isMove_push hb g
  let N₁ := (ChainPoint.endNode B.isHecke).around Set.univ
  let c := (ChainMoves.existsUnique_isMove (le_refl N₁) (le_refl N₁) hsf hsg).exists
  obtain ⟨c, hc⟩ := c
  have hsec : ∀ {t} (ht : t ≫ (B.point.chain.torsor N₁).proj = 𝟙 _),
      ChainMoves.sectionAt (le_refl N₁) t ht = t := fun ht => by
    refine (ChainMoves.eq_sectionAt (le_refl N₁) _ ht ht ?_).symm
    refine ((congrArg (_ ≫ ·) (B.point.chain.restrict_refl N₁)).trans (Category.comp_id _)).trans ?_
    refine Eq.trans (Category.id_comp _).symm (congrArg (· ≫ _) ?_)
    refine Eq.symm ((ChainPoint.functionsTestHom_congr (g := 𝟙 _) rfl).trans ?_)
    rw [functionsTestHom, CategoryTheory.Functor.map_id]
    exact PuncturedDiscData.testHom_id _
  have hsg' : lift sf c ≫ (B.point.chain.torsor N₁).act = sg := by
    have h := hc
    unfold ChainMoves.IsMove at h
    rwa [hsec, hsec] at h
  have h₂ := hbf.act_right c
  subst hsg'
  have hu := hbg.unique h₂
  refine ⟨testPointsEquiv φ' c, ?_⟩
  rw [← hnat f rfl, ← hnat g hfg.symm, hu, map_mul, inv_mul_cancel_left]
  exact (testPointsEquiv_comp hψ' c).symm

end LanglandsTheory

end
