import Canon.Lemmas.LanglandsTheory.CartanPosition.Position
import Canon.Lemmas.LanglandsTheory.LoopPosition.DiscSeries
import Canon.Lemmas.LanglandsTheory.LoopPosition.Cartan
import Canon.Lemmas.LanglandsTheory.Tori.Position

/-!
# Shapes of points from their loops

Where the disc of a one-label point is read as series in a coordinate, the move from the
trivialisation to a section of the second bundle is a loop over the parameters.  Wherever this
loop becomes `a t^l b` for arcs `a`, `b` the point has the shape of the position `l`.

## Main results

* `LanglandsTheory.hasPositionShape_of_loop`: the shape.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands LanglandsStatement
open LanglandsSpectral (graphsFunctionsIdeal)
open scoped MonObj PowerSeries LaurentSeries

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}

/-- **A point whose loop is `a t^l b` has the shape of the position `l`.** -/
theorem hasPositionShape_of_loop {C B : RootedGrassmannianPoint k H X 0} (f : C ⟶ B)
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
    {s : testScheme (PuncturedDiscData.functionsFunctor.obj (C.point.chain.discOn Set.univ)) ⟶
      (C.point.chain.torsor ((ChainPoint.endNode C.isHecke).around Set.univ)).tot}
    {hs : s ≫ (C.point.chain.torsor ((ChainPoint.endNode C.isHecke).around Set.univ)).proj = 𝟙 _}
    {b : testScheme (PuncturedDiscData.functionsFunctor.obj C.offDisc) ⟶ hopfGroup k H}
    (hb : ChainMoves.IsMove C.startNode_le_offNode
      ((ChainPoint.endNode C.isHecke).around_le_offPoints _) C.frame_proj hs b)
    {a' b' : ArcGroup k H B.point.chain.algebra}
    (e : LoopGroup.map k H f.hom.chain.map.hom (testPointsEquiv ψ b) =
      ArcGroup.toLoopGroup k H _ a' * loopTranslation P l B.point.chain.algebra *
        ArcGroup.toLoopGroup k H _ b') :
    HasPositionShape B P l := by
  let F := ChainPoint.pushDiscHom f.hom.chain (L := Set.univ) (L' := Set.univ) (Set.subset_univ _)
  let ϖ' := (PuncturedDiscData.functionsFunctor.map F).hom ϖ
  have hϖ' : graphsFunctionsIdeal (B.point.chain.discOn Set.univ) = Ideal.span {ϖ'} := by
    rw [← map_graphsFunctionsIdeal F (card_points_eq_one C) (card_points_eq_one B), hϖ,
      Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨φ', ψ', hφ', hφc', hψ'⟩ := exists_discSeries (punctured_discOn B) (card_points_eq_one B)
    hϖ' B.offHom rfl
  have hnat := discLaurent_natural (punctured_discOn C) hϖ C.offHom rfl φ ψ hψ F (offPush f)
    B.offHom (PuncturedDiscData.Hom.ext
      (show 𝟙 _ ≫ 𝟙 _ ≫ f.hom.chain.map = f.hom.chain.map ≫ 𝟙 _ by simp)) φ' ψ' hψ'
    (discSeries_natural (punctured_discOn C) (card_points_eq_one C) hϖ φ hφ hφc F φ' hφ' hφc')
  obtain ⟨s', hs', hb'⟩ := exists_isMove_push hb f
  have harc : ∀ x : testScheme (PuncturedDiscData.functionsFunctor.obj
      (B.point.chain.discOn Set.univ)) ⟶ hopfGroup k H,
      testPointsEquiv ψ' (functionsTestHom X B.offHom ≫ x) =
        ArcGroup.toLoopGroup k H _ (testPointsEquiv φ' x) :=
    fun x => testPointsEquiv_comp hψ' x
  have hu : IsUnit ((PuncturedDiscData.functionsFunctor.map B.offHom).hom ϖ') :=
    (coordinate_properties (f := B.offHom) (punctured_discOn B) rfl hϖ').2.2.1
  obtain ⟨ϖ₀, hϖ₀⟩ :=
    (LanglandsSpectral.bijective_toPuncturedAt (punctured_discOn B)).2 ϖ'
  let x := (testPointsEquiv φ').symm a'
  let y := (testPointsEquiv φ').symm b'⁻¹
  refine ⟨_, ChainMoves.act_proj_eq_id (C := B.point.chain)
    ((ChainPoint.endNode B.isHecke).around Set.univ) hs' y, x, ϖ₀, hu.unit, fun i => ?_, ?_, ?_⟩
  · rw [pointDiscIdeal_eq_discKer_of_card (D := B.offDisc) (card_points_eq_one B) i]
    have h := congrArg (Ideal.comap (toPuncturedAt (B.point.chain.discOn Set.univ).tuple
      (B.point.chain.discOn Set.univ).puncturedLabels).hom)
      (hϖ'.trans ((Ideal.map_span _ {ϖ₀}).trans ((congrArg Ideal.span Set.image_singleton).trans
        (congrArg (fun z => Ideal.span {z}) hϖ₀))).symm)
    rw [Ideal.comap_map_of_bijective _
        (LanglandsSpectral.bijective_toPuncturedAt (punctured_discOn B)),
      Ideal.comap_map_of_bijective _
        (LanglandsSpectral.bijective_toPuncturedAt (punctured_discOn B))] at h
    exact h
  · rw [IsUnit.unit_spec, ← hϖ₀, LanglandsSpectral.functionsMap_toPuncturedAt,
      (PuncturedDiscData.isSubtuple B.offHom).discMap_id (PuncturedDiscData.testHom_id _)]
    rfl
  · refine Eq.subst (motive := fun z => ChainMoves.IsMove B.startNode_le_offNode
      ((ChainPoint.endNode B.isHecke).around_le_offPoints _) B.frame_proj
      (ChainMoves.act_proj_eq_id (C := B.point.chain)
        ((ChainPoint.endNode B.isHecke).around Set.univ) hs' y) z) ?_ (hb'.act_right y)
    refine (testPointsEquiv ψ').injective ?_
    have hv : Units.map ψ'.toAlgHom hu.unit = variableUnit (B.point.chain.algebra : Type u) :=
      Units.ext ((hψ' ϖ').trans (by
        rw [hφ']; simp [LaurentSeries.ofPowerSeriesAlgHom, variableUnit]))
    rw [map_mul, map_mul, testPointsEquiv_cocharacterPoint, hv, harc,
      testPointsEquiv_comp (φ := ψ) (ψ := ψ') (g := LaurentSeries.mapAlgHom f.hom.chain.map.hom)
        (f := PuncturedDiscData.functionsFunctor.map (offPush f)) (AlgHom.congr_fun hnat) b]
    refine (congrArg (· * _) e).trans ?_
    rw [harc]
    simp only [x, y, MulEquiv.apply_symm_apply, map_inv]
    rw [mul_assoc, mul_inv_cancel, mul_one]
    rfl

end LanglandsTheory

end
