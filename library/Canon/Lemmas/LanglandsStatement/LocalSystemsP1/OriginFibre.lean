import Canon.Lemmas.DerivedGeometry.SpecDiscretePoints
import Canon.Lemmas.InfinityCat.LeftFibrationVertices
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.InfinityCat.PathFibreProduct.SectionFibre
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LoopsAdjointQuotient

/-!
# The fibre of the self-intersection of the origin

Let `z : BG ⟶ Q` be the origin of the adjoint quotient and `π` the map to `BG` from the arrows
out of the trivial torsor, a model of the point.  With the data of
`exists_adjointQuotient_originFibre`, the fibre over `π` of the first projection of the
self-intersection of `z` is the self-intersection of the origin `o` of `Spec Sym(m/m²)`: the two
are linked by trivial fibrations over animated algebras.  As the affine prestack of an ordinary
algebra is discrete over ordinary algebras, both are contractible there.

## Main results

* `LanglandsStatement.ProjectiveLine.rlp_monomorphisms_torsorSlice`
* `LanglandsStatement.ProjectiveLine.exists_originFibre`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization DerivedGeometry

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The arrows out of the trivial torsor map to animated algebras by a trivial fibration. -/
theorem rlp_monomorphisms_torsorSlice {BG : Over (animatedAlgebras k)}
    (η : classifyingPoints k H ⟶ BG) (hBG : leftFibrations BG.hom)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)))) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (sliceEnd (torsorVertex H η) ≫ BG.hom) := by
  have hv : BG.hom.app _ (torsorVertex H η) = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) (trivialTorsor k H)).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have := animatedAlgebras.quasicategory k
  rw [← sliceMap_sliceEnd]
  exact MorphismProperty.comp_mem _ _ _ (rlp_sliceMap hBG _)
    (rlp_sliceEnd_of_isStronglyInitial (hv.symm ▸ hk))

/-- **The fibre of the self-intersection of the origin over the trivial torsor.** It is linked by
trivial fibrations to the self-intersection of the origin `o` of `Spec Sym(m/m²)` over the arrows
out of the trivial torsor, and it is contractible over ordinary algebras. -/
theorem exists_originFibre {BG Q W : Over (animatedAlgebras k)}
    (η : classifyingPoints k H ⟶ BG) (z : BG ⟶ Q) (φ : W ⟶ BG) (e : Q ⟶ W) (z₁ : BG ⟶ W)
    (hz₁ : z₁ ≫ φ = 𝟙 BG)
    (ηc : (ClassicalPrestack.ofFunctor (lieAlgebraFunctor k H)).animatedPoints ⟶
      (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (lieCoordinateRing k H)))).obj)
    (u : (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (lieCoordinateRing k H)))).obj ⟶
      Over.mk (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
        sliceEnd (torsorVertex H η) ≫ BG.hom))
    (hBG : leftFibrations BG.hom) (hQ : leftFibrations Q.hom) (hW : leftFibrations W.hom)
    (hφ : leftFibrations φ.left) (he : IsEquivalenceOver Q.hom W.hom e.left)
    (hz : AreNaturallyEquivalentOver W.hom (z ≫ e).left z₁.left)
    (hu : IsEquivalenceOver (Prestack.Spec _).obj.hom
      (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
        sliceEnd (torsorVertex H η) ≫ BG.hom) u.left)
    (horigin : AreNaturallyEquivalentOver
      (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
        sliceEnd (torsorVertex H η) ≫ BG.hom)
      ((SSet.const (ComposableArrows.mk₀ (originPoint k H)) :
          (Δ[0] : SSet.{u + 1}) ⟶ nerve _) ≫
        nerveMap (adjointActedFunctor k H).unitPoint ≫ torsorSlice H η ≫
          pullback.lift (sliceEnd (torsorVertex H η) ≫ z₁.left) (𝟙 _)
            (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
              ((Over.comp_left _ _ _ _ _).symm.trans (congrArg (fun f => f.left) hz₁))).trans
                (Category.comp_id _))).trans (Category.id_comp _).symm))
      ((SSet.const (ComposableArrows.mk₀ (originPoint k H)) :
          (Δ[0] : SSet.{u + 1}) ⟶ nerve _) ≫ (ηc ≫ u).left))
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)))) :
    let π : Over.mk (sliceEnd (torsorVertex H η) ≫ BG.hom) ⟶ BG :=
      Over.homMk (sliceEnd (torsorVertex H η)) rfl
    ∃ o : Over.mk (sliceEnd (torsorVertex H η) ≫ BG.hom) ⟶
        (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (lieCoordinateRing k H)))).obj,
      (SSet.const (ComposableArrows.mk₀ (originPoint k H)) :
          (Δ[0] : SSet.{u + 1}) ⟶ nerve _) ≫
        nerveMap (adjointActedFunctor k H).unitPoint ≫ torsorSlice H η ≫ o.left =
          SSet.const (ComposableArrows.mk₀ (originPoint k H)) ≫ ηc.left ∧
      (∃ (P : Over (animatedAlgebras k)) (p : P ⟶ pathFibreProduct (pathFibreProduct.fst z z) π)
        (q : P ⟶ pathFibreProduct o o),
        (MorphismProperty.monomorphisms SSet.{u + 1}).rlp p.left ∧
          (MorphismProperty.monomorphisms SSet.{u + 1}).rlp q.left) ∧
      (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
        (pullback.snd (pathFibreProduct (pathFibreProduct.fst z z) π).hom
          (animatedAlgebras.ofAlgebraFunctor k)) := by
  intro π
  have := animatedAlgebras.quasicategory k
  let Y := Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (lieCoordinateRing k H)))
  let T : Over (animatedAlgebras k) := Over.mk (sliceEnd (torsorVertex H η) ≫ BG.hom)
  let G := pathFibreProduct.pointFibre φ π
  let s : T ⟶ G := pathFibreProduct.sectionPoint z₁ φ π hz₁
  have hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.hom :=
    rlp_monomorphisms_torsorSlice η hBG hk
  have hG : leftFibrations G.hom :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hφ)
      (leftFibrations.of_rlp_monomorphisms hT)
  -- its initial vertex, the unit over the origin
  let t : T.left _⦋0⦌ := (nerveMap (adjointActedFunctor k H).unitPoint ≫ torsorSlice H η).app _
    (ComposableArrows.mk₀ (originPoint k H))
  let x₀ : Y.obj.left _⦋0⦌ := ηc.left.app _ (ComposableArrows.mk₀ (originPoint k H))
  have htk : T.hom.app _ t = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)) := by
    refine (congrArg (BG.hom.app _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (torsorSlice_sliceEnd H η) (op ⦋0⦌)) _)).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have hxk : Y.obj.hom.app _ x₀ = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ηc) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have hti : IsStronglyInitial t :=
    (leftFibrations.isStronglyInitial_app_iff_of_rlp hT t).1 (htk.symm ▸ hk)
  have hta : leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ T.left) := by
    have h := hti.leftAnodyne
    rwa [SSet.yonedaEquiv_symm_zero] at h
  -- the origin of `Spec Sym(m/m²)` over the point
  have sq : CommSq (SSet.const x₀ : (Δ[0] : SSet.{u + 1}) ⟶ Y.obj.left) (SSet.const t) Y.obj.hom
      T.hom := ⟨by rw [SSet.const_comp, SSet.const_comp, hxk, htk]⟩
  have := hta _ Y.property
  let o : T ⟶ Y.obj := Over.homMk sq.lift sq.fac_right
  have hot : o.left.app _ t = x₀ := by
    refine Eq.trans ?_ (SSet.yonedaEquiv_const x₀)
    rw [← sq.fac_left, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  have hc : ∀ {X : SSet.{u + 1}} (f : T.left ⟶ X),
      (SSet.const (ComposableArrows.mk₀ (originPoint k H)) : (Δ[0] : SSet.{u + 1}) ⟶ nerve _) ≫
        nerveMap (adjointActedFunctor k H).unitPoint ≫ torsorSlice H η ≫ f =
          SSet.const (f.app _ t) := fun _ => SSet.const_comp _ _
  have hso : AreNaturallyEquivalentOver G.hom s.left (o ≫ u).left := by
    refine hG.areNaturallyEquivalentOver_of_vertex t hta ((Over.w s).trans (Over.w (o ≫ u)).symm) ?_
    have h₁ : (SSet.const (ComposableArrows.mk₀ (originPoint k H)) :
        (Δ[0] : SSet.{u + 1}) ⟶ nerve _) ≫ (ηc ≫ u).left =
          SSet.const ((o ≫ u).left.app _ t) :=
      (SSet.const_comp _ _).trans (congrArg (fun x => SSet.const (u.left.app _ x)) hot.symm)
    exact (congrArg₂ (AreNaturallyEquivalentOver G.hom) (hc s.left) h₁).mp horigin
  have hS := pathFibreProduct.exists_trivialSpan_sectionFibre z e φ π hBG hQ hW hT he hφ z₁ hz₁ hz
  obtain ⟨-, K, K₀, K₁, hK, -⟩ := hso
  rw [Over.w s] at hK
  have hH := pathFibreProduct.exists_trivialSpan_of_homotopy (𝟙 T) (𝟙 T) hG K
    (z := s) K₀ (z' := o ≫ u) K₁ hK
  rw [Category.id_comp, Category.id_comp] at hH
  obtain ⟨P₀, p₀, q₀, hp₀, hq₀⟩ :=
    pathFibreProduct.exists_trivialSpan_postcomp Y.property hG o o u hu
  obtain ⟨P, p, q, hp, hq⟩ :=
    exists_trivialSpan_trans hS (exists_trivialSpan_trans hH ⟨P₀, q₀, p₀, hq₀, hp₀⟩)
  obtain ⟨D, dD, eD, hD, heD, hdD⟩ :=
    exists_trivialFibration_specPoints_discrete (lieCoordinateRing k H)
  exact ⟨o, (hc o.left).trans ((congrArg SSet.const hot).trans (SSet.const_comp _ _).symm),
    ⟨P, p, q, hp, hq⟩,
    pathFibreProduct.rlp_monomorphisms_pullback_of_trivialSpan p q hp hq _
      (pathFibreProduct.rlp_monomorphisms_pullback_self_of_discrete o hT hD heD hdD)⟩

end LanglandsStatement.ProjectiveLine
