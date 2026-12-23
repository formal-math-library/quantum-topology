import Canon.Bridge.Proofs.FactorizationHomology.Agree.Main
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Unique
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.CubeSide
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.Manifold
import Canon.Bridge.Proofs.FactorizationHomology.Properties.CubeSymMon
import Canon.Lemmas.FactorizationHomology.ChiralFunctorUnderlying

/-!
# Topological chiral homology as a functor and on open subsets

There are two versions of the topological chiral homology of an algebra over the little `n`-discs.
One is a functor on all framed `n`-manifolds whose value at a manifold is the colimit over the
cubes in it. The other lives on one framed submanifold of a Euclidean space and gives every open
subset `U` the colimit over the discs in `U`. A symmetric monoidal functor on the families of
framed manifolds gives a value on the open subsets of every submanifold, and it is the first kind
exactly when these values are of the second kind.

## Main results

* `Published2.Links.FactorizationHomology.isChiralHomologyFunctor_iff_isChiralHomologyExtension`
* `Published2.Links.FactorizationHomology.isEquivalentTo_of_isChiralHomologyFunctor`: in a good
  target the functor gives every topological chiral homology on the open subsets, up to
  equivalence.
-/

universe u

open CategoryTheory MonoidalCategory SSet Simplicial Opposite InfinityCat InfinityCat.Rectification
open FactorizationHomology (FrFam FrOp CubeCollage FramedManifold cubeFamilies)
open Canon Canon.RelativeExtension Canon.DiscsAndOpens
open FactorizationHomology.FrOp (baseMap upMapUniv upMapUniv_proj)

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {n : ℕ}

/-- A framed submanifold is the piece of its largest open subset. -/
theorem openPiece_top {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ} (M : FramedSubmanifold n E) (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ))
    (hL : Function.Injective L) : M.openPiece L hL ⊤ = M.toFramedManifold L hL := by
  refine _root_.FactorizationHomology.FramedManifold.ext (Set.ext fun g => ⟨?_, ?_⟩)
  · rintro ⟨⟨_, p, -, rfl⟩, w, rfl⟩
    exact ⟨p, w, rfl⟩
  · rintro ⟨p, w, rfl⟩
    exact ⟨⟨p.1, p, trivial, rfl⟩, w, rfl⟩

variable {V : SSet.{u + 1}} {q : V ⟶ InfinityCat.NFin.{u + 1}}
  {F : FrOp.{u + 1} n ⟶ V} (hF : IsSymMonFunctor (FrOp.proj n) q F)
  {Fl : FrOp.{u + 1} n ⟶ elements q} (hl : Fl ≫ elementsToTotal q = F)

/-- At an open subset of a framed submanifold, the values of a symmetric monoidal functor are a
colimit over the cubes exactly when they are a colimit over the discs. -/
theorem isColimitCylinder_piece_iff (hq : IsSymmetricMonoidal q) {N : ℕ}
    (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))) (U : TopologicalSpace.Opens M.carrier) :
    SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (CubeCollage.toGamma n).toNerve)
          (P := fun v ↦ CubeCollage.IsCubesVertex v.down)
          (PartialSection.ofSection (sectionOfLift (CubeCollage.toGamma n).toNerve
            (CubeCollage.upToFrOp n ≫ Fl) (lift_comp_base hF hl CubeCollage.upToFrOp_proj)))
          ⟨CubeCollage.familyVertex (FrFam.single (Sum.inr
            (M.openPiece (ContinuousLinearMap.id ℝ _) Function.injective_id U)))⟩
          (c := SegalGamma.mk 1) (𝟙 _))
        (vertexValue (upMap.{u + 1} (CubeCollage.toGamma n).toNerve)
          (PartialSection.ofSection (sectionOfLift (CubeCollage.toGamma n).toNerve
            (CubeCollage.upToFrOp n ≫ Fl) (lift_comp_base hF hl CubeCollage.upToFrOp_proj)))
          ⟨CubeCollage.familyVertex (FrFam.single (Sum.inr
            (M.openPiece (ContinuousLinearMap.id ℝ _) Function.injective_id U)))⟩
          (c := SegalGamma.mk 1) (𝟙 _)) ↔
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (toGamma M).toNerve) (P := IsDiscVertex M)
          (PartialSection.ofSection (sectionOfFrOpLift M (ContinuousLinearMap.id ℝ _)
            Function.injective_id hF hl)) (openPoint M U) (c := SegalGamma.mk 1) (𝟙 _))
        (vertexValue (upMap.{u + 1} (toGamma M).toNerve)
          (PartialSection.ofSection (sectionOfFrOpLift M (ContinuousLinearMap.id ℝ _)
            Function.injective_id hF hl)) (openPoint M U) (c := SegalGamma.mk 1) (𝟙 _)) := by
  let L := ContinuousLinearMap.id ℝ ((Fin N → ℝ) × (Fin n → ℝ))
  have hL : Function.Injective L := Function.injective_id
  let Θ := sectionOfLift (baseMap n) (upMapUniv.{u + 1} n ≫ Fl)
    (lift_comp_base hF hl (upMapUniv_proj n))
  refine Iff.trans ?_ ((isColimitCylinder_cubes_iff_discs
    (S := InfinityCat.Rectification.symmetricMonoidal hq) (b := baseMap n) M L hL Θ U
    (c := SegalGamma.mk 1) (𝟙 _) (𝟙 _) HEq.rfl).trans ?_)
  · exact (InfinityCat.Rectification.isColimitCylinder_sectionOfLift_congr
      (g := SSet.uliftFunctor.map (CubeCollage.toFrOp n) ≫ upMapUniv.{u + 1} n ≫ Fl)
      (lift_comp_base hF hl (j := SSet.uliftFunctor.map (CubeCollage.toFrOp n) ≫ upMapUniv n)
        (b := CubeCollage.toFrOp n ≫ baseMap n) (by
          rw [Category.assoc, upMapUniv_proj, Functor.map_comp, Category.assoc]))
      (lift_comp_base hF hl CubeCollage.upToFrOp_proj)
      _root_.FactorizationHomology.CubeCollage.ofFrOp_toFrOp_toGamma
      (by rw [← Category.assoc, _root_.FactorizationHomology.FrOp.uliftMap_toFrOp_upMapUniv])
      rfl _ _ HEq.rfl).symm
  · exact InfinityCat.Rectification.isColimitCylinder_sectionOfLift_congr
      (g := SSet.uliftFunctor.map (toFrOp M L hL) ≫ upMapUniv.{u + 1} n ≫ Fl)
      (lift_comp_base hF hl (X := nerve M)
        (j := SSet.uliftFunctor.map (toFrOp M L hL) ≫ upMapUniv n)
        (b := toFrOp M L hL ≫ baseMap n) (by
          rw [Category.assoc, upMapUniv_proj, Functor.map_comp, Category.assoc]))
      (lift_comp_base hF hl (upToFrOp_proj M L hL))
      (toFrOp_ofFrOp_toGamma L hL)
      (by rw [← Category.assoc, _root_.FactorizationHomology.FrOp.uliftMap_toFrOp_discsAndOpens])
      rfl _ _ HEq.rfl

/-- **The two versions agree.** A symmetric monoidal functor on families of framed manifolds gives
topological chiral homology as a functor exactly when, on every framed submanifold of a Euclidean
space, its values on the open subsets are the topological chiral homology of the algebra that it
gives on the little discs. -/
theorem isChiralHomologyFunctor_iff_isChiralHomologyExtension (hq : IsSymmetricMonoidal q) :
    _root_.FactorizationHomology.IsChiralHomologyFunctor q ((cubeFamilies n).ι ≫ F)
        (underlyingMap F hF.1) ↔
      ∀ (N : ℕ) (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))),
        (LittleDiscs.algebraOfLift hq hF hl).IsChiralHomologyExtension M
          (sectionOfFrOpLift M (ContinuousLinearMap.id ℝ _) Function.injective_id hF hl) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  rw [_root_.FactorizationHomology.isChiralHomologyFunctor_underlyingMap_iff hF.1]
  constructor
  · intro h N M
    exact isChiralHomologyExtension_sectionOfFrOpLift M _ _ hq hF hl fun G =>
      (CubeCollage.isColimitCocone_cubesCocone_iff_sectionOfLift hq hF hl G).1 (h.2.2 G)
  · intro h
    refine ⟨hq, FrOp.isSymMonFunctor_cubeFamilies_of_isExact hin hF.1 fun X Y f hf =>
      hF.2 _ (FrOp.isCoCartesianEdge_of_isExact hf), fun G => ?_⟩
    refine (CubeCollage.isColimitCocone_cubesCocone_iff_sectionOfLift hq hF hl G).2 ?_
    obtain ⟨r, M, hM⟩ := FramedManifold.exists_framedSubmanifold G
    obtain rfl := (openPiece_top M _ _).trans hM
    exact (isColimitCylinder_piece_iff hF hl hq M ⊤).2
      ((h r M).isColimitCylinder_sliceCocone ⊤)

/-- When a symmetric monoidal functor to a good target is topological chiral homology, every
topological chiral homology of its algebra on the open subsets of a framed submanifold is
equivalent to the values of the functor. -/
theorem isEquivalentTo_of_isChiralHomologyFunctor (hq : IsSymmetricMonoidal q)
    (hS : (InfinityCat.Rectification.symmetricMonoidal hq).IsGood)
    (h : _root_.FactorizationHomology.IsChiralHomologyFunctor q ((cubeFamilies n).ι ≫ F)
      (underlyingMap F hF.1)) {N : ℕ} (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ)))
    {H : NerveSection (toGamma M).toNerve (InfinityCat.Rectification.symmetricMonoidal hq).diagram}
    (hH : (LittleDiscs.algebraOfLift hq hF hl).IsChiralHomologyExtension M H) :
    H.IsEquivalentTo (sectionOfFrOpLift M (ContinuousLinearMap.id ℝ _) Function.injective_id
      hF hl).app :=
  hH.isEquivalentTo hS ((isChiralHomologyFunctor_iff_isChiralHomologyExtension hF hl hq).1 h N M)

end Published2.Links.FactorizationHomology

end
