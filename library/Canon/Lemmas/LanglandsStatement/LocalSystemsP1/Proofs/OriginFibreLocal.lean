import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.SpecPostnikovLocal
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginFibre
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TorsorSliceLocal

/-!
# The self-intersection of the origin over the trivial torsor is Postnikov local

The fibre over the trivial torsor of the self-intersection of the origin of the adjoint quotient is
linked by trivial fibrations to the self-intersection of the origin of `Spec Sym(m/m²)`, so it is
local along Postnikov towers and squares, whether or not the quotient is.

## Main result

* `LanglandsStatement.ProjectiveLine.isPostnikovLocal_originFibre`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization DerivedGeometry

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [CommRing k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **The fibre over the trivial torsor of the self-intersection of the origin is Postnikov
local**, with the hypotheses of `exists_originFibre`. -/
theorem isPostnikovLocal_originFibre (hT : InfinityCat.IsEquivalence (toAnimated k))
    {BG Q W : Over (animatedAlgebras k)}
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
    IsPostnikovLocal (pathFibreProduct (pathFibreProduct.fst z z)
      (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ BG.hom) ⟶ BG)) := by
  obtain ⟨o, -, hspan, -⟩ :=
    exists_originFibre η z φ e z₁ hz₁ ηc u hBG hQ hW hφ he hz hu horigin hk
  have := animatedAlgebras.quasicategory k
  have : Quasicategory BG.left := by
    have := hBG.innerFibration
    exact quasicategory_of_innerFibration BG.hom
  have hS : leftFibrations (Over.mk (sliceEnd (torsorVertex H η) ≫ BG.hom)).hom :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd _) hBG
  exact isPostnikovLocal_of_trivialSpan_spec hT
    (pathFibreProduct.leftFibrations_hom (pathFibreProduct.fst z z) _
      (pathFibreProduct.leftFibrations_hom z z hBG hBG hQ) hS hBG)
    hS (isPostnikovLocal_slice_torsorVertex hBG hk) _ o hspan

end LanglandsStatement.ProjectiveLine

end
