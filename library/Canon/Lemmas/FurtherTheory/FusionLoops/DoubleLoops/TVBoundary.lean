import Canon.Lemmas.FurtherTheory.FusionLoops.DoubleLoops.LabelCentre
import Canon.Lemmas.FurtherTheory.FusionLoops.DoubleLoops.LabelFunctor
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.RegularReading

/-!
# The functor to the Drinfeld centre that returns labels

* `hasLabelFunctor`: the double loops at a multifusion category map to its centre, returning the
  labels.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory MonoidalCategory Simplicial Opposite _root_.HigherCat HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram _root_.TensorCat TensorCat
  _root_.TensorCat.FinBimodCat TensorCat.FinBimodCat

open _root_.FusionFieldTheory FusionFieldTheory _root_.FusionFieldTheory.Dualizable
  FusionFieldTheory.Dualizable _root_.CobordismLow.DimensionTwo.DualPart
  CobordismLow.DimensionTwo.DualPart

open HigherFusion.ArrowModule

open scoped Bicategory

noncomputable section

namespace HigherFusion

attribute [local instance] loopActionMonoidal ActionAssociator.centreMonoidal

set_option maxHeartbeats 4000000 in
-- the homotopy bicategories of a presentation are unified with the generic ones
/-- **The double loops at a multifusion category map to its centre, returning the labels.** -/
theorem hasLabelFunctor {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
    (Φ : FinTensorCat.{0, 0, 1} ℂ) [IsMultifusion ℂ Φ.carrier] {B : Type 1} [Category.{0} B]
    [MonoidalCategory B] [BraidedCategory B]
    (LC : GridComparisons (n := 0) (A.obj (1 : ℕ)) (P.obj Φ) B) : HasLabelFunctor P Φ LC := by
  have := Φ.isFiniteAbelian.abelian
  have : Limits.HasFiniteBiproducts Φ.carrier := Abelian.hasFiniteBiproducts
  obtain ⟨X, hX⟩ := exists_generatesByRetracts ℂ Φ.carrier
  obtain ⟨hm, hcoh⟩ := exists_monoidal_regularEnd P hX.isSeparator
  let := hm
  let e := (regularEnd P Φ).asEquivalence
  let : e.functor.Monoidal := hm
  let : e.inverse.Monoidal := e.inverseMonoidal
  have hA := isCompleteNFoldSegal_oneHom P (FinTensorCat.vect ℂ) Φ
  let c := (markedComparisons hA (P.one (vectRegular Φ))).push e.inverse
  obtain ⟨h, hh⟩ := exists_arrowOver (n := 0 + 1) (P.obj (FinTensorCat.vect ℂ)) (P.obj Φ)
    P.complete (P.one (vectRegular Φ))
  refine hasLabelFunctor_of_centre P LC c (fun hφ _ _ _ _ H => map_eq_smul_of_regularEnd P hφ
    c.realize (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e.counitIso ≪≫
      Functor.rightUnitor _) H) h hh fun T b₀ z l hl => ?_
  obtain ⟨il⟩ := hl
  obtain ⟨α, -⟩ := isReadingFactor_markedTransfer (n := 0) (isCompleteNFoldSegal_oneHom P Φ Φ)
    (idPt (P.obj Φ) P.complete) rfl LC.toEndComparisons.toReading
  obtain ⟨k⟩ := nonempty_centre_labelledLoop P hX hcoh LC c (isReadingFactor_push_inverse _ e) h hh
    T b₀ z
  exact ⟨T.centre.mapIso ((α.app l).symm ≪≫
    (loopValue (n := 0) P.complete LC).mapIso il) ≪≫ k⟩

/-! The theorem is read with the arrows of the category structures, as in its statement. -/

end HigherFusion

end

end FurtherTheory.FusionLoops
