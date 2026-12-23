/-
Invertible braided tensor categories, on compact objects.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.CompactEquivalence
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.CompactRegular
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.Proofs.CompactCentralComposite
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.Proofs.CompactComposite
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.Proofs.CompactProduct

/-!
# Inverses on compact objects

* `HigherFusion.BrTensorCatC.isInvertible_of_hasInverse`: a braided tensor category whose
  ind-completion has an inverse in the presentable Morita 4-category, by cells that come from
  finitely cocomplete categories, is invertible in `Alg₂(Cat_k)`.
* `HigherFusion.IsInvertibleBraidedCategory.exists_isInvertible`: a braided category that is
  invertible by `HigherFusion.IsInvertibleBraidedCategory` is an object of `Alg₂(Cat_k)` and
  invertible there.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open HigherFusion.IsInvertibleBraidedCategory

namespace HigherFusion

variable {k : Type u} [Field k] {X Y : BrTensCat k}

/-- Equivalent 1-morphisms have equivalent compact objects. -/
theorem areEquivalent_compactCentral (hX : IsObj X) (hY : IsObj Y) {C D : CentralAlg X Y}
    (hC : IsOne C) (hD : IsOne D) (h : AreEquivalentOne C D) :
    (compactCentral hX hY C hC).AreEquivalent (compactCentral hX hY D hD) := by
  obtain ⟨M, N, P, Q, ⟨hM, hN, hP, hQ⟩, ⟨c⟩, ⟨e⟩, ⟨c'⟩, ⟨e'⟩⟩ := h
  exact ⟨compactCentered hX hY hC hD M hM, compactCentered hX hY hD hC N hN,
    compactCentered hX hY hC hC P hP, compactCentered hX hY hD hD Q hQ,
    ⟨compactCenteredComposite hX hY hC hD hC hM hN hP c⟩,
    areEquivalent_compactCentered hX hY hC hC hP hC.isTwo_regular e,
    ⟨compactCenteredComposite hX hY hD hC hD hN hM hQ c'⟩,
    areEquivalent_compactCentered hX hY hD hD hQ hD.isTwo_regular e'⟩

/-- An object whose ind-completion has an inverse among the objects that come from finitely
cocomplete categories is invertible in `Alg₂(Cat_k)`. -/
theorem BrTensorCatC.isInvertible_of_hasInverse {B : BrTensorCatC k} (I : B.carrier ⥤ X.carrier)
    [I.Braided] [I.Additive] [I.Linear k] (hI : IsIndCompletion I) (hX : IsObj X)
    (h : HasInverse X) : B.IsInvertible := by
  obtain ⟨Y, P, ⟨hY, hP⟩, ⟨T⟩, C, D, E, F, ⟨hC, hD, hE, hF⟩, ⟨c⟩, e, ⟨c'⟩, e'⟩ := h
  have hV := isObj_vect k
  refine ⟨compactBraided Y hY, compactBraided P hP, ⟨productOfIndCompletion hX hY hP I hI T⟩, ?_⟩
  rw [← compactBraided_vect k, ← compactCentral_regular hP, ← compactCentral_regular hV]
  exact ⟨compactCentral hP hV C hC, compactCentral hV hP D hD, compactCentral hP hP E hE,
    compactCentral hV hV F hF, ⟨compactCentralComposite hP hV hP hC hD hE c⟩,
    areEquivalent_compactCentral hP hP hE hP.isOne_regular e,
    ⟨compactCentralComposite hV hP hV hD hC hF c'⟩,
    areEquivalent_compactCentral hV hV hF hV.isOne_regular e'⟩

/-- A braided `k`-linear monoidal category that is invertible by `IsInvertibleBraidedCategory` is an
invertible object of the Morita 4-category `Alg₂(Cat_k)`, whose cells are finitely cocomplete
categories with right exact functors. -/
theorem IsInvertibleBraidedCategory.exists_isInvertible {B : Type (u + 1)} [Category.{u} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B]
    (h : IsInvertibleBraidedCategory k B) :
    ∃ (_ : HasFiniteColimits B) (_ : EssentiallySmall.{u} B)
      (hB : TensorCat.IsRightExactBilinear k (curriedTensor B)),
      BrTensorCatC.IsInvertible { carrier := B, tensor_bilinear := hB : BrTensorCatC k } := by
  obtain ⟨_, ⟨hB, X, I, _, _, _, hI, hX, h⟩, -⟩ := h
  have := X.isPrTensor.locallyPresentable
  have := (isLocallyFinitelyPresentable_of_isIndCompletion hI).1
  exact ⟨inferInstance, inferInstance, hB, BrTensorCatC.isInvertible_of_hasInverse I hI hX h⟩

end HigherFusion
