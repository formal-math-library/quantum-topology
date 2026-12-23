/-
Invertible braided tensor categories in finitely cocomplete categories.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.RegularFunctor
import Canon.Lemmas.Checks.PrTensor.CompactFunctors
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndComposite
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndEquivalence
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndProduct
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.Proofs.CentralChange
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.Proofs.CompactInverse
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.Proofs.UnitObject
import Canon.Lemmas.HigherFusion.GappedBoundary.IndCompletionUnique

/-!
# Invertibility in the Morita 4-category of finitely cocomplete categories

* `HigherFusion.exists_equivalence_ind_vect`: the unit object of `Alg₂(Cat_k)` has the unit object
  of the presentable Morita 4-category as its ind-completion.
* `HigherFusion.isInvertibleBraidedCategory_iff_algTwoCatC`: the braided categories that are
  invertible by `HigherFusion.IsInvertibleBraidedCategory` are the invertible objects of
  `Alg₂(Cat_k)`, whose cells are finitely cocomplete categories with right exact functors.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor IndDiagram
open HigherFusion.IsInvertibleBraidedCategory

namespace HigherFusion

variable (k : Type u) [Field k]

/-- The ind-completion of the finite-dimensional vector spaces is equivalent to the category of all
vector spaces. -/
theorem exists_equivalence_ind_vect :
    ∃ (U : (BrTensCat.vect k).carrier ⥤ (BrTensorCatC.vect k).ind.carrier) (_ : U.Braided),
      U.Additive ∧ U.Linear k ∧ U.IsEquivalence := by
  have : IsLocallyFinitelyPresentable.{u} (ModuleCat.{u} k) := (isObj_vect k).1
  have hI : IsIndCompletion (ModuleCat.isFG.{u} k).ι := by
    rw [← isFinitelyPresentable_eq_isFG]
    exact Checks.CompactFunctors.isIndCompletion_ι
  let I : FGModuleCat.{u} k ⥤ ModuleCat.{u} k := (ModuleCat.isFG k).ι
  have h₁ : I.Braided := inferInstance
  have h₂ : I.Linear k := inferInstance
  obtain ⟨E, h, h', ⟨hE⟩⟩ := @IndExtension.exists_braided_equivalence k _ _ _ _ _ _ _
    (BrTensCat.vect k) (BrTensorCatC.vect k).ind I h₁ h₂ embed embedBraided
      (isRightExactLinear_embed k (FGModuleCat.{u} k)).2.1 hI isIndCompletion_embed
  exact ⟨E.functor, hE, h, h', inferInstance⟩

variable {k}

/-- The ind-completion of a 1-morphism equivalent to an identity is equivalent to an identity. -/
theorem CentralAlgC.AreEquivalent.ind_regular {A : BrTensorCatC k} {C : CentralAlgC A A}
    (h : C.AreEquivalent (CentralAlgC.regular A)) :
    AreEquivalentOne C.ind (CentralAlg.regular A.ind) := by
  let Φ : A.ind.carrier × A.ind.bop.carrier ⥤ Center (CentralAlgC.regular A).ind.carrier :=
    (CentralAlg.regular A.ind).functor
  let _ : Φ.Monoidal := (CentralAlg.regular A.ind).monoidal
  let φ : (CentralAlgC.regular A).ind.functor ≅ Φ := regularIso A.carrier
  have : NatTrans.IsMonoidal φ.hom := isMonoidal_regularIso A.carrier
  exact h.ind.change φ

/-- An invertible object of `Alg₂(Cat_k)` is invertible by `IsInvertibleBraidedCategory`: its
ind-completion is invertible by the ind-completions of the cells. -/
theorem BrTensorCatC.IsInvertible.isInvertibleBraidedCategory {X : BrTensorCatC k}
    (hX : X.IsInvertible) : IsInvertibleBraidedCategory k X.carrier := by
  obtain ⟨Y, P, ⟨T⟩, C, D, E, F, ⟨c⟩, hE, ⟨d⟩, hF⟩ := hX
  obtain ⟨U, _, _, _, _⟩ := exists_equivalence_ind_vect k
  have h : HasInverse X.ind := .of_unitObject U (BrTensorCatC.vect k).isObj_ind Y.isObj_ind
    P.isObj_ind T.ind C.ind D.ind E.ind F.ind
      ⟨C.isOne_ind, D.isOne_ind, E.isOne_ind, F.isOne_ind⟩ ⟨c.ind⟩ hE.ind_regular ⟨d.ind⟩
        hF.ind_regular
  have hI := isRightExactLinear_embed k X.carrier
  exact ⟨inferInstance, ⟨X.tensor_bilinear, X.ind, embed, embedBraided, hI.1, hI.2.1,
    isIndCompletion_embed, X.isObj_ind, h⟩, X.ind, embed, embedBraided, hI.1, hI.2.1,
      isIndCompletion_embed, h.top⟩

/-- **Invertibility in `Alg₂(Cat_k)`.** A braided `k`-linear monoidal category is invertible by
`IsInvertibleBraidedCategory` exactly when it is an object of the Morita 4-category `Alg₂(Cat_k)` -
an essentially small category with finite colimits and a right exact bilinear tensor product - and
is invertible there, by cells that are finitely cocomplete categories with right exact functors. -/
theorem isInvertibleBraidedCategory_iff_algTwoCatC {B : Type (u + 1)} [Category.{u} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] :
    IsInvertibleBraidedCategory k B ↔
      ∃ (_ : HasFiniteColimits B) (_ : EssentiallySmall.{u} B)
        (h : TensorCat.IsRightExactBilinear k (curriedTensor B)),
        BrTensorCatC.IsInvertible (⟨B, h⟩ : BrTensorCatC k) :=
  ⟨fun h => h.exists_isInvertible, fun ⟨_, _, _, h⟩ => h.isInvertibleBraidedCategory⟩

end HigherFusion
