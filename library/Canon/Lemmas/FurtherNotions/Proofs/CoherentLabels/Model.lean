import Canon.Lemmas.FurtherNotions.Proofs.CoherentLabels.CenteredCells
import Canon.Lemmas.FurtherNotions.Proofs.CoherentLabels.Transport
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.BrTens
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.PartOfBrTens
import Canon.Lemmas.PrTensor.Proofs.NormalGrids.Associators

/-!
# The Morita 4-category of braided tensor categories has a coherent presentation

The labels that the cells of the model of `BrTens` by strings of Morita grids give to the Morita
category of algebras with two multiplications in `Pr` are coherent: composites of functors and of
transformations are sent to composites, compatibly with the associators.

## Main results

* `Supplements.CoherentPresentation.isCoherentLabelling_labels`: strict cells with associative
  composites have coherent labels.
* `Supplements.nonempty_coherentPresentation_iff`: the functors that are coherently presented as
  `BrTens` are the models of the Morita 4-category.
-/

universe v u

noncomputable section

open CategoryTheory Bicategory PrTensor PrTensor.Labelling HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.BrTensModel HigherCat.Bridge
open Canon (GammaSpace)
open Canon.MultiSimplicialSpace (Object)
open Canon.GammaSpace (level)

namespace Supplements

variable {k : Type u} [Field k]

namespace CoherentPresentation

variable {S : SubBrTens k} {X : GammaSpace.{u + 1} 4}

/-- The labels of strict cells with associative composites are coherent if identity functors are
labelled by identities. -/
theorem isCoherentLabelling_labels {K : StrictCells4 S X} {H : K.Composites} (hH : H.HasAssociators)
    {W : NUpleSimplicialSpace.{u + 1} 4} (hW : IsNFoldSegal W) (φ : X.level 1 ⟶ W)
    (h : ∀ {A B : S.Obj} {C D : S.One A B} (M : S.Two C D),
      IsEquivalentObj _ (K.labelThree φ ⟨𝟙 M.1, S.three_id M.2⟩)
        (((W.homSpace (K.labelObj φ A) (K.labelObj φ B)).homSpace (K.labelOne φ C)
          (K.labelOne φ D)).idHom (K.labelTwo φ M))) :
    IsCoherentLabelling hW (K.labelObj φ) (K.labelOne φ) (K.labelTwo φ) (K.labelThree φ)
      (K.labelFour φ) :=
  fun C D => (strictLabels hH C D).isPseudofunctor _ (homToMap (homToMap φ _ _) _ _) fun M => h M.as

/-- The labels of exhaustive strict cells with associative composites are coherent. -/
theorem isCoherentLabelling_of_isExhaustive {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {K : StrictCells4 S X} (hK : K.IsExhaustive) (hX : Canon.IsInjectivelyFibrant X)
    (i : ofGammaSpace X ⋙ underlyingSegal 4 ⟶ A) (hi : ∀ m, IsCompletion (i.app m))
    (hA : IsSymmetricMonoidalComplete A) {C : K.Composites} (hC : C.HasAssociators) (P : K.Products)
    (hvect : TensorCat.IsUnitObj A
      (K.globular.labelObj ((completionMap i).app (1 : ℕ)) ⟨BrTensCat.vect k, S.obj_vect⟩)) :
    let L := hK.labels hX i hi hA C P hvect
    IsCoherentLabelling (L.complete_values (1 : ℕ)).1 L.obj L.one L.two L.three L.four :=
  isCoherentLabelling_labels hC.globular (hA.2 (1 : ℕ)).1 ((completionMap i).app (1 : ℕ))
    (hK.labels hX i hi hA C P hvect).matchesComposition.2.2.2.2.2.2.2.2.2.1

/-- The Morita categories of algebras with two multiplications in `Pr` are levelwise equivalent to
one with coherent labels by the cells of `BrTens`. -/
theorem exists_isCoherent_of_isMoritaRows {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} 4}
    (hB : IsMoritaRows (prRows k) 2 B) :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4,
      (∃ L : BrTensLabels (⊤ : SubBrTens k) A, L.IsCoherent) ∧ IsLevelwiseEquivalent A B := by
  obtain ⟨hB', Y, j, hY, kY, sY, hj⟩ := exists_isAlgRows_of_eq (N := 4) one_le_two rfl hB
  obtain ⟨U, hU⟩ := exists_labelsGrids (Y := Y) hY
  obtain ⟨e, h⟩ := hU.exists_isLabelling (normalGridCellData k).products
  obtain ⟨Z, F, hZ, hA, hE, hJ, hZB⟩ := h.exists_model.{u + 2, u + 1, u + 2} kY sY j hj hB'
    (map_ofStrict_globular (normalGridCellData k).labels.cells)
  exact ⟨ofGammaSpace Z, ⟨brTensLabelsOfCells (normalGridCellData k).composites.cells.globular
    (normalGridCellData k).products.cells.globular (globularObject e) F hZ hA hE (hJ _ _ rfl),
    isCoherentLabelling_of_isExhaustive _ _ _ _ _
      ((hasAssociators_normalGridCellData k).cells.globular.map F) _ _⟩, hZB⟩

end CoherentPresentation

/-- **The 4-category of braided tensor categories has a coherent presentation, unique up to
equivalence.** A functor on Segal's category `Γ` is coherently presented as `BrTens` if and only if
it is the Morita 4-category of algebras with two compatible multiplications in the 2-category of
locally presentable `k`-linear categories. -/
theorem nonempty_coherentPresentation_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} :
    Nonempty (CoherentPresentation (⊤ : SubBrTens k) A) ↔ IsMoritaPr k 2 A := by
  refine ⟨fun ⟨P⟩ => P.toBrTensPresentation.isMoritaPr, fun ⟨kA, B, hB, hAB⟩ => ?_⟩
  obtain ⟨A', ⟨P', hP'⟩, hA'B⟩ := CoherentPresentation.exists_isCoherent_of_isMoritaRows hB
  have h := hAB.trans hA'B.symm
  obtain ⟨P, hP⟩ := exists_isCoherent_of_isLevelwiseEquivalent h kA ⟨P', hP'⟩
  exact ⟨{ P.presentation (isPartOfBrTens_iff.2 ⟨A', A', P', P', 𝟙 A',
    ⟨fun m K => (P'.complete_values m).2.1 K.unop, B, hB, hA'B⟩, P'.isCarried_id, h⟩) with
      coherent := hP }⟩

end Supplements

end
