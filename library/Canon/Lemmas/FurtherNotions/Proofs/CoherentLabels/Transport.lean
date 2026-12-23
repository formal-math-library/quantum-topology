/-
Coherent labels go along levelwise equivalences.
-/
import Canon.Lemmas.FurtherNotions.Proofs.CoherentLabels.Along
import Canon.Lemmas.PrTensor.Proofs.Labelling.Transport

/-!
# Coherent labels along levelwise equivalences

Labels of the cells of a functor on Segal's category by a sub-4-category of the Morita 4-category of
braided tensor categories are coherent if they are the values of pseudofunctors.  Functors with
coherent labels are closed under levelwise equivalence, also between universes.

## Main definitions and results

* `PrTensor.BrTensLabels.IsCoherent`: the labels are coherent.
* `PrTensor.exists_isCoherent_of_isLevelwiseEquivalent`: coherent labels go along levelwise
  equivalences.
* `PrTensor.nonempty_coherentPresentation_of_isLevelwiseEquivalent`: so do coherent presentations.
-/

universe v v' u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie PrTensor
open Supplements.CoherentPresentation
open BraidedDualizability.BrTensModel.Small (UTrans)
open BraidedDualizability.Transport (IsLevelTrivialFibration exists_carries_of_fibration
  isPartOfBrTens_of_isLevelwiseEquivalent)
open ComparisonTheorems.TCPresentation (ofHom)

namespace PrTensor

variable {k : Type u} [Field k] {S : SubBrTens k}

/-- Labels by the cells of a sub-4-category of `BrTens` are coherent if the labels of the 2-, 3- and
4-morphisms between two 1-morphisms are the values of a pseudofunctor. -/
abbrev BrTensLabels.IsCoherent {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    (P : BrTensLabels S A) : Prop :=
  IsCoherentLabelling (P.complete_values (1 : ℕ)).1 P.obj P.one P.two P.three P.four

/-- Labels that an equivalence of cells carries to each other are coherent together. -/
theorem BrTensLabels.isCoherent_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    {A₁ : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 4} {P : BrTensLabels S A} {Q : BrTensLabels S A₁}
    {T : UTrans (A.obj (1 : ℕ)) (A₁.obj (1 : ℕ))} (h : T.Carries P Q) (hT : T.IsCellEquivalence) :
    P.IsCoherent ↔ Q.IsCoherent := by
  have key := fun {X Y : S.Obj} (C D : S.One X Y) =>
    isPseudofunctor_iff_of_isCellEquivalence (𝓑 := HomTwoCategory C D)
      (hV := IsNFoldSegal.homSpace (n := 2) ((P.complete_values _).1.homSpace _ _) (P.one C)
        (P.one D))
      (hV₁ := IsNFoldSegal.homSpace (n := 2) ((Q.complete_values _).1.homSpace _ _) (Q.one C)
        (Q.one D))
      (obj := fun M => P.two M.as)
      (map := fun F => P.three (Subtype.map InducedBicategory.Hom.hom (fun _ h => h) F))
      (map₂ := fun η => P.four (InducedBicategory.Hom₂.hom η))
      (obj₁ := fun M => Q.two M.as)
      (map₁ := fun F => Q.three (Subtype.map InducedBicategory.Hom.hom (fun _ h => h) F))
      (map₂₁ := fun η => Q.four (InducedBicategory.Hom₂.hom η))
      ((T.homSpace (h.obj X) (h.obj Y)).homSpace (h.one C) (h.one D))
      ((hT.homSpace_of_eq (h.obj X) (h.obj Y)).homSpace_of_eq (h.one C) (h.one D))
      (fun M => h.two M.as) (fun F => h.three _) (fun η => h.four _)
  exact ⟨fun h X Y C D => (key C D).1 (h C D), fun h X Y C D => (key C D).2 (h C D)⟩

/-- Coherent labels go along equivalences of cells. -/
theorem goesAlongCells_isCoherent (S : SubBrTens k) :
    GoesAlongCells (fun A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4 =>
        ∃ P : BrTensLabels S A, P.IsCoherent)
      (fun A : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 4 => ∃ P : BrTensLabels S A, P.IsCoherent) :=
  fun U hU hB hT ⟨P, hP⟩ =>
    let ⟨Q, hQ⟩ := UTrans.exists_carries U hU hB hT P
    ⟨Q, (BrTensLabels.isCoherent_iff hQ hT).1 hP⟩

/-- Coherent labels lift along levelwise trivial fibrations. -/
theorem exists_isCoherent_of_fibration {A B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (b : A ⟶ B)
    (hb : ∀ m, IsLevelTrivialFibration (b.app m)) (hA : IsSymmetricMonoidalComplete A)
    (hB : ∃ P : BrTensLabels S B, P.IsCoherent) : ∃ P : BrTensLabels S A, P.IsCoherent := by
  obtain ⟨P, hP⟩ := hB
  obtain ⟨Q, hQ⟩ := exists_carries_of_fibration b hb hA P
  exact ⟨Q, (BrTensLabels.isCoherent_iff hQ (UTrans.isCellEquivalence_of_factor.{v, v}
    (D := ofHom (𝟙 (B.obj (1 : ℕ)))) (fun _ _ _ => rfl) (fun _ _ => Function.bijective_id)
    ⟨hA.2 _, P.complete_values _, (hb _).isWeakEquivalence_app⟩)).2 hP⟩

/-- **Coherent labels by a sub-4-category of `BrTens` go along levelwise equivalences** to functors
on Segal's category with Kan levels, whatever the universes of the spaces. -/
theorem exists_isCoherent_of_isLevelwiseEquivalent {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 4} (h : IsLevelwiseEquivalent A B)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (hB : ∃ P : BrTensLabels S B, P.IsCoherent) : ∃ P : BrTensLabels S A, P.IsCoherent :=
  GoesAlongCells.of_isLevelwiseEquivalent (Θ := fun B => ∃ P : BrTensLabels S B, P.IsCoherent)
    (Φ := fun A => ∃ P : BrTensLabels S A, P.IsCoherent)
    (goesAlongCells_isCoherent.{v', max v v'} S)
    (goesAlongCells_isCoherent S) (goesAlongCells_isCoherent S)
    (fun b hb hA hB => exists_isCoherent_of_fibration b hb hA hB) h kA
    ⟨hB.choose.symmetricMonoidal, hB.choose.complete_values⟩ hB

/-- **Coherent presentations go along levelwise equivalences**, whatever the universes of the
spaces: a functor on Segal's category with Kan levels that is levelwise equivalent to one with a
coherent presentation as a sub-4-category of `BrTens` has one too. -/
theorem nonempty_coherentPresentation_of_isLevelwiseEquivalent
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {B : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 4}
    (h : IsLevelwiseEquivalent A B) (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (P : Nonempty (Supplements.CoherentPresentation S B)) :
    Nonempty (Supplements.CoherentPresentation S A) :=
  let ⟨P⟩ := P
  let ⟨Q, hQ⟩ := exists_isCoherent_of_isLevelwiseEquivalent h kA
    ⟨P.toBrTensPresentation.toBrTensLabels, P.coherent⟩
  ⟨{ Q.presentation (isPartOfBrTens_of_isLevelwiseEquivalent h P.isPart) with coherent := hQ }⟩

end PrTensor
