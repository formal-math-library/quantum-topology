/-
Multifusion 2-categories with identified centres are families over the spectrum.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Proofs.Coverings
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Coordinates
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Identified
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.NumberedPoints

/-!
# Identified centres and families

Let `π : E ⥤ F` be a faithful dominant functor of symmetric multifusion categories.  A multifusion
2-category with centres identified with `π` is one with centre `E` and a universal character, and a
family over a model of `Spec E` with identified points is one with a numbering of the simple
summands of the units.  In a cone of base changes these are the same.  So the two classifications
agree if multifusion 2-categories with centre `E` are families over `Spec E`.

## Main results

* `FurtherProofs.MultifusionClassification.areEquivalent_of_cones`
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat HigherCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E F : Type (u + 1)} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] [IsMultifusion k E]
  [Category.{u} F] [Preadditive F] [Linear k F] [MonoidalCategory F] [SymmetricCategory F]
  [IsMultifusion k F] {π : E ⥤ F} [π.Braided] [π.Additive] [π.Linear k] {P : FreeModel k E}

namespace BaseChangeCone

/-- **Cones with a universal character of the source** are cones with a numbering of the simple
summands of the units. -/
theorem areEquivalent_elements {A : E} [MonObj A] [IsCommMonObj A] (e : UniversalCharacter π A)
    (N : Numbering π P) (hπ : IsDominant π) :
    AreEquivalent (nerve (sourceFunctor P ⋙ characters k A).Elements)
      (nerve (targetFunctor P ⋙ familyNumberings N).Elements) := by
  choose s hs using fun (X : BaseChangeCone P) (χ : UniversalCharacter X.base A) =>
    X.exists_numbering e hπ N χ
  let G : (sourceFunctor P ⋙ characters k A).Elements ⥤
      (targetFunctor P ⋙ familyNumberings N).Elements :=
    { obj := fun x => ⟨x.1, s x.1 x.2⟩
      map := fun {x y} f => ⟨f.1, Corresponds.eq_numbering e (X := y.1)
        (Corresponds.map e f.1 (hs _ _))
        ((congrArg (fun χ => y.1.Corresponds e χ (s y.1 y.2)) f.2).mpr (hs _ _))⟩ }
  have h1 : G.Faithful := ⟨fun h => Subtype.ext (congrArg Subtype.val h :)⟩
  have h2 : G.Full := ⟨fun {x y} g => ⟨⟨g.1, Corresponds.eq_character e (X := y.1)
    ((congrArg (y.1.Corresponds e _) g.2).mp (Corresponds.map e g.1 (hs _ _))) (hs _ _)⟩, rfl⟩⟩
  have h3 : G.EssSurj := ⟨fun ⟨X, σ⟩ => by
    obtain ⟨χ, hχ⟩ := exists_corresponds e hπ (X := X) σ
    exact ⟨⟨X, χ⟩, ⟨eqToIso (congrArg (Sigma.mk X) (Corresponds.eq_numbering e (hs _ _) hχ))⟩⟩⟩
  have : G.IsEquivalence := ⟨h1, h2, h3⟩
  exact areEquivalent_nerve.{u + 1, u + 1} G

end BaseChangeCone

/-- **Multifusion 2-categories with identified centres are families over the spectrum**, if
multifusion 2-categories with centre `E` are families of multifusion 2-categories with centre
`sVect`. -/
theorem areEquivalent_of_cones (hπ : π.Faithful) (hπ' : IsDominant π)
    (hs : IsWeakEquivalence (nerveMap (BaseChangeCone.sourceFunctor P)))
    (ht : IsWeakEquivalence (nerveMap (BaseChangeCone.targetFunctor P))) :
    AreEquivalent (nerve (Identified (k := k) π)) (nerve (Family π P)) := by
  obtain ⟨A, _, _, e, he, he₁, he₂⟩ := exists_unit_algebra k π
  let e' : UniversalCharacter π A := ⟨e, he₁, he₂, he⟩
  obtain ⟨N⟩ := nonempty_numbering π hπ hπ' P
  have := full_toCharacters (k := k) e' hπ'
  have := essSurj_toCharacters (k := k) e' hπ'
  have : (toCharacters (k := k) e').IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  refine (areEquivalent_nerve.{u + 1, u + 1} (toCharacters (k := k) e')).trans ?_
  refine (AreEquivalent.of_map (isWeakEquivalence_nerveMap_precomp _ hs (characters k A)
    fun _ _ f => isIso_characters_map A f)).symm.trans ?_
  refine (BaseChangeCone.areEquivalent_elements e' N hπ').trans ?_
  refine (AreEquivalent.of_map (isWeakEquivalence_nerveMap_precomp _ ht (familyNumberings N)
    fun _ _ f => isIso_pointNumberings_map N _)).trans ?_
  exact (areEquivalent_family_numberings N).symm

end FurtherProofs.MultifusionClassification
