/-
The 3-groupoid of identified multifusion 2-categories and the weak equivalences between them.
-/
import Canon.Lemmas.CategoryTheory.RetractFamily.NatTrans
import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.StrictNerve
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Families
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Equivalent
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Restriction
import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential

/-!
# The 3-groupoid of identified multifusion 2-categories

Multifusion 2-categories are finite semisimple, so the weak equivalences between them are the
equivalences. When `π` is dominant a morphism of multifusion 2-categories identified with `π` is
compatible with the identifications in at most one way. So the 3-groupoid is the nerve of the
category of weak equivalences that respect the identifications.

## Main result

* `FurtherProofs.MultifusionClassification.areEquivalent_identificationSpace`
-/

universe u

open CategoryTheory HigherFusion TensorCat
open ShortProofs.WeakEquivalence (isWeakEquivalence_iff_exists_equivalence)

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k]

/-- Weak equivalences of multifusion 2-categories are equivalences of their 2-categories. -/
theorem isWeakEquivalence_iff_isEquivalence {C D : LinearGrayCat.{u, u} k (Fin 1)}
    (hC : C.IsMultifusion) (hD : D.IsMultifusion) (Φ : LinearGrayCat.Functor C D) :
    Φ.IsWeakEquivalence ↔ (Φ.fn 0 0).IsEquivalence := by
  refine (isWeakEquivalence_iff_exists_equivalence (fun i j => ?_) (fun i j => ?_) Φ).trans
    ⟨fun h => ⟨h.1 0 0, h.2 0 0⟩, fun h => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  all_goals obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · exact hC.isFiniteSemisimpleTwoCategory
  · exact hD.isFiniteSemisimpleTwoCategory
  · exact h.1
  · exact h.2

variable {E F : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] [Category.{u} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [SymmetricCategory F] {π : E ⥤ F} [π.Braided]

/-- Compatible equivalences are weak equivalences that respect the identifications. -/
def toIdentified : StrictIdentified.{u, u} (k := k) π ⥤ Identified (k := k) π where
  obj X := ⟨X.toCentralCat, X.identification⟩
  map {X Y} f := ⟨f.toHom, (isWeakEquivalence_iff_isEquivalence X.identification.isMultifusion
    Y.identification.isMultifusion _).2 f.isEquivalence, f.centreIso, f.isMonoidal, f.square⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The 3-groupoid of multifusion 2-categories identified with a dominant functor** is the nerve
of the weak equivalences that respect the identifications. -/
theorem areEquivalent_identificationSpace [IsMultifusion k F] (hπ : IsDominant π) :
    AreEquivalent (nerve (Identified (k := k) π)) (identificationSpace.{u, u} (k := k) π) := by
  have h₁ : (toIdentified (k := k) (π := π)).Full := ⟨fun {X Y} Φ => by
    obtain ⟨Φ, hΦ, δ, h, h'⟩ := Φ
    exact ⟨⟨Φ, (isWeakEquivalence_iff_isEquivalence X.identification.isMultifusion
      Y.identification.isMultifusion _).1 hΦ, δ, h, h'⟩, rfl⟩⟩
  have h₂ : (toIdentified (k := k) (π := π)).Faithful := ⟨fun {X Y f g} h => by
    obtain ⟨Φ, hΦ, δ, h₁, h₂⟩ := f
    obtain ⟨Ψ, hΨ, ε, h₃, h₄⟩ := g
    obtain rfl : Φ = Ψ := congrArg Subtype.val h
    have := X.identification.centre_linear.1
    have := LinearGrayCat.Functor.endMap_additive Φ.functor 0
    obtain rfl : δ = ε := Iso.ext ((generates_of_isDominant k hπ).natTrans_ext fun e =>
      (cancel_epi ((Φ.functor.endMap 0).mapIso (X.identification.square.app e)).hom).1
        ((h₂ e).trans (h₄ e).symm))
    rfl⟩
  have h₃ : (toIdentified (k := k) (π := π)).EssSurj :=
    ⟨fun X => ⟨⟨X.toCentralCat, X.identification⟩, ⟨Iso.refl _⟩⟩⟩
  have : (toIdentified (k := k) (π := π)).IsEquivalence := { }
  exact (areEquivalent_nerve.{u + 1, u + 1} toIdentified).symm.trans
    (.of_map (IdentifiedMultifusion.isWeakEquivalence_nerveMap_toIdentified k π))

end FurtherProofs.MultifusionClassification
