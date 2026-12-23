import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.AdjunctionRestriction
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Localisations onto full subcategories across an equivalence

An equivalence of quasicategories `Φ : A ⟶ N` matches the full subcategories of `A` on classes
of objects closed under equivalence with those of `N`.  So a map into such a full subcategory of
`A` is a localisation as soon as a map naturally equivalent to its image is a localisation onto
the corresponding full subcategory of `N`.

## Main results

* `InfinityCat.exists_isLocalizationAt_fullSubcomplex_of_isEquivalence`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  CobordismGeneral.Localisation

namespace InfinityCat

variable {A N Y : SSet.{u}} [Quasicategory A] [Quasicategory N]

/-- An equivalence `Φ : A ⟶ N` matches a class `P` of vertices closed under equivalence with a
class `Q` closed under equivalence, and a map into the full subcategory on `P` is a localisation
when a map naturally equivalent to its image is a localisation onto the one on `Q`. -/
theorem exists_isLocalizationAt_fullSubcomplex_of_isEquivalence {Φ : A ⟶ N}
    (hΦ : IsEquivalence Φ) {P : Set (A _⦋0⦌)}
    (hP : ∀ {v w : A _⦋0⦌} (e : Edge v w), e.InvStruct → v ∈ P → w ∈ P) :
    ∃ Q : Set (N _⦋0⦌), (∀ {v w : N _⦋0⦌} (e : Edge v w), e.InvStruct → v ∈ Q → w ∈ Q) ∧
      (∀ x, Φ.app _ x ∈ Q ↔ x ∈ P) ∧
      ∀ [Quasicategory Y] {S : Y _⦋1⦌ → Prop} (a : Y ⟶ (fullSubcomplex A P : SSet.{u}))
        (h : Y ⟶ (fullSubcomplex N Q : SSet.{u})), IsLocalizationAt S h →
          AreNaturallyEquivalent (a ≫ (fullSubcomplex A P).ι ≫ Φ)
            (h ≫ (fullSubcomplex N Q).ι) → IsLocalizationAt S a := by
  obtain ⟨-, -, Ψ, hη, hε⟩ := hΦ
  have hedge : ∀ x, ∃ e : Edge x (Ψ.app _ (Φ.app _ x)), Nonempty e.InvStruct := fun x =>
    let ⟨e, he⟩ := hη.exists_edge x
    ⟨e, he.nonempty_invStruct⟩
  have hiff : ∀ x, Ψ.app _ (Φ.app _ x) ∈ P ↔ x ∈ P := fun x => by
    obtain ⟨e, ⟨I⟩⟩ := hedge x
    exact ⟨fun h => hP I.inv I.invStructInv h, fun h => hP e I h⟩
  refine ⟨{y | Ψ.app _ y ∈ P}, fun e I h => hP (e.map Ψ) (I.map Ψ) h, hiff,
    fun {_ S} a h hloc hah => ?_⟩
  obtain ⟨η, η₀, η₁, hη'⟩ := hη
  obtain ⟨ε, ε₀, ε₁, hε'⟩ := hε
  obtain ⟨Ψ', hΨ', heΨ⟩ := exists_isEquivalence_restrict_fullSubcomplex_right
    (F := Φ) (G := Ψ) (P := P) (Q := {y | Ψ.app _ y ∈ P}) η ε η₀ η₁ ε₀ ε₁
    (fun x hx => (hiff x).2 hx) (fun y hy => hy) (fun x _ => hη' x) (fun y _ => hε' y)
  refine isLocalizationAt_of_natEquiv inferInstance heΨ.2.1
    (isLocalizationAt_comp_of_isEquivalence hloc heΨ)
    (natEquiv_of_areNaturallyEquivalent (areNaturallyEquivalent_of_comp_ι ?_))
  rw [Category.assoc, hΨ']
  have h₁ : AreNaturallyEquivalent ((a ≫ (fullSubcomplex A P).ι) ≫ 𝟙 A)
      ((h ≫ (fullSubcomplex N _).ι) ≫ Ψ) := by
    refine ((AreNaturallyEquivalent.comp_left ⟨η, η₀, η₁, hη'⟩
      (a ≫ (fullSubcomplex A P).ι)).trans ?_)
    simpa only [Category.assoc] using hah.comp_right Ψ
  simpa only [Category.assoc, Category.comp_id] using h₁.symm

end InfinityCat
