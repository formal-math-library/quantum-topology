import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# A functor between products that matches the factors

A product of equivalences over any index set is an equivalence.  So a functor between
infinity-categories that are split into factors is an equivalence as soon as, up to natural
equivalence, each factor of the target receives exactly one factor of the source by an
equivalence, each factor of the source being used once.

## Main results

* `InfinityCat.isEquivalence_piMap`: products of equivalences.
* `InfinityCat.isEquivalence_of_factors`: the criterion.
-/

universe u w

open CategoryTheory SSet Simplicial Limits

namespace InfinityCat

variable {J : Type w}

/-- A product of equivalences is an equivalence. -/
theorem isEquivalence_piMap {X Y : J → SSet.{u}} [HasProduct X] [HasProduct Y]
    (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, IsEquivalence (f j)) :
    IsEquivalence (Limits.Pi.map f) := by
  have : ∀ j, Quasicategory (X j) := fun j => (hf j).1
  have : ∀ j, Quasicategory (Y j) := fun j => (hf j).2.1
  choose g h₁ h₂ using fun j => (hf j).2.2
  refine ⟨inferInstance, inferInstance, Limits.Pi.map g, ?_, ?_⟩
  · rw [show 𝟙 (∏ᶜ X) = Pi.lift (Pi.π X) from Pi.hom_ext _ _ fun j => by simp,
      show Limits.Pi.map f ≫ Limits.Pi.map g = Pi.lift fun j => Pi.π X j ≫ f j ≫ g j from
        Pi.hom_ext _ _ fun j => by simp]
    exact AreNaturallyEquivalent.pi_lift fun j => by
      simpa only [Category.comp_id] using (h₁ j).comp_left (Pi.π X j)
  · rw [show 𝟙 (∏ᶜ Y) = Pi.lift (Pi.π Y) from Pi.hom_ext _ _ fun j => by simp,
      show Limits.Pi.map g ≫ Limits.Pi.map f = Pi.lift fun j => Pi.π Y j ≫ g j ≫ f j from
        Pi.hom_ext _ _ fun j => by simp]
    exact AreNaturallyEquivalent.pi_lift fun j => by
      simpa only [Category.comp_id] using (h₂ j).comp_left (Pi.π Y j)

/-- A product is the product of its factors. -/
theorem isEquivalence_piLift_π (X : J → SSet.{u}) [HasProduct X] [∀ j, Quasicategory (X j)] :
    IsEquivalence (Pi.lift (Pi.π X)) := by
  rw [show Pi.lift (Pi.π X) = 𝟙 (∏ᶜ X) from Pi.hom_ext _ _ fun j => by simp]
  exact isEquivalence_of_isIso _

variable {I : Type w} {S T : SSet.{u}} {A : I → SSet.{u}} {B : J → SSet.{u}}
  [HasProduct A] [HasProduct B]

/-- **A functor matching factors by equivalences is an equivalence**: `F : S ⟶ T`, where the
projections `a i` of `S` and `b j` of `T` are jointly equivalences, with `F ≫ b j` naturally
equivalent to `a (σ j) ≫ G j` for a bijection `σ` and equivalences `G j`. -/
theorem isEquivalence_of_factors {F : S ⟶ T} {a : ∀ i, S ⟶ A i} {b : ∀ j, T ⟶ B j}
    (ha : IsEquivalence (Pi.lift a)) (hb : IsEquivalence (Pi.lift b)) (σ : J ≃ I)
    [HasProduct fun j => A (σ j)] (G : ∀ j, A (σ j) ⟶ B j) (hG : ∀ j, IsEquivalence (G j))
    (h : ∀ j, AreNaturallyEquivalent (F ≫ b j) (a (σ j) ≫ G j)) : IsEquivalence F := by
  have : ∀ j, Quasicategory (B j) := fun j => (hG j).2.1
  have : Quasicategory (∏ᶜ A) := ha.2.1
  refine IsEquivalence.of_comp_right hb ?_
  have e : (Pi.lift a ≫ (Pi.whiskerEquiv (f := fun j => A (σ j)) (g := A) σ
      fun j => Iso.refl _).inv) ≫ Limits.Pi.map G = Pi.lift fun j => a (σ j) ≫ G j :=
    Pi.hom_ext _ _ fun j => by simp
  have hs : IsEquivalence (Pi.lift fun j => a (σ j) ≫ G j) :=
    e ▸ (ha.comp (isEquivalence_of_isIso _)).comp (isEquivalence_piMap G hG)
  rw [show F ≫ Pi.lift b = Pi.lift fun j => F ≫ b j from Pi.hom_ext _ _ fun j => by simp]
  exact hs.of_areNaturallyEquivalent (AreNaturallyEquivalent.pi_lift fun j => h j).symm

end InfinityCat
