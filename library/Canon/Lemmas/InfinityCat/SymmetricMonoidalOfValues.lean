import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# The Segal condition from values of a diagram

Let `p` be a coCartesian fibration over `N(Fin_*)` whose fibres are equivalent to given
infinity-categories, the functors associated to the `ρ^i` corresponding to given functors between
these.  If the given functors satisfy the Segal condition, `p` is symmetric monoidal.

## Main results

* `InfinityCat.isEquivalence_pi_map`: a product of equivalences is an equivalence.
* `InfinityCat.isSymmetricMonoidal_of_values`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial Limits

namespace InfinityCat

/-- A product of equivalences, over a finite index set, is an equivalence. -/
theorem isEquivalence_pi_map {ι : Type} [Fintype ι] {X Y : ι → SSet.{u}} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, IsEquivalence (f i)) :
    IsEquivalence (Pi.lift fun i => Pi.π X i ≫ f i) := by
  have : ∀ i, Quasicategory (X i) := fun i => (hf i).1
  have : ∀ i, Quasicategory (Y i) := fun i => (hf i).2.1
  choose g h₁ h₂ using fun i => (hf i).2.2
  refine ⟨inferInstance, inferInstance, Pi.lift fun i => Pi.π Y i ≫ g i, ?_, ?_⟩
  · rw [show (𝟙 (∏ᶜ X)) = Pi.lift (Pi.π X) from Pi.hom_ext _ _ fun i => by simp,
      show (Pi.lift fun i => Pi.π X i ≫ f i) ≫ (Pi.lift fun i => Pi.π Y i ≫ g i) =
        Pi.lift fun i => Pi.π X i ≫ f i ≫ g i from Pi.hom_ext _ _ fun i => by simp]
    exact AreNaturallyEquivalent.pi_lift fun i => by
      simpa only [Category.comp_id] using (h₁ i).comp_left (Pi.π X i)
  · rw [show (𝟙 (∏ᶜ Y)) = Pi.lift (Pi.π Y) from Pi.hom_ext _ _ fun i => by simp,
      show (Pi.lift fun i => Pi.π Y i ≫ g i) ≫ (Pi.lift fun i => Pi.π X i ≫ f i) =
        Pi.lift fun i => Pi.π Y i ≫ g i ≫ f i from Pi.hom_ext _ _ fun i => by simp]
    exact AreNaturallyEquivalent.pi_lift fun i => by
      simpa only [Category.comp_id] using (h₂ i).comp_left (Pi.π Y i)

/-- A coCartesian fibration over `N(Fin_*)` is symmetric monoidal if, along equivalences of its
fibres with given infinity-categories, the functors associated to the `ρ^i` are given functors
satisfying the Segal condition. -/
theorem isSymmetricMonoidal_of_values {X : SSet.{u}} {p : X ⟶ NFin.{u}}
    (hp : IsCoCartesianFibration p) {V : ℕ → SSet.{u}}
    (ε : ∀ n, V n ⟶ (fibre p (NFin.pt n) : SSet.{u})) (hε : ∀ n, IsEquivalence (ε n))
    (r : ∀ n (_ : Fin n), V n ⟶ V 1)
    (hr : ∀ n i F, IsAssociatedFunctor p (NFin.rho n i) F →
      AreNaturallyEquivalent (ε n ≫ F) (r n i ≫ ε 1))
    (hseg : ∀ n, IsEquivalence (Pi.lift (r n))) : IsSymmetricMonoidal p where
  isCoCartesianFibration := hp
  segal n := by
    choose F hF using fun i => hp.exists_isAssociatedFunctor (NFin.rho n i)
    refine ⟨F, hF, (hε n).of_comp_left ?_⟩
    have e₁ : ε n ≫ Pi.lift F = Pi.lift fun i => ε n ≫ F i :=
      Pi.hom_ext _ _ fun i => by simp
    have e₂ : (Pi.lift (r n)) ≫ (Pi.lift fun i : Fin n => Pi.π (fun _ => V 1) i ≫ ε 1) =
        Pi.lift fun i => r n i ≫ ε 1 := Pi.hom_ext _ _ fun i => by simp
    have : Quasicategory (fibre p (NFin.pt 1) : SSet.{u}) := (hε 1).2.1
    have hR : IsEquivalence (Pi.lift fun i => r n i ≫ ε 1) :=
      e₂ ▸ (hseg n).comp (isEquivalence_pi_map (fun _ => ε 1) fun _ => hε 1)
    rw [e₁]
    exact hR.of_areNaturallyEquivalent
      (AreNaturallyEquivalent.pi_lift fun i => (hr n i (F i) (hF i))).symm

end InfinityCat
