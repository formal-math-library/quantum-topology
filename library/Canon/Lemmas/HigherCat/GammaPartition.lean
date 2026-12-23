import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.PiWeakEquivalence

/-!
# Symmetric monoidal fold Segal spaces and partitions of finite pointed sets

For a symmetric monoidal fold Segal space `A`, a functor out of Segal's category `Γ`, the map
from `A⟨N⟩` to a finite product of values `A⟨M i⟩` induced by maps `⟨N⟩ ⟶ ⟨M i⟩` that together
split `⟨N⟩` into the pieces `⟨M i⟩` is a levelwise weak homotopy equivalence, when the levels of
the values of `A` are Kan complexes. Hence `A` remains symmetric monoidal after precomposition
with an endofunctor of `Γ` that takes the splitting of `⟨m⟩` into `m` copies of `⟨1⟩` to a
splitting of its value at `⟨m⟩` into `m` copies of its value at `⟨1⟩`.

## Main results

* `HigherCat.IsSymmetricMonoidal.isWeakEquivalence_pi_lift_map_app`: the map into the product
  induced by a splitting is a levelwise weak homotopy equivalence.
* `HigherCat.IsSymmetricMonoidal.comp_of_segalMorphism`: precomposition with an endofunctor of
  `Γ` compatible with splittings preserves symmetric monoidal fold Segal spaces.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

variable {n : ℕ} {ι : Type}

/-- A product indexed by `Fin N` is an iterated product, along a bijection from the disjoint
union of the sets `Fin (M i)` to `Fin N`. -/
noncomputable def piSigmaFinIso (M : ι → ℕ) {N : ℕ} (e : (Σ i, Fin (M i)) ≃ Fin N)
    (S : SSet.{u}) :
    (∏ᶜ fun _ : Fin N => S) ≅ ∏ᶜ fun i => ∏ᶜ fun _ : Fin (M i) => S where
  hom := Pi.lift fun i => Pi.lift fun γ => Pi.π _ (e ⟨i, γ⟩)
  inv := Pi.lift fun δ => Pi.π _ (e.symm δ).1 ≫ Pi.π _ (e.symm δ).2
  hom_inv_id := by
    refine Limits.Pi.hom_ext _ _ fun δ => ?_
    simp
  inv_hom_id := by
    refine Limits.Pi.hom_ext _ _ fun i => Limits.Pi.hom_ext _ _ fun γ => ?_
    simpa using congrArg (fun x : Σ i, Fin (M i) =>
      Pi.π (fun i => ∏ᶜ fun _ : Fin (M i) => S) x.1 ≫ Pi.π (fun _ : Fin (M x.1) => S) x.2)
      (e.symm_apply_apply ⟨i, γ⟩)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Let `A` be a symmetric monoidal n-fold Segal space whose values have Kan complexes as
levels, and let `φ i : ⟨N⟩ ⟶ ⟨M i⟩` be finitely many maps of finite pointed sets whose composites
with the Segal morphisms of the `⟨M i⟩` are the Segal morphisms of `⟨N⟩`, each exactly once.
Then the map from `A⟨N⟩` to the product of the `A⟨M i⟩` induced by the `φ i` is a weak homotopy
equivalence in every level. -/
theorem IsSymmetricMonoidal.isWeakEquivalence_pi_lift_map_app (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) [Finite ι] (M : ι → ℕ)
    {N : ℕ} (φ : ∀ i, @Quiver.Hom SegalGamma _ N (M i)) (e : (Σ i, Fin (M i)) ≃ Fin N)
    (hφ : ∀ i γ,
      φ i ≫ SegalGamma.segalMorphism (M i) γ = SegalGamma.segalMorphism N (e ⟨i, γ⟩))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun i => (A.map (φ i)).app K) := by
  have := fun i => kanComplex_pi fun _ : Fin (M i) => (A.obj (1 : ℕ)).obj K
  have hg : IsWeakEquivalence (Limits.Pi.map fun i =>
      Pi.lift fun γ : Fin (M i) => (A.map (SegalGamma.segalMorphism (M i) γ)).app K) :=
    isWeakEquivalence_pi_map fun i => hA.2 (M i) K
  refine IsWeakEquivalence.of_comp_right hg ?_
  have e' : (Pi.lift fun i => (A.map (φ i)).app K) ≫ (Limits.Pi.map fun i =>
      Pi.lift fun γ : Fin (M i) => (A.map (SegalGamma.segalMorphism (M i) γ)).app K) =
      (Pi.lift fun δ : Fin N => (A.map (SegalGamma.segalMorphism N δ)).app K) ≫
        (piSigmaFinIso M e _).hom := by
    refine Limits.Pi.hom_ext _ _ fun i => Limits.Pi.hom_ext _ _ fun γ => ?_
    simp [piSigmaFinIso, ← NatTrans.comp_app, ← Functor.map_comp, hφ]
  rw [e']
  exact (hA.2 N K).comp (isWeakEquivalence_of_isIso _)

/-- Let `A` be a symmetric monoidal n-fold Segal space whose values have Kan complexes as
levels, and let `F` be an endofunctor of `Γ` such that, for every `m`, the composites of the
images under `F` of the `m` Segal morphisms of `⟨m⟩` with the Segal morphisms of `F⟨1⟩` are the
Segal morphisms of `F⟨m⟩`, each exactly once. Then `A ∘ F` is a symmetric monoidal n-fold Segal
space. -/
theorem IsSymmetricMonoidal.comp_of_segalMorphism (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) (F : SegalGamma ⥤ SegalGamma)
    (e : ∀ m : ℕ, (Σ _ : Fin m, Fin (F.obj (1 : ℕ))) ≃ Fin (F.obj m))
    (hF : ∀ (m : ℕ) (β : Fin m) (γ : Fin (F.obj (1 : ℕ))),
      F.map (SegalGamma.segalMorphism m β) ≫ SegalGamma.segalMorphism (F.obj (1 : ℕ)) γ =
        SegalGamma.segalMorphism (F.obj m) (e m ⟨β, γ⟩)) :
    IsSymmetricMonoidal (F ⋙ A) :=
  ⟨fun m => hA.1 (F.obj m), fun m K =>
    hA.isWeakEquivalence_pi_lift_map_app kA (fun _ : Fin m => F.obj (1 : ℕ))
      (fun β => F.map (SegalGamma.segalMorphism m β)) (e m) (hF m) K⟩

end HigherCat
