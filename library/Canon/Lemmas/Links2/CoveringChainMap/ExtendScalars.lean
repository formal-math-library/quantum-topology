import Canon.Lemmas.Algebra.ExtendScalars

/-!
# Extension of scalars and semilinear maps

Let `σ : S → S'` and `φ : S' → F` be ring homomorphisms. A map from an `S`-module to an `S'`-module
that is semilinear along `σ` gives an `F`-linear map between the modules with scalars extended to
`F`, and so does a semilinear chain map.

## Main definitions

* `ExtendScalars.semilinearMap`, `ExtendScalars.semilinearChainMap`.
-/

universe u v w w'

open CategoryTheory

namespace ExtendScalars

variable {S : Type w} [Ring S] {S' : Type w'} [Ring S'] {F : Type u} [Ring F] (σ : S →+* S')
  (φ : S' →+* F)

section Module

variable {M M' : Type v} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S' M'] (g : M →+ M')
  (hg : ∀ (s : S) m, g (s • m) = σ s • g m)

/-- The `F`-linear map `a ⊗ m ↦ a ⊗ g(m)` of a semilinear map `g`. -/
noncomputable def semilinearMap : ExtendScalars (φ.comp σ) M →ₗ[F] ExtendScalars φ M' :=
  lift (φ.comp σ) ((mk φ).comp g) fun s m => by
    rw [AddMonoidHom.comp_apply, hg, mk_smul]
    rfl

theorem semilinearMap_mk (m : M) : semilinearMap σ φ g hg (mk _ m) = mk φ (g m) :=
  lift_mk _ _ _ m

end Module

variable {C : ChainComplex (ModuleCat.{v} S) ℕ} {C' : ChainComplex (ModuleCat.{v} S') ℕ}

/-- The chain map `a ⊗ c ↦ a ⊗ g(c)` of a semilinear chain map `g`. -/
noncomputable def semilinearChainMap (g : ∀ n, C.X n →+ C'.X n)
    (hg : ∀ n (s : S) c, g n (s • c) = σ s • g n c)
    (hd : ∀ n c, g n ((C.d (n + 1) n).hom c) = (C'.d (n + 1) n).hom (g (n + 1) c)) :
    complex (φ.comp σ) C ⟶ complex φ C' where
  f n := ModuleCat.ofHom (semilinearMap σ φ (g n) (hg n))
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    ext1
    refine hom_ext _ fun m => ?_
    change map φ (C'.d (j + 1) j).hom (semilinearMap σ φ (g (j + 1)) (hg (j + 1)) (mk _ m)) =
      semilinearMap σ φ (g j) (hg j) (map _ (C.d (j + 1) j).hom (mk _ m))
    rw [semilinearMap_mk, map_mk, map_mk, semilinearMap_mk, hd]

end ExtendScalars
