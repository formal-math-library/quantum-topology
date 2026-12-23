import Canon.Lemmas.LanglandsStatement.Hecke.GlueModules
import Canon.Lemmas.RingTheory.BeauvilleLaszlo

/-!
# Gluing sections over a completion and the complement of the divisor

Let `T` be a completion of `S` along `f` and `M` a module over `S` on which `f` is regular. An
element of `M[1/f]` and one of `T ⊗ M` that agree in the localisation of the latter come from one
element of `M`; so compatible maps of algebras into `M[1/f]` and `T ⊗ M` come from one.

## Main results

* `BeilinsonDrinfeldGrassmannian.IsPowerCompletion.existsUnique_mem`
* `BeilinsonDrinfeldGrassmannian.IsPowerCompletion.existsUnique_algHom`
-/

open TensorProduct

namespace BeilinsonDrinfeldGrassmannian

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T] {f : S}

section

variable {M M' N N' : Type*} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
  [AddCommGroup N] [Module S N] [Module T N] [IsScalarTower S T N] [AddCommGroup N'] [Module S N']
  (iM : M →ₗ[S] M') [IsLocalizedModule (Submonoid.powers f) iM] (q : M →ₗ[S] N)
  (iN : N →ₗ[S] N') [IsLocalizedModule (Submonoid.powers f) iN] (θ : M' →ₗ[S] N')

/-- Compatible elements of the localisation and of the base change come from one element. -/
theorem IsPowerCompletion.existsUnique_mem (hT : IsPowerCompletion f T) (hM : IsSMulRegular M f)
    (hq : Function.Bijective (q.liftBaseChange T)) (hθ : θ.comp iM = iN.comp q) (a : M') (b : N)
    (h : θ a = iN b) : ∃! m, iM m = a ∧ q m = b := by
  let E : T ⊗[S] M ≃ₗ[S] N := (LinearEquiv.ofBijective _ hq).restrictScalars S
  have hE : ∀ m, E (1 ⊗ₜ m) = q m := fun m => by simp [E]
  have hN : IsSMulRegular N f := fun x y hxy => E.symm.injective
    (hT.isSMulRegular_tensor hM ((map_smul E.symm f x).symm.trans
      ((congrArg E.symm hxy).trans (map_smul E.symm f y))))
  have hmap : θ = IsLocalizedModule.map (Submonoid.powers f) iM iN q := by
    refine IsLocalizedModule.linearMap_ext (Submonoid.powers f) iM iN (hθ.trans ?_)
    exact LinearMap.ext fun m => (IsLocalizedModule.map_apply (Submonoid.powers f) iM iN q m).symm
  have hf : ∀ (e : ℕ) (m : M) (y : N), f ^ e • y = q m → ∃ m', f ^ e • m' = m := fun e m y hy =>
    hT.exists_smul_eq_of_tensor (z := E.symm y) (E.injective
      ((map_smul E (f ^ e) _).trans ((congrArg _ (E.apply_symm_apply y)).trans
        (hy.trans (hE m).symm))))
  have hex := IsLocalizedModule.glueing_exact (t := f) iM iN q hN hf
  obtain ⟨m, hm⟩ := (hex (a, b)).1 (by
    rw [LinearMap.coprod_apply, ← hmap, LinearMap.neg_apply, add_neg_eq_zero]
    exact h)
  exact ⟨m, Prod.ext_iff.1 hm, fun m' hm' =>
    IsLocalizedModule.glueing_injective iM q hM ((Prod.ext hm'.1 hm'.2).trans hm.symm)⟩

end

/-- Compatible maps of algebras into the localisation and the base change come from one map. -/
theorem IsPowerCompletion.existsUnique_algHom (hT : IsPowerCompletion f T)
    {A A' C N N' : Type*} [CommRing A] [Algebra S A] [CommRing A'] [Algebra S A'] [CommRing C]
    [Algebra S C] [CommRing N] [Algebra S N] [Algebra T N] [IsScalarTower S T N] [CommRing N']
    [Algebra S N'] (hA : IsSMulRegular A f) (q' : A →ₐ[S] C)
    [IsLocalizedModule (Submonoid.powers f) q'.toLinearMap] (q : A →ₐ[S] N)
    (hq : Function.Bijective (q.toLinearMap.liftBaseChange T)) (iN : N →ₐ[S] N')
    [IsLocalizedModule (Submonoid.powers f) iN.toLinearMap] (θ : C →ₐ[S] N')
    (hθ : θ.comp q' = iN.comp q) (α : A' →ₐ[S] C) (β : A' →ₐ[S] N)
    (h : θ.comp α = iN.comp β) : ∃! γ : A' →ₐ[S] A, q'.comp γ = α ∧ q.comp γ = β := by
  choose g hg huniq using fun c => hT.existsUnique_mem q'.toLinearMap q.toLinearMap iN.toLinearMap
    θ.toLinearMap hA hq (congrArg AlgHom.toLinearMap hθ) (α c) (β c) (AlgHom.congr_fun h c)
  simp only [AlgHom.toLinearMap_apply] at hg huniq
  refine ⟨{ toFun := g
            map_one' := (huniq 1 1 ⟨by simp, by simp⟩).symm
            map_mul' := fun x y => (huniq (x * y) (g x * g y)
              ⟨by rw [map_mul, map_mul, (hg x).1, (hg y).1],
                by rw [map_mul, map_mul, (hg x).2, (hg y).2]⟩).symm
            map_zero' := (huniq 0 0 ⟨by simp, by simp⟩).symm
            map_add' := fun x y => (huniq (x + y) (g x + g y)
              ⟨by rw [map_add, map_add, (hg x).1, (hg y).1],
                by rw [map_add, map_add, (hg x).2, (hg y).2]⟩).symm
            commutes' := fun r => (huniq (algebraMap S A' r) (algebraMap S A r)
              ⟨by simp, by simp⟩).symm },
    ⟨AlgHom.ext fun c => (hg c).1, AlgHom.ext fun c => (hg c).2⟩,
    fun γ hγ => AlgHom.ext fun c => huniq c (γ c)
      ⟨AlgHom.congr_fun hγ.1 c, AlgHom.congr_fun hγ.2 c⟩⟩

end BeilinsonDrinfeldGrassmannian
