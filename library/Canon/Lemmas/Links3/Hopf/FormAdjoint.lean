/-
Adjoints of linear maps for sesquilinear forms: existence and uniqueness.
-/
import Canon.Hopf.Representation
import Canon.Published3.Hopf.BraidedForm
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Adjoints for sesquilinear forms

A linear map from a finite-dimensional space with a non-degenerate form has exactly one adjoint.
For contravariant forms the adjoint of a homomorphism of representations is a homomorphism.
-/

namespace Published3.FormAdjoint

variable {k V W : Type*} [Field k] {I : k →+* k} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [AddCommGroup W] [Module k W]

/-- A linear map from a finite-dimensional space with a non-degenerate form has exactly one
adjoint. -/
theorem existsUnique_adjoint {G : V →ₛₗ[I] V →ₗ[k] k} (hG : G.Nondegenerate)
    (K : W →ₛₗ[I] W →ₗ[k] k) (f : V →ₗ[k] W) :
    ∃! g : W →ₗ[k] V, ∀ x y, G x (g y) = K (f x) y := by
  let b := Module.finBasis k V
  let L : V →ₗ[k] Fin (Module.finrank k V) → k := LinearMap.pi fun i => G (b i)
  have hL (v : V) (φ : V →ₛₗ[I] k) (h : ∀ i, G (b i) v = φ (b i)) (x : V) : G x v = φ x := by
    have e : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    rw [e, map_sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.smul_apply, h]
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => hG.2 v fun x => ?_
    exact hL v 0 (fun i => congrFun hv i) x
  have hbij : Function.Bijective L :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Module.finrank_fin_fun k).symm).1 hinj⟩
  let e := LinearEquiv.ofBijective L hbij
  refine ⟨e.symm.toLinearMap ∘ₗ LinearMap.pi fun i => K (f (b i)), fun x y => ?_, fun g hg => ?_⟩
  · refine hL _ ((LinearMap.applyₗ y).comp (K.comp f)) (fun i => ?_) x
    exact congrFun (e.apply_symm_apply fun i => K (f (b i)) y) i
  · refine LinearMap.ext fun y => hinj (funext fun i => ?_)
    exact (hg (b i) y).trans (congrFun (e.apply_symm_apply fun i => K (f (b i)) y) i).symm

omit [FiniteDimensional k V] in
/-- For contravariant forms the adjoint of a homomorphism of representations is a homomorphism. -/
theorem isRepHom {A : Type*} [Ring A] [Algebra k A] {ρ : A →ₐ[k] Module.End k V}
    {σ : A →ₐ[k] Module.End k W} {τ : A → A} (hτ : Function.Surjective τ) {G : V →ₛₗ[I] V →ₗ[k] k}
    (hG : G.Nondegenerate) (hρ : IsContravariant τ ρ ρ G) {K : W →ₛₗ[I] W →ₗ[k] k}
    (hσ : IsContravariant τ σ σ K) {f : V →ₗ[k] W} (hf : Hopf.IsRepHom ρ σ f) {g : W →ₗ[k] V}
    (hg : ∀ x y, G x (g y) = K (f x) y) : Hopf.IsRepHom σ ρ g := by
  intro a
  obtain ⟨a, rfl⟩ := hτ a
  refine LinearMap.ext fun y => sub_eq_zero.1 (hG.2 _ fun x => ?_)
  rw [map_sub, sub_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply, hg, ← hσ, ← hρ, hg]
  exact (LinearMap.congr_fun (congrArg K (LinearMap.congr_fun (hf a) x)) y).symm

end Published3.FormAdjoint
