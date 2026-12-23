import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Projective

/-!
# The pairing between maps out of a projective module and out of its dual

Let `A` be an algebra over a field `k`, `W` a right `A`-module and `N` a left module which is the
`k`-dual of `W`. For a finitely generated projective `P` with right module of forms
`P* = Hom_A(P, A)`, maps `P → N` are the functionals on maps `P* → W`, naturally in `P`: the map
`f ↦ w · f(p)` is sent to the value at `w` of the image of `p`. Consequently exactness of the
complex of maps into `W` at a term of a complex of such modules gives exactness of the complex of
maps into `N` at that term.

## Main results

* `Monodromic.eq_sum_evalHom`: maps `P* → W` are sums of evaluations.
* `Monodromic.exists_comp_eq_of_exact`: the transfer of exactness.
-/

open MulOpposite

universe u

namespace Monodromic

variable {A : Type u} [Ring A] {W : Type*} [AddCommGroup W] [Module Aᵐᵒᵖ W]
  {P P' P'' : Type*} [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  [AddCommGroup P''] [Module A P'']

/-- The transpose of a linear map on forms with values in the ring, linear for the right action. -/
def dualPrecomp (d : P →ₗ[A] P') : (P' →ₗ[A] A) →ₗ[Aᵐᵒᵖ] P →ₗ[A] A :=
  LinearMap.lcomp Aᵐᵒᵖ A d

/-- Evaluation at `p` followed by the action on `w`. -/
def evalHom (p : P) (w : W) : (P →ₗ[A] A) →ₗ[Aᵐᵒᵖ] W where
  toFun f := op (f p) • w
  map_add' f g := by simp [add_smul]
  map_smul' a f := by simp [mul_smul]

@[simp]
theorem evalHom_apply (p : P) (w : W) (f : P →ₗ[A] A) : evalHom p w f = op (f p) • w := rfl

/-- Evaluation turns the action on a vector into the action on the value. -/
theorem evalHom_smul (a : A) (p : P) (w : W) :
    (evalHom (a • p) w : (P →ₗ[A] A) →ₗ[Aᵐᵒᵖ] W) = evalHom p (op a • w) := by
  ext f
  simp [mul_smul]

/-- Evaluation commutes with transposition. -/
theorem evalHom_comp_dualPrecomp (d : P →ₗ[A] P') (p : P) (w : W) :
    (evalHom p w).comp (dualPrecomp d) = evalHom (d p) w := rfl

/-- A finitely generated projective module has a finite dual basis. -/
theorem exists_dualBasis [Module.Finite A P] [Module.Projective A P] :
    ∃ (n : ℕ) (x : Fin n → P) (f : Fin n → (P →ₗ[A] A)), ∀ p, ∑ i, f i p • x i = p := by
  classical
  obtain ⟨n, s, t, -, -, hst⟩ := Module.Finite.exists_comp_eq_id_of_projective A P
  refine ⟨n, fun i => s (Pi.single i 1), fun i => (LinearMap.proj i).comp t, fun p => ?_⟩
  conv_rhs => rw [← LinearMap.id_apply (R := A) p, ← hst, LinearMap.comp_apply,
    pi_eq_sum_univ' (t p), map_sum]
  simp [map_smul]

/-- A map out of the dual module is a sum of evaluations, along a dual basis. -/
theorem eq_sum_evalHom {n : ℕ} (x : Fin n → P) (f : Fin n → (P →ₗ[A] A))
    (h : ∀ p, ∑ i, f i p • x i = p) (ψ : (P →ₗ[A] A) →ₗ[Aᵐᵒᵖ] W) :
    ψ = ∑ i, evalHom (x i) (ψ (f i)) := by
  refine LinearMap.ext fun g => ?_
  have hg : g = ∑ i, op (g (x i)) • f i := LinearMap.ext fun p => by
    conv_lhs => rw [← h p, map_sum]
    simp
  conv_lhs => rw [hg, map_sum]
  simp

variable {k : Type*} [Field k] [Algebra k A] [Module k W] [IsScalarTower k Aᵐᵒᵖ W]
  {N : Type*} [AddCommGroup N] [Module A N] (e : N ≃+ (W →ₗ[k] k))
  (he : ∀ (a : A) (x : N) (w : W), e (a • x) w = e x (op a • w))

include he in
/-- A map into the dual of `W` gives a functional on maps out of the dual module, with prescribed
values on evaluations. -/
theorem exists_functional [Module.Finite A P] [Module.Projective A P] (φ : P →ₗ[A] N) :
    ∃ Λ : ((P →ₗ[A] A) →ₗ[Aᵐᵒᵖ] W) →ₗ[k] k, ∀ p w, Λ (evalHom p w) = e (φ p) w := by
  obtain ⟨n, x, f, h⟩ := exists_dualBasis (A := A) (P := P)
  refine ⟨∑ i, (e (φ (x i))).comp (LinearMap.applyₗ' k (f i)), fun p w => ?_⟩
  conv_rhs => rw [← h p, map_sum, map_sum, LinearMap.sum_apply]
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [he]

include he in
/-- A functional on maps out of the dual module comes from a map into the dual of `W`. -/
theorem exists_map_of_functional (Λ : ((P →ₗ[A] A) →ₗ[Aᵐᵒᵖ] W) →ₗ[k] k) :
    ∃ φ : P →ₗ[A] N, ∀ p w, e (φ p) w = Λ (evalHom p w) := by
  let ev : P → (W →ₗ[k] k) := fun p =>
    { toFun := fun w => Λ (evalHom p w)
      map_add' := fun w w' => by
        rw [← map_add]; congr 1; ext f; simp
      map_smul' := fun c w => by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext f
        simp [smul_comm (op (f p)) c w] }
  refine ⟨{ toFun := fun p => e.symm (ev p), map_add' := fun p q => ?_,
            map_smul' := fun a p => ?_ }, fun p w => ?_⟩
  · refine e.injective (LinearMap.ext fun w => ?_)
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, LinearMap.add_apply]
    change Λ (evalHom (p + q) w) = Λ (evalHom p w) + Λ (evalHom q w)
    rw [← map_add]; congr 1; ext f; simp [add_smul]
  · refine e.injective (LinearMap.ext fun w => ?_)
    rw [RingHom.id_apply, he, e.apply_symm_apply, e.apply_symm_apply]
    change Λ (evalHom (a • p) w) = Λ (evalHom p (op a • w))
    rw [evalHom_smul]
  · change e (e.symm (ev p)) w = Λ (evalHom p w)
    rw [e.apply_symm_apply]
    rfl

include he in
/-- If the complex of maps from duals into `W` is exact at a term, so is the complex of maps into
the dual of `W`. -/
theorem exists_comp_eq_of_exact [Module.Finite A P] [Module.Projective A P] [Module.Finite A P']
    [Module.Projective A P'] (d₁ : P' →ₗ[A] P) (d₀ : P →ₗ[A] P'') (φ : P →ₗ[A] N)
    (hφ : φ.comp d₁ = 0)
    (hex : ∀ ψ : (P →ₗ[A] A) →ₗ[Aᵐᵒᵖ] W, ψ.comp (dualPrecomp d₀) = 0 →
      ∃ χ : (P' →ₗ[A] A) →ₗ[Aᵐᵒᵖ] W, χ.comp (dualPrecomp d₁) = ψ) :
    ∃ g : P'' →ₗ[A] N, g.comp d₀ = φ := by
  obtain ⟨Λ, hΛ⟩ := exists_functional e he φ
  let α : ((P →ₗ[A] A) →ₗ[Aᵐᵒᵖ] W) →ₗ[k] ((P'' →ₗ[A] A) →ₗ[Aᵐᵒᵖ] W) :=
    LinearMap.lcomp k W (dualPrecomp d₀)
  have hker : Λ ∈ (LinearMap.ker α).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro ψ hψ
    obtain ⟨χ, rfl⟩ := hex ψ (LinearMap.mem_ker.1 hψ)
    obtain ⟨n, y, g, h⟩ := exists_dualBasis (A := A) (P := P')
    rw [eq_sum_evalHom y g h χ, show (∑ i, evalHom (y i) (χ (g i))).comp (dualPrecomp d₁) =
      ∑ i, evalHom (d₁ (y i)) (χ (g i)) from LinearMap.ext fun f => by simp [dualPrecomp],
      map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hΛ, show φ (d₁ (y i)) = 0 from LinearMap.congr_fun hφ (y i), map_zero, LinearMap.zero_apply]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
  obtain ⟨L, rfl⟩ := hker
  obtain ⟨g, hg⟩ := exists_map_of_functional e he L
  refine ⟨g, LinearMap.ext fun p => e.injective (LinearMap.ext fun w => ?_)⟩
  rw [LinearMap.comp_apply, hg, ← hΛ]
  rfl

end Monodromic
