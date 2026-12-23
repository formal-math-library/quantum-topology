import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Equivariant maps from a module whose endomorphisms are the algebra

If an algebra consists of all endomorphisms of a space `W`, every module over it is the tensor
product of `W` and the space of equivariant maps from `W`, and equivariant maps between such
products are maps between the second factors.
-/

noncomputable section

open TensorProduct

namespace Supplements.AlgebraClasses

section Morita

variable {A W P : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup W] [Module ℂ W] [AddCommGroup P]
  [Module ℂ P] (ρ : A →ₐ[ℂ] Module.End ℂ W) (π : A →ₐ[ℂ] Module.End ℂ P)

/-- The linear maps that commute with two actions of an algebra. -/
def equivariantMaps : Submodule ℂ (W →ₗ[ℂ] P) where
  carrier := {f | ∀ a w, f (ρ a w) = π a (f w)}
  add_mem' hf hg a w := by simp [hf a w, hg a w]
  zero_mem' a w := by simp
  smul_mem' z f hf a w := by simp [hf a w]

variable {ρ} (hρ : Function.Bijective ρ)

/-- The element of the algebra that acts as the operator `v ↦ l v • w` of rank one. -/
def rankOne (l : W →ₗ[ℂ] ℂ) : W →ₗ[ℂ] A :=
  (AlgEquiv.ofBijective ρ hρ).symm.toLinearMap ∘ₗ LinearMap.smulRightₗ l

/-- An operator of rank one on a vector. -/
theorem apply_rankOne (l : W →ₗ[ℂ] ℂ) (w v : W) : ρ (rankOne hρ l w) v = l v • w := by
  have h := (AlgEquiv.ofBijective ρ hρ).apply_symm_apply (LinearMap.smulRightₗ l w)
  exact LinearMap.congr_fun h v

/-- Products with operators of rank one. -/
theorem mul_rankOne (l : W →ₗ[ℂ] ℂ) (a : A) (w : W) :
    a * rankOne hρ l w = rankOne hρ l (ρ a w) :=
  hρ.1 (LinearMap.ext fun v => by simp [apply_rankOne])

/-- The operators of rank one of a basis add up to the identity. -/
theorem sum_rankOne {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) :
    ∑ i, rankOne hρ (b.coord i) (b i) = 1 :=
  hρ.1 (LinearMap.ext fun v => by simp [apply_rankOne, b.sum_repr])

/-- The equivariant map that takes the value `π (v ↦ l v • w) q` at `w`. -/
def equivariantOf (l : W →ₗ[ℂ] ℂ) : P →ₗ[ℂ] equivariantMaps ρ π :=
  LinearMap.codRestrict _ ((π.toLinearMap ∘ₗ rankOne hρ l).flip) fun q a w => by
    show π (rankOne hρ l (ρ a w)) q = π a (π (rankOne hρ l w) q)
    rw [← mul_rankOne, map_mul]
    rfl

/-- The equivariant map with a given value on a vector. -/
theorem equivariantOf_apply (l : W →ₗ[ℂ] ℂ) (q : P) (w : W) :
    (equivariantOf π hρ l q).1 w = π (rankOne hρ l w) q :=
  rfl

/-- An equivariant map is given by its value at one vector. -/
theorem equivariantOf_eq {l : W →ₗ[ℂ] ℂ} {w₀ : W} (h : l w₀ = 1) (f : equivariantMaps ρ π) :
    equivariantOf π hρ l (f.1 w₀) = f :=
  Subtype.ext (LinearMap.ext fun w => by
    rw [equivariantOf_apply, ← f.2, apply_rankOne, h, one_smul])

include hρ in
/-- Equivariant maps are determined by their value on one nonzero vector. -/
theorem eval_injective {w₀ : W} (h : w₀ ≠ 0) :
    Function.Injective fun f : equivariantMaps ρ π => f.1 w₀ := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ h
  exact Function.LeftInverse.injective (equivariantOf_eq π hρ hl)

/-- Every vector of a module over the endomorphisms of `W` is a sum of values of equivariant maps.
-/
theorem sum_equivariantOf {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) {l : W →ₗ[ℂ] ℂ} {w₀ : W}
    (h : l w₀ = 1) (p : P) :
    ∑ i, (equivariantOf π hρ l (π (rankOne hρ (b.coord i) w₀) p)).1 (b i) = p := by
  have h₁ : ∀ i, rankOne hρ l (b i) * rankOne hρ (b.coord i) w₀ = rankOne hρ (b.coord i) (b i) :=
    fun i => by rw [mul_rankOne, apply_rankOne, h, one_smul]
  calc ∑ i, (equivariantOf π hρ l (π (rankOne hρ (b.coord i) w₀) p)).1 (b i)
      = ∑ i, π (rankOne hρ (b.coord i) (b i)) p := Finset.sum_congr rfl fun i _ => by
        rw [equivariantOf_apply, ← h₁, map_mul]
        rfl
    _ = p := by
        rw [← LinearMap.sum_apply, ← map_sum, sum_rankOne, map_one]
        rfl

/-- **Modules over the endomorphisms of `W`** are the tensor products of `W` with their equivariant
maps. -/
def evalEquiv [FiniteDimensional ℂ W] {l : W →ₗ[ℂ] ℂ} {w₀ : W} (h : l w₀ = 1) :
    W ⊗[ℂ] equivariantMaps ρ π ≃ₗ[ℂ] P :=
  .ofLinearMap (TensorProduct.lift (equivariantMaps ρ π).subtype.flip)
    (∑ i, TensorProduct.mk ℂ W (equivariantMaps ρ π) (Module.finBasis ℂ W i) ∘ₗ
      equivariantOf π hρ l ∘ₗ π (rankOne hρ ((Module.finBasis ℂ W).coord i) w₀))
    (LinearMap.ext fun p => by
      rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      exact sum_equivariantOf π hρ (Module.finBasis ℂ W) h p)
    (TensorProduct.ext' fun w f => by
      have h₁ : ∀ i,
          equivariantOf π hρ l (π (rankOne hρ ((Module.finBasis ℂ W).coord i) w₀) (f.1 w)) =
          (Module.finBasis ℂ W).coord i w • f := fun i => by
        rw [← f.2, apply_rankOne, map_smul, map_smul, equivariantOf_eq π hρ h]
      rw [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.id_apply]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((TensorProduct.sum_tmul _ _ _).symm.trans
        (congrArg (· ⊗ₜ f) ((Module.finBasis ℂ W).sum_repr w)))
      refine (congrArg (_ ⊗ₜ[ℂ] ·) (h₁ i)).trans ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rfl)

include hρ in
/-- **Schur's lemma**: an equivariant map between tensor products with `W` comes from a linear map
of the other factors. -/
theorem exists_descent {P' F F' : Type*} [AddCommGroup P'] [Module ℂ P'] [AddCommGroup F]
    [Module ℂ F]
    [AddCommGroup F'] [Module ℂ F'] [Nontrivial W] {π : A →ₐ[ℂ] Module.End ℂ P}
    {π' : A →ₐ[ℂ] Module.End ℂ P'} {m : W ⊗[ℂ] F ≃ₗ[ℂ] P} {m' : W ⊗[ℂ] F' ≃ₗ[ℂ] P'}
    (hm : ∀ a w v, π a (m (w ⊗ₜ v)) = m (ρ a w ⊗ₜ v))
    (hm' : ∀ a w v, π' a (m' (w ⊗ₜ v)) = m' (ρ a w ⊗ₜ v)) {k : P →ₗ[ℂ] P'}
    (hk : ∀ a p, k (π a p) = π' a (k p)) :
    ∃ h : F →ₗ[ℂ] F', ∀ w v, k (m (w ⊗ₜ v)) = m' (w ⊗ₜ h v) := by
  obtain ⟨w₀, hw⟩ := exists_ne (0 : W)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  refine ⟨(TensorProduct.lid ℂ F').toLinearMap ∘ₗ l.rTensor F' ∘ₗ m'.symm.toLinearMap ∘ₗ k ∘ₗ
    m.toLinearMap ∘ₗ TensorProduct.mk ℂ W F w₀, fun w v => ?_⟩
  have h₁ : ∀ t, π' (rankOne hρ l w) (m' t) =
      m' (w ⊗ₜ TensorProduct.lid ℂ F' (l.rTensor F' t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u f =>
      rw [hm', apply_rankOne, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        TensorProduct.smul_tmul]
    | add s t hs ht => simp only [map_add, hs, ht, TensorProduct.tmul_add]
  refine Eq.trans ?_ (h₁ (m'.symm (k (m (w₀ ⊗ₜ v)))))
  rw [LinearEquiv.apply_symm_apply, ← hk, hm, apply_rankOne, hl, one_smul]

end Morita

end Supplements.AlgebraClasses
