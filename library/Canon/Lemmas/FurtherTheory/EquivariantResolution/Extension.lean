import Canon.Lemmas.FurtherTheory.EquivariantResolution.Chevalley
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The Chevalley–Eilenberg resolution

The resolution `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ` of the trivial module, and its tensor product with a module `M`, on
which `𝔫^ℓ` acts diagonally.  An equivariant linear map from this tensor product is given by its
values on the monomials of `Λ 𝔫^ℓ`, which are arbitrary linear maps on `M`.

## Main definitions

* `FurtherTheory.EquivariantResolution.Chains`: the module `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`.
* `FurtherTheory.EquivariantResolution.ceChain`: the differential.
* `FurtherTheory.EquivariantResolution.extend`: the equivariant map with given values.

## Main results

* `FurtherTheory.EquivariantResolution.ceChain_ceChain`: the differential squares to zero.
* `FurtherTheory.EquivariantResolution.ext_of_monomial`: an equivariant map is determined by its
  values on monomials.
-/

noncomputable section

open MatrixFactorization TensorProduct

namespace FurtherTheory.EquivariantResolution

variable {n ℓ : ℕ}

theorem IsRootFamily.map {A A' : Type*} [Ring A] [Ring A'] {x : Root n ℓ → A}
    (hx : IsRootFamily x) (f : A →+* A') : IsRootFamily fun a => f (x a) := fun a b => by
  simp only [← map_mul, ← map_sub, hx a b]
  rw [map_sub]
  congr 1 <;> split_ifs <;> simp

/-! ### The resolution -/

/-- The module `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`: the coefficients of the monomials in the root vectors, each
monomial being written in decreasing order. -/
abbrev Chains (n ℓ : ℕ) : Type :=
  Finset (Root n ℓ) → Env n ℓ

/-- The monomial of a set of roots, in decreasing order. -/
def monomial (T : Finset (Root n ℓ)) : Chains n ℓ :=
  Pi.single T 1

theorem sum_smul_monomial (v : Chains n ℓ) : ∑ T, v T • monomial T = v := by
  funext T
  rw [Finset.sum_apply, Finset.sum_eq_single T (fun S _ h => by simp [monomial, h.symm])
    fun h => absurd (Finset.mem_univ T) h]
  simp [monomial]

/-- The action of a root vector on `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ` by multiplication from the left. -/
def leftRoot (a : Root n ℓ) : Module.End ℂ (Chains n ℓ) :=
  Algebra.lsmul ℂ ℂ (Chains n ℓ) (envRoot a)

@[simp] theorem leftRoot_apply (a : Root n ℓ) (v : Chains n ℓ) : leftRoot a v = envRoot a • v :=
  rfl

theorem isRootFamily_leftRoot : IsRootFamily (leftRoot (n := n) (ℓ := ℓ)) :=
  isRootFamily_envRoot.map (Algebra.lsmul ℂ ℂ (Chains n ℓ)).toRingHom

/-- The universal form: its value on a monomial is the monomial. -/
def universalForm (n ℓ : ℕ) : Finset (Root n ℓ) → Unit → Chains n ℓ :=
  fun T _ => monomial T

/-- The differential of the resolution `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`, linear over `U(𝔫^ℓ)`. -/
def ceChain : Chains n ℓ →ₗ[Env n ℓ] Chains n ℓ :=
  ∑ T, (LinearMap.proj T : Chains n ℓ →ₗ[Env n ℓ] Env n ℓ).smulRight
    (-(-1 : ℂ) ^ T.card • ceForm leftRoot (universalForm n ℓ) T ())

theorem ceChain_monomial (T : Finset (Root n ℓ)) : ceChain (monomial T) =
    -(-1 : ℂ) ^ T.card • ceForm leftRoot (universalForm n ℓ) T () := by
  rw [ceChain, LinearMap.sum_apply, Finset.sum_eq_single T (fun S _ h => by simp [monomial, h])
    fun h => absurd (Finset.mem_univ T) h]
  simp [monomial]

/-- The differential of forms commutes with `U(𝔫^ℓ)`-linear maps. -/
theorem ceForm_leftRoot_map (L : Chains n ℓ →ₗ[Env n ℓ] Chains n ℓ)
    (m : Finset (Root n ℓ) → Unit → Chains n ℓ) :
    ceForm leftRoot (fun S z => L (m S z)) = fun S z => L (ceForm leftRoot m S z) :=
  ceForm_map (L.restrictScalars ℂ) (fun a v => L.map_smul (envRoot a) v) m

/-- The differential squares to zero. -/
theorem ceChain_ceChain (v : Chains n ℓ) : ceChain (ceChain v) = 0 := by
  suffices h : ∀ T, ceChain (ceChain (monomial T)) = (0 : Chains n ℓ) by
    rw [← sum_smul_monomial v]
    simp [h]
  intro T
  have e : (fun S z => ceChain (universalForm n ℓ S z)) =
      -Forms.totalSign LinearMap.id (ceForm leftRoot (universalForm n ℓ)) := by
    funext S z
    rw [universalForm, ceChain_monomial]
    simp [Forms.totalSign]
  have h := congrFun (congrFun (ceForm_leftRoot_map ceChain (universalForm n ℓ)) T) ()
  rw [e, totalSign_id_ceForm, neg_neg, ceForm_ceForm isRootFamily_leftRoot] at h
  rw [ceChain_monomial, LinearMap.map_smul_of_tower, ← h]
  simp

/-! ### Equivariant maps -/

variable {M Q : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup Q] [Module ℂ Q]

/-- The diagonal action of the root vectors on a tensor product. -/
def tensorRoot (x : Root n ℓ → Module.End ℂ M) (y : Root n ℓ → Module.End ℂ Q) (a : Root n ℓ) :
    Module.End ℂ (M ⊗[ℂ] Q) :=
  (x a).rTensor Q + (y a).lTensor M

@[simp] theorem tensorRoot_tmul (x : Root n ℓ → Module.End ℂ M) (y : Root n ℓ → Module.End ℂ Q)
    (a : Root n ℓ) (m : M) (q : Q) : tensorRoot x y a (m ⊗ₜ q) = x a m ⊗ₜ q + m ⊗ₜ y a q :=
  rfl

/-- The action of the root vectors on linear maps. -/
def homRoot (x : Root n ℓ → Module.End ℂ M) (y : Root n ℓ → Module.End ℂ Q) (a : Root n ℓ) :
    Module.End ℂ (M →ₗ[ℂ] Q) where
  toFun f := y a ∘ₗ f - f ∘ₗ x a
  map_add' f g := by
    rw [LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' c f := by
    rw [LinearMap.comp_smul, LinearMap.smul_comp, ← smul_sub]
    rfl

@[simp] theorem homRoot_apply (x : Root n ℓ → Module.End ℂ M) (y : Root n ℓ → Module.End ℂ Q)
    (a : Root n ℓ) (f : M →ₗ[ℂ] Q) (m : M) : homRoot x y a f m = y a (f m) - f (x a m) :=
  rfl

theorem isRootFamily_homRoot {x : Root n ℓ → Module.End ℂ M} {y : Root n ℓ → Module.End ℂ Q}
    (hx : IsRootFamily x) (hy : IsRootFamily y) : IsRootFamily (homRoot x y) := fun a b => by
  have e : ∀ c d : Root n ℓ, (if h : c.Composes d then homRoot x y (c.comp d h) else 0) =
      { toFun := fun f => (if h : c.Composes d then y (c.comp d h) else 0) ∘ₗ f -
          f ∘ₗ (if h : c.Composes d then x (c.comp d h) else 0)
        map_add' := fun f g => by
          rw [LinearMap.comp_add, LinearMap.add_comp]
          abel
        map_smul' := fun r f => by
          rw [LinearMap.comp_smul, LinearMap.smul_comp, ← smul_sub]
          rfl } := fun c d => by
    ext f m
    split_ifs <;> simp
  rw [e, e]
  ext f m
  have h₁ := LinearMap.congr_fun (hy a b) (f m)
  have h₂ := congrArg f (LinearMap.congr_fun (hx a b) m)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub] at h₁ h₂
  simp only [LinearMap.sub_apply, Module.End.mul_apply, homRoot_apply, map_sub, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.comp_apply]
  linear_combination (norm := module) h₁ - h₂

theorem isRootFamily_tensorRoot {x : Root n ℓ → Module.End ℂ M} {y : Root n ℓ → Module.End ℂ Q}
    (hx : IsRootFamily x) (hy : IsRootFamily y) : IsRootFamily (tensorRoot x y) := fun a b => by
  have e : ∀ c d : Root n ℓ, (if h : c.Composes d then tensorRoot x y (c.comp d h) else 0) =
      (if h : c.Composes d then x (c.comp d h) else 0).rTensor Q +
        (if h : c.Composes d then y (c.comp d h) else 0).lTensor M := fun c d => by
    split_ifs
    · rfl
    · simp
  rw [e, e]
  refine TensorProduct.ext' fun m q => ?_
  have h₁ := congrArg (· ⊗ₜ[ℂ] q) (LinearMap.congr_fun (hx a b) m)
  have h₂ := congrArg (m ⊗ₜ[ℂ] ·) (LinearMap.congr_fun (hy a b) q)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub] at h₁ h₂
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, tensorRoot_tmul,
    map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  linear_combination (norm := module) h₁ + h₂

/-- The equivariant map from `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ ⊗ M` with given values on the monomials. -/
def extend {x : Root n ℓ → Module.End ℂ M} {y : Root n ℓ → Module.End ℂ Q} (hx : IsRootFamily x)
    (hy : IsRootFamily y) (θ : Finset (Root n ℓ) → M →ₗ[ℂ] Q) : Chains n ℓ ⊗[ℂ] M →ₗ[ℂ] Q :=
  TensorProduct.lift (∑ T, LinearMap.applyₗ (θ T) ∘ₗ
    (liftRoots (homRoot x y) (isRootFamily_homRoot hx hy)).toLinearMap ∘ₗ LinearMap.proj T)

variable {x : Root n ℓ → Module.End ℂ M} {y : Root n ℓ → Module.End ℂ Q} (hx : IsRootFamily x)
  (hy : IsRootFamily y) (θ : Finset (Root n ℓ) → M →ₗ[ℂ] Q)

theorem extend_tmul (v : Chains n ℓ) (m : M) : extend hx hy θ (v ⊗ₜ m) =
    ∑ T, liftRoots (homRoot x y) (isRootFamily_homRoot hx hy) (v T) (θ T) m := by
  rw [extend, TensorProduct.lift.tmul, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

@[simp] theorem extend_monomial (T : Finset (Root n ℓ)) (m : M) :
    extend hx hy θ (monomial T ⊗ₜ m) = θ T m := by
  rw [extend_tmul, Finset.sum_eq_single T (fun S _ h => by simp [monomial, h])
    fun h => absurd (Finset.mem_univ T) h]
  simp [monomial]

theorem extend_tensorRoot (a : Root n ℓ) (t : Chains n ℓ ⊗[ℂ] M) :
    extend hx hy θ (tensorRoot leftRoot x a t) = y a (extend hx hy θ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp [ht, ht']
  | tmul v m =>
    rw [tensorRoot_tmul, map_add, extend_tmul, extend_tmul, extend_tmul, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [leftRoot_apply, Pi.smul_apply, smul_eq_mul, map_mul, liftRoots_envRoot,
      Module.End.mul_apply, homRoot_apply, sub_add_cancel]

/-- The monomials generate the resolution of a module under the root vectors. -/
theorem tensor_generated (x : Root n ℓ → Module.End ℂ M) (N : Submodule ℂ (Chains n ℓ ⊗[ℂ] M))
    (h₀ : ∀ T m, monomial T ⊗ₜ m ∈ N) (h : ∀ a, ∀ t ∈ N, tensorRoot leftRoot x a t ∈ N)
    (t : Chains n ℓ ⊗[ℂ] M) : t ∈ N := by
  induction t using TensorProduct.induction_on with
  | zero => exact N.zero_mem
  | add t t' ht ht' => exact N.add_mem ht ht'
  | tmul v m =>
    rw [← sum_smul_monomial v, TensorProduct.sum_tmul]
    refine N.sum_mem fun T _ => ?_
    generalize v T = u
    induction u using env_induction_left generalizing m with
    | one => rw [one_smul]; exact h₀ T m
    | add u v hu hv =>
      rw [add_smul, TensorProduct.add_tmul]
      exact N.add_mem (hu m) (hv m)
    | smul c u hu =>
      rw [smul_assoc, ← TensorProduct.smul_tmul']
      exact N.smul_mem c (hu m)
    | mul a u hu =>
      have e : ((envRoot a * u) • monomial T) ⊗ₜ[ℂ] m =
          tensorRoot leftRoot x a ((u • monomial T) ⊗ₜ m) - (u • monomial T) ⊗ₜ[ℂ] x a m := by
        rw [tensorRoot_tmul, add_sub_cancel_right, leftRoot_apply, mul_smul]
      rw [e]
      exact N.sub_mem (h a _ (hu m)) (hu (x a m))

/-- Two maps that intertwine the root vectors with the same operators agree if they agree on the
monomials. -/
theorem ext_of_monomial {y : Root n ℓ → Module.End ℂ Q} {f g : Chains n ℓ ⊗[ℂ] M →ₗ[ℂ] Q}
    (hf : ∀ a t, f (tensorRoot leftRoot x a t) = y a (f t))
    (hg : ∀ a t, g (tensorRoot leftRoot x a t) = y a (g t))
    (h : ∀ T m, f (monomial T ⊗ₜ m) = g (monomial T ⊗ₜ m)) : f = g :=
  LinearMap.ext fun t => tensor_generated x (LinearMap.eqLocus f g) h
    (fun a t (ht : f t = g t) => show f _ = g _ by rw [hf, hg, ht]) t

end FurtherTheory.EquivariantResolution
