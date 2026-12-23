import Canon.Lemmas.FurtherTheory.EquivariantResolution.Extension
import Canon.MatrixFactorization.Equivariant.Field

/-!
# Forms with values in linear maps, and maps of resolutions

A linear map from `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ ⊗ M` has a form of values on the monomials.  A form with values in
linear maps `M → M'` gives an equivariant map of resolutions.  Composition with this map, and with
the differential, becomes the product of forms and their differential.

## Main definitions

* `FurtherTheory.EquivariantResolution.valueForm`: the form of values on the monomials.
* `FurtherTheory.EquivariantResolution.formMap`: the map of resolutions of a form.
-/

noncomputable section

open MatrixFactorization TensorProduct

namespace FurtherTheory.EquivariantResolution

variable {n ℓ : ℕ} {M M' Q : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup Q] [Module ℂ Q]

/-- The sign of the degree on `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`. -/
def degreeSign : Chains n ℓ →ₗ[ℂ] Chains n ℓ :=
  LinearMap.pi fun T => (-1 : ℂ) ^ T.card • LinearMap.proj T

theorem degreeSign_smul_monomial (u : Env n ℓ) (T : Finset (Root n ℓ)) :
    degreeSign (u • monomial T) = (-1 : ℂ) ^ T.card • u • monomial T := by
  funext S
  by_cases h : S = T
  · subst h; simp [degreeSign]
  · simp [degreeSign, monomial, h]

/-- The sign of the total degree on the resolution of a module with a parity. -/
def totalParity (n ℓ : ℕ) (σ : M →ₗ[ℂ] M) : Chains n ℓ ⊗[ℂ] M →ₗ[ℂ] Chains n ℓ ⊗[ℂ] M :=
  TensorProduct.map degreeSign σ

theorem totalParity_monomial (σ : M →ₗ[ℂ] M) (T : Finset (Root n ℓ)) (m : M) :
    totalParity n ℓ σ (monomial T ⊗ₜ m) = (-1 : ℂ) ^ T.card • monomial T ⊗ₜ σ m := by
  have h := degreeSign_smul_monomial (1 : Env n ℓ) T
  rw [one_smul] at h
  rw [totalParity, TensorProduct.map_tmul, h, TensorProduct.smul_tmul']

/-- The values of a linear map on the monomials, with the sign of a map of parity `q`. -/
def valueForm (q : ℕ) (f : Chains n ℓ ⊗[ℂ] M →ₗ[ℂ] Q) : Finset (Root n ℓ) → Unit → (M →ₗ[ℂ] Q) :=
  fun T _ => (-1 : ℂ) ^ (q * T.card) • f ∘ₗ TensorProduct.mk ℂ (Chains n ℓ) M (monomial T)

/-- The composite of forms with values in linear maps. -/
def compForm (σ' : M' →ₗ[ℂ] M') (τ : Q →ₗ[ℂ] Q) (θ : Finset (Root n ℓ) → Unit → (M' →ₗ[ℂ] Q))
    (f : Finset (Root n ℓ) → Unit → (M →ₗ[ℂ] M')) : Finset (Root n ℓ) → Unit → (M →ₗ[ℂ] Q) :=
  Forms.mul (LinearMap.llcomp ℂ M M' Q) (conjParity σ' τ) θ f

/-- The map of resolutions given by a form of parity `p` with values in linear maps. -/
def formMap {x : Root n ℓ → Module.End ℂ M} {x' : Root n ℓ → Module.End ℂ M'} (hx : IsRootFamily x)
    (hx' : IsRootFamily x') (σ' : M' →ₗ[ℂ] M') (p : ℕ)
    (f : Finset (Root n ℓ) → Unit → (M →ₗ[ℂ] M')) :
    Chains n ℓ ⊗[ℂ] M →ₗ[ℂ] Chains n ℓ ⊗[ℂ] M' :=
  extend hx (isRootFamily_tensorRoot isRootFamily_leftRoot hx') fun T =>
    (-1 : ℂ) ^ (p * T.card) •
      compForm σ' (totalParity n ℓ σ') (valueForm 0 LinearMap.id) f T ()

theorem conjParity_pow_comp {Q' : Type*} [AddCommGroup Q'] [Module ℂ Q'] {σ : M →ₗ[ℂ] M}
    {τ : Q →ₗ[ℂ] Q} {τ' : Q' →ₗ[ℂ] Q'} {q : ℕ} {f : Q →ₗ[ℂ] Q'}
    (hf : ∀ t, τ' (f t) = (-1 : ℂ) ^ q • f (τ t)) (j : ℕ) (g : M →ₗ[ℂ] Q) :
    (conjParity σ τ' ^ j) (f ∘ₗ g) = (-1 : ℂ) ^ (q * j) • f ∘ₗ (conjParity σ τ ^ j) g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    ext m
    simp [hf, smul_smul, mul_add, pow_add, mul_comm]

/-- The values of a map of resolutions on monomials. -/
theorem formMap_monomial {x : Root n ℓ → Module.End ℂ M} {x' : Root n ℓ → Module.End ℂ M'}
    (hx : IsRootFamily x) (hx' : IsRootFamily x') {σ' : M' →ₗ[ℂ] M'} (hσ' : ∀ m, σ' (σ' m) = m)
    (p : ℕ) (f : Finset (Root n ℓ) → Unit → (M →ₗ[ℂ] M')) (T : Finset (Root n ℓ)) (m : M) :
    formMap hx hx' σ' p f (monomial T ⊗ₜ m) = ∑ U ∈ T.powerset,
      ((-1 : ℂ) ^ (p * T.card) * Forms.shuffle U (T \ U) * ((-1 : ℂ) ^ U.card) ^ (T \ U).card) •
        monomial U ⊗ₜ f (T \ U) () m := by
  have h : ∀ (U : Finset (Root n ℓ)) (k : ℕ), (conjParity σ' (totalParity n ℓ σ') ^ k)
      (TensorProduct.mk ℂ (Chains n ℓ) M' (monomial U)) =
      ((-1 : ℂ) ^ U.card) ^ k • TensorProduct.mk ℂ (Chains n ℓ) M' (monomial U) := fun U k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul]
      ext m
      simp [totalParity_monomial, hσ', pow_succ, smul_smul]
  simp only [formMap, extend_monomial, compForm, Forms.mul, valueForm, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.llcomp_apply, zero_mul, pow_zero, one_smul, LinearMap.id_comp, h,
    Finset.smul_sum, smul_smul, TensorProduct.mk_apply]

/-- Composition with a map of resolutions is the product with its form. -/
theorem valueForm_comp_formMap {x : Root n ℓ → Module.End ℂ M} {x' : Root n ℓ → Module.End ℂ M'}
    (hx : IsRootFamily x) (hx' : IsRootFamily x') {σ' : M' →ₗ[ℂ] M'} {τ : Q →ₗ[ℂ] Q} {q : ℕ}
    {g : Chains n ℓ ⊗[ℂ] M' →ₗ[ℂ] Q}
    (hg : ∀ t, τ (g t) = (-1 : ℂ) ^ q • g (totalParity n ℓ σ' t)) (p : ℕ)
    (f : Finset (Root n ℓ) → Unit → (M →ₗ[ℂ] M')) :
    valueForm (q + p) (g ∘ₗ formMap hx hx' σ' p f) = compForm σ' τ (valueForm q g) f := by
  funext T z
  ext m
  have e : ∀ U ⊆ T, q * U.card + q * (T \ U).card = q * T.card := fun U hU => by
    rw [← mul_add, add_comm, Finset.card_sdiff_add_card_eq_card hU]
  simp only [valueForm, compForm, Forms.mul, formMap, LinearMap.smul_apply, LinearMap.comp_apply,
    TensorProduct.mk_apply, extend_monomial, LinearMap.sum_apply, map_smul, map_sum, smul_smul,
    LinearMap.llcomp_apply]
  have hs : (-1 : ℂ) ^ ((q + p) * T.card) * (-1 : ℂ) ^ (p * T.card) = (-1) ^ (q * T.card) := by
    rw [add_mul, pow_add, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  rw [hs, Finset.smul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [conjParity_pow_comp hg, LinearMap.smul_apply, LinearMap.comp_apply, smul_smul, smul_smul,
    ← e U (Finset.mem_powerset.1 hU), pow_add, LinearMap.id_comp, zero_mul, pow_zero]
  congr 1
  ring

theorem ceForm_sign (x : Root n ℓ → M →ₗ[ℂ] M) (q : ℕ) (m : Finset (Root n ℓ) → Unit → M) :
    ceForm x (fun T z => (-1 : ℂ) ^ (q * T.card) • m T z) =
      fun T z => ((-1 : ℂ) ^ q * (-1 : ℂ) ^ (q * T.card)) • ceForm x m T z := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : (fun (T : Finset (Root n ℓ)) (z : Unit) => (-1 : ℂ) ^ ((q + 1) * T.card) • m T z) =
        Forms.totalSign LinearMap.id fun T z => (-1 : ℂ) ^ (q * T.card) • m T z := by
      funext T z
      rw [Forms.totalSign, LinearMap.id_apply, smul_smul, add_mul, one_mul, pow_add, mul_comm]
    rw [e, ← neg_neg (ceForm x _), ← totalSign_id_ceForm, ih]
    funext T z
    rw [Pi.neg_apply, Pi.neg_apply, Forms.totalSign, LinearMap.id_apply, smul_smul, ← neg_smul]
    congr 1
    ring

/-- The differential of `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ` on the resolution of a module. -/
def ceTensor (n ℓ : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M] :
    Chains n ℓ ⊗[ℂ] M →ₗ[ℂ] Chains n ℓ ⊗[ℂ] M :=
  (ceChain.restrictScalars ℂ).rTensor M

theorem ceTensor_ceTensor (t : Chains n ℓ ⊗[ℂ] M) : ceTensor n ℓ M (ceTensor n ℓ M t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', add_zero]
  | tmul v m =>
    show ceChain (ceChain v) ⊗ₜ[ℂ] m = 0
    rw [ceChain_ceChain, TensorProduct.zero_tmul]

/-- Composition with the differential is the differential of the form of values. -/
theorem valueForm_comp_ceTensor {x : Root n ℓ → Module.End ℂ M} {y : Root n ℓ → Module.End ℂ Q}
    {g : Chains n ℓ ⊗[ℂ] M →ₗ[ℂ] Q} (hg : ∀ a t, g (tensorRoot leftRoot x a t) = y a (g t))
    (q : ℕ) : valueForm (q + 1) (g ∘ₗ ceTensor n ℓ M) =
      (-(-1 : ℂ) ^ q) • ceForm (homRoot x y) (valueForm q g) := by
  let L : Chains n ℓ →ₗ[ℂ] M →ₗ[ℂ] Q := (TensorProduct.mk ℂ (Chains n ℓ) M).compr₂ g
  have hL : ceForm (homRoot x y) (fun T z => L (universalForm n ℓ T z)) =
      fun T z => L (ceForm leftRoot (universalForm n ℓ) T z) :=
    ceForm_map L (fun a v => LinearMap.ext fun m => by
      have h := hg a (v ⊗ₜ m)
      rw [tensorRoot_tmul, map_add] at h
      exact eq_sub_of_add_eq h) _
  have e : valueForm q g =
      fun T z => (-1 : ℂ) ^ (q * T.card) • L (universalForm n ℓ T z) := rfl
  rw [e, ceForm_sign, hL]
  funext T z
  ext m
  have hc : (ceTensor n ℓ M) (monomial T ⊗ₜ m) = ceChain (monomial T) ⊗ₜ m := rfl
  simp only [valueForm, LinearMap.smul_apply, LinearMap.comp_apply, TensorProduct.mk_apply, hc,
    ceChain_monomial, ← TensorProduct.smul_tmul', map_smul, smul_smul, Pi.smul_apply]
  show _ = _ • g (ceForm leftRoot (universalForm n ℓ) T () ⊗ₜ m)
  have h₁ : (-1 : ℂ) ^ T.card * (-1 : ℂ) ^ T.card = 1 := by simp [← mul_pow]
  have h₂ : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by simp [← mul_pow]
  congr 1
  rw [add_mul, one_mul, pow_add]
  linear_combination (-1 : ℂ) ^ (q * T.card) * (h₂ - h₁)

/-! ### Formal rules -/

section Rules

variable {N : Type*} [AddCommGroup N] [Module ℂ N] {σ : M →ₗ[ℂ] M} {σ' : M' →ₗ[ℂ] M'}
  {τ : Q →ₗ[ℂ] Q}

theorem compForm_assoc (hσ' : ∀ m, σ' (σ' m) = m)
    (θ : Finset (Root n ℓ) → Unit → (M' →ₗ[ℂ] Q)) (g : Finset (Root n ℓ) → Unit → (M →ₗ[ℂ] M'))
    (f : Finset (Root n ℓ) → Unit → (N →ₗ[ℂ] M)) :
    compForm σ τ (compForm σ' τ θ g) f = compForm σ' τ θ (compForm σ σ' g f) :=
  Forms.mul_assoc' _ _ _ _ _ _ _ (fun _ _ _ => rfl)
    (fun a b => LinearMap.ext fun w => by simp [hσ']) _ _ _

/-- The differential is a derivation of the composition of forms. -/
theorem ceForm_compForm {x : Root n ℓ → Module.End ℂ M} {x' : Root n ℓ → Module.End ℂ M'}
    {y : Root n ℓ → Module.End ℂ Q} (hσ' : ∀ m, σ' (σ' m) = m) (hτ : ∀ t, τ (τ t) = t)
    (hσx : ∀ a m, σ' (x' a m) = x' a (σ' m)) (hτy : ∀ a t, τ (y a t) = y a (τ t))
    (θ : Finset (Root n ℓ) → Unit → (M' →ₗ[ℂ] Q)) (f : Finset (Root n ℓ) → Unit → (M →ₗ[ℂ] M')) :
    ceForm (homRoot x y) (compForm σ' τ θ f) =
      compForm σ' τ (ceForm (homRoot x' y) θ) f +
        compForm σ' τ (Forms.totalSign (conjParity σ' τ) θ) (ceForm (homRoot x x') f) :=
  ceForm_mul _ (fun a g f => by ext m; simp) (fun g => by ext m; simp [hσ', hτ])
    (fun a g => by ext m; simp [hσx, hτy]) θ f

end Rules

end FurtherTheory.EquivariantResolution
