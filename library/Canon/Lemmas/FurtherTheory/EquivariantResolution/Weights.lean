import Canon.Lemmas.FurtherTheory.EquivariantResolution.Contraction
import Canon.MatrixFactorization.Equivariant.Weight

/-!
# The torus action on the Chevalley–Eilenberg resolution

The torus scales the root vectors, and with them `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`.  The generators of the exterior
algebra have also the weight of `t`, as their duals in the definition of equivariant factorizations.

## Main definitions

* `FurtherTheory.EquivariantResolution.chainWeight`: the action of `G × T^ℓ × T_sc`.
-/

noncomputable section

open MatrixFactorization

namespace FurtherTheory.EquivariantResolution

variable {n ℓ : ℕ} {G : Type} (s : StrongGroup G n ℓ)

/-- The character of the torus on a root vector. -/
def rootChar (a : Root n ℓ) : ℂ :=
  (s.2.1 a.copy a.row * (s.2.1 a.copy a.col)⁻¹ : ℂˣ)

theorem rootChar_comp (a b : Root n ℓ) (h : a.Composes b) :
    rootChar s (a.comp b h) = rootChar s a * rootChar s b := by
  rw [rootChar, rootChar, rootChar, ← Units.val_mul, ← h.1, ← h.2]
  congr 1
  group

theorem isRootFamily_rootChar :
    IsRootFamily fun a : Root n ℓ => rootChar s a • envRoot a := fun a b => by
  have h := congrArg ((rootChar s a * rootChar s b) • ·) (isRootFamily_envRoot a b)
  have e : ∀ c d : Root n ℓ, (if h : c.Composes d then
      rootChar s (c.comp d h) • envRoot (c.comp d h) else 0) =
      (rootChar s c * rootChar s d) • if h : c.Composes d then envRoot (c.comp d h) else 0 :=
    fun c d => by
      split_ifs with h
      · rw [rootChar_comp]
      · rw [smul_zero]
  rw [e, e, mul_comm (rootChar s b), ← smul_sub, ← h]
  simp only [smul_mul_smul_comm, smul_sub, mul_comm (rootChar s b)]

/-- The action of the torus on the enveloping algebra. -/
def envWeight : Env n ℓ →ₐ[ℂ] Env n ℓ :=
  liftRoots _ (isRootFamily_rootChar s)

@[simp] theorem envWeight_envRoot (a : Root n ℓ) :
    envWeight s (envRoot a) = rootChar s a • envRoot a :=
  liftRoots_envRoot _ a


theorem envWeight_coneMatrix (u : Env n ℓ) (k : Fin ℓ) (i j : Fin n) :
    coneMatrix n ℓ (envWeight s u) k i j =
      ((s.2.1 k i * (s.2.1 k j)⁻¹ : ℂˣ) : ℂ) • envWeight s (coneMatrix n ℓ u k i j) := by
  induction u using env_induction_right generalizing i j with
  | one =>
    by_cases h : i = j
    · subst h; simp [coneMatrix_one]
    · simp [coneMatrix_one, h]
  | add u v hu hv =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, Matrix.add_apply, Matrix.add_apply,
      hu, hv, map_add, smul_add]
  | smul c u hu =>
    rw [map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, Matrix.smul_apply,
      Matrix.smul_apply, hu, map_smul, smul_comm]
  | mul a u hu =>
    rw [map_mul, envWeight_envRoot, mul_smul_comm, map_smul, Pi.smul_apply, Matrix.smul_apply,
      coneMatrix_mul_apply, coneMatrix_mul_apply, map_sub, map_add, map_mul, envWeight_envRoot]
    have e₁ : a.copy = k ∧ a.col = j → rootChar s a * ((s.2.1 k i * (s.2.1 k a.row)⁻¹ : ℂˣ) : ℂ) =
        ((s.2.1 k i * (s.2.1 k j)⁻¹ : ℂˣ) : ℂ) := by
      rintro ⟨rfl, rfl⟩
      rw [rootChar, ← Units.val_mul]
      congr 1
      rw [mul_comm (s.2.1 a.copy i), mul_comm (s.2.1 a.copy i), mul_comm (s.2.1 a.copy a.row)]
      group
    have e₂ : a.copy = k ∧ a.row = i → rootChar s a * ((s.2.1 k a.col * (s.2.1 k j)⁻¹ : ℂˣ) : ℂ) =
        ((s.2.1 k i * (s.2.1 k j)⁻¹ : ℂˣ) : ℂ) := by
      rintro ⟨rfl, rfl⟩
      rw [rootChar, ← Units.val_mul]
      congr 1
      group
    simp only [smul_sub, smul_add, hu, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    · congr 1
      · rw [mul_comm]
      · split_ifs with h
        · rw [smul_smul, e₁ h]
        · simp
    · split_ifs with h
      · rw [smul_smul, e₂ h]
      · simp

variable [Group G]

/-- The action of `G × T^ℓ × T_sc` on `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`. -/
def chainWeight : Module.End ℂ (Chains n ℓ) where
  toFun v T := (monomialWeight G T s : ℂ)⁻¹ • envWeight s (v T)
  map_add' v w := funext fun T => by simp
  map_smul' c v := funext fun T => by simp [smul_comm c]

theorem chainWeight_apply (v : Chains n ℓ) (T : Finset (Root n ℓ)) :
    chainWeight s v T = (monomialWeight G T s : ℂ)⁻¹ • envWeight s (v T) :=
  rfl

theorem monomialWeight_insert {a : Root n ℓ} {T : Finset (Root n ℓ)} (h : a ∉ T) :
    (monomialWeight G (insert a T) s : ℂ) = rootWeight G a s * monomialWeight G T s := by
  simp only [monomialWeight, MonoidHom.finsetProd_apply]
  rw [Finset.prod_insert h, Units.val_mul]

theorem chainWeight_extChain (a : Root n ℓ) (v : Chains n ℓ) :
    chainWeight s (extChain a v) = (rootWeight G a s : ℂ)⁻¹ • extChain a (chainWeight s v) := by
  funext T
  show (monomialWeight G T s : ℂ)⁻¹ • envWeight s (Forms.ext a (fun T (_ : Unit) => v T) T ()) =
    (rootWeight G a s : ℂ)⁻¹ • Forms.ext a (fun T (_ : Unit) => chainWeight s v T) T ()
  rw [Forms.ext_apply, Forms.ext_apply]
  split_ifs with h
  · have e := monomialWeight_insert s (Finset.notMem_erase a T)
    rw [Finset.insert_erase h] at e
    rw [e, map_smul, chainWeight_apply, mul_inv, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  · simp

theorem chainWeight_intChain (a : Root n ℓ) (v : Chains n ℓ) :
    chainWeight s (intChain a v) = (rootWeight G a s : ℂ) • intChain a (chainWeight s v) := by
  funext T
  show (monomialWeight G T s : ℂ)⁻¹ • envWeight s (Forms.int a (fun T (_ : Unit) => v T) T ()) =
    (rootWeight G a s : ℂ) • Forms.int a (fun T (_ : Unit) => chainWeight s v T) T ()
  rw [Forms.int, Forms.int]
  split_ifs with h
  · simp
  · rw [map_smul, chainWeight_apply, monomialWeight_insert s h, mul_inv, smul_smul, smul_smul,
      smul_smul]
    congr 1
    field_simp

theorem chainWeight_rightRoot (a : Root n ℓ) (v : Chains n ℓ) :
    chainWeight s (rightRoot a v) = rootChar s a • rightRoot a (chainWeight s v) := by
  funext T
  simp [chainWeight_apply, smul_comm (rootChar s a)]

theorem coeffMap_coneCoeff_chainWeight (a : Root n ℓ) (v : Chains n ℓ) :
    coeffMap (coneCoeff a) (chainWeight s v) =
      rootChar s a • chainWeight s (coeffMap (coneCoeff a) v) := by
  funext T
  have h := envWeight_coneMatrix s (v T) a.copy a.row a.col
  rw [LinearMap.compLeft_apply, Function.comp_apply, chainWeight_apply, map_smul]
  exact (congrArg _ h).trans (smul_comm _ _ _)

theorem chainWeight_degreeSign (v : Chains n ℓ) :
    chainWeight s (degreeSign v) = degreeSign (chainWeight s v) := by
  funext T
  simp [chainWeight_apply, degreeSign, smul_comm ((-1 : ℂ) ^ T.card)]

theorem boundary_chainWeight (v : Chains n ℓ) :
    boundary n ℓ (chainWeight s v) = (s.2.2.2 : ℂ) • chainWeight s (boundary n ℓ v) := by
  have hμ : (s.2.2.2 : ℂ) ≠ 0 := Units.ne_zero _
  simp only [boundary, LinearMap.sum_apply, LinearMap.sub_apply, Module.End.mul_apply, map_sum,
    map_sub, chainWeight_extChain, chainWeight_intChain, chainWeight_rightRoot, map_smul, smul_smul,
    Finset.smul_sum, smul_sub]
  refine Finset.sum_congr rfl fun a _ => congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · have h : (rootWeight G a s : ℂ) * rootChar s a = (s.2.2.2 : ℂ)⁻¹ := rootWeight_mul_root a s
    rw [h, mul_inv_cancel₀ hμ, one_smul]
  · have h := rootWeight_bracket (G := G) a j j.2.1 j.2.2 s
    rw [← mul_assoc, mul_comm] at h
    rw [mul_comm (rootWeight G (⟨a.copy, j, a.col, j.2.2⟩ : Root n ℓ) s : ℂ), h,
      mul_inv_cancel₀ hμ, one_smul]

theorem coneChain_chainWeight (v : Chains n ℓ) :
    coneChain n ℓ (chainWeight s v) = (s.2.2.2 : ℂ)⁻¹ • chainWeight s (coneChain n ℓ v) := by
  simp only [coneChain, LinearMap.sum_apply, Module.End.mul_apply, map_sum,
    coeffMap_coneCoeff_chainWeight, chainWeight_extChain, map_smul, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (rootWeight G a s : ℂ) * rootChar s a = (s.2.2.2 : ℂ)⁻¹ := rootWeight_mul_root a s
  rw [← h, mul_right_comm, mul_inv_cancel₀ (Units.ne_zero _), one_mul]

/-- The differential of the resolution has the weight of `t`. -/
theorem ceChain_chainWeight (v : Chains n ℓ) :
    ceChain (chainWeight s v) = (s.2.2.2 : ℂ) • chainWeight s (ceChain v) := by
  rw [ceChain_eq, ceChain_eq, ← chainWeight_degreeSign, boundary_chainWeight, map_neg, smul_neg]

end FurtherTheory.EquivariantResolution
