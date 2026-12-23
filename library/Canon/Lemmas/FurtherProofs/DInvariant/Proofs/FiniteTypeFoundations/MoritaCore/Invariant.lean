import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.ThirdOrder

/-!
# Invariant forms on the triple tensors

`ω³` pairs triple tensors with `ω` in each factor.  On the alternated tensors the combination
`(2g - 2) ω³ - 3 ω(C ·, C ·)` with the contraction `C` is invariant and vanishes against
`Ω ∧ ℤ^(2g)`, so it descends to the closed surface of genus `g`.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.contractFirst_alternate`: `C (Alt t)
  = -6 k + 6 (e - α • e)` on the tensor `t` of `α`.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.tripleForm_act`: `ω³` is invariant.
  -/

open Matrix

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

variable {g n m : ℕ}

/-- An entry of a transformed tensor. -/
theorem act_apply (M : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ) (T : Tens g)
    (r p q : Fin n ⊕ Fin n) :
    act M T r p q = ∑ c, ∑ a, ∑ b, M r c * M p a * M q b * T c a b := by
  change (∑ c, M r c • (M * T c * Mᵀ)) p q = _
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The action of a product. -/
theorem act_act (M : Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) ℤ)
    (N : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ) (T : Tens g) :
    act M (act N T) = act (M * N) T := by
  funext r
  change ∑ c, M r c • (M * (∑ d, N c d • (N * T d * Nᵀ)) * Mᵀ) =
    ∑ d, (M * N) r d • (M * N * T d * (M * N)ᵀ)
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum,
    smul_smul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => by rw [Matrix.mul_apply, Finset.sum_smul]

/-- The cyclic sum of a tensor. -/
def alternate : Tens g →ₗ[ℤ] Tens g where
  toFun T r := fun p q => T r p q + T p q r + T q r p
  map_add' T T' := by
    funext r
    ext p q
    change T r p q + T' r p q + (T p q r + T' p q r) + (T q r p + T' q r p) =
      T r p q + T p q r + T q r p + (T' r p q + T' p q r + T' q r p)
    abel
  map_smul' c T := by
    funext r
    ext p q
    change c * T r p q + c * T p q r + c * T q r p = c * (T r p q + T p q r + T q r p)
    ring

/-- An entry of the cyclic sum. -/
theorem alternate_apply (T : Tens g) (r p q : Fin g ⊕ Fin g) :
    alternate T r p q = T r p q + T p q r + T q r p := rfl

/-- The cyclic sum commutes with the action. -/
theorem alternate_act (M : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ) (T : Tens g) :
    alternate (act M T) = act M (alternate T) := by
  funext r p q
  simp only [alternate_apply, act_apply, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm_cycle (f := fun c a b => M p c * M q a * M r b * T c a b),
    Finset.sum_comm_cycle (f := fun c a b => M q c * M r a * M p b * T c a b)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_comm_cycle]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

/-- The coordinatewise pairing of two tensors. -/
def tensDot : Tens g →ₗ[ℤ] Tens g →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun T T' => ∑ r, ((T r)ᵀ * T' r).trace)
    (fun T T' X => by
      simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add, Finset.sum_add_distrib])
    (fun c T X => by
      simp only [Pi.smul_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
        Finset.smul_sum])
    (fun T X X' => by simp [Matrix.mul_add, Matrix.trace_add, Finset.sum_add_distrib])
    (fun c T X => by
      simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul, Finset.smul_sum])

/-- The action has the transposed action as adjoint. -/
theorem tensDot_act (M : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ) (T : Tens g) (X : Tens n) :
    tensDot (act M T) X = tensDot T (act Mᵀ X) := by
  simp only [tensDot, LinearMap.mk₂_apply, act, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, Matrix.transpose_apply,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  congr 1
  rw [Matrix.trace_mul_comm (T c)ᵀ]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm M]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (T c)ᵀ]
  simp only [Matrix.mul_assoc]

/-- A map that preserves the form, as an identity of matrices. -/
theorem transpose_mul_omegaMatrix_mul {M : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ}
    (hM : ∀ u v, omega (M *ᵥ u) (M *ᵥ v) = omega u v) :
    Mᵀ * omegaMatrix n * M = omegaMatrix g := by
  ext a b
  have h := hM (Pi.single a 1) (Pi.single b 1)
  simp only [omega_eq_dotProduct, Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_mulVec,
    ← Matrix.mul_assoc] at h
  rw [← dotProduct_mulVec, Matrix.mulVec_single_one, single_one_dotProduct,
    ← dotProduct_mulVec, Matrix.mulVec_single_one, single_one_dotProduct] at h
  exact h

/-- The form `ω³`. -/
def tripleForm : Tens g →ₗ[ℤ] Tens g →ₗ[ℤ] ℤ := tensDot.compl₂ (act (omegaMatrix g))

/-- **`ω³` is invariant.** -/
theorem tripleForm_act {M : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ}
    (hM : ∀ u v, omega (M *ᵥ u) (M *ᵥ v) = omega u v) (T T' : Tens g) :
    tripleForm (act M T) (act M T') = tripleForm T T' := by
  simp only [tripleForm, LinearMap.compl₂_apply, tensDot_act, act_act, ← Matrix.mul_assoc,
    transpose_mul_omegaMatrix_mul hM]

/-- The contraction of a transformed tensor. -/
theorem contractFirst_act {M : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ}
    (hM : ∀ u v, omega (M *ᵥ u) (M *ᵥ v) = omega u v) (T : Tens g) :
    contractFirst (act M T) = M *ᵥ contractFirst T := by
  funext r
  simp only [contractFirst, act, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    contractForm_congr hM, smul_eq_mul, Matrix.mulVec, dotProduct]

/-- The contraction as a linear map. -/
def contraction : Tens g →ₗ[ℤ] Vec g where
  toFun := contractFirst
  map_add' T T' := by funext r; simp [contractFirst]
  map_smul' c T := by funext r; exact map_smul contractForm c (T r)

/-- The second order function has antisymmetric values. -/
theorem secondFun_transpose (x : FreeGroup (Fin g ⊕ Fin g)) :
    (secondFun x)ᵀ = -secondFun x := by
  simp [← thirdLift_second]

/-- The tensor of an automorphism is antisymmetric in its first two factors. -/
theorem tensor_swap (α : Aut g) (r p q : Fin g ⊕ Fin g) :
    tensor α r q p = -tensor α r p q := by
  have h : ∀ x, (displacement α x)ᵀ = -displacement α x := fun x => by
    simp [displacement, Matrix.transpose_mul, secondFun_transpose, Matrix.mul_assoc, sub_eq_add_neg,
      add_comm]
  rcases r with i | i
  · exact congrFun (congrFun (h (FreeGroup.of (.inr i))) p) q
  · simpa [tensor] using congrArg Neg.neg (congrFun (congrFun (h (FreeGroup.of (.inl i))) p) q)

/-- **The contraction of the alternated tensor of an automorphism.** -/
theorem contractFirst_alternate (α : wordStabilizer g) :
    contractFirst (alternate (tensor (α : Aut g))) = (-6 : ℤ) • crossed (α : Aut g) +
      (6 : ℤ) • (generatorSum g - classMatrix (α : Aut g) *ᵥ generatorSum g) := by
  have h : contractFirst (alternate (tensor (α : Aut g))) =
      contractFirst (tensor (α : Aut g)) + (2 : ℤ) • contractSecond (tensor (α : Aut g)) := by
    funext r
    simp only [contractFirst, contractSecond, contractForm, LinearMap.coe_mk, AddHom.coe_mk,
      alternate_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      two_mul, ← add_assoc]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [tensor_swap (α : Aut g) p r q]
    rcases q with i | i <;> rcases p with j | j <;>
      simp [omegaMatrix, Matrix.J, Matrix.one_apply, eq_comm]
  rw [h, contractFirst_tensor, contractSecond_tensor]
  module

/-- The form that descends to the closed surface of genus `g`. -/
def genusForm : Tens g →ₗ[ℤ] Tens g →ₗ[ℤ] ℤ :=
  (2 * (g : ℤ) - 2) • tripleForm.compl₁₂ alternate alternate -
    (3 : ℤ) • omega.compl₁₂ (contraction ∘ₗ alternate) (contraction ∘ₗ alternate)

/-- The value of the form. -/
theorem genusForm_apply (T T' : Tens g) : genusForm T T' =
    (2 * (g : ℤ) - 2) * tripleForm (alternate T) (alternate T') -
      3 * omega (contractFirst (alternate T)) (contractFirst (alternate T')) := rfl

/-- The form of genus `n` on tensors pushed from genus `g`. -/
theorem genusForm_act {M : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ}
    (hM : ∀ u v, omega (M *ᵥ u) (M *ᵥ v) = omega u v) (T T' : Tens g) :
    genusForm (act M T) (act M T') =
      (2 * (n : ℤ) - 2) * tripleForm (alternate T) (alternate T') -
        3 * omega (contractFirst (alternate T)) (contractFirst (alternate T')) := by
  rw [genusForm_apply, alternate_act, alternate_act, tripleForm_act hM, contractFirst_act hM,
    contractFirst_act hM, hM]

/-- The cocycle of a crossed homomorphism and an invariant form. -/
theorem crossed_pairing_cocycle {G N A : Type*} [Group G] [AddCommGroup N] [AddCommGroup A]
    (ρ : G →* Module.End ℤ N) (B : N →ₗ[ℤ] N →ₗ[ℤ] A) (hB : ∀ x u v, B (ρ x u) (ρ x v) = B u v)
    (k : G → N) (hk : ∀ x y, k (x * y) = k x + ρ x (k y)) (x y z : G) :
    B (k y⁻¹) (k z) + B (k x⁻¹) (k (y * z)) =
      B (k (x * y)⁻¹) (k z) + B (k x⁻¹) (k y) := by
  have h3 : B (ρ y⁻¹ (k x⁻¹)) (k z) = B (k x⁻¹) (ρ y (k z)) := by
    have h := hB y⁻¹ (k x⁻¹) (ρ y (k z))
    rwa [← Module.End.mul_apply (ρ y⁻¹), ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] at h
  rw [_root_.mul_inv_rev, hk, hk, map_add, map_add, LinearMap.add_apply, h3]
  abel

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
