import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lie.Casimir
import Canon.Lemmas.Lie.Sl3Chevalley

/-!
# The six roots of `sl₃`

For the Chevalley generators of `Canon.Lemmas.Lie.Sl3Chevalley` over the rationals: linear forms
on the Cartan subalgebra are determined by the values at the two coroots, the roots take the six
pairs of values of `±α₀`, `±α₁`, `±(α₀ + α₁)` there, and the elementary matrices span the root
spaces.  The trace form on the Cartan subalgebra has the Cartan matrix as its values at the
coroots and the Casimir tensor `(2 h₀⊗h₀ + h₀⊗h₁ + h₁⊗h₀ + 2 h₁⊗h₁) / 3`.
-/

namespace LieAlgebra.Sl3Chevalley

open SpecialLinear LieModule Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A linear form on the Cartan subalgebra is determined by its values at the coroots. -/
theorem dual_ext {φ ψ : Dual ℚ cartan} (h0 : φ (basis.h' 0) = ψ (basis.h' 0))
    (h1 : φ (basis.h' 1) = ψ (basis.h' 1)) : φ = ψ :=
  basis.corootBasis.ext fun k => by
    rw [basis.corootBasis_apply]
    fin_cases k
    · exact h0
    · exact h1

/-- The values of the simple roots at the coroots. -/
theorem baseSupp_values :
    basis.baseSupp 0 (basis.h' 0) = 2 ∧ basis.baseSupp 0 (basis.h' 1) = -1 ∧
      basis.baseSupp 1 (basis.h' 0) = -1 ∧ basis.baseSupp 1 (basis.h' 1) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [basis.baseSupp_apply_h'] <;> norm_num [basis]

/-- The entries of the coroots. -/
theorem h'_apply (k : Fin 2) (i j : Fin 3) :
    (basis.h' k : sl (Fin 3) ℚ).1 i j =
      (if i = j then (if i = k.castSucc then 1 else if i = k.succ then -1 else 0) else 0) := by
  change (h k).1 i j = _
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [h]

/-- In a root space the nonzero entries stand at the places whose difference of diagonal
coordinates is the linear form. -/
theorem apply_eq_of_mem_rootSpace {φ : Dual ℚ cartan} {z : sl (Fin 3) ℚ}
    (hz : z ∈ rootSpace cartan φ) {i j : Fin 3} (hij : z.1 i j ≠ 0) (k : Fin 2) :
    φ (basis.h' k) = (basis.h' k : sl (Fin 3) ℚ).1 i i - (basis.h' k : sl (Fin 3) ℚ).1 j j := by
  obtain ⟨n, hn⟩ := (mem_genWeightSpace _ _ _).1 hz (basis.h' k)
  have hpow : ∀ (m : ℕ) (w : sl (Fin 3) ℚ),
      (((toEnd ℚ cartan (sl (Fin 3) ℚ) (basis.h' k) - φ (basis.h' k) •
        (1 : Module.End ℚ (sl (Fin 3) ℚ))) ^ m) w).1 i j =
      ((basis.h' k : sl (Fin 3) ℚ).1 i i - (basis.h' k : sl (Fin 3) ℚ).1 j j -
        φ (basis.h' k)) ^ m * w.1 i j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro w
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, LinearMap.sub_apply,
        LinearMap.smul_apply, Module.End.one_apply, toEnd_apply_apply,
        LieSubalgebra.coe_bracket_of_module]
      change _ * ((((basis.h' k : sl (Fin 3) ℚ).1 * w.1 - w.1 * (basis.h' k : sl (Fin 3) ℚ).1)
        i j) - φ (basis.h' k) * w.1 i j) = _
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_single i (fun l _ hl => by
          rw [apply_eq_zero_of_mem_cartan (basis.h' k).2 i l (Ne.symm hl), zero_mul]) (by simp),
        Finset.sum_eq_single j (fun l _ hl => by
          rw [apply_eq_zero_of_mem_cartan (basis.h' k).2 l j hl, mul_zero]) (by simp)]
      ring
  have h := hpow n z
  rw [hn] at h
  have h' := (mul_eq_zero.1 h.symm).resolve_right hij
  exact (sub_eq_zero.1 (eq_zero_of_pow_eq_zero h')).symm

/-- A root is the difference of two different diagonal coordinates. -/
theorem exists_entry (β : cartan.root) :
    ∃ i j : Fin 3, i ≠ j ∧ ∀ k : Fin 2,
      β.1 (basis.h' k) = (basis.h' k : sl (Fin 3) ℚ).1 i i - (basis.h' k : sl (Fin 3) ℚ).1 j j := by
  obtain ⟨z, hz, hz0⟩ := β.1.exists_ne_zero
  obtain ⟨i, j, hij⟩ : ∃ i j, z.1 i j ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hz0 (Subtype.ext (Matrix.ext fun a b => hcon a b))
  have key : ∀ k : Fin 2,
      β.1 (basis.h' k) = (basis.h' k : sl (Fin 3) ℚ).1 i i - (basis.h' k : sl (Fin 3) ℚ).1 j j :=
    apply_eq_of_mem_rootSpace (φ := (β.1 : Dual ℚ cartan)) hz hij
  refine ⟨i, j, fun e => (LieSubalgebra.isNonZero_coe_root β) ?_, key⟩
  have h0 := key 0
  have h1 := key 1
  subst e
  rw [sub_self] at h0 h1
  have hφ : (β.1 : Dual ℚ cartan) = 0 := dual_ext (by simpa using h0) (by simpa using h1)
  funext x
  exact LinearMap.congr_fun hφ x

/-- The six possible pairs of values of a root at the two coroots. -/
theorem root_values (β : cartan.root) :
    let p := (β.1 (basis.h' 0), β.1 (basis.h' 1))
    p = (2, -1) ∨ p = (-1, 2) ∨ p = (1, 1) ∨ p = (-2, 1) ∨ p = (1, -2) ∨ p = (-1, -1) := by
  obtain ⟨i, j, hij, h⟩ := exists_entry β
  intro p
  have hv : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide
  rcases hv i with rfl | rfl | rfl <;> rcases hv j with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | norm_num [p, h, h'_apply, Fin.ext_iff]

/-- An elementary matrix off the diagonal lies in the root space of every linear form with the
corresponding values at the coroots. -/
theorem single_mem_rootSpace (i j : Fin 3) (hij : i ≠ j) (φ : Dual ℚ cartan)
    (hφ : ∀ k : Fin 2,
      φ (basis.h' k) = (basis.h' k : sl (Fin 3) ℚ).1 i i - (basis.h' k : sl (Fin 3) ℚ).1 j j) :
    single i j hij (1 : ℚ) ∈ rootSpace cartan φ := by
  have key : ∀ x : cartan,
      ⁅(x : sl (Fin 3) ℚ), single i j hij (1 : ℚ)⁆ = φ x • single i j hij (1 : ℚ) := by
    intro x
    have hx : φ x = (x : sl (Fin 3) ℚ).1 i i - (x : sl (Fin 3) ℚ).1 j j := by
      let ψ : Dual ℚ cartan :=
        (Matrix.entryLinearMap ℚ ℚ i i - Matrix.entryLinearMap ℚ ℚ j j) ∘ₗ
          (sl (Fin 3) ℚ).incl.toLinearMap ∘ₗ cartan.incl.toLinearMap
      have : φ = ψ := dual_ext (hφ 0) (hφ 1)
      rw [this]
      rfl
    apply Subtype.ext
    rw [sl_bracket, SetLike.val_smul]
    ext a b
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, val_single,
      Finset.sum_eq_single a (fun l _ hl => by
        rw [apply_eq_zero_of_mem_cartan x.2 a l (Ne.symm hl), zero_mul]) (by simp),
      Finset.sum_eq_single b (fun l _ hl => by
        rw [apply_eq_zero_of_mem_cartan x.2 l b hl, mul_zero]) (by simp), hx]
    simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hab
    · obtain ⟨rfl, rfl⟩ := hab
      ring
    · ring
  refine (mem_genWeightSpace _ _ _).2 fun x => ⟨1, ?_⟩
  simp [key x]

/-- The trace form `(x, y) ↦ tr (x y)` of `sl₃`. -/
def traceForm : LinearMap.BilinForm ℚ (sl (Fin 3) ℚ) :=
  ((LinearMap.mul ℚ (Matrix (Fin 3) (Fin 3) ℚ)).compr₂
    (Matrix.traceLinearMap (Fin 3) ℚ ℚ)).compl₁₂
    (sl (Fin 3) ℚ).toSubmodule.subtype (sl (Fin 3) ℚ).toSubmodule.subtype

/-- The trace form of `sl₃` in matrices. -/
theorem traceForm_apply (x y : sl (Fin 3) ℚ) : traceForm x y = Matrix.trace (x.1 * y.1) := rfl

/-- The trace form of `sl₃` is symmetric. -/
theorem isSymm_traceForm : traceForm.IsSymm :=
  ⟨fun x y => Matrix.trace_mul_comm x.1 y.1⟩

/-- The trace form of `sl₃` is invariant. -/
theorem lieInvariant_traceForm : traceForm.lieInvariant (sl (Fin 3) ℚ) := by
  intro x y z
  change Matrix.trace ((x.1 * y.1 - y.1 * x.1) * z.1) =
    -Matrix.trace (y.1 * (x.1 * z.1 - z.1 * x.1))
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, neg_sub, Matrix.mul_assoc x.1,
    Matrix.trace_mul_comm x.1, Matrix.mul_assoc y.1 z.1, Matrix.mul_assoc y.1 x.1]

/-- The trace form pairs opposite elementary matrices to one. -/
theorem traceForm_f_e (k : Fin 2) : traceForm (basis.f k) (basis.e k) = 1 := by
  fin_cases k <;>
    simp [traceForm_apply, basis, e, f, Matrix.trace]

/-- The trace form on the coroots. -/
theorem traceForm_h' (i j : Fin 2) :
    traceForm (basis.h' i : sl (Fin 3) ℚ) (basis.h' j : sl (Fin 3) ℚ) = (basis.A i j : ℚ) := by
  change traceForm (basis.h i) (basis.h' j : sl (Fin 3) ℚ) = _
  rw [basis.apply_h_of_lieInvariant lieInvariant_traceForm i, traceForm_f_e, mul_one,
    basis.baseSupp_apply_h']

/-- The trace form identifies the Cartan subalgebra with its dual. -/
theorem bijective_restrict_traceForm :
    Function.Bijective (traceForm.compl₁₂ (cartan.incl : cartan →ₗ[ℚ] sl (Fin 3) ℚ)
      (cartan.incl : cartan →ₗ[ℚ] sl (Fin 3) ℚ)) :=
  basis.bijective_compl₁₂_incl_of_apply_eq basis.h' fun j x =>
    basis.apply_eq_baseSupp_of_forall_apply_h (B := traceForm) (basis.h' j : sl (Fin 3) ℚ) j
      (fun k => traceForm_h' j k) x

open TensorProduct in
/-- Contracting the Casimir tensor of the Cartan subalgebra by `tr (· z)` returns `z`. -/
theorem casimirTensor_restrict_contract (z : cartan) :
    TensorProduct.lid ℚ cartan (((traceForm.flip (z : sl (Fin 3) ℚ)).comp
      (cartan.incl : cartan →ₗ[ℚ] sl (Fin 3) ℚ)).rTensor cartan
      (casimirTensor (traceForm.compl₁₂ (cartan.incl : cartan →ₗ[ℚ] sl (Fin 3) ℚ)
        (cartan.incl : cartan →ₗ[ℚ] sl (Fin 3) ℚ)))) = z := by
  have key : ∀ c : Dual ℚ cartan ⊗[ℚ] cartan,
      TensorProduct.lid ℚ cartan (((traceForm.flip (z : sl (Fin 3) ℚ)).comp
        (cartan.incl : cartan →ₗ[ℚ] sl (Fin 3) ℚ)).rTensor cartan
        (LinearMap.rTensor cartan
          (LinearEquiv.ofBijective _ bijective_restrict_traceForm).symm.toLinearMap c)) =
      dualTensorHom ℚ cartan cartan c z := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul φ y =>
      have h := LinearMap.congr_fun
        ((LinearEquiv.ofBijective _ bijective_restrict_traceForm).apply_symm_apply φ) z
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.coe_comp,
        Function.comp_apply, LinearEquiv.coe_coe]
      rw [dualTensorHom_apply, ← h]
      rfl
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  rw [casimirTensor, dif_pos bijective_restrict_traceForm, key]
  exact congrArg (fun F : cartan →ₗ[ℚ] cartan => F z)
    ((dualTensorHomEquiv ℚ cartan cartan).apply_symm_apply LinearMap.id)

open TensorProduct in
/-- The Casimir tensor of the trace form on the Cartan subalgebra. -/
theorem casimirTensor_restrict_traceForm :
    casimirTensor (traceForm.compl₁₂ (cartan.incl : cartan →ₗ[ℚ] sl (Fin 3) ℚ)
      (cartan.incl : cartan →ₗ[ℚ] sl (Fin 3) ℚ)) =
      (3⁻¹ : ℚ) • ((2 : ℚ) • (basis.h' 0 ⊗ₜ[ℚ] basis.h' 0) + basis.h' 0 ⊗ₜ[ℚ] basis.h' 1 +
        basis.h' 1 ⊗ₜ[ℚ] basis.h' 0 + (2 : ℚ) • (basis.h' 1 ⊗ₜ[ℚ] basis.h' 1)) := by
  let F : cartan ⊗[ℚ] cartan →ₗ[ℚ] (cartan →ₗ[ℚ] cartan) :=
    dualTensorHom ℚ cartan cartan ∘ₗ LinearMap.rTensor cartan
      (traceForm.compl₁₂ (cartan.incl : cartan →ₗ[ℚ] sl (Fin 3) ℚ)
        (cartan.incl : cartan →ₗ[ℚ] sl (Fin 3) ℚ))
  have hF : Function.Injective F :=
    (dualTensorHomEquiv ℚ cartan cartan).injective.comp
      (LinearEquiv.rTensor cartan
        (LinearEquiv.ofBijective _ bijective_restrict_traceForm)).injective
  refine hF (basis.corootBasis.ext fun k => ?_)
  rw [basis.corootBasis_apply]
  have hc : ∀ t z, F t z = TensorProduct.lid ℚ cartan
      (((traceForm.flip (z : sl (Fin 3) ℚ)).comp
        (cartan.incl : cartan →ₗ[ℚ] sl (Fin 3) ℚ)).rTensor cartan t) := by
    intro t z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [F]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  rw [hc, hc, casimirTensor_restrict_contract]
  simp only [map_smul, map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    LinearMap.coe_comp, Function.comp_apply]
  change _ = (3⁻¹ : ℚ) •
    ((2 : ℚ) • traceForm (basis.h' 0 : sl (Fin 3) ℚ) (basis.h' k : sl (Fin 3) ℚ) • basis.h' 0 +
    traceForm (basis.h' 0 : sl (Fin 3) ℚ) (basis.h' k : sl (Fin 3) ℚ) • basis.h' 1 +
    traceForm (basis.h' 1 : sl (Fin 3) ℚ) (basis.h' k : sl (Fin 3) ℚ) • basis.h' 0 +
    (2 : ℚ) • traceForm (basis.h' 1 : sl (Fin 3) ℚ) (basis.h' k : sl (Fin 3) ℚ) • basis.h' 1)
  simp only [traceForm_h']
  fin_cases k <;> norm_num [basis] <;> module

end LieAlgebra.Sl3Chevalley
