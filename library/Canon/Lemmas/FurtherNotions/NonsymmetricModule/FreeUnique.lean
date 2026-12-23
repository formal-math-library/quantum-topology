/-
Two free modules with the same symmetric part.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.Induced

/-!
# Free modules over the crossed product are determined by their symmetric part

Let `q⁴ - 1` be no zero divisor. A module `N` over `A_q ⋊ ℤ/2` with symmetric part `M` receives
`A_q ⊗ M`, and both `q⁴ - 1` and `X - X⁻¹` move `N` into the image. If `N` is free over the Laurent
polynomials in `X`, an element which `X - X⁻¹` moves into the multiples of `q⁴ - 1` is such a
multiple itself. So two free modules with the same symmetric part are isomorphic, by exactly one
isomorphism compatible with it.

## Main results

* `FurtherNotions.NonsymmetricModule.existsUnique_linearMap_of_isFreeOverX`: the free module is the
  largest one.
* `FurtherNotions.NonsymmetricModule.existsUnique_linearEquiv_of_isFreeOverX`: it is unique.
-/

open Skein DAHA.RankOne
open scoped TensorProduct LaurentPolynomial

noncomputable section

namespace FurtherNotions.NonsymmetricModule

variable {R : Type*} [CommRing R] {q : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]
  {ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M}
  {N : Type*} [AddCommGroup N] [Module (CrossedProduct R q) N] [Module R N]
  [IsScalarTower R (CrossedProduct R q) N] {η : M →ₗ[R] N}

/-- Two linear maps out of `A_q ⊗ M` are equal if they agree on the elements `1 ⊗ m`. -/
theorem hom_ext {P : Type*} [AddCommGroup P] [Module (CrossedProduct R q) P]
    {f g : InducedModule ρ →ₗ[CrossedProduct R q] P}
    (h : ∀ m, f (toInducedModule ρ m) = g (toInducedModule ρ m)) : f = g := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := (inducedRelations ρ).mkQ_surjective z
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul b m => rw [← smul_toInducedModule, map_smul, map_smul, h]

/-- A constant Laurent polynomial in `X` acts as the scalar. -/
theorem evalX_C_smul (r : R) (x : N) : evalX q (LaurentPolynomial.C r) • x = r • x := by
  rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, algebraMap_smul]

/-- A module free over the Laurent polynomials in `X` has no torsion by a constant that is no zero
divisor. -/
theorem eq_zero_of_smul_of_isFreeOverX (hN : IsFreeOverX q N) {r : R} (hr : r ∈ nonZeroDivisors R)
    {x : N} (hx : r • x = 0) : x = 0 := by
  let _ : Module R[T;T⁻¹] N := Module.compHom N (evalX q).toRingHom
  have : Module.Free R[T;T⁻¹] N := hN
  obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := R[T;T⁻¹]) (M := N)
  have hC : (LaurentPolynomial.C r : R[T;T⁻¹]) • x = 0 := (evalX_C_smul r x).trans hx
  refine b.repr.injective (Finsupp.ext fun i => ?_)
  have h1 : LaurentPolynomial.C r * b.repr x i = 0 := by
    rw [← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul, hC, map_zero, Finsupp.zero_apply]
  rw [map_zero, Finsupp.zero_apply]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  have h2 := congrArg (fun f : R[T;T⁻¹] => f.coeff k) h1
  simp only [← LaurentPolynomial.single_eq_C] at h2
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff k (fun _ _ => by omega)] at h2
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hr).1 h2

/-- In a module free over the Laurent polynomials in `X` an element that `X - X⁻¹` moves into the
multiples of a constant is such a multiple. -/
theorem exists_smul_eq_of_isFreeOverX (hN : IsFreeOverX q N) {r : R} {x y : N}
    (h : (X q - Xinv q) • x = r • y) : ∃ w : N, r • w = x := by
  let _ : Module R[T;T⁻¹] N := Module.compHom N (evalX q).toRingHom
  have : Module.Free R[T;T⁻¹] N := hN
  obtain ⟨w, hw⟩ := exists_C_smul_eq_of_sub_smul (R := R) (ρ := r) (v := x) (v' := y) (by
    show evalX q _ • x = evalX q _ • y
    rw [evalX_C_smul, ← h, map_sub, evalX_T, evalX_T]
    rfl)
  exact ⟨w, (evalX_C_smul r w).symm.trans hw⟩

variable [Algebra ℚ R]

/-- `X - X⁻¹` moves a module into the image of `A_q ⊗ M`, for its symmetric part `M`. -/
theorem sub_smul_mem_range (hη : IsNonsymmetricModule ρ η)
    {φ : InducedModule ρ →ₗ[CrossedProduct R q] N} (hφ : ∀ m, φ (toInducedModule ρ m) = η m)
    (y : N) : (X q - Xinv q) • y ∈ LinearMap.range φ := by
  have hr : ∀ x : N, symmetrizer q • x = x → x ∈ LinearMap.range φ := fun x hx => by
    obtain ⟨m, rfl⟩ := (hη.2.1 x).2 hx
    exact ⟨_, hφ m⟩
  have h1 : (X q - Xinv q) • y = (X q - Xinv q) • symmetrizer q • y +
      (X q - Xinv q) • (y - symmetrizer q • y) := by rw [← smul_add, add_sub_cancel]
  have h2 : s q • symmetrizer q • y = symmetrizer q • y := by
    rw [smul_smul, symmetrizer, mul_smul_comm, mul_add, mul_one, s_mul_s, add_comm]
  have h3 : symmetrizer q • y + symmetrizer q • y = y + s q • y := by
    rw [symmetrizer, smul_assoc, ← add_smul, ← map_add, add_smul, one_smul]
    norm_num
  have hs : s q • (y - symmetrizer q • y) = -(y - symmetrizer q • y) := by
    rw [smul_sub, h2, neg_sub, sub_eq_sub_iff_add_eq_add, h3, add_comm]
  rw [h1]
  refine add_mem (Submodule.smul_mem _ _ (hr _ ((symmetrizer_smul_eq_self_iff _).2 h2))) (hr _ ?_)
  rw [symmetrizer_smul_eq_self_iff, smul_smul, mul_sub, X, Xinv, s_mul_ofTorus, s_mul_ofTorus,
    ← sub_mul, mul_smul, hs, smul_neg, ← neg_smul, neg_sub, QuantumTorus.sigma_e,
    QuantumTorus.sigma_e]
  simp

/-- Where `q⁴ - 1` is no zero divisor, every module with symmetric part `M` maps to one that is free
over the Laurent polynomials in `X`, by exactly one map compatible with `M`. -/
theorem existsUnique_linearMap_of_isFreeOverX (hq : (q : R) ^ 4 - 1 ∈ nonZeroDivisors R)
    (hη : IsNonsymmetricModule ρ η) {N' : Type*} [AddCommGroup N'] [Module (CrossedProduct R q) N']
    [Module R N'] [IsScalarTower R (CrossedProduct R q) N'] {η' : M →ₗ[R] N'}
    (hη' : IsNonsymmetricModule ρ η') (hN' : IsFreeOverX q N') :
    ∃! e : N →ₗ[CrossedProduct R q] N', ∀ m, e (η m) = η' m := by
  obtain ⟨φ, hφ, hk, hc⟩ := exists_inducedModule_comparison ρ hη
  obtain ⟨φ', hφ', -, -⟩ := exists_inducedModule_comparison ρ hη'
  let c : R := (q : R) ^ 4 - 1
  have hc0 : ∀ {x : N'}, c • x = 0 → x = 0 := eq_zero_of_smul_of_isFreeOverX hN' hq
  have h0 : ∀ z, φ z = 0 → φ' z = 0 := fun z h =>
    hc0 (by rw [← LinearMap.map_smul_of_tower, hk z h, map_zero])
  have key : ∀ y, ∃ y', ∀ z, φ z = c • y → φ' z = c • y' := fun y => by
    obtain ⟨z, hz⟩ := hc y
    obtain ⟨w, hw⟩ := sub_smul_mem_range hη hφ y
    have h1 := h0 ((X q - Xinv q) • z - c • w) (by
      rw [map_sub, map_smul, hz, LinearMap.map_smul_of_tower, hw, smul_comm, sub_self])
    rw [map_sub, map_smul, LinearMap.map_smul_of_tower, sub_eq_zero] at h1
    obtain ⟨y', hy'⟩ := exists_smul_eq_of_isFreeOverX hN' h1
    refine ⟨y', fun z' hz' => ?_⟩
    rw [hy', ← sub_eq_zero, ← map_sub]
    exact h0 _ (by rw [map_sub, hz', hz, sub_self])
  choose e he using key
  have huniq : ∀ {y y'}, (∃ z, φ z = c • y ∧ φ' z = c • y') → e y = y' := fun {y y'} ⟨z, h, h'⟩ =>
    sub_eq_zero.1 (hc0 (by rw [smul_sub, ← he y z h, h', sub_self]))
  refine ⟨{ toFun := e, map_add' := fun x y => ?_, map_smul' := fun a x => ?_ }, fun m => ?_,
    fun f hf => LinearMap.ext fun y => ?_⟩
  · obtain ⟨z, hz⟩ := hc x
    obtain ⟨w, hw⟩ := hc y
    exact huniq ⟨z + w, by rw [map_add, hz, hw, smul_add], by
      rw [map_add, he x z hz, he y w hw, smul_add]⟩
  · obtain ⟨z, hz⟩ := hc x
    exact huniq ⟨a • z, by rw [map_smul, hz, smul_comm], by
      rw [map_smul, he x z hz, smul_comm, RingHom.id_apply]⟩
  · exact huniq ⟨c • toInducedModule ρ m, by rw [LinearMap.map_smul_of_tower, hφ],
      by rw [LinearMap.map_smul_of_tower, hφ']⟩
  · obtain ⟨z, hz⟩ := hc y
    have h1 : f.comp φ = φ' := hom_ext fun m => by rw [LinearMap.comp_apply, hφ, hf, hφ']
    refine (huniq ⟨z, hz, ?_⟩).symm
    rw [← h1, LinearMap.comp_apply, hz, LinearMap.map_smul_of_tower]

/-- **Uniqueness.** Where `q⁴ - 1` is no zero divisor, two modules that are free over the Laurent
polynomials in `X` and have the symmetric part `M` are isomorphic by exactly one isomorphism
compatible with `M`. -/
theorem existsUnique_linearEquiv_of_isFreeOverX (hq : (q : R) ^ 4 - 1 ∈ nonZeroDivisors R)
    (hη : IsNonsymmetricModule ρ η) (hN : IsFreeOverX q N) {N' : Type*} [AddCommGroup N']
    [Module (CrossedProduct R q) N'] [Module R N'] [IsScalarTower R (CrossedProduct R q) N']
    {η' : M →ₗ[R] N'} (hη' : IsNonsymmetricModule ρ η') (hN' : IsFreeOverX q N') :
    ∃! e : N ≃ₗ[CrossedProduct R q] N', ∀ m, e (η m) = η' m := by
  obtain ⟨f, hf, huf⟩ := existsUnique_linearMap_of_isFreeOverX hq hη hη' hN'
  obtain ⟨g, hg, -⟩ := existsUnique_linearMap_of_isFreeOverX hq hη' hη hN
  refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_, hf, fun e he => LinearEquiv.toLinearMap_injective
    (huf _ he)⟩
  · exact (existsUnique_linearMap_of_isFreeOverX hq hη' hη' hN').unique
      (fun m => by rw [LinearMap.comp_apply, hg, hf]) fun _ => rfl
  · exact (existsUnique_linearMap_of_isFreeOverX hq hη hη hN).unique
      (fun m => by rw [LinearMap.comp_apply, hf, hg]) fun _ => rfl

end FurtherNotions.NonsymmetricModule

end
