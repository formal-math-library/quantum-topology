/-
Weight spaces of modules of the enveloping algebra of a semisimple Lie algebra.
-/
import Canon.Lie.FormalCharacter
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# Weight spaces for a Cartan subalgebra

Let `g` be a semisimple Lie algebra with a Cartan subalgebra `h` and `M` a module of `U(g)`.
The weight spaces of `M` in the sense of `formalCharacter.weightSpace` are independent, and a
root vector moves the weight by the root.

## Main statements

* `formalCharacter.iSupIndep_weightSpace`: the weight spaces are independent.
* `formalCharacter.mem_of_weightSpace_ne_bot`: if the weight spaces of a set of forms span `M`,
  every weight of `M` is in the set.
* `formalCharacter.pow_ι_smul_mem_weightSpace`: root vectors shift the weights.
* `formalCharacter_eq_of_linearEquiv`: isomorphic modules have the same formal character.
* `coeff_formalCharacter`: the coefficient of `e^ν` is the dimension of the weight space.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {M : Type*} [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

namespace formalCharacter

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] in
/-- A vector has the weight `ν` when every `h` in the Cartan subalgebra multiplies it by
`ν h`. -/
theorem mem_weightSpace_iff {ν : Dual K H} {v : M} :
    v ∈ weightSpace H M ν ↔ ∀ h : H, ι K (h : L) • v = ν h • v := by
  simp [weightSpace, Submodule.mem_iInf]

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Module K M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] in
/-- The commutation of two elements of `g` acting on a vector. -/
theorem ι_smul_ι_smul (x y : L) (v : M) :
    ι K x • ι K y • v = ι K y • ι K x • v + ι K ⁅x, y⁆ • v := by
  rw [← mul_smul, ← mul_smul, ← add_smul, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  congr 1
  abel

/-- A root vector moves a weight by the root. -/
theorem ι_smul_mem_weightSpace {α : H.root} {x : L} (hx : x ∈ rootSpace H (α.1 : H → K))
    {ν : Dual K H} {v : M} (hv : v ∈ weightSpace H M ν) :
    ι K x • v ∈ weightSpace H M (ν + (rootSystem H).root α) := by
  rw [mem_weightSpace_iff] at hv ⊢
  intro h
  rw [ι_smul_ι_smul, hv h, smul_comm, LinearMap.add_apply, rootSystem_root_apply,
    Weight.toLinear_apply, add_smul]
  congr 1
  rw [show ⁅(h : L), x⁆ = α.1 h • x from lie_eq_smul_of_mem_rootSpace hx h, map_smul, smul_assoc]

/-- The `n`-th power of a root vector moves a weight by `n` times the root. -/
theorem pow_ι_smul_mem_weightSpace {α : H.root} {x : L} (hx : x ∈ rootSpace H (α.1 : H → K))
    {ν : Dual K H} {v : M} (hv : v ∈ weightSpace H M ν) (n : ℕ) :
    (ι K x) ^ n • v ∈ weightSpace H M (ν + n • (rootSystem H).root α) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', mul_smul, succ_nsmul, ← add_assoc]
    exact ι_smul_mem_weightSpace hx ih

variable (H M) in
omit [CharZero K] [IsTriangularizable K H L] in
/-- The weight spaces are independent. -/
theorem iSupIndep_weightSpace : iSupIndep (weightSpace H M) := by
  set f : H → Module.End K M := fun h => Algebra.lsmul K K M (ι K (h : L))
  have hcomm : ∀ i j : H, Commute (f i) (f j) := fun i j => by
    refine LinearMap.ext fun v => ?_
    have hij : ⁅(i : L), (j : L)⁆ = 0 := by
      have h := trivial_lie_zero H H i j
      exact congrArg Subtype.val h
    simp only [f, Module.End.mul_apply, Algebra.lsmul_coe]
    rw [ι_smul_ι_smul, hij, map_zero, zero_smul, add_zero]
  refine ((Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f fun i j φ =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ).comp
      (f := fun ν : Dual K H => (ν : H → K)) DFunLike.coe_injective).mono fun ν => ?_
  exact iInf_mono fun h => (f h).eigenspace_le_maxGenEigenspace

omit [CharZero K] [IsTriangularizable K H L] in
/-- If the weight spaces of a set of linear forms span the module, every weight of the module
lies in the set. -/
theorem mem_of_weightSpace_ne_bot {S : Set (Dual K H)}
    (hS : (⨆ ν ∈ S, weightSpace H M ν) = ⊤) {ν : Dual K H} (hν : weightSpace H M ν ≠ ⊥) :
    ν ∈ S := by
  by_contra h
  refine hν (disjoint_self.1 (((iSupIndep_weightSpace H M) ν).mono_right ?_))
  refine le_trans (le_top.trans hS.ge) ?_
  exact iSup₂_le fun ν' hν' => le_iSup₂_of_le ν' (fun e => h (e ▸ hν')) le_rfl

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] in
/-- An isomorphism of modules maps weight spaces onto weight spaces. -/
theorem finrank_weightSpace_congr {M' : Type*} [AddCommGroup M'] [Module K M']
    [Module (UniversalEnvelopingAlgebra K L) M']
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M']
    (e : M ≃ₗ[UniversalEnvelopingAlgebra K L] M') (ν : Dual K H) :
    finrank K (weightSpace H M ν) = finrank K (weightSpace H M' ν) := by
  refine LinearEquiv.finrank_eq ((e.restrictScalars K).ofSubmodules _ _ (Submodule.ext fun v => ?_))
  refine ⟨?_, fun hv => ⟨e.symm v, ?_, e.apply_symm_apply v⟩⟩
  · rintro ⟨w, hw, rfl⟩
    refine mem_weightSpace_iff.2 fun h => ?_
    change _ • e w = _ • e w
    rw [← map_smul, mem_weightSpace_iff.1 hw h]
    exact (e.restrictScalars K).map_smul _ w
  · refine mem_weightSpace_iff.2 fun h => e.injective ?_
    rw [map_smul, LinearEquiv.apply_symm_apply, mem_weightSpace_iff.1 hv h]
    refine (((e.restrictScalars K).map_smul _ (e.symm v)).trans ?_).symm
    exact congrArg (_ • ·) (e.apply_symm_apply v)

end formalCharacter

open formalCharacter

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] in
/-- Isomorphic modules have the same formal character. -/
theorem formalCharacter_eq_of_linearEquiv {M' : Type*} [AddCommGroup M'] [Module K M']
    [Module (UniversalEnvelopingAlgebra K L) M']
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M']
    (e : M ≃ₗ[UniversalEnvelopingAlgebra K L] M') :
    formalCharacter H M = formalCharacter H M' :=
  finsum_congr fun ν => by rw [finrank_weightSpace_congr e ν]

omit [CharZero K] [IsTriangularizable K H L] in
/-- A finite-dimensional module has finitely many weights. -/
theorem finite_setOf_weightSpace_ne_bot [FiniteDimensional K M] :
    {ν : Dual K H | weightSpace H M ν ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace H M)

omit [CharZero K] [IsTriangularizable K H L] in
/-- The coefficient of `e^ν` in the formal character of a finite-dimensional module is the
dimension of the weight space of `ν`. -/
theorem coeff_formalCharacter [FiniteDimensional K M] (ν : Dual K H) :
    (formalCharacter H M).coeff ν = finrank K (weightSpace H M ν) := by
  classical
  have hs : (Function.support fun ν : Dual K H => AddMonoidAlgebra.single ν
      (finrank K (weightSpace H M ν) : ℤ)) ⊆
      ((finite_setOf_weightSpace_ne_bot (H := H) (M := M)).toFinset : Set (Dual K H)) := by
    intro ν hν
    simp only [Set.Finite.coe_toFinset]
    intro hbot
    exact hν (by simp [hbot])
  rw [formalCharacter, finsum_eq_sum_of_support_subset _ hs, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Set.Finite.mem_toFinset] at h
    rw [show weightSpace H M ν = ⊥ from not_not.1 h, finrank_bot, Nat.cast_zero]

end LieAlgebra.IsKilling

end
