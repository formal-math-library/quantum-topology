/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Parabolic

/-!
# The Casimir operator of a module

The Casimir element of a semisimple Lie algebra acts on every module by an operator that commutes
with the Lie algebra and with the maps of modules; on a vector of weight `μ` killed by the positive
root vectors it is the scalar `casimirValue b μ`.

## Main definitions

* `casimirEnd H A`: the Casimir operator of the module `A`.

## Main results

* `casimirEnd_lie`: it commutes with the Lie algebra.
* `map_casimirEnd`: it commutes with the maps of modules.
* `casimirEnd_of_primitive`: its value on primitive vectors.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling UniversalEnvelopingAlgebra

namespace FurtherTheory.GinzburgKazhdan.Generation

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

variable (H) in
/-- A family of root vectors. -/
def rootVector (α : H.root) : L := (exists_rootVectors (H := H)).choose α

variable (H) in
/-- The dual family of root vectors, of the opposite roots. -/
def dualRootVector (α : H.root) : L := (exists_rootVectors (H := H)).choose_spec.choose α

theorem rootVector_mem (α : H.root) : rootVector H α ∈ rootSpace H (α.1 : H → K) :=
  ((exists_rootVectors (H := H)).choose_spec.choose_spec α).1

theorem dualRootVector_mem (α : H.root) :
    dualRootVector H α ∈ rootSpace H (((rootSystem H).reflectionPerm α α).1 : H → K) :=
  ((exists_rootVectors (H := H)).choose_spec.choose_spec α).2.1

theorem killingForm_rootVector (α : H.root) :
    killingForm K L (rootVector H α) (dualRootVector H α) = 1 :=
  ((exists_rootVectors (H := H)).choose_spec.choose_spec α).2.2

variable (H) in
/-- A basis of the Cartan subalgebra together with the root vectors. -/
def casimirFamily : Fin (finrank K H) ⊕ H.root → L :=
  Sum.elim (fun k => (finBasis K H k : L)) (rootVector H)

variable (H) in
/-- The dual family for the Killing form. -/
def dualCasimirFamily : Fin (finrank K H) ⊕ H.root → L :=
  Sum.elim (fun k => ((cartanEquivDual H).symm ((finBasis K H).coord k) : L)) (dualRootVector H)

omit [CharZero K] [IsTriangularizable K H L] in
theorem killingForm_coe_coe (x y : H) : killingForm K L (x : L) y = cartanEquivDual H x y := rfl

omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
theorem coe_mem_rootSpace_zero (y : H) : (y : L) ∈ rootSpace H (0 : H → K) := by
  rw [← LieSubmodule.mem_toSubmodule, rootSpace_zero_eq]
  exact y.2

omit [CharZero K] [IsKilling K L] in
theorem killingForm_rootSpace_coe (α : H.root) {x : L} (hx : x ∈ rootSpace H (α.1 : H → K))
    (y : H) : killingForm K L x y = 0 := by
  refine killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H hx
    (coe_mem_rootSpace_zero y) ?_
  rw [add_zero]
  exact fun h => (Finset.mem_filter.1 α.2).2 h

theorem sum_killingForm_smul_casimirFamily (y : L) :
    ∑ i, killingForm K L y (dualCasimirFamily H i) • casimirFamily H i = y := by
  let Φ : L →ₗ[K] L :=
    ∑ i, ((killingForm K L).flip (dualCasimirFamily H i)).smulRight (casimirFamily H i)
  suffices h : ⊤ ≤ LinearMap.eqLocus Φ LinearMap.id by
    simpa [Φ, LinearMap.sum_apply] using h (Submodule.mem_top (x := y))
  intro y _
  have hy : y ∈ ⨆ χ : LieModule.Weight K H L, genWeightSpace L (χ : H → K) := by
    rw [iSup_genWeightSpace_eq_top']
    trivial
  refine LieSubmodule.iSup_induction (motive := fun z => z ∈ LinearMap.eqLocus Φ LinearMap.id) _
    hy (fun χ y hy => ?_) (Submodule.zero_mem _) fun _ _ => Submodule.add_mem _
  show Φ y = y
  rw [show Φ y = ∑ i, killingForm K L y (dualCasimirFamily H i) • casimirFamily H i from
    LinearMap.sum_apply ..]
  simp only [Fintype.sum_sum_type, casimirFamily, dualCasimirFamily, Sum.elim_inl, Sum.elim_inr]
  by_cases hχ : χ.IsZero
  · obtain ⟨y, rfl⟩ : ∃ y' : H, (y' : L) = y := by
      have h0 : y ∈ rootSpace H (0 : H → K) := by rwa [hχ.eq] at hy
      rw [← LieSubmodule.mem_toSubmodule, rootSpace_zero_eq] at h0
      exact ⟨⟨y, h0⟩, rfl⟩
    have hf : ∀ α : H.root, killingForm K L (y : L) (dualRootVector H α) = 0 := fun α => by
      rw [traceForm_comm]
      exact killingForm_rootSpace_coe _ (dualRootVector_mem α) y
    simp only [hf, zero_smul, Finset.sum_const_zero, add_zero, killingForm_coe_coe]
    have hc : ∀ k, cartanEquivDual H y ((cartanEquivDual H).symm ((finBasis K H).coord k)) =
        (finBasis K H).repr y k := fun k => by
      rw [← killingForm_coe_coe, traceForm_comm, killingForm_coe_coe,
        LinearEquiv.apply_symm_apply, Basis.coord_apply]
    simp only [hc]
    have h := congrArg (H.toSubmodule.subtype) ((finBasis K H).sum_repr y)
    simp only [map_sum, map_smul] at h
    exact h
  · let β : H.root := ⟨χ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hχ⟩⟩
    have hy' : y ∈ rootSpace H (β.1 : H → K) := hy
    simp only [killingForm_rootSpace_coe β hy', zero_smul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single β]
    · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
        (⟨rootVector H β, rootVector_mem β⟩ : rootSpace H (β.1 : H → K))
        (fun h => by
          have h0 := killingForm_rootVector β
          rw [show rootVector H β = 0 from congrArg Subtype.val h] at h0
          simp at h0)).1 (finrank_rootSpace_eq_one β.1 (Finset.mem_filter.1 β.2).2) ⟨y, hy'⟩
      have hc' : c • rootVector H β = y := congrArg Subtype.val hc
      rw [← hc', map_smul, LinearMap.smul_apply, killingForm_rootVector, smul_eq_mul, mul_one]
    · intro α _ hα
      rw [killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H hy'
        (dualRootVector_mem α) fun h => hα ?_, zero_smul]
      rw [coe_reflectionPerm_self] at h
      exact Subtype.ext (DFunLike.coe_injective (add_neg_eq_zero.1 h)).symm
    · simp

theorem sum_killingForm_smul_dualCasimirFamily (y : L) :
    ∑ i, killingForm K L (casimirFamily H i) y • dualCasimirFamily H i = y := by
  refine sub_eq_zero.1 ((killingForm_nondegenerate K L).2 _ fun z => ?_)
  rw [map_sub, sub_eq_zero, map_sum]
  conv_rhs => rw [← sum_killingForm_smul_casimirFamily (H := H) z, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

section Module

variable (H) (A : Type*) [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A]

/-- The Casimir operator of a module. -/
def casimirEnd : Module.End K A :=
  ∑ i, toEnd K L A (casimirFamily H i) * toEnd K L A (dualCasimirFamily H i)

variable {A}

theorem casimirEnd_apply (a : A) :
    casimirEnd H A a = ∑ i, ⁅casimirFamily H i, ⁅dualCasimirFamily H i, a⁆⁆ := by
  simp [casimirEnd, LinearMap.sum_apply, Module.End.mul_apply]

/-- The Casimir operator commutes with the maps of modules. -/
theorem map_casimirEnd {A' : Type*} [AddCommGroup A'] [Module K A'] [LieRingModule L A']
    [LieModule K L A'] (f : A →ₗ[K] A') (hf : ∀ (y : L) a, f ⁅y, a⁆ = ⁅y, f a⁆) (a : A) :
    f (casimirEnd H A a) = casimirEnd H A' (f a) := by
  simp [casimirEnd_apply, hf]

/-- The Casimir operator commutes with the Lie algebra. -/
theorem casimirEnd_lie (y : L) (a : A) : casimirEnd H A ⁅y, a⁆ = ⁅y, casimirEnd H A a⁆ := by
  have h := congrArg (fun u => UniversalEnvelopingAlgebra.lift K (toEnd K L A) u a)
    (commute_casimir (v := casimirFamily H) (v' := dualCasimirFamily H)
      sum_killingForm_smul_casimirFamily sum_killingForm_smul_dualCasimirFamily (ι K y)).eq
  simpa [casimirEnd_apply, LinearMap.sum_apply, Module.End.mul_apply] using h

variable {H}

/-- The generalised eigenspaces of the Casimir operator are submodules. -/
theorem lie_mem_maxGenEigenspace (y : L) {c : K} {a : A}
    (ha : a ∈ (casimirEnd H A).maxGenEigenspace c) :
    ⁅y, a⁆ ∈ (casimirEnd H A).maxGenEigenspace c := by
  have h : Commute (casimirEnd H A) (toEnd K L A y) :=
    LinearMap.ext fun a => casimirEnd_lie H y a
  exact Module.End.mapsTo_maxGenEigenspace_of_comm h c ha

/-- Maps of modules preserve the generalised eigenspaces of the Casimir operators. -/
theorem map_mem_maxGenEigenspace {A' : Type*} [AddCommGroup A'] [Module K A'] [LieRingModule L A']
    [LieModule K L A'] {f : A →ₗ[K] A'} (hf : ∀ (y : L) a, f ⁅y, a⁆ = ⁅y, f a⁆) {c : K} {a : A}
    (ha : a ∈ (casimirEnd H A).maxGenEigenspace c) :
    f a ∈ (casimirEnd H A').maxGenEigenspace c := by
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 ha
  refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, ?_⟩
  have h : ∀ (n : ℕ) (a : A), f (((casimirEnd H A - c • (1 : Module.End K A)) ^ n) a) =
      ((casimirEnd H A' - c • (1 : Module.End K A')) ^ n) (f a) := by
    intro n
    induction n with
    | zero => exact fun a => rfl
    | succ n ih =>
      intro a
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      simp [map_casimirEnd H f hf]
  rw [← h, hn, map_zero]

variable (b : (rootSystem H).Base)

/-- The Casimir operator on a primitive vector. -/
theorem casimirEnd_of_primitive {a : A} {μ : Dual K H} (hμ : ∀ h : H, ⁅(h : L), a⁆ = μ h • a)
    (ha : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, a⁆ = 0) :
    casimirEnd H A a = casimirValue b μ • a := by
  classical
  let := (rootSystem H).indexNeg
  rw [casimirEnd_apply, Fintype.sum_sum_type, casimirValue, add_smul]
  simp only [casimirFamily, dualCasimirFamily, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · have hcart : ∀ k,
        ⁅(finBasis K H k : L), ⁅((cartanEquivDual H).symm ((finBasis K H).coord k) : L), a⁆⁆ =
          (μ ((cartanEquivDual H).symm ((finBasis K H).coord k)) * μ (finBasis K H k)) • a :=
      fun k => by rw [hμ, lie_smul, hμ, smul_smul]
    simp only [hcart]
    rw [← Finset.sum_smul]
    congr 1
    conv_rhs => rw [← (finBasis K H).sum_repr ((cartanEquivDual H).symm μ), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (finBasis K H).repr ((cartanEquivDual H).symm μ) k =
        μ ((cartanEquivDual H).symm ((finBasis K H).coord k)) := by
      conv_lhs => rw [← Basis.coord_apply,
        ← (cartanEquivDual H).apply_symm_apply ((finBasis K H).coord k)]
      rw [← killingForm_coe_coe, traceForm_comm, killingForm_coe_coe,
        LinearEquiv.apply_symm_apply]
    rw [map_smul, smul_eq_mul, hk]
  · rw [Finset.sum_smul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with hα
    · rw [leibniz_lie, ha α hα _ (rootVector_mem α), lie_zero, add_zero,
        lie_rootVectors (rootVector_mem α) (dualRootVector_mem α) (killingForm_rootVector α), hμ]
    · rw [ha _ ((RootPairing.Base.IsPos.neg_iff_not b α).2 hα) _ (dualRootVector_mem α), lie_zero]

end Module

end FurtherTheory.GinzburgKazhdan.Generation
