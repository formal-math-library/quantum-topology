/-
Linear forms on a module over a commutative ring that are sums of forms equivariant for characters.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Invariant.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Forms with a weight decomposition

Let `O` be a commutative algebra over `R` and `H` a domain over `R`.  On the `H`-valued linear
forms of an `O`-module `C` we single out those on which `O` acts through a character
`χ : O →ₐ[R] H` and those that become, after multiplication by a nonzero element of `H`, a sum of
such forms for finitely many given characters.

## Main definitions

* `eigenforms C χ`: the forms that are equivariant for `χ`.
* `weightForms C F`: the forms with weights in the finite set `F` of characters.
-/

namespace FurtherTheory.GinzburgKazhdan

variable {R H O : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]

section

variable (C : Type*) [AddCommGroup C] [Module R C] [Module O C]

/-- The linear forms on `C` with values in `H` on which `O` acts through the character `χ`. -/
def eigenforms (χ : O →ₐ[R] H) : Submodule H (C →ₗ[R] H) where
  carrier := {z | ∀ x c, z (x • c) = χ x * z c}
  add_mem' {y z} hy hz x c := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hy x c, hz x c, mul_add]
  zero_mem' x c := by simp
  smul_mem' h z hz x c := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hz x c, smul_eq_mul, smul_eq_mul,
      mul_left_comm]

variable {C}

/-- Membership in the eigenforms of a character. -/
theorem mem_eigenforms {χ : O →ₐ[R] H} {z : C →ₗ[R] H} :
    z ∈ eigenforms C χ ↔ ∀ x c, z (x • c) = χ x * z c :=
  Iff.rfl

variable [IsDomain H]

/-- An eigenform may be divided by a nonzero element. -/
theorem mem_eigenforms_of_smul_mem {χ : O →ₐ[R] H} {z : C →ₗ[R] H} {d : H} (hd : d ≠ 0)
    (h : d • z ∈ eigenforms C χ) : z ∈ eigenforms C χ := fun x c ↦ by
  have := h x c
  simp only [LinearMap.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hd (this.trans (mul_left_comm _ _ _))

/-- Eigenforms for different characters are linearly independent. -/
theorem eq_zero_of_sum_eigenforms_eq_zero (F : Finset (O →ₐ[R] H))
    (y : (O →ₐ[R] H) → C →ₗ[R] H) (hy : ∀ χ ∈ F, y χ ∈ eigenforms C χ)
    (h : ∑ χ ∈ F, y χ = 0) : ∀ χ ∈ F, y χ = 0 := by
  classical
  induction F using Finset.induction_on generalizing y with
  | empty => simp
  | insert ψ F hψ ih =>
    have key : ∀ χ ∈ F, y χ = 0 := fun χ hχ ↦ by
      obtain ⟨x, hx⟩ : ∃ x, χ x ≠ ψ x := by
        by_contra hcon
        push Not at hcon
        exact hψ ((AlgHom.ext hcon : χ = ψ) ▸ hχ)
      have hz := ih (fun φ ↦ (φ x - ψ x) • y φ)
        (fun φ hφ ↦ Submodule.smul_mem _ _ (hy φ (Finset.mem_insert_of_mem hφ))) (by
          ext c
          have h₁ := LinearMap.congr_fun h (x • c)
          have h₂ := LinearMap.congr_fun h c
          rw [Finset.sum_insert hψ, LinearMap.add_apply, LinearMap.sum_apply] at h₁ h₂
          rw [hy ψ (Finset.mem_insert_self _ _) x c, Finset.sum_congr rfl fun φ hφ ↦
            hy φ (Finset.mem_insert_of_mem hφ) x c] at h₁
          simp only [LinearMap.zero_apply] at h₁ h₂
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sub_mul,
            Finset.sum_sub_distrib, ← Finset.mul_sum, LinearMap.zero_apply]
          linear_combination h₁ - ψ x * h₂) χ hχ
      exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hx)
    intro χ hχ
    rcases Finset.mem_insert.mp hχ with rfl | hχ
    · rwa [Finset.sum_insert hψ, Finset.sum_eq_zero key, add_zero] at h
    · exact key χ hχ

variable (C) in
/-- The linear forms on `C` that are, up to multiplication by a nonzero element of `H`, sums of
eigenforms for characters in the finite set `F`. -/
def weightForms (F : Finset (O →ₐ[R] H)) : Submodule H (C →ₗ[R] H) where
  carrier := {z | ∃ d : H, d ≠ 0 ∧ ∃ y : (O →ₐ[R] H) → C →ₗ[R] H,
    (∀ χ, y χ ∈ eigenforms C χ) ∧ d • z = ∑ χ ∈ F, y χ}
  add_mem' := by
    rintro z z' ⟨d, hd, y, hy, h⟩ ⟨d', hd', y', hy', h'⟩
    refine ⟨d * d', mul_ne_zero hd hd', fun χ ↦ d' • y χ + d • y' χ,
      fun χ ↦ add_mem (Submodule.smul_mem _ _ (hy χ)) (Submodule.smul_mem _ _ (hy' χ)), ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← h, ← h', smul_add,
      smul_smul, smul_smul, mul_comm d' d]
  zero_mem' := ⟨1, one_ne_zero, 0, fun χ ↦ zero_mem _, by simp⟩
  smul_mem' := by
    rintro a z ⟨d, hd, y, hy, h⟩
    refine ⟨d, hd, fun χ ↦ a • y χ, fun χ ↦ Submodule.smul_mem _ _ (hy χ), ?_⟩
    rw [← Finset.smul_sum, ← h, smul_comm]

/-- Membership in the forms with given weights. -/
theorem mem_weightForms {F : Finset (O →ₐ[R] H)} {z : C →ₗ[R] H} :
    z ∈ weightForms C F ↔ ∃ d : H, d ≠ 0 ∧ ∃ y : (O →ₐ[R] H) → C →ₗ[R] H,
      (∀ χ, y χ ∈ eigenforms C χ) ∧ d • z = ∑ χ ∈ F, y χ :=
  Iff.rfl

/-- The forms with given weights may be divided by a nonzero element. -/
theorem mem_weightForms_of_smul_mem {F : Finset (O →ₐ[R] H)} {z : C →ₗ[R] H} {a : H} (ha : a ≠ 0)
    (h : a • z ∈ weightForms C F) : z ∈ weightForms C F := by
  obtain ⟨d, hd, y, hy, h⟩ := h
  exact ⟨d * a, mul_ne_zero hd ha, y, hy, by rw [mul_smul, h]⟩

/-- More weights allow more forms. -/
theorem weightForms_mono {F F' : Finset (O →ₐ[R] H)} (h : F ⊆ F') :
    weightForms C F ≤ weightForms C F' := by
  classical
  rintro z ⟨d, hd, y, hy, hz⟩
  refine ⟨d, hd, fun χ ↦ if χ ∈ F then y χ else 0, fun χ ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [hy χ, zero_mem _]
  · rw [hz, ← Finset.sum_subset h fun χ _ hχ ↦ if_neg hχ]
    exact Finset.sum_congr rfl fun χ hχ ↦ (if_pos hχ).symm

/-- An eigenform has its character as weight. -/
theorem eigenforms_le_weightForms {F : Finset (O →ₐ[R] H)} {χ : O →ₐ[R] H} (h : χ ∈ F) :
    eigenforms C χ ≤ weightForms C F := by
  classical
  intro z hz
  refine ⟨1, one_ne_zero, fun φ ↦ if φ = χ then z else 0, fun φ ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hφ
    exacts [hφ ▸ hz, zero_mem _]
  · rw [one_smul, Finset.sum_ite_eq' F χ, if_pos h]

/-- A form with no weight is zero. -/
theorem eq_zero_of_mem_weightForms_empty {z : C →ₗ[R] H}
    (h : z ∈ weightForms C (∅ : Finset (O →ₐ[R] H))) : z = 0 := by
  obtain ⟨d, hd, y, -, hz⟩ := h
  rw [Finset.sum_empty] at hz
  exact (smul_eq_zero.mp hz).resolve_left hd

/-- A form with weights in two sets has its weights in their intersection. -/
theorem mem_weightForms_inter [DecidableEq (O →ₐ[R] H)] {F F' : Finset (O →ₐ[R] H)}
    {z : C →ₗ[R] H} (h : z ∈ weightForms C F) (h' : z ∈ weightForms C F') :
    z ∈ weightForms C (F ∩ F') := by
  obtain ⟨d, hd, y, hy, hz⟩ := h
  obtain ⟨d', hd', y', hy', hz'⟩ := h'
  have key := eq_zero_of_sum_eigenforms_eq_zero (F ∪ F')
    (fun χ ↦ d' • (if χ ∈ F then y χ else 0) - d • (if χ ∈ F' then y' χ else 0)) (fun χ _ ↦ by
      refine sub_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_) <;> split_ifs
      exacts [hy χ, zero_mem _, hy' χ, zero_mem _]) (by
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
        ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left,
        Finset.union_inter_cancel_right, ← hz, ← hz', smul_comm, sub_self])
  refine ⟨d' * d, mul_ne_zero hd' hd, fun χ ↦ d' • y χ, fun χ ↦ Submodule.smul_mem _ _ (hy χ), ?_⟩
  rw [mul_smul, hz, Finset.smul_sum]
  refine (Finset.sum_subset Finset.inter_subset_left fun χ hχ hχ' ↦ ?_).symm
  have := key χ (Finset.mem_union_left _ hχ)
  rw [if_pos hχ, if_neg fun h ↦ hχ' (Finset.mem_inter.mpr ⟨hχ, h⟩), smul_zero, sub_zero] at this
  exact this

/-- A form with one weight is an eigenform. -/
theorem mem_eigenforms_of_mem_weightForms_singleton {χ : O →ₐ[R] H} {z : C →ₗ[R] H}
    (h : z ∈ weightForms C {χ}) : z ∈ eigenforms C χ := by
  obtain ⟨d, hd, y, hy, hz⟩ := h
  rw [Finset.sum_singleton] at hz
  exact mem_eigenforms_of_smul_mem hd (hz ▸ hy χ)

omit [Module O C] in
/-- A form all of whose values are multiples of a nonzero element may be divided by it. -/
theorem exists_smul_eq_of_forall_dvd {a : H} (ha : a ≠ 0) {z : C →ₗ[R] H} (h : ∀ c, a ∣ z c) :
    ∃ y : C →ₗ[R] H, a • y = z := by
  choose y hy using h
  refine ⟨⟨⟨y, fun c c' ↦ mul_left_cancel₀ ha ?_⟩, fun r c ↦ mul_left_cancel₀ ha ?_⟩,
    LinearMap.ext fun c ↦ (hy c).symm⟩
  · rw [mul_add, ← hy, ← hy, ← hy, map_add]
  · rw [← hy, map_smul, hy c, RingHom.id_apply, mul_smul_comm]

/-- An eigenform whose weights avoid its character is zero. -/
theorem eq_zero_of_mem_eigenforms_of_mem_weightForms {F : Finset (O →ₐ[R] H)} {χ : O →ₐ[R] H}
    {z : C →ₗ[R] H} (h : z ∈ eigenforms C χ) (hF : z ∈ weightForms C F) (hχ : χ ∉ F) : z = 0 := by
  classical
  refine eq_zero_of_mem_weightForms_empty (O := O) ?_
  have := mem_weightForms_inter (eigenforms_le_weightForms (Finset.mem_singleton_self χ) h) hF
  rwa [Finset.singleton_inter_of_notMem hχ] at this

end

end FurtherTheory.GinzburgKazhdan
