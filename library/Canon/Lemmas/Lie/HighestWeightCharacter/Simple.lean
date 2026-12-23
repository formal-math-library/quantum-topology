/-
The simple highest weight module of a linear form on the Cartan subalgebra.
-/
import Canon.Lemmas.Lie.EnvelopingCyclic
import Canon.Lemmas.Lie.HighestWeightCharacter.Nonzero
import Canon.Lemmas.Lie.HighestWeightCharacter.Symmetry

/-!
# The simple module of a highest weight

For a linear form `μ` the module `L(μ + ρ)` is simple with a highest weight vector of weight `μ`,
and it is, up to isomorphism, the only simple module with such a vector.

## Main statements

* `LieAlgebra.IsKilling.isSimpleModule_shiftedSimpleModule`: `L(λ)` is simple.
* `LieAlgebra.IsKilling.exists_highest_shiftedSimpleModule`: its highest weight vector.
* `LieAlgebra.IsKilling.nonempty_linearEquiv_of_highest`: uniqueness.
* `LieAlgebra.IsKilling.finiteDimensional_shiftedSimpleModule`: finite dimension for dominant
  integral weights.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- The module `L(λ)` is simple. -/
theorem isSimpleModule_shiftedSimpleModule (l : Dual K H) :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (ShiftedSimpleModule H b l) := by
  rw [isSimpleModule_iff_isCoatom]
  refine ⟨vermaRadical_ne_top H b l, fun P hP => ?_⟩
  by_contra hPtop
  exact lt_irrefl _ (lt_of_lt_of_le hP (le_sSup hPtop))

/-- The module `L(μ + ρ)` has a highest weight vector of weight `μ`. -/
theorem exists_highest_shiftedSimpleModule (μ : Dual K H) :
    ∃ g : ShiftedSimpleModule H b (μ + halfSumPos H b), g ≠ 0 ∧
      (∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0) ∧
      ∀ h : H, ι K (h : L) • g = μ h • g := by
  set one : ShiftedVermaModule H b (μ + halfSumPos H b) := Submodule.Quotient.mk 1
  refine ⟨Submodule.Quotient.mk one, fun h0 => ?_, fun α hα x hx => ?_, fun h => ?_⟩
  · refine vermaRadical_ne_top H b (μ + halfSumPos H b) (eq_top_iff.2 fun m _ => ?_)
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have h1 := Submodule.smul_mem _ u ((Submodule.Quotient.mk_eq_zero _).1 h0)
    rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at h1
  · have h1 : ι K x • one = 0 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact Ideal.subset_span (Or.inl ⟨α, hα, x, hx, rfl⟩)
    rw [← Submodule.Quotient.mk_smul, h1, Submodule.Quotient.mk_zero]
  · have h1 : ι K (h : L) • one =
        algebraMap K (UniversalEnvelopingAlgebra K L) (μ h) • one := by
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one, Submodule.Quotient.eq]
      exact Ideal.subset_span (Or.inr ⟨h, by rw [add_sub_cancel_right]⟩)
    refine ((Submodule.Quotient.mk_smul _ _ _).symm.trans
      (congrArg Submodule.Quotient.mk h1)).trans ?_
    rw [Submodule.Quotient.mk_smul, algebraMap_smul]

/-- A simple module with a highest weight vector of weight `μ` is isomorphic to `L(μ + ρ)`. -/
theorem nonempty_linearEquiv_of_highest {V : Type*} [AddCommGroup V] [Module K V]
    [Module (UniversalEnvelopingAlgebra K L) V]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) V]
    [IsSimpleModule (UniversalEnvelopingAlgebra K L) V] {v : V} {μ : Dual K H} (hv : v ≠ 0)
    (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • v = 0)
    (hh : ∀ h : H, ι K (h : L) • v = μ h • v) :
    Nonempty (ShiftedSimpleModule H b (μ + halfSumPos H b) ≃ₗ[UniversalEnvelopingAlgebra K L]
      V) := by
  let f : ShiftedVermaModule H b (μ + halfSumPos H b) →ₗ[UniversalEnvelopingAlgebra K L] V :=
    Ideal.quotientSpanLift _ v (by
      rintro s (⟨α, hα, x, hx, rfl⟩ | ⟨h, rfl⟩)
      · exact hn α hα x hx
      · rw [sub_smul, hh, algebraMap_smul, add_sub_cancel_right, sub_self])
  have hsurj : Function.Surjective f := fun w => by
    obtain ⟨u, hu⟩ := IsSimpleModule.toSpanSingleton_surjective
      (UniversalEnvelopingAlgebra K L) hv w
    exact ⟨Submodule.Quotient.mk u, (Ideal.quotientSpanLift_mk _ _ _ u).trans hu⟩
  let e := f.quotKerEquivOfSurjective hsurj
  have hco : IsCoatom (LinearMap.ker f) :=
    isSimpleModule_iff_isCoatom.1 (IsSimpleModule.congr e)
  have hle : LinearMap.ker f ≤ vermaRadical H b (μ + halfSumPos H b) := le_sSup hco.1
  have heq : LinearMap.ker f = vermaRadical H b (μ + halfSumPos H b) := by
    by_contra hne
    exact vermaRadical_ne_top H b _ (hco.2 _ (lt_of_le_of_ne hle hne))
  exact ⟨(Submodule.quotEquivOfEq _ _ heq.symm).trans e⟩

variable {b} in
/-- For a dominant integral weight `μ` the module `L(μ + ρ)` is finite dimensional. -/
theorem finiteDimensional_shiftedSimpleModule {μ : Dual K H} (hμ : IsDominantWeight H b μ) :
    FiniteDimensional K (ShiftedSimpleModule H b (μ + halfSumPos H b)) := by
  obtain ⟨g, hg, hn, hh⟩ := exists_highest_shiftedSimpleModule H b μ
  have := isSimpleModule_shiftedSimpleModule H b (μ + halfSumPos H b)
  exact finiteDimensional_of_isSimpleModule hg hn hh hμ

end LieAlgebra.IsKilling

end
