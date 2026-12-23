import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Eigenvalues of the commutator with an operator

The eigenvalues of the commutator `X ↦ A X - X A` on all operators of a vector space of finite
dimension over an algebraically closed field are the differences of the eigenvalues of `A`.

## Main results

* `Published2.hasEigenvalue_commutator_iff`
-/

namespace Published2

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The eigenvalues of the commutator with an operator `A` are the differences of the eigenvalues
of `A`. -/
theorem hasEigenvalue_commutator_iff (A : Module.End K V) (c : K) :
    Module.End.HasEigenvalue (LinearMap.mulLeft K A - LinearMap.mulRight K A) c ↔
      ∃ a b, A.HasEigenvalue a ∧ A.HasEigenvalue b ∧ a - b = c := by
  constructor
  · intro hA
    obtain ⟨X, hX⟩ := hA.exists_hasEigenvector
    have hc : ∀ v, A (X v) = X (A v + c • v) := fun v => by
      have := LinearMap.congr_fun hX.apply_eq_smul v
      simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        Module.End.mul_apply, LinearMap.smul_apply] at this
      rw [map_add, map_smul, ← this, add_sub_cancel]
    have hR : ∀ w ∈ LinearMap.range X, A w ∈ LinearMap.range X := by
      rintro _ ⟨v, rfl⟩
      exact ⟨_, (hc v).symm⟩
    have : Nontrivial (LinearMap.range X) := by
      rw [Submodule.nontrivial_iff_ne_bot, Ne, LinearMap.range_eq_bot]
      exact hX.2
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (A.restrict hR)
    have ha' : A.HasEigenvalue a := by
      obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
      exact Module.End.hasEigenvalue_of_hasEigenvector (x := w.1)
        ⟨Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hw.apply_eq_smul),
          fun h0 => hw.2 (Subtype.ext h0)⟩
    refine ⟨a, a - c, ha', ?_, by ring⟩
    by_contra hb
    rw [Module.End.HasEigenvalue, Module.End.HasUnifEigenvalue, not_not,
      ← Module.End.eigenspace, Module.End.eigenspace_def, LinearMap.ker_eq_bot,
      LinearMap.injective_iff_surjective] at hb
    refine ha ?_
    rw [← Module.End.eigenspace, Module.End.eigenspace_def, LinearMap.ker_eq_bot,
      LinearMap.injective_iff_surjective]
    rintro ⟨_, v, rfl⟩
    obtain ⟨u, rfl⟩ := hb v
    refine ⟨⟨X u, u, rfl⟩, Subtype.ext ?_⟩
    change A (X u) - a • X u = X (A u - (a - c) • u)
    rw [hc, ← map_smul, ← map_sub]
    congr 1
    module
  · rintro ⟨a, b, ha, hb, rfl⟩
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    have hs : LinearMap.range (A - b • (1 : Module.End K V)) < ⊤ := by
      rw [lt_top_iff_ne_top, Ne, LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective,
        ← LinearMap.ker_eq_bot, ← Module.End.eigenspace_def]
      exact hb
    obtain ⟨φ, hφ, hr⟩ := Submodule.exists_le_ker_of_lt_top _ hs
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := φ.smulRight v) ⟨?_, fun h0 => ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      ext w
      have hw : φ (A w) = b * φ w := by
        have := hr ⟨w, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero] at this
        rw [this]
        simp
      simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        Module.End.mul_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, map_smul,
        hv.apply_eq_smul, hw]
      module
    · refine hφ (LinearMap.ext fun w => ?_)
      have := LinearMap.congr_fun h0 w
      simpa [hv.2] using this

end Published2
