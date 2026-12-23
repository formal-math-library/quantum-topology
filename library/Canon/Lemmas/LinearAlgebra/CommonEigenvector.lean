/-
Common eigenvectors of two commuting operators.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Common eigenvectors of two commuting operators

The common generalised eigenspace of two commuting operators contains a common eigenvector unless
it is zero.  So it consists of common eigenvectors if it is a line.

## Main results

* `Module.End.inf_eigenspace_eq_bot_iff`: one is zero if the other is.
* `Module.End.inf_maxGenEigenspace_eq_inf_eigenspace`: they agree if the larger is a line.
-/

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {f g : End K V} {a b : K}

/-- Some power of `f - a` sends a generalised eigenvector to an eigenvector. -/
theorem exists_pow_mem_eigenspace {x : V} (hx : x ∈ f.maxGenEigenspace a) (h0 : x ≠ 0) :
    ∃ k : ℕ, ((f - a • (1 : End K V)) ^ k) x ≠ 0 ∧
      ((f - a • (1 : End K V)) ^ k) x ∈ f.eigenspace a := by
  classical
  have h := (mem_maxGenEigenspace _ _ _).1 hx
  obtain ⟨k, hk⟩ : ∃ k, Nat.find h = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h' => h0 (by simpa [h'] using Nat.find_spec h)
  refine ⟨k, Nat.find_min h (by omega), ?_⟩
  have h1 := Nat.find_spec h
  rw [hk, pow_succ', mul_apply] at h1
  rw [mem_eigenspace_iff, ← sub_eq_zero]
  simpa using h1

/-- **The common generalised eigenspace** of commuting operators is zero if the common eigenspace
is. -/
theorem inf_eigenspace_eq_bot_iff (h : Commute f g) :
    f.eigenspace a ⊓ g.eigenspace b = ⊥ ↔ f.maxGenEigenspace a ⊓ g.maxGenEigenspace b = ⊥ := by
  refine ⟨fun h0 => (Submodule.eq_bot_iff _).2 fun x hx => by_contra fun hx0 => ?_, fun h0 =>
    eq_bot_mono (inf_le_inf eigenspace_le_maxGenEigenspace eigenspace_le_maxGenEigenspace) h0⟩
  obtain ⟨k, hk0, hk⟩ := exists_pow_mem_eigenspace hx.1 hx0
  have h1 : Commute (f - a • (1 : End K V)) g :=
    h.sub_left ((Commute.one_left g).smul_left a)
  obtain ⟨l, hl0, hl⟩ := exists_pow_mem_eigenspace
    (mapsTo_maxGenEigenspace_of_comm (h1.pow_left k).symm b hx.2) hk0
  have h2 : Commute f (g - b • (1 : End K V)) :=
    h.sub_right ((Commute.one_right f).smul_right b)
  refine hl0 ((Submodule.eq_bot_iff _).1 h0 _ ⟨mem_eigenspace_iff.2 ?_, hl⟩)
  rw [← mul_apply, (h2.pow_right l).eq, mul_apply, mem_eigenspace_iff.1 hk, map_smul]

/-- **A line of generalised eigenvectors** consists of eigenvectors. -/
theorem inf_maxGenEigenspace_eq_inf_eigenspace (h : Commute f g)
    (h1 : finrank K ↥(f.maxGenEigenspace a ⊓ g.maxGenEigenspace b) = 1) :
    f.maxGenEigenspace a ⊓ g.maxGenEigenspace b = f.eigenspace a ⊓ g.eigenspace b := by
  have := Module.finite_of_finrank_eq_succ h1
  refine (Submodule.eq_of_le_of_finrank_le
    (inf_le_inf eigenspace_le_maxGenEigenspace eigenspace_le_maxGenEigenspace) ?_).symm
  rw [h1, Nat.one_le_iff_ne_zero]
  intro h0
  have hf : Module.Finite K ↥(f.eigenspace a ⊓ g.eigenspace b) := Submodule.finiteDimensional_of_le
    (inf_le_inf eigenspace_le_maxGenEigenspace eigenspace_le_maxGenEigenspace)
  have := (inf_eigenspace_eq_bot_iff h).1 (Submodule.finrank_eq_zero.1 h0)
  rw [this, finrank_bot] at h1
  exact zero_ne_one h1

end Module.End
