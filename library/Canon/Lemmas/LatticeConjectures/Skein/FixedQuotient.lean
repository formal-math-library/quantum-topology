import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.LinearMap.End

/-!
# The common fixed space of commuting idempotents as a quotient

For finitely many commuting idempotents `Q i` of a module the vectors fixed by all of them form a
complement of the sum of the images of the `1 - Q i`, so they are isomorphic to the quotient by
it.

## Main results

* `LatticeConjectures.Skein.isCompl_iInf_ker_iSup_range`
* `LatticeConjectures.Skein.fixedEquivQuotient`
-/

namespace LatticeConjectures.Skein

open LinearMap

variable {K W ι : Type*} [CommRing K] [AddCommGroup W] [Module K W]

/-- The common fixed vectors of finitely many commuting idempotents form a complement of the sum
of the images of their complements. -/
theorem isCompl_iInf_ker_iSup_range [Finite ι] {Q : ι → Module.End K W}
    (hQ : ∀ i, IsIdempotentElem (Q i)) (hc : ∀ i j, Commute (Q i) (Q j)) :
    IsCompl (⨅ i, ker (Q i - 1)) (⨆ i, range (1 - Q i)) := by
  classical
  have := Fintype.ofFinite ι
  let R : Submodule K W := ⨆ i, range (1 - Q i)
  have key : ∀ s : Finset ι, ∃ P : Module.End K W, (∀ i, Commute (Q i) P) ∧
      (∀ i ∈ s, Q i * P = P) ∧ (∀ i ∈ s, P * (1 - Q i) = 0) ∧ (∀ x, x - P x ∈ R) ∧
      ∀ x, (∀ i ∈ s, Q i x = x) → P x = x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, fun i => Commute.one_right _, by simp, by simp, fun x => by simp, fun x _ => rfl⟩
    | insert j s _ ih =>
      obtain ⟨P, hP, hfix, hkill, hR, hone⟩ := ih
      refine ⟨Q j * P, fun i => (hc i j).mul_right (hP i), fun i hi => ?_, fun i hi => ?_,
        fun x => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [← mul_assoc, hQ i]
        · rw [← mul_assoc, (hc i j).eq, mul_assoc, hfix i hi]
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [(hP i).eq, mul_assoc, mul_sub, mul_one, hQ i, sub_self, mul_zero]
        · rw [mul_assoc, hkill i hi, mul_zero]
      · have h1 : P x - Q j (P x) ∈ R := Submodule.mem_iSup_of_mem j ⟨P x, rfl⟩
        have h2 := R.add_mem (hR x) h1
        rwa [show x - P x + (P x - Q j (P x)) = x - (Q j * P) x by
          rw [Module.End.mul_apply]; abel] at h2
      · rw [Module.End.mul_apply, hone x fun i hi => hx i (Finset.mem_insert_of_mem hi),
          hx j (Finset.mem_insert_self j s)]
  obtain ⟨P, -, hfix, hkill, hR, hone⟩ := key Finset.univ
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hxR
    have hx' : ∀ i, Q i x = x := fun i => by
      simpa [sub_eq_zero] using (Submodule.mem_iInf _).1 hx i
    have hker : R ≤ ker P := iSup_le fun i => by
      rintro _ ⟨y, rfl⟩
      exact LinearMap.congr_fun (hkill i (Finset.mem_univ i)) y
    rw [← hone x fun i _ => hx' i]
    exact hker hxR
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [← add_sub_cancel (P x) x]
    refine Submodule.add_mem_sup ((Submodule.mem_iInf _).2 fun i => ?_) (hR x)
    simpa [sub_eq_zero] using LinearMap.congr_fun (hfix i (Finset.mem_univ i)) x

/-- The common fixed vectors of finitely many commuting idempotents are the quotient by the
images of their complements. -/
noncomputable def fixedEquivQuotient [Finite ι] {Q : ι → Module.End K W}
    (hQ : ∀ i, IsIdempotentElem (Q i)) (hc : ∀ i j, Commute (Q i) (Q j)) :
    (⨅ i, ker (Q i - 1) : Submodule K W) ≃ₗ[K] W ⧸ (⨆ i, range (1 - Q i)) :=
  (Submodule.quotientEquivOfIsCompl _ _ (isCompl_iInf_ker_iSup_range hQ hc).symm).symm

end LatticeConjectures.Skein
