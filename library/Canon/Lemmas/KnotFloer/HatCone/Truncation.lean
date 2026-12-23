/-
The kernel and cokernel of a linear map which is bijective away from finite-dimensional
subspaces.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Truncation of a map of infinite-dimensional spaces

If a linear map sends a finite-dimensional subspace `A'` of its source into a finite-dimensional
subspace `B'` of its target and is bijective from the quotient by `A'` to the quotient by `B'`,
then its kernel and cokernel are finite-dimensional and their dimensions differ by
`dim A' - dim B'`.

## Main results

* `LinearMap.finrank_ker_add_finrank_eq_of_bijective_quotient`
-/

open Module Submodule

namespace LinearMap

variable {k A B : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

/-- For a map that carries `A'` into `B'`, is injective modulo these and surjective modulo `B'`,
the dimension of the kernel plus that of `B'` is that of `A'` plus that of the cokernel. -/
theorem finrank_ker_add_finrank_eq_of_bijective_quotient (D : A →ₗ[k] B) (A' : Submodule k A)
    (B' : Submodule k B) [FiniteDimensional k A'] [FiniteDimensional k B']
    (hmap : A' ≤ B'.comap D) (hinj : B'.comap D ≤ A') (hsurj : range D ⊔ B' = ⊤) :
    finrank k (ker D) + finrank k B' = finrank k A' + finrank k (B ⧸ range D) := by
  set E : A' →ₗ[k] B' := (D.comp A'.subtype).codRestrict B' fun a => hmap a.2 with hE
  have hker : ker E = (ker D).comap A'.subtype := by
    ext a; simp [hE]
  have hle : ker D ≤ A' := fun a ha => hinj (by simp [mem_ker.1 ha])
  have h1 : finrank k (ker E) = finrank k (ker D) := by
    rw [hker]; exact (comapSubtypeEquivOfLe hle).finrank_eq
  have hr : range E = (range D).comap B'.subtype := by
    ext b
    refine ⟨fun ⟨a, ha⟩ => ⟨a, congrArg Subtype.val ha⟩, fun ⟨a, ha⟩ => ?_⟩
    exact ⟨⟨a, hinj (show D a ∈ B' by rw [ha]; exact b.2)⟩, Subtype.ext ha⟩
  have h2 : finrank k (B' ⧸ range E) = finrank k (B ⧸ range D) := by
    let φ : B' →ₗ[k] B ⧸ range D := (range D).mkQ.comp B'.subtype
    have hφker : ker φ = range E := by rw [hr, ker_comp, ker_mkQ]
    have hφsurj : Function.Surjective φ := fun x => by
      obtain ⟨b, rfl⟩ := (range D).mkQ_surjective x
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (hsurj.symm ▸ Submodule.mem_top : b ∈ _)
      refine ⟨⟨w, hw⟩, (Submodule.Quotient.eq _).2 ?_⟩
      simpa using neg_mem hu
    rw [← hφker]
    exact (φ.quotKerEquivOfSurjective hφsurj).finrank_eq
  rw [← E.finrank_range_add_finrank_ker, ← h1, ← h2, ← (range E).finrank_quotient_add_finrank]
  ring

end LinearMap
