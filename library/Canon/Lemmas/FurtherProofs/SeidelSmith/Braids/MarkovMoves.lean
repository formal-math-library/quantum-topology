import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.Conjugation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.Stabilisation
import Canon.SymplecticKhovanov.Invariant

/-!
# Symplectic Khovanov cohomology and Markov moves

All data of a braid have the same symplectic Khovanov cohomology.  Their Floer cohomology does not
change when the braid is conjugated, and moves by two degrees, or not at all, when a strand is added
with a positive or a negative crossing.  The number of strands and the exponent sum in the degree
make up for this, so the symplectic Khovanov cohomology stays the same.

## Main results

* `SymplecticKhovanov.InvariantData.nonempty_cohomology_equiv`
* `SymplecticKhovanov.InvariantData.nonempty_cohomology_equiv_conj`
* `SymplecticKhovanov.InvariantData.nonempty_cohomology_equiv_stabilise`
-/

open Braid

namespace SymplecticKhovanov

variable {n : ℕ} {β : BraidGroup n}

/-- Conjugate braids have the same degrees. -/
theorem floerDegree_conj (i : Fin (n - 1)) (k : ℤ) :
    floerDegree ((BraidGroup.σ i)⁻¹ * β * BraidGroup.σ i) k = floerDegree β k := by
  simp [floerDegree, mul_comm]

/-- A stabilisation moves the degrees by two, or not at all. -/
theorem floerDegree_stabilise (b : Bool) (i : Fin n) (k : ℤ) :
    floerDegree (BraidGroup.inclSucc n β *
      BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)])) k =
        floerDegree β k + if b then 2 else 0 := by
  have h : (BraidGroup.exponentSum (n + 1)).comp (BraidGroup.inclSucc n) =
      BraidGroup.exponentSum n := by
    ext i
    simp [BraidGroup.inclSucc]
  have h1 := DFunLike.congr_fun h β
  rw [MonoidHom.comp_apply] at h1
  have h2 : Multiplicative.toAdd (BraidGroup.exponentSum (n + 1)
      (BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)]))) = if b then 1 else -1 := by
    cases b
    · exact BraidGroup.toAdd_exponentSum_σ_inv _
    · exact BraidGroup.toAdd_exponentSum_σ _
  rw [floerDegree, map_mul, toAdd_mul, h1, h2, floerDegree]
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false] <;> push_cast <;> ring

namespace InvariantData

/-- **All data of one braid** have the same symplectic Khovanov cohomology. -/
theorem nonempty_cohomology_equiv (hn : 1 ≤ n) (D D' : InvariantData n β) (k : ℤ) :
    Nonempty (D.cohomology k ≃ₗ[ZMod 2] D'.cohomology k) :=
  SeidelSmith.nonempty_cohomology_equiv_of_data hn D D' _

/-- **The first Markov move**: conjugation with a generator. -/
theorem nonempty_cohomology_equiv_conj (hn : 1 ≤ n) (i : Fin (n - 1)) (D : InvariantData n β)
    (D' : InvariantData n ((BraidGroup.σ i)⁻¹ * β * BraidGroup.σ i)) (k : ℤ) :
    Nonempty (D.cohomology k ≃ₗ[ZMod 2] D'.cohomology k) := by
  change Nonempty (D.floer.cohomology _ ≃ₗ[ZMod 2] D'.floer.cohomology (floerDegree _ k))
  rw [floerDegree_conj]
  exact SeidelSmith.nonempty_cohomology_equiv_conj hn i D D' _

/-- **The second Markov move**, for both signs of the new crossing. -/
theorem nonempty_cohomology_equiv_stabilise (b : Bool) (i : Fin n) (hi : i.val + 1 = n)
    (D : InvariantData n β) (D' : InvariantData (n + 1) (BraidGroup.inclSucc n β *
      BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)]))) (k : ℤ) :
    Nonempty (D.cohomology k ≃ₗ[ZMod 2] D'.cohomology k) := by
  change Nonempty (D.floer.cohomology _ ≃ₗ[ZMod 2] D'.floer.cohomology (floerDegree _ k))
  rw [floerDegree_stabilise]
  exact SeidelSmith.nonempty_cohomology_equiv_stabilise b i hi D D' _

end InvariantData

end SymplecticKhovanov
