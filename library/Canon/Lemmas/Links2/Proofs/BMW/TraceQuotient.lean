/-
The null elements of a Markov trace and the adjoint on Birman–Murakami–Wenzl algebras.
-/
import Canon.BMW.RootOfUnity
import Canon.Lemmas.BMW.MarkovModel.Quotient
import Canon.Published2.TraceFunctional.Annihilator

/-!
# Null elements and adjoints in Birman–Murakami–Wenzl algebras

The proofs divide a Birman–Murakami–Wenzl algebra by the elements that its Markov trace does not
see, and for parameters of modulus one they write down the adjoint that inverts the crossings.
Officially these are the annihilator ideal of the trace, and a map described by its properties.

## Main results

* `Published2.Links.BMW.nullCon_eq_ringCon`: the congruence of the proofs belongs to the official
  annihilator ideal;
* `Published2.Links.BMW.isUnitaryAdjoint_iff`: the adjoint of the proofs is the official one, and
  there is no other.
-/

noncomputable section

open BWMAlgebra ComplexConjugate

namespace Published2.Links.BMW

variable {r q : ℂˣ} {n : ℕ}

/-- **The null congruence of a Markov trace belongs to its annihilator ideal.** -/
theorem nullCon_eq_ringCon
    {tr : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - (q : ℂ)) n →ₗ[ℂ] ℂ}
    (h : IsMarkovTrace r q tr) (n : ℕ) :
    h.nullCon n = (TraceFunctional.annihilator (tr n) (h.map_mul_comm n)).ringCon := by
  refine RingCon.ext fun a b => Iff.trans (forall_congr' fun y => ?_)
    (((TraceFunctional.annihilator (tr n) (h.map_mul_comm n)).rel_iff a b).trans
      (TwoSidedIdeal.mem_mk' ..)).symm
  rw [h.map_mul_comm n y a, h.map_mul_comm n y b, sub_mul, map_sub, sub_eq_zero]

/-- **The adjoint of the proofs is the only official adjoint.** -/
theorem isUnitaryAdjoint_iff (hr : conj (r : ℂ) = (r : ℂ)⁻¹) (hqc : conj (q : ℂ) = (q : ℂ)⁻¹)
    (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0)
    {st : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →
      BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n} :
    IsUnitaryAdjoint r q n st ↔ st = adjointMap hr hqc hq n := by
  refine ⟨fun h => funext fun x => ?_, ?_⟩
  · have h1 : st 1 = 1 := by simpa [h.involutive] using (h.map_mul (st 1) 1).symm
    have h0 : st 0 = 0 := by simpa using h.map_add_smul 1 0 0
    induction x using BWMAlgebra.induction with
    | halg c =>
      rw [adjointMap_algebraMap, Algebra.algebraMap_eq_smul_one, ← zero_add (c • 1),
        h.map_add_smul, h0, h1, zero_add, Algebra.algebraMap_eq_smul_one]
    | hg i => rw [h.map_g, adjointMap_g]
    | hginv i => rw [adjointMap_g_inv, ← h.map_g, h.involutive]
    | he i => rw [h.map_e, adjointMap_e]
    | hadd x y hx hy =>
      rw [adjointMap_add, ← hx, ← hy]
      simpa using h.map_add_smul 1 x y
    | hmul x y hx hy => rw [adjointMap_mul, ← hx, ← hy, h.map_mul]
  · rintro rfl
    exact ⟨fun c a b => by rw [adjointMap_add, adjointMap_smul], adjointMap_mul hr hqc hq,
      adjointMap_adjointMap hr hqc hq, adjointMap_g hr hqc hq, adjointMap_e hr hqc hq⟩

end Published2.Links.BMW
