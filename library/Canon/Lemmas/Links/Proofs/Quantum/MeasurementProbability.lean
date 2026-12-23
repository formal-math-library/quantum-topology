import Canon.Lemmas.Quantum.NLTS.Depth.Variance
import Canon.Published.Quantum.MeasurementProbability

/-!
# Probabilities of outcomes on some of the qubits

The probability that a measurement in the computational basis has its outcome in a given set is
`Published.Quantum.measurementProbability` for a set of qubits of the register, and
`Quantum.NLTS.outMass` for a family of different qubits. The first is the second for the family of all
qubits of the set, and the second is the first for the set of all qubits of the family.

## Main results

* `Published.Links.MeasurementProbability.outMass_eq`: a family of qubits.
* `Published.Links.MeasurementProbability.measurementProbability_eq`: a set of qubits.
-/

namespace Published.Links.MeasurementProbability

open Finset Published.Quantum _root_.Quantum _root_.Quantum.NLTS

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (ψ : QubitSpace ι)

/-- **The outcomes on a family of qubits.** For different qubits `v j` and a set `S` of bit strings
on their indices, `Quantum.NLTS.outMass` is the probability
`Published.Quantum.measurementProbability` that the bits of the qubits in the range of `v` make up a
bit string in `S`. -/
theorem outMass_eq (v : κ ↪ ι) (S : Finset (κ → ZMod 2)) :
    outMass ψ v S = measurementProbability (univ.map v)
      {s | (fun j => s ⟨v j, mem_map_of_mem v (mem_univ j)⟩) ∈ S} ψ :=
  sum_congr (by ext x; simp) fun _ _ => rfl

open scoped Classical in
/-- **The outcomes on a set of qubits.** The probability `Published.Quantum.measurementProbability`
that the bits of the qubits in `A` make up a bit string in `S` is `Quantum.NLTS.outMass` for the
family of the qubits in `A`, indexed by themselves. -/
theorem measurementProbability_eq (A : Finset ι) (S : Set (A → ZMod 2)) :
    measurementProbability A S ψ = outMass ψ (.subtype (· ∈ A)) S.toFinset :=
  sum_congr (by ext x; simp) fun _ _ => rfl

end Published.Links.MeasurementProbability
