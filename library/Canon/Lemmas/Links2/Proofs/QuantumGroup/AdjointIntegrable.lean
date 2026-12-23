import Canon.Lemmas.Links2.Proofs.QuantumGroup.AdjointAction
import Canon.Lemmas.QuantumAffine.AdjointIntegrable
import Canon.Published2.QuantumAdjoint.Integrable

/-!
# Integrable elements for the quantum adjoint action

The elements of a weight on which the quantum adjoint action of all Chevalley generators is
nilpotent are, in the proofs on quantum affine algebras, `QuantumAffine.adIntegrable`, with a
parameter `v i` for every index, and officially `Published2.QuantumAdjoint.integrablePart`, with the
powers `q ^ d i` of one number.

* `adIntegrable_qPow_eq_integrablePart`: they agree for these parameters.
* `adIntegrable_eq_iInf_integrablePart`: the elements for arbitrary parameters.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.QuantumAdjoint

variable {A : Type*} [Ring A] [Algebra ℂ A] {I : Type} [Fintype I] (C : CartanDatum I)

/-- **The integrable elements** of the proofs for the parameters `q ^ d i` are the official ones for
the root lattice, for all elements `e i` and `f i`, all units `k i` and all weights. -/
theorem adIntegrable_qPow_eq_integrablePart (q : ℂˣ) (k : I → Aˣ) (e f : I → A) (μ : I →₀ ℤ) :
    _root_.QuantumAffine.adIntegrable C (qPow C q) k e f μ =
      Published2.QuantumAdjoint.integrablePart q (RootDatum.rootLattice C) e f k μ := by
  simp only [_root_.QuantumAffine.adIntegrable, Published2.QuantumAdjoint.integrablePart,
    adWeight_qPow_eq_weightSpace, adRaise_eq_adE, adLower_eq_adF]

/-- The integrable elements of the proofs for arbitrary parameters are those that are officially
integrable for every index by itself. -/
theorem adIntegrable_eq_iInf_integrablePart (v : I → ℂˣ) (k : I → Aˣ) (e f : I → A) (μ : I → ℤ) :
    _root_.QuantumAffine.adIntegrable C v k e f μ =
      ⨅ i, Published2.QuantumAdjoint.integrablePart (v i) weightLattice (fun _ => e i)
        (fun _ => f i) (fun _ => k i) (C.toWeight μ i) := by
  simp only [_root_.QuantumAffine.adIntegrable, Published2.QuantumAdjoint.integrablePart,
    adWeight_eq_iInf_weightSpace, adRaise_eq_adE, adLower_eq_adF, iInf_const, iInf_inf_eq]

end Published2.Links.QuantumAdjoint
