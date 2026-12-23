/-
The balanced Fock–Goncharov algebra is a quantum torus.
-/
import Canon.Lemmas.Skein.QuantumTorusLattice
import Canon.FurtherTheorems.SLnQuantumTrace

/-!
# The balanced Fock–Goncharov algebra as a quantum torus

The balanced Fock–Goncharov algebra consists of the elements whose monomials have balanced
exponents, and it is the quantum torus of these exponents.

## Main results

* `FurtherTheorems.SLnQuantumTrace.mem_balanced`: the elements.
* `FurtherTheorems.SLnQuantumTrace.exists_algEquiv_balanced`: the quantum torus.
-/

open Surface Skein

namespace FurtherTheorems.SLnQuantumTrace

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] {R : Type*} [CommRing R]
  {w : Rˣ} {lam : IdealTriangulation S F E} {n : ℕ}

/-- An element of the Fock–Goncharov torus lies in the balanced algebra exactly when each of its
monomials has a balanced exponent. -/
theorem mem_balanced {x : FockGoncharovTorus R w lam n} :
    x ∈ balanced w lam n ↔
      ∀ k, QuantumTorus.coeff w (lam.nForm n) x k ≠ 0 → k ∈ balancedExponents lam n := by
  simp only [← Finsupp.mem_support_iff]
  exact QuantumTorus.mem_latticeSubalgebra_iff_coeff

variable (w lam n) in
/-- **The balanced Fock–Goncharov algebra is a quantum torus**, that of the lattice of the balanced
exponents with the restricted form; the monomials correspond. -/
theorem exists_algEquiv_balanced :
    ∃ φ : QuantumTorus R w (((lam.nForm n).compl₂ (balancedExponents lam n).subtype).comp
        (balancedExponents lam n).subtype) ≃ₐ[R] balanced w lam n,
      ∀ k : balancedExponents lam n, (φ (QuantumTorus.e w _ k) : FockGoncharovTorus R w lam n) =
        QuantumTorus.e w (lam.nForm n) k :=
  ⟨QuantumTorus.latticeEquiv w (lam.nForm n) _, QuantumTorus.coe_latticeEquiv_e _⟩

end FurtherTheorems.SLnQuantumTrace
