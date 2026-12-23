/-
The scalar factor of the symmetrised quantum dilogarithm in the proofs.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.ChargeGauge

/-!
# The scalar factor of the symmetrised quantum dilogarithm

The proofs write the symmetrised quantum dilogarithm of a charged tetrahedron as a scalar
`SpineCalculus.Dilogarithm.chargeScalar` times a kernel. The scalar is the factor by which the
official `QuantumHyperbolic.symDilog` differs from the matrix quantum dilogarithm with shifted
indices.

## Main result

* `Published2.Links.CyclicDilogarithm.symDilog_eq_chargeScalar_mul`
-/

open QuantumHyperbolic SpineCalculus.Dilogarithm

namespace Published2.Links.CyclicDilogarithm

/-- **The symmetrised quantum dilogarithm is its scalar times an entry of the matrix quantum
dilogarithm** with shifted indices, or of its inverse, according to the index of the tetrahedron. -/
theorem symDilog_eq_chargeScalar_mul (N : ℕ) [NeZero N] (D : ChargedTetrahedron) (q : D.Roots N)
    (α β γ δ : ZMod N) :
    symDilog N D q α β γ δ = chargeScalar N q.root (D.edgeCharge 0) (D.edgeCharge 1) *
      (ZMod.stdAddChar (((N / 2 + 1 : ℕ) : ZMod N) * (D.edgeCharge 1 : ZMod N) * (γ - α)) *
        if D.index = 1 then
          matrixDilog N (q.root 1) (q.root 0) (-(q.root 2)) α
            (β - ((N / 2 + 1 : ℕ) : ZMod N) * (D.edgeCharge 0 : ZMod N))
            (γ - ((N / 2 + 1 : ℕ) : ZMod N) * (D.edgeCharge 0 : ZMod N)) δ
        else
          matrixDilogInv N (q.root 1) (q.root 0) (-(q.root 2)) α
            (β + ((N / 2 + 1 : ℕ) : ZMod N) * (D.edgeCharge 0 : ZMod N))
            (γ + ((N / 2 + 1 : ℕ) : ZMod N) * (D.edgeCharge 0 : ZMod N)) δ) := by
  have h : q.turn 1 = q.root := by
    funext i
    simp [ChargedTetrahedron.Roots.turn]
  have key := symDilog_eq D q 1 α β γ δ
  rw [h] at key
  exact key

end Published2.Links.CyclicDilogarithm
