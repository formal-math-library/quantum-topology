/-
The currents in the Borel algebra of a quantum loop algebra.
-/
import Canon.Lemmas.QuantumAffine.CategoryO.CoproductPhi
import Canon.Published2.QuantumLoop.Borel

/-!
# The currents in the Borel algebra

The proofs take the elements `x⁺_{i,r}` and `φ⁺_{i,m}` of the Borel algebra under the hypothesis
that the algebra contains the modes of nonnegative degree
(`QuantumGroup.QuantumAffine.CategoryO.BorelModes`). The official element `x⁺_{i,r}` is defined for
indecomposable Cartan data of finite type and `q` not a root of unity, where the hypothesis holds,
and the official `φ⁺_{i,m}` is an element of the quantum affine algebra.

## Main results

* `Published2.Links.QuantumLoop.xPos_eq_xPos`: the elements `x⁺_{i,r}` are the official ones.
* `Published2.Links.QuantumLoop.coe_phiPos`: the value of `φ⁺_{i,m}` in the quantum loop algebra is
  that of the official element.
* `Published2.Links.QuantumLoop.isHighestLWeightVector_iff_phiPos`: the official highest ℓ-weight
  vectors are the generators that the `e_i` kill and that the `φ⁺_{i,m}` multiply.
-/

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.CategoryO

namespace Published2.Links.QuantumLoop

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- **The elements `x⁺_{i,r}` agree**, for indecomposable Cartan data of finite type and `q` not a
root of unity. -/
theorem xPos_eq_xPos (hB : BorelModes C q) (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (i : I) (r : ℕ) :
    xPos hB i r = Published2.QuantumLoop.Borel.xPos hC hind hq i r :=
  rfl

/-- **The elements `φ⁺_{i,m}` agree**: in the quantum loop algebra that of the proofs is the value
of the official one. -/
theorem coe_phiPos (hB : BorelModes C q) (i : I) (m : ℕ) :
    (phiPos hB i m : QuantumLoop C q) = toLoop C q (phi C q 1 i m) :=
  rfl

/-- The official highest ℓ-weight vectors, written with the elements `φ⁺_{i,m}` of the proofs. -/
theorem isHighestLWeightVector_iff_phiPos (hB : BorelModes C q) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] {Ψ : I → PowerSeries ℂ}
    {v : V} :
    Published2.QuantumLoop.Borel.IsHighestLWeightVector C q V Ψ v ↔
      Submodule.span (borel C q) {v} = ⊤ ∧ (∀ i, QuantumAffine.Borel.e C q i • v = 0) ∧
        ∀ (i : I) (m : ℕ), phiPos hB i m • v = PowerSeries.coeff m (Ψ i) • v :=
  and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun i m =>
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨hB.phi_mem i m, h⟩⟩

end Published2.Links.QuantumLoop
