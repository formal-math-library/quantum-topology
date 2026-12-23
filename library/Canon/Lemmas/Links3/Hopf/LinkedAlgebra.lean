/-
The quantum Serre relations between generators that are not linked.
-/
import Canon.Published3.Hopf.LinkedAlgebra

/-!
# Generators of `U(D, λ)` that are not linked

In the Hopf algebra `U(D, λ)` the quantum Serre relations hold for all pairs of vertices of the
Dynkin diagram that are not linked, also for those of different components.

## Main result

* `Published3.Links.LinkedAlgebra.serre_of_scalar_eq_zero`
-/

namespace Published3.Links.LinkedAlgebra

open CartanTypeDatum.LinkedAlgebra Published3.QuantumGroup

variable {k Γ I : Type*} [Field k] [CommGroup Γ] [Fintype I] [LinearOrder I]
  {C : _root_.QuantumGroup.CartanDatum I} {D : CartanTypeDatum k Γ C} {l : D.LinkingParameters}

/-- The first iterated q-commutator is the braided commutator. -/
theorem iteratedQCommutator_one {A : Type*} [Ring A] [Algebra k A] (p r : k) (a b : A) :
    iteratedQCommutator p r a b 1 = a * b - r • (b * a) := by
  change a * b - (r * p ^ 0) • (b * a) = _
  rw [pow_zero, mul_one]

/-- The quantum Serre relations hold for any two vertices that are not linked. -/
theorem serre_of_scalar_eq_zero {i j : I} (hij : i ≠ j) (h : l.scalar i j = 0)
    (h' : l.scalar j i = 0) :
    iteratedQCommutator (D.braiding i i : k) (D.braiding i j) (x l i) (x l j)
      (C.serreExp i j) = 0 := by
  by_cases hc : C.component i = C.component j
  · exact serre hij hc
  have hq : D.braiding i j * D.braiding j i = 1 := braiding_mul_braiding hc
  have h1 : x l i * x l j = (D.braiding i j : k) • (x l j * x l i) := by
    rcases hij.lt_or_gt with hij | hij
    · rw [← sub_eq_zero, linking hij hc, h, zero_smul]
    · have h2 := linking (l := l) hij (Ne.symm hc)
      rw [h', zero_smul, sub_eq_zero] at h2
      rw [h2, smul_smul, ← Units.val_mul, hq, Units.val_one, one_smul]
  rw [show C.serreExp i j = 1 by simp [_root_.QuantumGroup.CartanDatum.serreExp,
    _root_.QuantumGroup.CartanDatum.cartan_eq_zero_of_component_ne hc],
    iteratedQCommutator_one, h1, sub_self]

end Published3.Links.LinkedAlgebra
