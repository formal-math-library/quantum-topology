/-
The coordinates of a tensor product of powers of vectors are those of the Segre–Veronese map.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Tensor
import Canon.Published3.LinearAlgebra.SegreVeronese

/-!
# Tensor products of powers of vectors

The tensor products of powers of complex vectors that give products of powers of lines are the
values of the Segre–Veronese map.
-/

namespace Published3.Links

/-- **The tensor product of powers of complex vectors** is the value of the Segre–Veronese map. -/
theorem segre_eq {G : Type*} [Fintype G] {m : G → Type*} (n : G → ℕ) (v : ∀ g, m g → ℂ) :
    HodgeRiemann.segre n v = segreVeronese n v :=
  rfl

end Published3.Links
