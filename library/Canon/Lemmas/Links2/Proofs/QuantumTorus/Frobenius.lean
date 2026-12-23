/-
The Frobenius homomorphism of a quantum torus, as used in two proofs, against the published one,
and the cyclic form on the lattice of rank three against the form of an ideal triangle.
-/
import Canon.Lemmas.Skein.PuncturedTorusChebyshev
import Canon.Lemmas.Skein.QuantumTorusFrobenius
import Canon.Published2.QuantumTorus.Frobenius
import Canon.Surface.IdealTriangulation.EdgeForm
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The Frobenius homomorphism and the cyclic form

Two proofs in the library carry their own Frobenius homomorphism `e a ↦ e (N • a)`: one for the
quantum torus of any form, one for the quantum torus of the cyclic form on `ℤ × ℤ × ℤ`. Both are
the published homomorphism `Published2.QuantumTorus.frobenius`.

The cyclic form itself is the form `Surface.edgeForm` of a single triangle whose three sides carry
the three coordinates in clockwise order. The once-punctured torus is glued from two triangles
whose sides carry the same three edges in the same cyclic order, so its form is twice the cyclic
form.

## Main results

* `Published2.Links.QuantumTorus.frobenius_eq`, `Published2.Links.QuantumTorus.frobenius_cyclic_eq`:
  the Frobenius homomorphisms agree.
* `Published2.Links.QuantumTorus.cyclicForm_eq_edgeForm`: the cyclic form is the form of a triangle
  with its sides numbered clockwise.
* `Published2.Links.QuantumTorus.edgeForm_puncturedTorus`: the form of the once-punctured torus is
  twice the cyclic form.
-/

namespace Published2

namespace Links

namespace QuantumTorus

section Frobenius

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ]

/-- The Frobenius homomorphism used in the computation of the centre of the symmetric part of a
quantum torus is the published one. -/
theorem frobenius_eq (ω : Λ →+ Λ →+ ℤ) (ζ : Rˣ) (N : ℕ) :
    Skein.QuantumTorus.frobenius ω ζ N = Published2.QuantumTorus.frobenius ζ ω N :=
  rfl

/-- The Frobenius homomorphism used for the skein algebra of the one-holed torus is the published
one, for the cyclic form. -/
theorem frobenius_cyclic_eq {k : Type*} [Field k] (ρ : kˣ) (N : ℕ) :
    Skein.CyclicTorus.frobenius ρ N =
      Published2.QuantumTorus.frobenius ρ Skein.CyclicTorus.form N :=
  rfl

end Frobenius

section CyclicForm

/-- The cyclic form is the edge form of one triangle whose sides, read clockwise, carry the first,
the second and the third coordinate. -/
theorem cyclicForm_eq_edgeForm (a b : ℤ × ℤ × ℤ) :
    Skein.CyclicTorus.form a b =
      Surface.edgeForm (fun (_ : Unit) (k : Fin 3) => k.rev)
        ![a.1, a.2.1, a.2.2] ![b.1, b.2.1, b.2.2] := by
  obtain ⟨a₁, a₂, a₃⟩ := a
  obtain ⟨b₁, b₂, b₃⟩ := b
  rw [Skein.CyclicTorus.form_apply]
  simp [Surface.edgeForm, Fin.sum_univ_three, Fin.rev]
  ring

/-- The edge form of the once-punctured torus, glued from two triangles whose sides, read
clockwise, carry the same three edges in the same order, is twice the cyclic form. -/
theorem edgeForm_puncturedTorus (a b : ℤ × ℤ × ℤ) :
    Surface.edgeForm (fun (_ : Fin 2) (k : Fin 3) => k.rev)
        ![a.1, a.2.1, a.2.2] ![b.1, b.2.1, b.2.2] = 2 * Skein.CyclicTorus.form a b := by
  rw [cyclicForm_eq_edgeForm]
  simp only [Surface.edgeForm, AddMonoidHom.mk'_apply, Fin.sum_univ_two, Finset.univ_unique,
    Finset.sum_singleton, two_mul]

end CyclicForm

end QuantumTorus

end Links

end Published2
