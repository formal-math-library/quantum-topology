import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.GroupTheory.LeadingLieNatural
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Displacements of automorphisms and the trilinear map of Johnson

Let `F` be free on `a i`, `b i`, let `Q` be its quotient by the term `2` of the lower central
series and `H` the free abelian group on the generators.  An automorphism of `F` is displaced by
a linear map `T : H → Z(Q)` when it is trivial on `H` and multiplies the class of each `f` by `T`
of the exponents of `f`.  Three vectors `u v w` of `H` give the map
`y ↦ ω(u, y) [v, w] + ω(v, y) [w, u] + ω(w, y) [u, v]`, with `ω` the standard symplectic form.
-/

open scoped commutatorElement IsMulCommutative

noncomputable section

namespace FurtherProofs.DInvariant.Surface.Johnson

variable {g : ℕ}

variable (g) in
/-- The free abelian group on the generators of the surface group. -/
@[reducible] def Homology : Type := (Fin g ⊕ Fin g) →₀ ℤ

/-- The exponents of an element. -/
@[reducible] def expo (f : FreeGroup (Fin g ⊕ Fin g)) : Homology g :=
  (FreeGroup.exponentVector (Fin g ⊕ Fin g) f).toAdd

@[simp] theorem expo_of (x : Fin g ⊕ Fin g) : expo (FreeGroup.of x) = Finsupp.single x 1 := by
  simp [expo, FreeGroup.exponentVector]

@[simp] theorem expo_one : expo (1 : FreeGroup (Fin g ⊕ Fin g)) = 0 := by simp [expo]

@[simp] theorem expo_mul (a b : FreeGroup (Fin g ⊕ Fin g)) : expo (a * b) = expo a + expo b := by
  simp [expo]

@[simp] theorem expo_inv (a : FreeGroup (Fin g ⊕ Fin g)) : expo a⁻¹ = -expo a := by simp [expo]

/-- The standard symplectic form. -/
def form : Homology g →ₗ[ℤ] Homology g →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun p => Finsupp.linearCombination ℤ fun q => Matrix.J (Fin g) ℤ p q

theorem form_single (p q : Fin g ⊕ Fin g) :
    form (Finsupp.single p 1) (Finsupp.single q 1) = Matrix.J (Fin g) ℤ p q := by
  simp [form]

end FurtherProofs.DInvariant.Surface.Johnson
