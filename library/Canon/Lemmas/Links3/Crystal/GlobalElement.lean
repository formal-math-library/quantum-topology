/-
The elements `G(b)` of the global crystal basis, characterised.
-/
import Canon.Lemmas.Crystal.Global.Family
import Canon.Lemmas.Crystal.IntegralGlobalBasis
import Canon.Published3.Crystal.GlobalElement

/-!
# The elements `G(b)` of the global crystal basis

Every member `b` of the crystal `B(∞)` is the class of exactly one element of `A_f ∩ L(∞)` that the
bar involution fixes, so this element is `G(b)`.

## Main results

* `Published3.BasisCrystal.eq_globalElement_iff`: the element `G(b)` is the one with its defining
  properties.
* `Published3.BasisCrystal.globalElement_eq`: a member of the global crystal basis is `G(b)` for its
  own class `b`.
-/

namespace Published3.BasisCrystal

open QuantumGroup QuantumGroup.LusztigAlgebraB
open scoped Pointwise

variable {I : Type*} {C : CartanDatum I}

/-- An element is `G(b)` exactly when it is an element of the integral form, fixed by the bar
involution, that lies in `L(∞)` and has the class `b`. -/
theorem eq_globalElement_iff (b : crystal C) (G : LusztigAlgebraB C) :
    G = globalElement b ↔ G ∈ integralForm C ∧ bar C G = G ∧
      ∃ x : crystalLattice C, (x : LusztigAlgebraB C) = G ∧ Submodule.Quotient.mk x = b.1 := by
  obtain ⟨G₀, ⟨hG₀, hb₀⟩, huniq⟩ := (global_basis_sets.{_, 0} C).2.1 b.1 b.2
  have huniq' : ∀ G, (G ∈ integralForm C ∧ bar C G = G ∧
      ∃ x : crystalLattice C, (x : LusztigAlgebraB C) = G ∧ Submodule.Quotient.mk x = b.1) →
      G = G₀ := by
    rintro _ ⟨h1, h2, x, rfl, hx⟩
    refine congrArg Subtype.val (huniq x ⟨?_, hx⟩)
    rw [← integralGlobalBasis_eq_globalBasis]
    exact ⟨h1, x.2, h2, x, rfl, hx ▸ b.2⟩
  rw [← integralGlobalBasis_eq_globalBasis] at hG₀
  obtain ⟨⟨h1, -, h2, -⟩, h3⟩ := Classical.epsilon_spec (p := fun G => G ∈ integralGlobalBasis C ∧
    ∃ x : crystalLattice C, (x : LusztigAlgebraB C) = G ∧ Submodule.Quotient.mk x = b.1)
    ⟨G₀, hG₀, G₀, rfl, hb₀⟩
  exact ⟨fun h => h ▸ ⟨h1, h2, h3⟩, fun h => (huniq' G h).trans (huniq' _ ⟨h1, h2, h3⟩).symm⟩

/-- A member of the global crystal basis is `G(b)` for its own class `b`. -/
theorem globalElement_eq {b : crystal C} {x : crystalLattice C}
    (hx : (x : LusztigAlgebraB C) ∈ integralGlobalBasis C) (hb : Submodule.Quotient.mk x = b.1) :
    globalElement b = x :=
  ((eq_globalElement_iff b x).mpr ⟨hx.1, hx.2.2.1, x, rfl, hb⟩).symm

end Published3.BasisCrystal
