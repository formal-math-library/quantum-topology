/-
The exchange of raising and lowering currents in the proofs and in the library.
-/
import Canon.Lemmas.Links2.Proofs.QuantumLoop.Action
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Span
import Canon.Published2.QuantumLoop.Swap

/-!
# The exchange of raising and lowering currents

In the proofs an action by currents becomes one for the inverse parameter when the raising and the
lowering currents change places. For the action of a representation of the quantum loop algebra this
is the action of the representation composed with the official exchange isomorphism.  Every other
action by currents is exchanged by the rule that the official isomorphism follows on the generators.

## Main statements

* `Published2.Links.QuantumLoop.swap_eq`: actions of representations.
* `Published2.Links.QuantumLoop.swap_currents`: all actions by currents.
-/

open Module QuantumAffine QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop

namespace Published2.Links.QuantumLoop

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The action by currents `A` consists of the operators of the representation `ρ` of the quantum
loop algebra. -/
def IsActionOf (A : LoopAction C.cartan C.d q V)
    (ρ : QuantumGroup.QuantumAffine.QuantumLoop C q →ₐ[ℂ] End ℂ V) : Prop :=
  ∀ s i n, rootCurrent A s i n = ρ (toLoop C q (x C q s i n)) ∧
    cartanCurrent A.cartan s i n = ρ (toLoop C q (phi C q s i n))

/-- If `A` is the action of the representation `ρ`, then the exchanged action of the proofs is that
of the composite of the official exchange isomorphism with `ρ`. -/
theorem swap_eq {A : LoopAction C.cartan C.d q V}
    {ρ : QuantumGroup.QuantumAffine.QuantumLoop C q →ₐ[ℂ] End ℂ V} (h : IsActionOf A ρ) :
    IsActionOf A.swap (ρ.comp (Published2.QuantumLoop.swapEquiv C q).toAlgHom) := by
  intro s i n
  have hx : Published2.QuantumLoop.swapEquiv C q (toLoop C q⁻¹ (x C q⁻¹ s i n)) =
      toLoop C q (x C q (-s) i n) := Published2.QuantumLoop.swapHom_xgen C _ s i n
  have hφ : Published2.QuantumLoop.swapEquiv C q (toLoop C q⁻¹ (phi C q⁻¹ s i n)) =
      toLoop C q (phi C q s i n) := Published2.QuantumLoop.swapHom_phiGen C _ s i n
  refine ⟨?_, ?_⟩
  · refine Eq.trans ?_ (congrArg ρ hx).symm
    rw [← (h (-s) i n).1]
    rcases Int.units_eq_one_or s with rfl | rfl <;> rfl
  · exact (h s i n).2.trans (congrArg ρ hφ).symm

/-- **The exchange on every action by currents.**  The official exchange isomorphism takes the
generator `x^s_{i,n}` to `x^{-s}_{i,n}` and `φ^s_{i,n}` to itself.  By the same rule the exchanged
action of the proofs is made from the currents of an arbitrary action `A`, which need not come from a
representation of the quantum loop algebra. -/
theorem swap_currents (A : LoopAction C.cartan C.d q V) (s : ℤˣ) (i : I) (n : ℤ) :
    (Published2.QuantumLoop.swapEquiv C q (toLoop C q⁻¹ (x C q⁻¹ s i n)) =
        toLoop C q (x C q (-s) i n) ∧ rootCurrent A.swap s i n = rootCurrent A (-s) i n) ∧
      Published2.QuantumLoop.swapEquiv C q (toLoop C q⁻¹ (phi C q⁻¹ s i n)) =
        toLoop C q (phi C q s i n) ∧ cartanCurrent A.swap.cartan s i n =
          cartanCurrent A.cartan s i n :=
  ⟨⟨Published2.QuantumLoop.swapHom_xgen C _ s i n, by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rfl⟩,
    Published2.QuantumLoop.swapHom_phiGen C _ s i n, rfl⟩

end Published2.Links.QuantumLoop
