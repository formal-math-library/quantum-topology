/-
Modules over a quantum affine algebra of level zero as representations of the quantum loop algebra.
-/
import Canon.Lemmas.QuantumAffine.OfModule
import Canon.Lemmas.QuantumAffine.Transfer.Symmetry

/-!
# Modules of level zero

The quantum loop algebra is the quotient of the quantum affine algebra by the relation `c^{1/2} =
1`. So a module on which `c^{1/2}` is the identity is a representation of the quantum loop algebra.
The proofs give it by the operators of the Drinfeld generators, `QuantumAffine.loopAction`.

## Main results

* `Published2.Links.QuantumLoop.existsUnique_comp_toLoop`: the representation of the quotient.
* `Published2.Links.QuantumLoop.loopAction_eq`: its operators are those of the proofs.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.QuantumLoop

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- A module over the quantum affine algebra on which `c^{1/2}` is the identity is a representation
of the quantum loop algebra in exactly one way. -/
theorem existsUnique_comp_toLoop (hc : ∀ v : V, cHalf C q 1 • v = v) :
    ∃! ρ : QuantumLoop C q →ₐ[ℂ] End ℂ V, ρ.comp (toLoop C q) = Algebra.lsmul ℂ ℂ V :=
  (Loop.existsUnique_comp_toLoop_iff _).2 (LinearMap.ext hc)

/-- **The two representations agree**: on a module over the quantum affine algebra on which
`c^{1/2}` is the identity, the operators of `loopAction` are those by which the generators of the
quantum loop algebra act: `x^±_{i,n}`, and the coefficients `φ^±_{i,±m}` of the Cartan currents. -/
theorem loopAction_eq (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) {ρ : QuantumLoop C q →ₐ[ℂ] End ℂ V}
    (hρ : ρ.comp (toLoop C q) = Algebra.lsmul ℂ ℂ V) (i : I) :
    (∀ n, (loopAction C q V hc hq).xPlus i n = ρ (toLoop C q (x C q 1 i n))) ∧
      (∀ n, (loopAction C q V hc hq).xMinus i n = ρ (toLoop C q (x C q (-1) i n))) ∧
      (∀ m : ℕ, (loopAction C q V hc hq).cartan (.inl (i, m)) = ρ (toLoop C q (phi C q 1 i m))) ∧
      ∀ m : ℕ, (loopAction C q V hc hq).cartan (.inr (i, m)) =
        ρ (toLoop C q (phi C q (-1) i (-m))) := by
  have h := fun a => (DFunLike.congr_fun hρ a).symm
  refine ⟨fun n => h _, fun n => h _, fun m => ?_, fun m => ?_⟩
  · exact (congrArg (fun k => Algebra.lsmul ℂ ℂ V (phi C q 1 i k)) (by simp)).trans (h _)
  · exact (congrArg (fun k => Algebra.lsmul ℂ ℂ V (phi C q (-1) i k)) (by simp)).trans (h _)

end Published2.Links.QuantumLoop
