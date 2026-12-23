/-
The relations of currents in the proofs and Drinfeld's relations.
-/
import Canon.Lemmas.Links2.QuantumLoop.CurrentRelations

/-!
# The relations of currents in the proofs and Drinfeld's relations

The proofs write the relations of the quantum loop algebra for currents and Cartan series in an
algebra with the Serre relations of degree zero only, and name the constant terms of the Cartan
series. In an algebra of finite dimension, and for `q_i` of infinite order, these are Drinfeld's
relations.

## Main statements

* `Published2.Links.QuantumLoop.loopRelations_of_currentRelations`: in every algebra the official
  relations imply those of the proofs.
* `Published2.Links.QuantumLoop.loopRelations_iff`: in finite dimension they are equivalent.
-/

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop
open StatementNotions.MeromorphicTensor

namespace Published2.Links.QuantumLoop

open Published2.QuantumLoop

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A] {k : I → Aˣ}
  {x φ : ℤˣ → I → ℤ → A}

/-- The official relations imply those of the proofs, for the constant terms `k` of the series
`φ⁺`. -/
theorem loopRelations_of_currentRelations (h : CurrentRelations C q φ x)
    (hk : ∀ i, (k i : A) = φ 1 i 0) : LoopRelations C q k x φ := by
  obtain rfl : k = h.unit := funext fun i => Units.ext (hk i)
  exact h.loopRelations

/-- **The relations between currents.** In an algebra of finite dimension, and for `q_i` of infinite
order, the relations of the proofs are the official ones together with the name `k` for the constant
terms of the series `φ⁺`. -/
theorem loopRelations_iff [FiniteDimensional ℂ A] (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    LoopRelations C q k x φ ↔ CurrentRelations C q φ x ∧ ∀ i, (k i : A) = φ 1 i 0 := by
  refine ⟨fun h => ?_, fun h => loopRelations_of_currentRelations h.1 h.2⟩
  obtain ⟨ρ, hρ, hk, hx⟩ := h.exists_algHom hq
  have hφ := loopRelations_series_unique hq (loopRelations_algHom hρ) (by
    convert h using 1
    · exact funext fun i => Units.ext (hk i)
    · exact funext fun s => funext fun i => funext fun n => hx s i n)
  let σ : QuantumGroup.QuantumAffine.QuantumLoop C q →ₐ[ℂ] A :=
    RingQuot.liftAlgHom ℂ ⟨ρ, fun u v huv => by rw [huv.1, huv.2, hρ, map_one]⟩
  have hσ : ∀ a, σ (toLoop C q a) = ρ a := fun a => RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _
  have hσφ : (fun s i n => σ (phiGen C q s i n)) = φ :=
    hφ ▸ funext fun s => funext fun i => funext fun n => hσ _
  have hσx : (fun s i n => σ (xgen C q s i n)) = x :=
    funext fun s => funext fun i => funext fun n => (hσ _).trans (hx s i n)
  refine ⟨hσφ ▸ hσx ▸ currentRelations_phiGen_xgen.map σ, fun i => ?_⟩
  rw [h.φ_zero, Units.val_one, zpow_one]

end Published2.Links.QuantumLoop
