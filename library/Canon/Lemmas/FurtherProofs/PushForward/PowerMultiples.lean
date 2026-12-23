/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PowerMap
import Canon.Lemmas.FurtherProofs.PushForward.RepAction

/-!
# Exterior products of multiples of one class

The exterior product of multiples of one class by representations is a multiple of its exterior
power, by the exterior product of the representations.

## Main results

* `FurtherProofs.PushForward.exists_repAct_power`
-/

noncomputable section

open KTheory KTheory.CompactOperatorBundle

namespace FurtherProofs.PushForward

open KTheory.ConjugationTwisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- **Products of restrictions** of multiples of two classes are multiples of the product. -/
theorem eq_repAct_of_isProduct
    {G G₁ G₂ X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [CompactSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [CompactSpace G₂]
    [TopologicalSpace X₁] [MulAction G₁ X₁] [ContinuousSMul G₁ X₁]
    [TopologicalSpace X₂] [MulAction G₂ X₂] [ContinuousSMul G₂ X₂]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P₁] [MulAction G₁ P₁] [TopologicalSpace P₂] [MulAction G₂ P₂]
    [TopologicalSpace P] [MulAction G P]
    {τ₁ : CompactOperatorBundle G₁ X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G₂ X₂ H₂ P₂}
    {τ : CompactOperatorBundle G X H P} {φ : G →ₜ* G₁} {ψ : G →ₜ* G₂}
    {f : EquivariantMap G (Along φ X₁ × Along ψ X₂) X}
    {μ : Pairing (τ₁.along φ) (τ₂.along ψ) τ f} {x x' : equivariantK0 τ₁.action}
    {y y' : equivariantK0 τ₂.action} {z z' : equivariantK0 τ.action}
    {r : equivariantK0 (1 : G₁ →* (ℂ →ₐ[ℂ] ℂ))} {s : equivariantK0 (1 : G₂ →* (ℂ →ₐ[ℂ] ℂ))}
    (hx : x' = repAct r x) (hy : y' = repAct s y)
    (h : μ.IsProduct (τ₁.alongK0 φ x) (τ₂.alongK0 ψ y) z)
    (h' : μ.IsProduct (τ₁.alongK0 φ x') (τ₂.alongK0 ψ y') z') :
    z' = repAct (repAct (repRestrict (map_continuous φ) r)
      (repRestrict (map_continuous ψ) s)) z := by
  have h₁ := h.repAct_repAct (repRestrict (map_continuous φ) r) (repRestrict (map_continuous ψ) s)
  rw [← alongK0_repAct, ← alongK0_repAct, ← hx, ← hy] at h₁
  exact h'.unique h₁

variable {G H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P} {d : ℕ}

/-- **Exterior products of multiples of one class** are multiples of its power. -/
theorem exists_repAct_power (T : PowerSystem τ d) {x₁ : τ.TwistedKDegree d} {k : ℕ}
    {x : Fin k → τ.TwistedKDegree d} {r : Fin k → equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))}
    (hx : ∀ i, (x i).val = repAct (r i) x₁.val) {z E : T.CirclesK k} (hz : T.IsPowerClass k x z)
    (hE : T.IsPowerClass k (fun _ => x₁) E) :
    ∃ r' : equivariantK0 (1 : (Fin k → G) →* (ℂ →ₐ[ℂ] ℂ)), z.val = repAct r' E.val ∧
      ∀ t : Fin k → G, equivariantK0.character t r' = ∏ i, equivariantK0.character (t i) (r i) := by
  induction k with
  | zero =>
    obtain ⟨M, hM⟩ := exists_powerMultilinearMap T 0
    have h : z = E := by rw [(hM _ _).1 hz, (hM _ _).1 hE, Subsingleton.elim x]
    exact ⟨repOne _, by rw [h, repAct_repOne], fun t => (character_repOne t).trans (by simp)⟩
  | succ k ih =>
    obtain ⟨w, hw, hwz⟩ := hz
    obtain ⟨w', hw', hwE⟩ := hE
    obtain ⟨r', hr', hc⟩ := ih (fun i => hx i.castSucc) hw hw'
    let φ := powerHom G (Fin.castSucc (n := k))
    let ψ := factorHom G (Fin.last k)
    refine ⟨repAct (repRestrict (map_continuous φ) r')
      (repRestrict (map_continuous ψ) (r (Fin.last k))),
      eq_repAct_of_isProduct hr' (hx _) hwE hwz, fun t => ?_⟩
    rw [character_repAct, character_repRestrict, character_repRestrict, Fin.prod_univ_castSucc]
    exact congrArg (· * _) (hc _)

end FurtherProofs.PushForward
