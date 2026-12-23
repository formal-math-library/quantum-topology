/-
Clean projections of pushed links.
-/
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.FloerLinks.MovieDictionary.ClearThird.Push

/-!
# Clean projections

A link whose projection is immersed with transversal double points keeps this property under a
push if the points that move cross the others transversally, and it has no more triple points if
no point that moves is on one.

## Main definitions

* `FloerLinks.ClearThird.IsClean`: the links with such projections.
* `FloerLinks.ClearThird.IsTriple`: three points of a link over one point of the plane.

## Main results

* `FloerLinks.ClearThird.isClean_fingerLink`: pushes that keep the property.
* `FloerLinks.ClearThird.exists_isProjectionOf_iff`: the links with a diagram.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real
open Diagram (PlaneDiagram planeDet SameParam vertProj)
open Knot (Link)

namespace FloerLinks.ClearThird

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin 3) → ℝ} {W : EuclideanSpace ℝ (Fin 3)}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The velocity of the projection of a link. -/
theorem deriv_vertProj (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (l : Fin n) (τ : ℝ) : deriv (fun τ => vertProj (L l τ)) τ = vertProj (deriv (L l) τ) :=
  Diagram.deriv_vertProj_comp ((L.contDiff l).differentiable (by simp) τ)

/-- The projection of the link is immersed with transversal double points. -/
structure IsClean (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Prop where
  velocity : ∀ l τ, vertProj (deriv (L l) τ) ≠ 0
  transversal : ∀ l m τ σ, vertProj (L l τ) = vertProj (L m σ) → ¬SameParam l m τ σ →
    planeDet (vertProj (deriv (L l) τ)) (vertProj (deriv (L m) σ)) ≠ 0

/-- Three different points of the link lie over one point of the plane. -/
structure IsTriple (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (l m o : Fin n) (τ σ ρ : ℝ) : Prop where
  eq₁₂ : vertProj (L l τ) = vertProj (L m σ)
  eq₂₃ : vertProj (L m σ) = vertProj (L o ρ)
  not_sameParam₁₂ : ¬SameParam l m τ σ
  not_sameParam₁₃ : ¬SameParam l o τ ρ
  not_sameParam₂₃ : ¬SameParam m o σ ρ

/-- The links with a diagram. -/
theorem exists_isProjectionOf_iff :
    (∃ D : PlaneDiagram n, D.IsProjectionOf L) ↔
      IsClean L ∧ ∀ l m o τ σ ρ, ¬IsTriple L l m o τ σ ρ := by
  constructor
  · rintro ⟨D, hD⟩
    have h := Reidemeister.isGeneric_of_isProjectionOf hD
    refine ⟨⟨fun l τ => deriv_vertProj L l τ ▸ h.deriv_ne_zero l τ, fun l m τ σ he hne => ?_⟩,
      fun l m o τ σ ρ ht => ?_⟩
    · rw [← deriv_vertProj, ← deriv_vertProj]
      exact h.transversal l m τ σ ⟨he, hne⟩
    · rcases h.no_triple l m o τ σ ρ ht.eq₁₂ ht.eq₂₃ with h | h | h
      exacts [ht.not_sameParam₁₂ h, ht.not_sameParam₂₃ h, ht.not_sameParam₁₃ h]
  · rintro ⟨h, h'⟩
    refine Diagram.exists_isProjectionOf_of_isGeneric L ⟨two_pi_pos, fun l => ?_, fun l τ => ?_,
      fun l τ => ?_, fun l m τ σ hc => ?_, fun l m o τ σ ρ h₁ h₂ => ?_⟩
    · exact (Diagram.vertProjL.contDiff.comp (L.contDiff l)).of_le (by simp)
    · exact congrArg vertProj (L.periodic l τ)
    · rw [deriv_vertProj]
      exact h.velocity l τ
    · rw [deriv_vertProj, deriv_vertProj]
      exact h.transversal l m τ σ hc.1 hc.2
    · by_contra! hn
      exact h' l m o τ σ ρ ⟨h₁, h₂, hn.1, hn.2.2, hn.2.1⟩

/-- A push keeps clean projections if the points that move are immersed and cross the others
transversally. -/
theorem isClean_fingerLink (hL : IsClean L) (h : IsSlow g W) (a : Icc (0 : ℝ) 1)
    (h₁ : ∀ l τ, g (L l τ) ≠ 0 → vertProj (deriv (fingerLink h a L l) τ) ≠ 0)
    (h₂ : ∀ l m τ σ, g (L l τ) ≠ 0 →
      vertProj (fingerLink h a L l τ) = vertProj (fingerLink h a L m σ) → ¬SameParam l m τ σ →
      planeDet (vertProj (deriv (fingerLink h a L l) τ))
        (vertProj (deriv (fingerLink h a L m) σ)) ≠ 0) :
    IsClean (fingerLink h a L) where
  velocity l τ := by
    by_cases h0 : g (L l τ) = 0
    · rw [deriv_fingerLink_of_eq_zero h a h0]
      exact hL.velocity l τ
    · exact h₁ l τ h0
  transversal l m τ σ he hne := by
    by_cases h0 : g (L l τ) = 0
    · by_cases h0' : g (L m σ) = 0
      · rw [deriv_fingerLink_of_eq_zero h a h0, deriv_fingerLink_of_eq_zero h a h0']
        rw [fingerLink_apply, fingerLink_apply, finger_of_eq_zero h0, finger_of_eq_zero h0'] at he
        exact hL.transversal l m τ σ he hne
      · have := h₂ m l σ τ h0' he.symm fun h => hne h.symm
        rw [Reidemeister.planeDet_swap] at this
        exact neg_ne_zero.1 this
    · exact h₂ l m τ σ h0 he hne

/-- Three points over one point that do not move. -/
theorem IsTriple.of_fingerLink (h : IsSlow g W) {a : Icc (0 : ℝ) 1} {l m o : Fin n} {τ σ ρ : ℝ}
    (ht : IsTriple (fingerLink h a L) l m o τ σ ρ) (h₁ : g (L l τ) = 0) (h₂ : g (L m σ) = 0)
    (h₃ : g (L o ρ) = 0) : IsTriple L l m o τ σ ρ := by
  obtain ⟨h₁₂, h₂₃, n₁, n₂, n₃⟩ := ht
  rw [fingerLink_apply, fingerLink_apply, finger_of_eq_zero h₁, finger_of_eq_zero h₂] at h₁₂
  rw [fingerLink_apply, fingerLink_apply, finger_of_eq_zero h₂, finger_of_eq_zero h₃] at h₂₃
  exact ⟨h₁₂, h₂₃, n₁, n₂, n₃⟩

end FloerLinks.ClearThird

end
