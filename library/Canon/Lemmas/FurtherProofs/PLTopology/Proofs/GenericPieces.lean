import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LevelGluing
import Canon.Lemmas.StatementNotions.PLTopology.DecompositionParts

/-!
# Generic levels and gluing decompositions

The parts of a compact piecewise-linear manifold below and above all but finitely many levels of a
piecewise-linear function are manifolds, and so are their preimages in the manifolds and seams of a
gluing decomposition.

## Main results

* `PLTopology.exists_finite_isPiece`: the parts are manifolds.
* `PLTopology.exists_finite_isAdapted`: the parts are adapted to a gluing decomposition.
-/

open Set PLBlob
open scoped Manifold

namespace PLTopology

variable {k : ℕ}

/-- For all but finitely many levels of a piecewise-linear function the parts below and above are
manifolds. -/
theorem exists_finite_isPiece (X : Manifold k) {h : X → ℝ} (hh : PL.IsPLMap 𝓘(ℝ, ℝ) h) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ t ∉ S,
      (∃ (L : Manifold k) (a : L → X), IsPiece a {x | h x ≤ t}) ∧
        ∃ (L : Manifold k) (a : L → X), IsPiece a {x | t ≤ h x} := by
  rcases k with _ | k
  · have := discreteTopology_zero X
    exact ⟨∅, finite_empty, fun t _ ↦ ⟨exists_isPiece_of_isClopen X (isClopen_discrete _),
      exists_isPiece_of_isClopen X (isClopen_discrete _)⟩⟩
  · obtain ⟨S, hS, hS'⟩ := exists_finite_isCover_level X hh
    refine ⟨S, hS, fun t ht ↦ ?_⟩
    obtain ⟨M, M', N, a, b, c, c', hab, ha, hb⟩ := hS' t ht
    exact ⟨⟨M, a, hab.isPL_left, hab.injective_left, ha⟩,
      ⟨M', b, hab.isPL_right, hab.injective_right, hb⟩⟩

/-- The parts below and above all but finitely many levels of a piecewise-linear function are
adapted to a gluing decomposition. -/
theorem exists_finite_isAdapted {M W : Manifold k} (s : GluingSequence M W) {h : W → ℝ}
    (hh : PL.IsPLMap 𝓘(ℝ, ℝ) h) : ∃ S : Set ℝ, S.Finite ∧ ∀ t ∉ S,
      IsAdapted s {x | h x ≤ t} ∧ IsAdapted s {x | t ≤ h x} := by
  induction s with
  | homeo e => exact exists_finite_isPiece _ (isPLMap_comp hh e.isPL)
  | glue g s ih =>
    obtain ⟨S, hS, h₀⟩ := ih hh
    have hp := s.isPL_proj.comp g.isPL_proj
    obtain ⟨S₁, hS₁, h₁⟩ := exists_finite_isPiece _ (isPLMap_comp hh hp)
    obtain ⟨S₂, hS₂, h₂⟩ := exists_finite_isPiece _ (isPLMap_comp hh
      (hp.comp ((Manifold.isPL_incl _).comp g.isPL_fst)))
    refine ⟨S ∪ S₁ ∪ S₂, (hS.union hS₁).union hS₂, fun t ht ↦ ?_⟩
    have h₀ := h₀ t fun h ↦ ht (.inl (.inl h))
    have h₁ := h₁ t fun h ↦ ht (.inl (.inr h))
    have h₂ := h₂ t fun h ↦ ht (.inr h)
    exact ⟨⟨h₀.1, h₁.1, h₂.1⟩, ⟨h₀.2, h₁.2, h₂.2⟩⟩

end PLTopology
