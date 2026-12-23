/-
Existence of surfaces that turn intervals into circles.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.BlockCell
import Canon.Lemmas.FurtherNotions.CircleCap.Cap
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenChains
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Roof

/-!
# Annuli over intervals

Every boundary type has a surface that consists of strips and of annuli from intervals to its
circles.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_isAnnulusChain`
* `FurtherNotions.OpenClosedModuli.exists_isAnnulusChain_circle`: the annulus from an interval to a
  circle.
-/

open ChainFactorization CategoryTheory Set StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open CircleCap CircleCapping

variable (K : Type u) [Field K] (d : ℤ) {L : Type u} {α : OpenClosedBoundary L} {γ : OpenBoundary L}

/-- Annuli over intervals, and strips, exist for every boundary type. -/
theorem exists_isAnnulusChain (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen)
    (hc : ∀ k, γ.1.src (e (.inl k)) = γ.1.tgt (e (.inl k)))
    (he : ∀ k, γ.1.src (e (.inr k)) = α.src k ∧ γ.1.tgt (e (.inr k)) = α.tgt k) :
    ∃ x : SurfaceChains (det K d γ.1 α), IsAnnulusChain (range fun k => e (.inl k)) x := by
  obtain ⟨W, g, hW⟩ := exists_isPrecapping e hc (fun k => (he k).1) fun k => (he k).2
  obtain ⟨o⟩ := nonempty_orientation W
  exact ⟨(classEquiv K d γ.1 α).symm (OrientedSimplicialSet.chain K d (OrientedFamily.cls ⟨W, o⟩)),
    ⟨W, o⟩, e, g, hW, rfl, LinearEquiv.apply_symm_apply _ _⟩

/-- The annulus from an interval to a circle. -/
theorem exists_isAnnulusChain_circle [CharZero K] (b : L) :
    ∃ x : (⟨capInterval b⟩ : OpenClosedChains K d L) ⟶ ⟨circleBoundary L⟩,
      IsAnnulusChain (γ := ⟨capInterval b, rfl⟩) univ x := by
  obtain ⟨x, hx⟩ := exists_isAnnulusChain K d (α := circleBoundary L) (γ := ⟨capInterval b, rfl⟩)
    (Equiv.sumEmpty (Fin 1) (Fin 0)) (fun _ => rfl) fun k => k.elim0
  exact ⟨x, (range_eq_univ.2 fun k => ⟨k, rfl⟩ : range (fun k : Fin 1 => k) = univ) ▸ hx⟩

end FurtherNotions.OpenClosedModuli

end
