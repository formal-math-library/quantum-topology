/-
Strips as annuli and caps.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.IncomingCircles
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Roof

/-!
# Strips as annuli and caps

Boundaries without circles need neither annuli nor caps: the identity consists of strips alone.

## Main results

* `FurtherNotions.OpenClosedModuli.isAnnulusChain_id`, `FurtherNotions.CircleCapping.isCapChain_id`: the
  identities of the chains on moduli spaces.
* `FurtherNotions.CircleCap.isCaps_surfaceId`: the identities of the cellular category.
* `FurtherNotions.OpenClosedModuli.IsAnnulusChain.mem`: annuli over incoming intervals have degree zero.
-/

open CategoryTheory ChainFactorization Set StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

open OpenClosedModuli (OrientedFamily classEquiv_thin)
open FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily (IsThin outPoint)

variable {L : Type u} {α : OpenClosedBoundary L} {γ : OpenBoundary L}

/-- The thinnest strips cap a boundary without circles. -/
theorem isCapping_of_isThin [IsEmpty (Fin γ.1.numClosed)] {S : OpenClosedFamily γ.1 γ.1 0}
    (hS : IsThin (.refl γ.1) S) :
    IsCapping S (Equiv.emptySum _ _) isEmptyElim where
  isLocalDiffeomorphAt := isEmptyElim
  holomorphic _ := isEmptyElim
  eq_of_eq := isEmptyElim
  ne_incoming := isEmptyElim
  mem_range b p := by
    obtain ⟨⟨k | k, z⟩, h⟩ := hS.2 b p
    exacts [isEmptyElim k, .inr ⟨k, z, h⟩]
  incoming_closed := isEmptyElim
  outgoing_closed := isEmptyElim
  outgoing_open k b z := hS.1 b ⟨.inr k, z⟩

/-- The thinnest strips, read backwards. -/
theorem isThin_turnFamily {S : OpenClosedFamily α α 0} (hS : IsThin (.refl α) S)
    (h : IsTurnable S) : IsThin (.refl (turned α)) (turnFamily S h) := by
  have hp (b : ExtendedSimplex 0) (k : Fin α.numClosed ⊕ Fin α.numOpen) (z : collar k) :
      S.outgoing k b z = S.incoming k b z :=
    (congrArg (outPoint S b) (OpenClosedModuli.EndPoint.map_refl ⟨k, z⟩)).symm.trans (hS.1 b ⟨k, z⟩)
  refine ⟨fun b p => ?_, fun b x => ?_⟩
  · rw [OpenClosedModuli.EndPoint.map_refl]
    exact (hp b p.1 (turnCollar p.2)).symm
  · obtain ⟨p, rfl⟩ := hS.2 b x
    exact ⟨⟨p.1, turnCollar p.2⟩, (congrArg (S.outgoing p.1 b) (turnCollar_turnCollar p.2)).trans
      (hp b p.1 p.2)⟩

variable (K : Type u) [Field K] [CharZero K] (d : ℤ)

/-- The identities are capping surfaces. -/
theorem isCapChain_id (γ : OpenBoundary L) :
    IsCapChain (β := γ) ∅ (𝟙 (⟨γ.1⟩ : OpenClosedModuli.OpenClosedChains K d L)) := by
  have := OpenClosedFamily.isEmpty_closed γ
  obtain ⟨S, hS⟩ := OrientedFamily.exists_isThin 0 (.refl γ.1)
  exact ⟨S, _, _, isCapping_of_isThin hS.1, range_eq_empty _, (classEquiv_thin _).trans
    (congrArg _ ((OpenClosedModuli.surfaceSystem L).strip_eq hS))⟩

end FurtherNotions.CircleCapping

namespace FurtherNotions.OpenClosedModuli

open CircleCapping

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

variable (K d) in
/-- The identities turn open boundaries into themselves. -/
theorem isAnnulusChain_id (γ : OpenBoundary L) :
    IsAnnulusChain (γ := γ) ∅ (𝟙 (⟨γ.1⟩ : OpenClosedChains K d L)) := by
  have := OpenClosedFamily.isEmpty_closed γ
  have : IsEmpty (Fin (turnedOpen γ).1.numClosed) := OpenClosedFamily.isEmpty_closed γ
  obtain ⟨S, hS⟩ := OrientedFamily.exists_isThin 0 (.refl γ.1)
  exact ⟨S, _, _, ⟨isTurnable_of_open S.1, isCapping_of_isThin (γ := turnedOpen γ)
    (isThin_turnFamily hS.1 _)⟩, range_eq_empty _, (classEquiv_thin _).trans
      (congrArg _ ((surfaceSystem L).strip_eq hS))⟩

omit [CharZero K] in
/-- Annuli over incoming intervals have degree `0`. -/
theorem IsAnnulusChain.mem {α : OpenClosedBoundary L} {γ : OpenBoundary L}
    {I : Set (Fin γ.1.numOpen)} {x : SurfaceChains (det K d γ.1 α)} (h : IsAnnulusChain I x) :
    x ∈ SurfaceChains.ofDegree (det K d γ.1 α) 0 := by
  obtain ⟨w, e, g, hw, -, hx⟩ := h
  have h := OrientedSimplicialSet.chain_mem (K := K) (d := d) w.cls
  rw [OrientedFamily.degree_cls, hw.degree_eq, ← hx, mul_zero] at h
  exact mem_ofDegree_iff.2 h

end FurtherNotions.OpenClosedModuli

namespace FurtherNotions.CircleCap

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) {L : Type u} {α : OpenClosedBoundary L}

/-- The identities of open boundaries consist of strips. -/
theorem isCaps_surfaceId (b : L) (h : α.numClosed = 0) : IsCaps b ∅ 0 (surfaceId K d α) :=
  ⟨α, h, ((isRenumbering_swap surfaceId_mem surfaceId_mem).trans
    (isRenumbering_empty ∅ univ (surfaceId K d α))).symm⟩

end FurtherNotions.CircleCap
