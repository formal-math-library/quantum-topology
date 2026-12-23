/-
Chains of surfaces without boundaries and labels.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Invariants

/-!
# Surfaces without boundaries and labels

Every component of a surface has an incoming circle or a free boundary.  So the empty surface is the
only one without either.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_eq_smul_thin`
-/

open CategoryTheory ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open FurtherNotions SurfaceChains

variable {L K : Type u} [CommRing K] {d : ℤ} {α β : OpenClosedBoundary L} {n : ℕ}

/-- A family of thinnest strips and annuli over a simplex of positive dimension is degenerate. -/
theorem surfaceChain_eq_zero_of_isThin {e : BoundaryIso α β} {x : OrientedFamily α β (n + 1)}
    (h : OrientedFamily.IsThin e x) : surfaceChain (ofOriented (K := K) (d := d) x) = 0 :=
  (classEquiv K d α β).injective (by
    rw [classEquiv_surfaceChain, toChain_eq (line_ofOriented x), one_smul, map_zero]
    have hs : x.cls = _ := ((surfaceSystem L).strip_eq h).symm.trans
      ((surfaceCategory L).map_strip (SimplexCategory.σ 0) e).symm
    exact OrientedSimplicialSet.chain_degenerate (hs ▸ SSet.σ_mem_degenerate _ _ _))

/-- Without incoming circles and labels there is only the empty surface. -/
theorem exists_eq_smul_thin [IsEmpty L] (hα : α.numClosed = 0) (c : SurfaceChains (det K d α α)) :
    ∃ r : K, c = r • thin K d (.refl α) := by
  have hp : IsEmpty (Fin α.numClosed ⊕ Fin α.numOpen) :=
    isEmpty_sum.2 ⟨hα ▸ Fin.isEmpty, ⟨fun k => isEmptyElim (α.src k)⟩⟩
  suffices h : (Submodule.span K {thin K d (.refl α)}).mkQ = 0 from
    (Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1
      (LinearMap.congr_fun h c))).imp fun _ => Eq.symm
  refine SurfaceChains.hom_ext fun {n e} x => (Submodule.Quotient.mk_eq_zero _).2 ?_
  have hx : x.1.IsThin (.refl α) := ⟨fun _ p => isEmptyElim p.1, fun b z => by
    rcases x.1.nonempty_boundary b z with ⟨y, -, hy⟩ | ⟨k, -⟩
    exacts [isEmptyElim (x.1.label ⟨y, hy⟩), isEmptyElim (Sum.inl k : Fin _ ⊕ Fin α.numOpen)]⟩
  obtain ⟨o, ho⟩ := PairOrientation.exists_isOne (OrientedFamily.forall_mem_outgoingEnds hx)
  obtain ⟨r, hr⟩ := exists_eq_smul_power (line x) o
  rw [surfaceChain_eq_smul x hr]
  refine Submodule.smul_mem _ r ?_
  cases n with
  | zero =>
    rw [surfaceChain_ofOriented_of_isThin (x := ⟨x.1, o⟩) ⟨hx, ho⟩]
    exact Submodule.mem_span_singleton_self _
  | succ n =>
    rw [surfaceChain_eq_zero_of_isThin (x := ⟨x.1, o⟩) ⟨hx, ho⟩]
    exact zero_mem _

end FurtherNotions.OpenClosedModuli

end
