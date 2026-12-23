/-
The lists of cells are the strata of the moduli space of surfaces made of discs and annuli.
-/
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Cellular
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Existence
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Realisation
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Reorientation
import Canon.Lemmas.FurtherNotions.SurfaceStrata.SameList
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Transport

/-!
# The strata of `G(α, β)`

The lists of discs, annuli, nodes and marked boundaries, up to changes of orientation, are the
strata of the space `G(α, β)`, in which two surfaces lie together if their marked and oriented
two-cell complexes are isomorphic.

## Main results

* `FurtherNotions.SurfaceStrata.exists_cell`: the bijection.
-/

open ChainFactorization Set

noncomputable section

namespace FurtherNotions.SurfaceStrata

variable {L : Type*} {α β : OpenClosedBoundary L}

/-- **The strata of `G(α, β)` are the lists of cells up to orientation.**  Every surface in `G(α,
β)` has a list, the class of this list depends only on the point of the moduli space, every list
occurs, and two surfaces have the same class if and only if they lie in the same stratum. -/
theorem exists_cell (hα : α.numClosed = 0) :
    ∃ F : BorderedNodalSurface.cellularModel α β → Quot (@IsReorientation L α β),
      Function.Surjective F ∧
      ∀ (S : BorderedNodalSurface α β) (hS : S.IsCellular),
        (∀ l : {l : CellList α β // l.IsSurface},
          F ⟨.mk S, S, rfl, hS⟩ = Quot.mk _ l ↔ Presents S l.1) ∧
        ∀ (T : BorderedNodalSurface α β) (hT : T.IsCellular),
          F ⟨.mk S, S, rfl, hS⟩ = F ⟨.mk T, T, rfl, hT⟩ ↔ SameStratum S T := by
  have hex (x : BorderedNodalSurface.cellularModel α β) : ∃ l : {l : CellList α β // l.IsSurface},
      ∃ S : BorderedNodalSurface α β, .mk S = x.1 ∧ Presents S l.1 := by
    obtain ⟨_, S, rfl, hS⟩ := x
    obtain ⟨l, hl⟩ := exists_presents hS
    exact ⟨⟨l, hl.isSurface⟩, S, rfl, hl⟩
  choose f U hU hf using hex
  have hF (S : BorderedNodalSurface α β) (hS : S.IsCellular)
      (l : {l : CellList α β // l.IsSurface}) :
      Quot.mk IsReorientation (f ⟨.mk S, S, rfl, hS⟩) = Quot.mk _ l ↔ Presents S l.1 := by
    have h : Presents S (f ⟨.mk S, S, rfl, hS⟩).1 :=
      (congrArg (Quot.lift (Presents · (f ⟨.mk S, S, rfl, hS⟩).1) fun _ _ h => propext
        ⟨(sameStratum_of_iso h).presents, (sameStratum_of_iso h).symm.presents⟩) (hU _)).mp (hf _)
    exact ⟨fun e => (congrArg (Quot.lift (fun l => Presents S l.1) fun _ _ h => propext
      (presents_iff_of_isReorientation h)) e).mp h, fun hl => Quot.eqvGen_sound (h.eqvGen hl)⟩
  refine ⟨fun x => Quot.mk _ (f x), fun q => ?_, fun S hS => ⟨hF S hS, fun T hT => ⟨fun e => ?_,
    fun h => ?_⟩⟩⟩
  · obtain ⟨l, rfl⟩ := q.exists_rep
    obtain ⟨S, hS⟩ := exists_surface_presents hα l.2
    exact ⟨⟨.mk S, S, rfl, hS.isCellular⟩, (hF S hS.isCellular l).2 hS⟩
  · exact ((hF S hS _).1 rfl).sameStratum ((hF T hT _).1 e.symm)
  · exact ((hF T hT _).2 (h.presents ((hF S hS _).1 rfl))).symm

end FurtherNotions.SurfaceStrata
