/-
Vertices over one side are linked on their surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CanonicalSystem.Proofs.SurfaceLinks
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceRelations.Proofs.OneSide

/-!
# Vertices over one side

The moves on one Heegaard surface link vertices.  So two vertices of positive genus with one lower
handlebody are linked.

## Main results

* `FurtherProofs.FloerNaturality.areSurfaceLinked_of_lowerBody_eq`: the links.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.MOV FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- **Links are a relation along the moves on one surface.** -/
theorem isSurfaceRelation_areSurfaceLinked (H : Set X.carrier) :
    IsSurfaceRelation H univ univ (AreSurfaceLinked (f := f) (s := s)) where
  trans := .trans
  of_isImage := .of_isImage
  of_joined := .of_joined
  of_diagram_eq hg _ := .of_diagram_eq hg
  of_upper _ _ := .of_upper
  of_lower _ _ := .of_lower

/-- **Vertices of positive genus over one side are linked on their surface.** -/
theorem areSurfaceLinked_of_lowerBody_eq {n n' : FloerVertex X f s} (hg : 0 < n.diagram.genus)
    (h : n.diagram.lowerBody = n'.diagram.lowerBody) : AreSurfaceLinked n n' := by
  refine (isSurfaceRelation_areSurfaceLinked _).of_hasCirclesIn (fun A hside _ hw => ?_) hg
    ⟨h, mem_univ _, mem_univ _⟩ ⟨rfl, mem_univ _, mem_univ _⟩
  have hwound : HasWoundSystems A f s univ univ := by
    intro avoid hfin hwa β hβ _ m α hα P hP
    obtain ⟨β', h'⟩ := A.exists_isWoundRound hside hw hfin hwa hβ (fun k => (hα k).1) hP f s
    exact ⟨β', mem_univ _, h'⟩
  refine ⟨hwound, hwound, fun a b ha _ _ _ hfin O hO hsub => ?_⟩
  have hS : Surface.IsOfType A.diagram.Surface A.diagram.d 0 0 := by
    have h := A.diagram.isOfType
    have e := A.d_eq_genus_add_one_sub_one
    rwa [show A.diagram.genus = A.diagram.d by omega] at h
  have := A.diagram.isOfType.compactSpace
  have := A.diagram.isOfType.connectedSpace
  obtain ⟨K, hKO, -, ψ, hψ, hψa, hgen⟩ :=
    (MarkedSurface.refl A.diagram.Surface).exists_isotopy_isInGeneralPosition hS
      ha.isSmoothEmbedding ha.disjoint hfin hO hsub
  exact ⟨ψ, ⟨hψ.contMDiff, hψ.apply_zero, fun t x hx => hψ.eq_of_notMem t x fun h => hx (hKO h),
    fun _ _ h => h.elim⟩, hψa, mem_univ _, hgen⟩

end FurtherProofs.FloerNaturality

end
