import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceIdentification
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Lemmas.Links2.Proofs.DiagramStage.Equiv

/-!
# Stages carried along by isotopies

A stage of the proofs is carried to another one by a diffeomorphism of the manifold isotopic to the
identity exactly when the official embedded diagrams of the two stages are ambient isotopic.

## Main statements

* `Published2.Links.DiagramStage.isCarried_iff`
-/

open Set FloerAnalysis
open scoped Manifold ContDiff

namespace Published2.Links.DiagramStage

open HeegaardDiagram

/-- The circles of a family after an injective map. -/
theorem range_range_comp {X Y ι : Type*} (f : X → Y) (γ : ι → Circle → X) :
    (range fun i => range (f ∘ γ i)) = image f '' range fun i => range (γ i) := by
  rw [← range_comp]
  exact congrArg range (funext fun i => range_comp f (γ i))

variable {M : Canon.ClosedOrientedManifold 3} {A B : MOV.Stage M}

/-- **Carried stages.** The diffeomorphisms isotopic to the identity of the manifold carry one stage
to another exactly when the embedded diagrams of the stages are ambient isotopic. -/
theorem isCarried_iff (hA : MOV.IsSide A.side) (hB : MOV.IsSide B.side) :
    MOV.Stage.IsCarried A B ↔ (ofStage A hA).IsAmbientIsotopic ∅ (ofStage B hB) := by
  constructor
  · rintro ⟨F, φ, hF, ⟨-, hl, hu, hw⟩, hside, hmap⟩
    obtain ⟨Ψ, hΨ, h0, h1⟩ := hF.exists_family
    obtain ⟨G, hG⟩ := AmbientIsotopy.exists_stage_eq Ψ hΨ h0
    obtain rfl : G.stage 1 = F := by rw [hG]; exact Diffeomorph.ext h1
    have hcirc : ∀ {c : Fin A.diagram.d → Circle → A.diagram.Surface}
        {c' : Fin B.diagram.d → Circle → B.diagram.Surface},
        range (fun i => range (φ ∘ c i)) = range (range ∘ c') →
        (range fun i => range (G.stage 1 ∘ A.map ∘ c i)) = range fun i => range (B.map ∘ c' i) :=
      fun {c c'} h => by
        simp only [← Function.comp_assoc (G.stage 1), ← hmap]
        rw [range_range_comp B.map c', show (range fun i => range (c' i)) = _ from h.symm,
          ← range_range_comp]
        rfl
    refine ⟨G, fun _ _ h => h.elim, ?_, ?_, hcirc hl, hcirc hu, ?_⟩
    · show _ '' closure A.side = closure B.side
      rw [← hside]
      exact (G.stage 1).toHomeomorph.image_closure _
    · show _ '' A.sideᶜ = B.sideᶜ
      rw [← hside, image_compl_eq (f := G.stage 1) (G.stage 1).bijective]
    · show range (G.stage 1 ∘ A.map ∘ A.diagram.w) = range (B.map ∘ B.diagram.w)
      rw [← Function.comp_assoc, ← hmap, range_comp B.map, ← hw, ← range_comp, ← range_comp]
      rfl
  · rintro ⟨G, -, hl, hu, hcl, hcu, hw⟩
    have hF : Manifold.IsSmoothlyIsotopicRefl (G.stage 1) :=
      .of_family G.contMDiff_stage (fun x => by rw [G.stage_zero]; rfl) fun _ => rfl
    have hside : G.stage 1 '' A.side = B.side := by
      rw [← compl_inj_iff, ← image_compl_eq (f := G.stage 1) (G.stage 1).bijective]
      exact hu
    obtain ⟨φ, hφ, hmap⟩ := Link.exists_identification_of_isSide hB
      (hside ▸ A.placed.map (G.stage 1) (MOV.isOrientationPreserving_of_isotopic hF)) B.placed
    have hmap' : B.map ∘ φ = G.stage 1 ∘ A.map := funext hmap
    have hinj := B.placed.isEmbedding.injective.image_injective
    have hcirc : ∀ {c : Fin A.diagram.d → Circle → A.diagram.Surface}
        {c' : Fin B.diagram.d → Circle → B.diagram.Surface},
        (range fun i => range (G.stage 1 ∘ A.map ∘ c i)) = (range fun i => range (B.map ∘ c' i)) →
        range (fun i => range (φ ∘ c i)) = range (range ∘ c') := fun {c c'} h => by
      simp only [← Function.comp_assoc (G.stage 1), ← hmap'] at h
      refine hinj.image_injective ?_
      rw [← range_range_comp]
      exact h.trans (range_range_comp B.map c')
    refine ⟨G.stage 1, φ, hF, ⟨hφ, hcirc hcl, hcirc hcu, hinj ?_⟩, hside, hmap'⟩
    rw [← range_comp, ← range_comp, ← Function.comp_assoc, hmap', ← range_comp B.map]
    exact hw

end Published2.Links.DiagramStage
