import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.StageChain
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.FlowMovable
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceIdentification

/-!
# Diagrams over a stage as pointed diagrams

A diagram with analytic data over a stage at a side and the stage itself are placed at one side of
the manifold.  So their surfaces are identified, over the manifold and keeping orientations, by a
pointed diffeomorphism, along which the Floer theory of the one is compared with that of the other
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 7).

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.MOV.exists_diffeomorph_of_isPlaced_isSide`: two surfaces
  placed at one side.
* `FurtherProofs.DInvariant.HeegaardFloer.IsDiagramOverStage.exists_pointedDiffeomorphism`: the
  identification. -/

open scoped Manifold ContDiff

open Set Function

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.MOV

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV

open FurtherProofs.DInvariant

variable {M : Canon.ClosedOrientedManifold 3} {D D' : PointedDiagram}

/-- The identifications of two surfaces placed at one side differ by an orientation preserving
diffeomorphism. -/
theorem exists_diffeomorph_of_isPlaced_isSide {U K K' : Set M.carrier} (hU : IsSide U)
    {e : D.Surface → M.carrier} {e' : D'.Surface → M.carrier} (h : IsPlaced D K U e)
    (h' : IsPlaced D' K' U e') :
    ∃ φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface,
      IsOrientationPreservingOn φ univ ∧ ∀ x, e' (φ x) = e x := by
  obtain ⟨N, hN⟩ := hU
  obtain ⟨g, hg, hgU⟩ :=
    FurtherProofs.SmallFacts.exists_diffeomorph_of_isFlowMovable hN.symm
  obtain ⟨φ, hφ, he⟩ := exists_diffeomorph_of_isPlaced N (hgU ▸ h.map g hg) (hgU ▸ h'.map g hg)
  exact ⟨φ, hφ, fun x => g.injective (he x)⟩

end FurtherProofs.DInvariant.FloerAnalysis.MOV

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV FurtherProofs.DInvariant.FloerAnalysis.MOV

variable {M : Canon.ClosedOrientedManifold 3}
  {X : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)} {A : Stage M}

/-- **The pointed diagram of a diagram over a stage is that of the stage**, by a diffeomorphism
that commutes with the maps to the manifold. -/
theorem IsDiagramOverStage.exists_pointedDiffeomorphism (h : IsDiagramOverStage X A)
    (hside : IsSide A.side) (hd : 0 < X.genus + 1 - 1) :
    ∃ e : (AnalyticBridge.pointed X hd).Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface,
      (AnalyticBridge.pointed X hd).IsPointedDiffeomorphism A.diagram e ∧
        ∀ x, A.map (e x) = X.inclusion x := by
  obtain ⟨-, -, h2, hl, hu, hw⟩ := h
  have hs := X.isDiagram.complexStructure.isHeegaardSplitting
  have hpl := (Stage.ofDiagram (D := AnalyticBridge.pointed X hd) rfl X.isDiagram).placed
  have hU : (Stage.ofDiagram (D := AnalyticBridge.pointed X hd) rfl X.isDiagram).side = A.side := by
    show interior X.lowerBody = A.side
    rw [interior_fst_eq hs, h2, compl_compl]
  obtain ⟨φ, hφ, he⟩ := exists_diffeomorph_of_isPlaced_isSide hside (hU ▸ hpl) A.placed
  have hinj := A.placed.isEmbedding.injective
  have push : ∀ {n m : ℕ} (c : Fin n → Circle → X.Surface)
      (a : Fin m → Circle → A.diagram.Surface),
      (range fun i => range (X.inclusion ∘ c i)) = (range fun i => range (A.map ∘ a i)) →
      (range fun i => range (φ ∘ c i)) = range (range ∘ a) := fun c a hca => by
    refine hinj.image_injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    refine ((congrArg range (funext fun i => ?_)).trans hca).trans
      (congrArg range (funext fun i => range_comp A.map (a i)))
    exact ((range_comp A.map (φ ∘ c i)).symm.trans (congrArg range (funext fun t => he (c i t))) :)
  refine ⟨φ, ⟨hφ, push _ _ hl, push _ _ hu, ?_⟩, he⟩
  have hsub : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
  refine hinj.image_injective ?_
  rw [← range_comp, ← range_comp, ← range_comp]
  ext y
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨Fin.cast A.k_eq_one.symm 0, (hw _).trans (he _).symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨0, (he _).trans (hw m).symm⟩

end FurtherProofs.DInvariant.HeegaardFloer

end
