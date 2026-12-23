/-
Analytic data over a diagram whose lower circles are those of a winding frame.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.DiagramData
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesOfDiagrams
import Canon.Lemmas.FloerAnalysis.SURG.FrameTransport
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.StageSurface

/-!
# Analytic data over the diagram of a winding frame

A pointed diagram has analytic data on a surface with a generic complex structure.  The two surfaces
are placed at the same side of the manifold, so a diffeomorphism of positive Jacobian identifies
them, and it carries a winding frame of the lower circles along.

## Main result

* `FurtherProofs.ContactClass.exists_analyticDiagram_of_frame`
-/

open scoped Manifold ContDiff Topology Real
open Set Function Manifold3 HeegaardFloer FloerAnalysis
open FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **Analytic data over the diagram of a winding frame.**  A diffeomorphism of positive Jacobian
carries the frame, the upper circles and the basepoint to those of a diagram with analytic data on
the same handlebodies. -/
theorem exists_analyticDiagram_of_frame {g : ℕ} {H₁ H₂ : Set Y} {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (g + 1 - 1)}
    {β : Fin (g + 1 - 1) → Circle → S} {w : S}
    (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ F.lower i) (fun i => ι ∘ β i)
      (fun _ => ι w) ι) :
    ∃ (D : AnalyticDiagram o) (F' : WindingFrame D.Surface (D.genus + 1 - 1))
      (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
      (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det),
      D.genus = g ∧ D.lowerBody = H₁ ∧ D.upperBody = H₂ ∧ (∀ x, D.inclusion (e x) = ι x) ∧
        F' ≍ F.transport e he ∧ D.lower = F'.lower ∧ D.upper ≍ (fun i => e ∘ β i) ∧
        D.basepoint = e w := by
  obtain ⟨E, rfl, rfl, rfl, hw, hα, hβ⟩ :=
    FloerTheory.exists_analyticDiagram_of_isComplexHeegaardDiagram h
  have hs := E.isDiagram.complexStructure
  have : ConnectedSpace Y := hs.isHeegaardSplitting.connectedSpace
  let M : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  have hd : 0 < E.genus + 1 - 1 := F.μ.pos
  have hside : MOV.IsSide (M := M) (interior E.lowerBody) :=
    BP.isSide_interior_fst (M := M) hs.isHeegaardSplitting hs.contMDiff hs.isEmbedding
      hs.injective_mfderiv hs.range_eq
  have hE := MOV.isPlaced_of_isComplexHeegaardDiagram (M := M) (D := AnalyticBridge.pointed E hd)
    E.isDiagram
  have hS := MOV.isPlaced_of_isComplexHeegaardDiagram (M := M)
    (D := PointedDiagram.ofComplex (a := F.lower) (b := β) (w' := fun _ => w) h hd
      (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl) h
  obtain ⟨e, he, hι⟩ := MOV.exists_diffeomorph_of_isPlaced_isSide hside hS hE
  have hinj := hs.isEmbedding.injective
  refine ⟨E, F.transport e fun x => he x (mem_univ x), e, fun x => he x (mem_univ x), rfl, rfl, rfl,
    hι, HEq.rfl, funext fun i => funext fun t => hinj ?_,
    heq_of_eq (funext fun i => funext fun t => hinj ?_), hinj (hw.trans (hι w).symm)⟩
  · exact (congrFun (congrFun (eq_of_heq hα) i) t).trans (hι _).symm
  · exact (congrFun (congrFun (eq_of_heq hβ) i) t).trans (hι _).symm

end FurtherProofs.ContactClass

end
