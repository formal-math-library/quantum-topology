/-
The circles of the vertices at one side are systems on one surface.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.Manifold.ImmersionRetraction

/-!
# Vertices at one side

The Heegaard surfaces of two vertices with the same handlebodies are one surface in the manifold.
So the circles of a vertex are systems on the surface of any stage at its side.

## Main results

* `OneSurface.exists_isSystemPair`: the circles of a vertex on the surface of a stage.
-/

open Set Function Topology HeegaardFloer FloerAnalysis FloerAnalysis.MOV
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.OneSurface

open HeegaardFloer.CurveFamily

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} (A : Stage X.toClosed)

/-- **The circles of a vertex at the side of a stage** are two systems on the surface of the
stage. -/
theorem exists_isSystemPair (hw : A.map '' range A.diagram.w = {X.basepoint})
    (n : FloerVertex X f s) (hg : 0 < n.diagram.genus) (hup : n.diagram.upperBody = A.sideᶜ) :
    ∃ (e : A.diagram.d = n.diagram.genus + 1 - 1)
      (φ : n.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface),
      A.map ∘ φ = n.diagram.inclusion ∧
      A.IsSystemPair (fun i => φ ∘ n.diagram.lower (Fin.cast e i))
        fun i => φ ∘ n.diagram.upper (Fin.cast e i) := by
  set B := n.stage hg with hB
  have hover := n.isOver_stage hg
  have hside : B.side = A.side := compl_injective (hover.upperBody_eq.symm.trans hup)
  obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_of_range_eq B.placed.contMDiff A.placed.contMDiff
    B.placed.isEmbedding A.placed.isEmbedding B.placed.injective_mfderiv A.placed.injective_mfderiv
    (B.placed.range_eq.trans ((congrArg frontier hside).trans A.placed.range_eq.symm))
  have := SmoothEmbedding.isManifold_real B.diagram.Surface
  have := SmoothEmbedding.isManifold_real A.diagram.Surface
  have e : A.diagram.d = n.diagram.genus + 1 - 1 := A.d_eq_genus_add_one_sub_one.trans (congrArg
    (· + 1 - 1) (A.diagram.isOfType.genus_unique (B.diagram.isOfType.of_homeomorph φ.toHomeomorph)))
  have hw' : φ '' range B.diagram.w = range A.diagram.w := by
    refine A.placed.isEmbedding.injective.image_injective ?_
    rw [image_image, hw, ← n.inclusion_basepoint, ← hover.basepoint_eq]
    exact image_congr fun x _ => hφ x
  have hb : ∀ {T : Set X.carrier} {γ : Fin (n.diagram.genus + 1 - 1) → Circle → B.diagram.Surface},
      B.BoundsIn T γ → A.BoundsIn T fun i => φ ∘ γ i := fun h i => by
    rw [range_comp, image_image, image_congr fun x _ => hφ x]
    exact h i
  have g := B.isSystemPair_self
  refine ⟨e, φ, funext hφ, Stage.property_cast e (fun _ a b => A.IsSystemPair a b)
    { card_eq := e.symm
      lower := hw' ▸ g.lower.map φ
      upper := hw' ▸ g.upper.map φ
      crosses := crosses_comp φ (fun i => (g.lower.isSmoothEmbedding i).contMDiff)
        (fun i => (g.upper.isSmoothEmbedding i).contMDiff) g.crosses
      lower_bounds := hb (hside ▸ g.lower_bounds)
      upper_bounds := hb (hside ▸ g.upper_bounds) }⟩

end FurtherTheory.FloerNaturality.OneSurface
