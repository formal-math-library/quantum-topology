/-
Deformations of ribbon diagrams over the square and over the open square of the plane.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Data
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.RibbonGraph.Deformation

/-!
# Deformations over the square

A ribbon diagram over the square is one over the open square of the plane.  The smooth deformations
through ribbon diagrams are the same in both senses.

## Main result

* `FurtherNotions.SurfaceDeformation.isDeformationStep_toSurface_iff`
-/

noncomputable section

open CategoryTheory RibbonGraphB
open FurtherNotions.RibbonGraphB.SurfaceDiagram (IsDeformationStep)
open scoped Manifold ContDiff

universe v u

namespace FurtherNotions.SurfaceDeformation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A family of vectors of the plane is smooth if the points and the vectors are. -/
theorem contMDiffOn_tangent_plane_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set E} {p w : E → ℝ × ℝ} : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun s => (⟨p s, w s⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) T ↔
        ContDiffOn ℝ ∞ p T ∧ ContDiffOn ℝ ∞ w T := by
  simp only [ContMDiffOn, Bundle.contMDiffWithinAt_totalSpace, trivializationAt_model_space_apply,
    contMDiffWithinAt_iff_contDiffWithinAt, forall_and, ContDiffOn]

/-- The deformations over the open square of the plane are those over the square. -/
theorem isDeformationStep_toSurface_iff {F G : Diagram A B} :
    IsDeformationStep F.toSurface G.toSurface ↔ F.IsDeformationStep G := by
  constructor
  · rintro ⟨γ, ν, κ, h, hS, h0, h1⟩
    let φ : FurtherNotions.RibbonGraphB.SurfaceDiagram.Data C (ℝ × ℝ) →
        Σ Γ : RibbonGraphB, Γ.Colouring C × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
          (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) := fun d =>
      ⟨d.1, d.2.1, fun r s => ((d.2.2.1 r s).1.1, (d.2.2.1 r s).1.2, (d.2.2.1 r s).2), d.2.2.2.1,
        fun c q => ((d.2.2.2.2 c q).1.1, (d.2.2.2.2 c q).1.2, (d.2.2.2.2 c q).2)⟩
    refine ⟨fun r p => ((γ r p).1.1, (γ r p).1.2, (γ r p).2), ν,
      fun c p => ((κ c p).1.1, (κ c p).1.2, (κ c p).2), fun r => ?_, fun r => ?_, fun c => ?_,
      fun t ht => ?_, congrArg φ h0, congrArg φ h1⟩
    · have := contMDiffOn_iff_contDiffOn.1 (h.strand r).1
      exact this.fst.prodMk (this.snd.prodMk (h.strand r).2)
    · have := (contMDiffOn_tangent_plane_iff.1 (h.framing r).1).2
      exact this.fst.prodMk (this.snd.prodMk (h.framing r).2)
    · have := contMDiffOn_iff_contDiffOn.1 (h.plaque c).1
      exact this.fst.prodMk (this.snd.prodMk (h.plaque c).2)
    · obtain ⟨S, hS⟩ := hS t ht
      exact ⟨S.ofSurface, congrArg φ hS⟩
  · rintro ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩
    let ψ : (Σ Γ : RibbonGraphB, Γ.Colouring C × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
        (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) →
      FurtherNotions.RibbonGraphB.SurfaceDiagram.Data C (ℝ × ℝ) := fun d =>
      ⟨d.1, d.2.1, fun r s => (((d.2.2.1 r s).1, (d.2.2.1 r s).2.1), (d.2.2.1 r s).2.2), d.2.2.2.1,
        fun c q => (((d.2.2.2.2 c q).1, (d.2.2.2.2 c q).2.1), (d.2.2.2.2 c q).2.2)⟩
    refine ⟨fun r p => (((γ r p).1, (γ r p).2.1), (γ r p).2.2), ν,
      fun c p => (((κ c p).1, (κ c p).2.1), (κ c p).2.2), ⟨fun r => ⟨?_, (hγ r).snd.snd⟩,
      fun r => ⟨?_, (hν r).snd.snd⟩, fun c => ⟨?_, (hκ c).snd.snd⟩⟩,
      fun t ht => ?_, congrArg ψ h0, congrArg ψ h1⟩
    · exact contMDiffOn_iff_contDiffOn.2 ((hγ r).fst.prodMk (hγ r).snd.fst)
    · exact contMDiffOn_tangent_plane_iff.2 ⟨(hγ r).fst.prodMk (hγ r).snd.fst,
        (hν r).fst.prodMk (hν r).snd.fst⟩
    · exact contMDiffOn_iff_contDiffOn.2 ((hκ c).fst.prodMk (hκ c).snd.fst)
    · obtain ⟨S, hS⟩ := hS t ht
      exact ⟨S.toSurface, congrArg ψ hS⟩

end FurtherNotions.SurfaceDeformation
