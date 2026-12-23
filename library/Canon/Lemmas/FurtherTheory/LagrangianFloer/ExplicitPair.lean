/-
The explicit chart of the framed Lagrangians.
-/
import Canon.Lemmas.FurtherTheory.SkeinFloer.EmbeddedPair
import Canon.Lemmas.FurtherTheory.SkeinFloer.FramedWords

/-!
# The explicit chart of the framed Lagrangians

The tuples of matrices near the representations of a closed surface form a complex symplectic
manifold, in which the tuples that come from the handlebodies of a Heegaard splitting are two
Lagrangians.
-/

open Set Topology FarTopology.SkeinFloer FurtherTheory.SkeinFloer Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}

/-- **The explicit chart of the framed Lagrangians**, for every base point and all standard
generators of the group of the surface. -/
theorem exists_explicitPair (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (z : ↥(U₀ ∩ U₁))
    (φ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup ↥(U₀ ∩ U₁) z) :
    ∃ (A : LagrangianPair (g * 3)) (m : A.ambient → SurfaceTuple g),
      IsSmoothEmbedding 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) 𝓘(ℂ, SurfaceTuple g) ω m ∧
      range m = twistedNeighbourhood g ∧
      (∀ (x : A.ambient) (v w : TangentSpace 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) x),
        A.form x ![v, w] = twistedSurfaceForm stabilise (m x)
          (mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) 𝓘(ℂ, SurfaceTuple g) m x v)
          (mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) 𝓘(ℂ, SurfaceTuple g) m x w)) ∧
      A.fst.carrier =
        m ⁻¹' factoringTuples ((inclusionMap inter_subset_left z).comp φ.toMonoidHom) ∧
      A.snd.carrier =
        m ⁻¹' factoringTuples ((inclusionMap inter_subset_right z).comp φ.toMonoidHom) := by
  obtain ⟨w₀, w₁, h₀, h₁⟩ := exists_words h z φ
  obtain ⟨A, m, _, _, H⟩ :=
    exists_isEmbeddedPair (SplittingMarking.framedPair ⟨z, φ, w₀, w₁, h₀, h₁⟩)
  exact ⟨A, m, H.isSmoothEmbedding, H.range_eq, H.form_eq, Set.ext H.mem_fst_iff,
    Set.ext H.mem_snd_iff⟩

end FurtherTheory.LagrangianFloer

end
