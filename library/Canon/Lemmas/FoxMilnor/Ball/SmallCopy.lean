/-
A homology ball with a slice knot in its boundary has a homeomorphic copy in the lowest universe.
-/
import Canon.Alexander.Module
import Canon.TopManifold.HomologyBall
import Canon.TopManifold.SliceDisc
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.SingularHomology.UniverseCongr
import Canon.Lemmas.TopManifold.SliceDiscBasic
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A copy of a homology ball in the lowest universe

An integral homology `4`-ball `X` is a compact second countable Hausdorff space, so by Urysohn's
theorem it is homeomorphic to a subspace `X₀` of the Banach space of bounded real sequences, a
type of the lowest universe whatever the universe of `X` is.  With the charts of `X` carried
along the homeomorphism, `X₀` is an integral homology `4`-ball, its boundary is the image of the
boundary of `X`, and a knot in the boundary of `X` that is topologically slice in `X` goes to a
knot in the boundary of `X₀` that is topologically slice in `X₀` and has the same Alexander
polynomials.  Theorems about such knots proved for spaces in `Type` thus hold in every universe.
-/

open scoped Manifold
open AlgebraicTopology

namespace FoxMilnor

/-- For an integral homology `4`-ball `X` of any universe and a knot `K` in its boundary that is
topologically slice in `X`, there are an integral homology `4`-ball `X₀ : Type` and a knot `K₀`
in its boundary that is topologically slice in `X₀`, such that every Alexander polynomial of `K`
is one of `K₀`.  In the proof `X₀` is a copy of `X` among the bounded real sequences and `K₀` is
the image of `K`. -/
theorem exists_small_copy {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (hX : TopManifold.IsIntegralHomologyBall 4 X)
    (K : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → (𝓡∂ 4).boundary X)
    (hK : TopManifold.IsLocallyFlatKnot K)
    (hslice : TopManifold.IsTopologicallySlice (Set.range fun t => (K t : X))) :
    ∃ (X₀ : Type) (_ : TopologicalSpace X₀) (_ : ChartedSpace (EuclideanHalfSpace 4) X₀)
      (K₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → (𝓡∂ 4).boundary X₀),
      TopManifold.IsIntegralHomologyBall 4 X₀ ∧ TopManifold.IsLocallyFlatKnot K₀ ∧
        TopManifold.IsTopologicallySlice (Set.range fun t => (K₀ t : X₀)) ∧
          ∀ Δ : LaurentPolynomial ℤ, Alexander.IsAlexanderPolynomial ↥(Set.range K)ᶜ Δ →
            Alexander.IsAlexanderPolynomial ↥(Set.range K₀)ᶜ Δ := by
  obtain ⟨_, _, _, hpt⟩ := hX
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty X
  -- the copy of `X` among the bounded sequences, with the charts of `X`
  let e : X ≃ₜ Set.range f := hf.toHomeomorph
  let _ : ChartedSpace (EuclideanHalfSpace 4) (Set.range f) := e.symm.chartedSpacePullback
  have hb : ∀ x : X, x ∈ (𝓡∂ 4).boundary X ↔ e x ∈ (𝓡∂ 4).boundary (Set.range f) := by
    intro x
    show (𝓡∂ 4).IsBoundaryPoint x ↔ (𝓡∂ 4).IsBoundaryPoint (e x)
    rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
    show _ ↔ (𝓡∂ 4) (chartAt (EuclideanHalfSpace 4) (e.symm (e x)) (e.symm (e x))) ∈ _
    rw [e.symm_apply_apply]
    rfl
  -- the boundaries correspond, and so do the complements of the knots
  let eb : (𝓡∂ 4).boundary X ≃ₜ (𝓡∂ 4).boundary (Set.range f) := e.subtype hb
  have hc : ∀ y : (𝓡∂ 4).boundary X, y ∈ (Set.range K)ᶜ ↔ eb y ∈ (Set.range (eb ∘ K))ᶜ := by
    intro y
    rw [Set.range_comp, Set.mem_compl_iff, Set.mem_compl_iff, eb.injective.mem_set_image]
  refine ⟨Set.range f, inferInstance, inferInstance, eb ∘ K,
    ⟨e.t2Space, e.symm.secondCountableTopology, e.compactSpace,
      HasHomologyOfPoint.of_homeomorph ℤ e hpt⟩,
    (TopManifold.isLocallyFlatKnot_homeomorph_comp eb).2 hK, ?_,
    fun Δ hΔ => hΔ.of_homeomorph (eb.subtype hc)⟩
  have h := (TopManifold.isTopologicallySlice_image_homeomorph e).2 hslice
  rwa [← Set.range_comp] at h

end FoxMilnor
