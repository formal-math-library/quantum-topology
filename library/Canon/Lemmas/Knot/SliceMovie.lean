/-
The movie of a slice surface.
-/
import Canon.Lemmas.Bordism.MorseSurfaceChain
import Canon.Lemmas.Knot.LevelBordism

/-!
# The movie of a slice surface

A slice surface of a knot, moved into general position with respect to the height, is cut by
levels into a movie of plane diagrams from a closed curve without crossings to a diagram of the
knot; the Euler characteristic of the movie is that of the surface.

## Main results

* `Knot.IsSliceSurface.exists_planeMovie`: the movie of a slice surface.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Knot

/-- **The movie of a slice surface.**  A knot `K` of the 3-sphere with a slice surface of
genus `g` is isotopic to the image of a knot `k` of `ℝ³` with a plane diagram `D₁` which is the
last level of a movie of plane diagrams; the first level is a closed curve without crossings,
the Euler characteristic of the movie is `-2 g`, and its surface is connected: every choice of
components of the levels that is respected by the steps is constant. -/
theorem IsSliceSurface.exists_planeMovie
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ} (h : IsSliceSurface K S g) :
    ∃ (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (M : Diagram.PlaneMovie) (D₀ D₁ : Diagram.PlaneDiagram 1),
      K.IsotopicB k.toSphere ∧ D₁.IsDiagramOf k ∧ D₀.crossings = ∅ ∧
      M.level 0 = ⟨1, D₀⟩ ∧ M.level (Fin.last M.length) = ⟨1, D₁⟩ ∧
      M.euler = -2 * (g : ℤ) ∧
      ∀ T : ∀ i, Fin (M.level i).1 → Bool,
        (∀ (i : Fin M.length) a b, (M.step i).Rel a b → T i.castSucc a = T i.succ b) →
        ∀ i a j b, T i a = T j b := by
  obtain ⟨k, W, f, Φ, hK, hemb, hconn, hk, hgen⟩ := h.exists_isMorseEmbedding
  have hne : Nonempty W.carrier := hconn.toNonempty
  obtain ⟨x⟩ := hne
  obtain ⟨N, G, S', t, c, hchain, ⟨X₀, D₀, hX₀, hD₀⟩, htop, heuler, hG⟩ :=
    hemb.exists_isSlabChain k hk x
  obtain ⟨M, Y, hM0, hM1, hMe, -, hMc⟩ := hchain.exists_planeMovie X₀ hG
  obtain ⟨D₁, hY, hD₁⟩ := htop Y
  refine ⟨k, M, D₀, D₁, hK, hD₁, hD₀, hM0.trans hX₀, hM1.trans hY, ?_, hMc⟩
  rw [hMe, heuler, hgen x]

end Knot
