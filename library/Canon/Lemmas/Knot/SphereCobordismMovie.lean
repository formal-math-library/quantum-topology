/-
The movie of a knot cobordism in the 3-sphere.
-/
import Canon.Lemmas.Knot.CircleBordismMovie
import Canon.Lemmas.Knot.SphereCobordismMorse

/-!
# The movie of a knot cobordism in the 3-sphere

A connected knot cobordism of genus `g` with Morse height is moved off a point of the sphere and
cut by regular levels into a movie of plane diagrams.

## Main results

* `Knot.SphereCobordism.exists_planeMovie`: the movie, of Euler characteristic `-2 g`, connected,
  with no more deaths than the cobordism has maxima.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot.SphereCobordism

/-- **The movie of a knot cobordism.**  A connected knot cobordism of genus `g` from `K` to `K'`
with Morse height gives knots `k` and `k'` of `ℝ³`, with images isotopic to `K` and `K'`, and a
movie of plane diagrams from a diagram of `k` to one of `k'` of Euler characteristic `-2 g`: a
choice of components of the levels respected by the steps is constant, and the steps at which a
component ends are at most as many as the local maxima of the cobordism. -/
theorem exists_planeMovie {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (C : SphereCobordism K K') {g : ℕ} (hg : C.HasGenus g) (hM : C.IsMorse) :
    ∃ (k k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (M : Diagram.PlaneMovie) (D₀ D₁ : Diagram.PlaneDiagram 1),
      K.IsotopicB k.toSphere ∧ K'.IsotopicB k'.toSphere ∧ M.level 0 = ⟨1, D₀⟩ ∧
      M.level (Fin.last M.length) = ⟨1, D₁⟩ ∧ D₀.IsDiagramOf k ∧ D₁.IsDiagramOf k' ∧
      M.euler = -2 * (g : ℤ) ∧
      (∀ T : ∀ i, Fin (M.level i).1 → Bool,
        (∀ (i : Fin M.length) a b, (M.step i).Rel a b → T i.castSucc a = T i.succ b) →
        ∀ i a j b, T i a = T j b) ∧
      (Nat.card {i // ∃ a, ∀ b, ¬ (M.step i).Rel a b} : ℕ∞) ≤ C.maxima.encard := by
  obtain ⟨k, k', W, f, Φ, ε, hε, hk, hk', hemb, hconn, hΦ, -, hk₀, hk₁, hgen, hmax⟩ :=
    C.exists_isMorseEmbedding hg hM
  obtain ⟨x⟩ := hconn.toNonempty
  obtain ⟨M, D₀, D₁, h0, h1, hD₀, hD₁, he, hT, hd⟩ :=
    hemb.exists_planeMovie hε hΦ k k' hk₀ hk₁ x
  exact ⟨k, k', M, D₀, D₁, hk, hk', h0, h1, hD₀, hD₁, he.trans (by rw [hgen x]), hT,
    hd.trans hmax⟩

end Knot.SphereCobordism
