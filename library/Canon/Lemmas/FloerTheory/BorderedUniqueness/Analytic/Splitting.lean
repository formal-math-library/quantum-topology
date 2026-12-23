/-
Topological splittings of a manifold along the punctured surface of a bordered diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Hex.TorusParametrisation

/-!
# Topological splittings along a diagram

What the taming of a bordered diagram gives before anything is smooth.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsTopologicalSplitting`: the splitting.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Topology BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The map `e` puts the surface `S` without the puncture `l 0 1` into the interior, its end at
the puncture, read in the chart `c₀`, going to the circle of the marked disc; there it splits `M`
into the handlebodies `Hα` and `Hβ` with their discs.  Neither smoothness nor a coorientation is
asked. -/
structure IsTopologicalSplitting (φ : ℝ × ℝ → M) {g : ℕ} (S : Set M) (a : Fin g → Circle → M)
    (b : Fin (g + 1) → Circle → M) (l : Fin 2 → Circle → M) (c₀ : OpenPartialHomeomorph S ℂ)
    (e : S → M) (Hα Hβ : Set M) : Prop where
  /-- The punctured surface is in the interior. -/
  isInteriorPoint : ∀ x : S, (x : M) ≠ l 0 1 → (𝓡∂ 3).IsInteriorPoint (e x)
  /-- The punctured surface is embedded. -/
  isEmbedding : IsEmbedding (({x : S | (x : M) ≠ l 0 1}).domRestrict e)
  /-- At the puncture the surface ends in the circle of the marked disc. -/
  continuousOn_end : ContinuousOn (fun v : ℝ × ℝ => if v.2 = 0 then
      torusParametrisation φ (Surface.markedCircle torusCircle v.1)
    else e (c₀.symm ((v.2 : ℂ) * Complex.exp (((π / 4 - 2 * π * v.1 : ℝ) : ℂ) * Complex.I))))
    (Icc 0 1 ×ˢ Ico 0 1)
  /-- The two pieces cover the manifold. -/
  union_eq_univ : Hα ∪ Hβ = univ
  /-- They meet in the surface and its end. -/
  inter_eq : Hα ∩ Hβ = e '' {x : S | (x : M) ≠ l 0 1} ∪
    range fun t => torusParametrisation φ (Surface.markedCircle torusCircle t)
  /-- Their parts of the boundary. -/
  inter_boundary : Hα ∩ range φ = torusParametrisation φ '' Surface.markedComplement torusCircle ∧
    Hβ ∩ range φ = torusParametrisation φ '' Surface.markedDisc torusCircle
  /-- The piece of the β-circles is a handlebody. -/
  upper_handlebody : ∃ f : Hβ ≃ₜ Manifold3.handlebody (g + 1), ∀ y : Hβ,
    (y : M) ∈ Hα ∪ torusParametrisation φ '' Surface.markedDisc torusCircle ↔
      (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (g + 1))
  /-- The piece of the α-curves is a handlebody. -/
  lower_handlebody : ∃ f : Hα ≃ₜ Manifold3.handlebody (g + 2), ∀ y : Hα,
    (y : M) ∈ Hβ ∪ torusParametrisation φ '' Surface.markedComplement torusCircle ↔
      (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (g + 2))
  /-- The β-circles bound discs. -/
  upper_disc : ∀ j, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ Hβ ∧
    (∀ z, F z ∈ Hα ∪ torusParametrisation φ '' Surface.markedDisc torusCircle ↔ ‖(z : ℂ)‖ = 1) ∧
    F '' {z | ‖(z : ℂ)‖ = 1} = e '' {x : S | (x : M) ∈ range (b j)}
  /-- The α-circles bound discs. -/
  lower_disc : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ Hα ∧
    (∀ z, F z ∈ Hβ ∪ torusParametrisation φ '' Surface.markedComplement torusCircle ↔
      ‖(z : ℂ)‖ = 1) ∧
    F '' {z | ‖(z : ℂ)‖ = 1} = e '' {x : S | (x : M) ∈ range (a i)}
  /-- The loops completed by the cores of the handles bound discs. -/
  loop_disc : ∀ s, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ Hα ∧
    (∀ z, F z ∈ Hβ ∪ torusParametrisation φ '' Surface.markedComplement torusCircle ↔
      ‖(z : ℂ)‖ = 1) ∧
    F '' {z | ‖(z : ℂ)‖ = 1} = e '' {x : S | (x : M) ∈ range (l s) \ {l 0 1}} ∪
      torusParametrisation φ '' Surface.handleCore torusCircle s
  /-- The α-curves do not separate the surface. -/
  lower_connected : IsConnected (S \ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)))

end FloerTheory.BorderedUniqueness
