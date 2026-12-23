/-
Flat edges of a surface in Euclidean 3-space and smooth families of diffeomorphisms.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Flat edges

* `Knot.halfPlane c T W`: the closed half-plane through `c` with edge direction `T` and inward
  direction `W`.
* `Knot.IsDiffeoFamily ψ`: a smooth family of diffeomorphisms of `ℝ³` starting at the identity;
  such families compose (`Knot.IsDiffeoFamily.trans`).
* `Knot.IsFlatEdge L F j c T W ρ`: in the ball of radius `ρ` about `c` the set `F` is a
  half-plane, the link `L` is its edge, and the component `j` runs through `c` in the direction
  of the edge.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The closed half-plane through `c` with edge direction `T` and inward direction `W`. -/
def halfPlane (c T W : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ a b : ℝ, 0 ≤ a ∧ x = c + a • W + b • T}

/-- A smooth family of diffeomorphisms of `ℝ³` that starts at the identity. -/
def IsDiffeoFamily (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) : Prop
    :=
  ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1 p.2) ∧ ψ 0 = Diffeomorph.refl (𝓡 3)
      (EuclideanSpace ℝ (Fin 3)) ∞

/-- The constant family at the identity is a smooth family of diffeomorphisms. -/
theorem IsDiffeoFamily.refl :
    IsDiffeoFamily (fun _ : ℝ => Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞) :=
  ⟨contDiff_snd, rfl⟩

/-- Two smooth families of diffeomorphisms starting at the identity compose, stage by stage, to
such a family. -/
theorem IsDiffeoFamily.trans
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsDiffeoFamily ψ₁) (h₂ : IsDiffeoFamily ψ₂) :
    IsDiffeoFamily fun u => (ψ₁ u).trans (ψ₂ u) := by
  refine ⟨h₂.1.comp (contDiff_fst.prodMk h₁.1), ?_⟩
  change (ψ₁ 0).trans (ψ₂ 0) = _
  rw [h₁.2, h₂.2, Diffeomorph.trans_refl]

variable {n : ℕ}

/-- In the ball of radius `ρ` about `c` the set `F` is the half-plane through `c` with edge
direction `T` and inward direction `W`, the link is its edge, and the component `j` of the link
passes through `c` in the direction `T`. -/
structure IsFlatEdge (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) (j : Fin n) (c T W : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    Prop where
  pos : 0 < ρ
  norm_T : ‖T‖ = 1
  norm_W : ‖W‖ = 1
  inner_TW : inner ℝ T W = 0
  surface : F ∩ ball c ρ = halfPlane c T W ∩ ball c ρ
  carrier : L.carrier ∩ ball c ρ = {x | ∃ b : ℝ, x = c + b • T} ∩ ball c ρ
  through : ∃ t₀ κ : ℝ, 0 < κ ∧ L j t₀ = c ∧ deriv (L j) t₀ = κ • T

end Knot
