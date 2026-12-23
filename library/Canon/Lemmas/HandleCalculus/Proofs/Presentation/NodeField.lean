/-
The fields from which the node of a presentation is read off.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.BaseField
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.HollowCut

/-!
# The fields of the node of a presentation

A Morse function on a presented manifold with a pseudo-gradient and a cut at the level of a hollow
cut, the zeros of index two being the centres of the handles: the field is linear near them, in
each handle it lowers the first radius away from the core and raises the second away from the
cocore, and in the shell between the cut and the sphere it points outwards and, at some distance beyond the
bumps, towards the discs.

## Main definitions

* `HandleCalculus.Presentation.Data.IsNodeField`.
-/

noncomputable section

open Set Metric Filter Canon
open scoped Manifold ContDiff Topology
open Kirby (secondCoord hollowBall)
open HandleCalculus.HollowModel (hollowFun)
open HandleCalculus.HollowCut (cutFun IsCutData)

namespace HandleCalculus.Presentation

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {m k : ℕ}
  {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {c : Fin k → ℂ} {ε : ℝ}

/-- A Morse function `f` with pseudo-gradient `X` and cut `h` fit for a node of the presentation,
with the radii `μ`, `ν`, `ρ` of the hollow cut. -/
structure Data.IsNodeField (D : Data M o t c ε) (f : M → ℝ) (X : M → E4) (φ : ℝ → M → M)
    (h : M → ℝ) (μ ν ρ : ℝ) : Prop where
  /-- The function is Morse. -/
  isMorse : IsMorseFunction (𝓡 4) f
  /-- The field is a pseudo-gradient of it. -/
  isPseudoGradient : IsPseudoGradient f X
  /-- The flow of the field. -/
  isFlow : IsFlowOf φ X
  /-- The zeros are linear. -/
  isLinearZero : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i
  /-- The cut is crossed upwards. -/
  isFlowCut : IsFlowCut X h
  /-- Exactly the zeros of index at most one lie below. -/
  neg_iff : ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ 1)
  /-- No orbit comes from a zero of index at least two and ends at one of index two. -/
  noConnection : ∀ x p q i, IsLinearZero X p i → 2 ≤ i → IsLinearZero X q 2 →
    Tendsto (fun s => φ s x) atBot (𝓝 p) → Tendsto (fun s => φ s x) atTop (𝓝 q) → x = q
  /-- The zeros of index two are the centres of the handles. -/
  index_two_iff : ∀ p, IsLinearZero X p 2 ↔ ∃ j, D.η j 0 = p
  /-- The radii give a hollow cut. -/
  isCutData : IsCutData c ε μ ν ρ
  /-- The centres divided by the radius stay in the discs. -/
  near : ∀ l, ‖c l / ρ - c l‖ < ε
  /-- The level of the cut. -/
  level : {x | h x = 0} = D.g '' {q | cutFun c μ ν ρ q = 0}
  /-- The low part of the cut is that of the hollow cut. -/
  low_set : {x | h x ≤ 0} = D.g '' {q | cutFun c μ ν ρ q ≤ 0}
  /-- Near its level the cut is the hollow cut. -/
  cut_eventuallyEq : ∀ q, cutFun c μ ν ρ q = 0 → (fun p => h (D.g p)) =ᶠ[𝓝 q] cutFun c μ ν ρ
  /-- Near the centres the field is linear. -/
  eq_pure : ∀ j, ∀ q ∈ Data.pureBox,
    differential (𝓡 4) 𝓘(ℝ, ℂ × ℂ) (D.ηinv j) (D.η j q) (X (D.η j q)) = (-q.1, q.2)
  /-- Away from the core, near the core disc, the first radius falls. -/
  core_neg : ∀ j, ∀ q ∈ bidisc, 1 / 2 ≤ ‖q.1‖ → ‖q.2‖ ≤ 1 / 2 →
    differential (𝓡 4) 𝓘(ℝ, ℝ) (D.coreFun j) (D.η j q) (X (D.η j q)) < 0
  /-- Away from the cocore the second radius rises. -/
  side_pos : ∀ j, ∀ q ∈ bidisc, 1 / 4 ≤ ‖q.2‖ →
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.sideFun j) (D.η j q) (X (D.η j q))
  /-- In the shell clear of the bumps the field points outwards. -/
  shell_pos : ∀ q ∈ hollowBall (range c) ε, ρ ≤ ‖q‖ → (∀ l, ν ≤ ‖secondCoord q - c l‖ ^ 2) →
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun none) (D.g q) (X (D.g q))
  /-- Some distance beyond the bumps keeps clear of the discs after scaling to the unit sphere and
  of the attaching regions, and there the field points towards the discs. -/
  exists_clearance : ∃ σ, ν ≤ σ ∧ (∀ l, ε + (1 - ρ) * ‖c l‖ < √σ) ∧
    (∀ j p l, σ ≤ ‖secondCoord (t j p : E4) - c l‖ ^ 2) ∧
    ∀ q ∈ hollowBall (range c) ε, ρ ≤ ‖q‖ → ∀ l, ‖secondCoord q - c l‖ ^ 2 = σ →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun (some l)) (D.g q) (X (D.g q))

end HandleCalculus.Presentation

end
