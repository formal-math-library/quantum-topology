/-
Flows that carry a page of an open book along the Liouville field to the binding.
-/
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.FurtherProofs.ContactClass.BookPage

/-!
# Leg flows

A leg flow of an open book with an explicit page carries the page into itself.  Far from the binding
it follows the Liouville field of the page, and near the binding it is radial.  So the points of the
page that do not lie over the skeleton run to the binding, each on its own leg.

## Main definitions

* `FurtherProofs.ContactClass.IsLegFlow`: the laws of a leg flow.
-/

open Set Function ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]

/-- The flow `Φ` of the field `V` is a *leg flow* for the page `j` of angle `π`: it keeps this page,
it is radial in the tubes of radius `r`, on the part `N` of the page it is the flow of `c` times the
Liouville field of the coordinates `φ`, no point returns to `N`, and all points that do not lie over
the skeleton run into the thin tubes. -/
structure IsLegFlow (π : M → ℂ) (T : Knot.Tube L) (j : P → M) (B : BandedPlane e Y)
    (lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ) (φ : P → Y)
    (V : (x : M) → TangentSpace (𝓡 3) x) (Φ : ℝ → M → M) (N : Set M) (r c : ℝ) : Prop where
  /-- The flow is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Φ p.1 p.2
  /-- The flow starts at the identity. -/
  zero : ∀ x, Φ 0 x = x
  /-- The flow is a one-parameter group. -/
  add : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)
  /-- The flow has the given field. -/
  isMIntegralCurve : ∀ x, IsMIntegralCurve (fun s => Φ s x) V
  /-- The flow keeps the page. -/
  page : ∀ s, ∀ x ∉ ⋃ i, range (L i), π x = -1 → Φ s x ∉ (⋃ i, range (L i)) ∧ π (Φ s x) = -1
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- The thin tubes lie in the closed tubes. -/
  radius_le : r ≤ 1
  /-- In the thin tubes the flow is radial. -/
  tube : ∀ s, 0 ≤ s → ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ r → Φ s (T i (t, w)) = T i (t, Real.exp (-s) * w)
  /-- The page off the half tubes. -/
  mem_of_notMem : ∀ x ∉ (T.scale (1 / 2) (by norm_num)).closedTube, π x = -1 → x ∈ N
  /-- The thin tubes lie off the set. -/
  lt_norm : ∀ i p, T i p ∈ N → r < ‖p.2‖
  /-- The flow does not return. -/
  mem_of_flow : ∀ s, 0 ≤ s → ∀ x ∉ ⋃ i, range (L i), π x = -1 → Φ s x ∈ N → x ∈ N
  /-- The factor is positive. -/
  factor_pos : 0 < c
  /-- Far from the binding the field is a multiple of the Liouville field. -/
  liouville : ∀ p, j p ∈ N → ∃ b : TangentSpace (𝓡∂ 2) p, mfderiv (𝓡∂ 2) (𝓡 3) j p b = V (j p) ∧
    ∀ w : TangentSpace (𝓡∂ 2) p, Manifold.extDeriv (𝓡 2) lam (φ p)
      ![mfderiv (𝓡∂ 2) (𝓡 2) φ p b, mfderiv (𝓡∂ 2) (𝓡 2) φ p w] =
        c * lam (φ p) ![mfderiv (𝓡∂ 2) (𝓡 2) φ p w]
  /-- All points off the skeleton run into the thin tubes. -/
  exists_mem_tube : ∀ p, φ p ∉ B.skeleton → ∃ s, 0 ≤ s ∧ ∃ i t w, ‖w‖ ≤ r ∧ Φ s (j p) = T i (t, w)

end FurtherProofs.ContactClass
