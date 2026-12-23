/-
Tubes about closed curves in the leaves of a Lipschitz foliation, and the leaves in them.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.LipschitzFoliation
import Canon.Manifold.Orientation.Euclidean

/-!
# Tubes about leaf loops

Near a closed curve in a leaf, the foliation is read in a solid torus, given as a map of space with
a period.  Cut open along a disc, the solid torus is filled by leaves that are graphs.

## Main definitions

* `FurtherProofs.TautFoliation.IsTube o Z α γ ε X`: the map `X` is a tube about `γ`.
* `FurtherProofs.TautFoliation.IsLeafHeight α ε X ρ L h`: the graphs of `h` are the leaves.
-/

open Set Manifold
open scoped ContDiff NNReal
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]

/-- A *tube* about the closed curve `γ`: a smooth map of space, of period one in the first
coordinate, that carries the first axis to `γ` and the lines in the third direction to orbits of
`Z`, and is a diffeomorphism, up to the period, near the first axis.  Near the planes on which the
first coordinate is an integer, `α` is the differential of the third coordinate. -/
structure IsTube (o : Manifold.Orientation (𝓡 3) M) (Z : (x : M) → TangentSpace (𝓡 3) x)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (γ : ℝ → M) (ε : ℝ) (X : Space3 → M) :
    Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ X
  /-- The map has period one. -/
  apply_add : ∀ t y s, X !₂[t + 1, y, s] = X !₂[t, y, s]
  /-- The first axis is mapped to the curve. -/
  apply_axis : ∀ t, X !₂[t, 0, 0] = γ t
  /-- The lines in the third direction are orbits. -/
  mfderiv_apply : ∀ z, mfderiv (𝓡 3) (𝓡 3) X z (EuclideanSpace.single 2 1) = Z (X z)
  /-- The map is a local diffeomorphism near the axis and preserves orientation. -/
  preservesAt : ∀ t, ∀ y ∈ Ioo (-ε) ε, ∀ s ∈ Ioo (-ε) ε,
    (Manifold.Orientation.euclidean 3).PreservesAt o X !₂[t, y, s]
  /-- The map is injective near the axis, up to the period. -/
  eq_of_apply_eq : ∀ t t', ∀ y ∈ Ioo (-ε) ε, ∀ y' ∈ Ioo (-ε) ε, ∀ s ∈ Ioo (-ε) ε,
    ∀ s' ∈ Ioo (-ε) ε, X !₂[t, y, s] = X !₂[t', y', s'] → (∃ n : ℤ, t' = t + n) ∧ y' = y ∧ s' = s
  /-- Near the plane `t = 0` the form is the differential of the third coordinate. -/
  apply_flat : ∀ t ∈ Ioo (-ε) ε, ∀ y ∈ Ioo (-ε) ε, ∀ s ∈ Ioo (-ε) ε, ∀ v : Space3,
    α (X !₂[t, y, s]) (fun _ => mfderiv (𝓡 3) (𝓡 3) X !₂[t, y, s] v) = v 2

/-- The surfaces `s = h t y l`, for small `l`, are leaves of `α` in the tube `X`, cut open along
the plane `t = 0`, at which `s = l`. -/
structure IsLeafHeight (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (ε : ℝ)
    (X : Space3 → M) (ρ : ℝ) (L : ℝ≥0) (h : ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- The size is positive. -/
  pos : 0 < ρ
  /-- The leaves are in the tube. -/
  mem : ∀ t ∈ Ioo (-ρ) (1 + ρ), ∀ y ∈ Ioo (-ρ) ρ, ∀ l ∈ Ioo (-ρ) ρ, h t y l ∈ Ioo (-ε) ε
  /-- The leaves are smooth. -/
  contDiffAt : ∀ t ∈ Ioo (-ρ) (1 + ρ), ∀ y ∈ Ioo (-ρ) ρ, ∀ l ∈ Ioo (-ρ) ρ,
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => h p.1 p.2 l) (t, y)
  /-- The form vanishes on the leaves. -/
  apply_eq_zero : ∀ t ∈ Ioo (-ρ) (1 + ρ), ∀ y ∈ Ioo (-ρ) ρ, ∀ l ∈ Ioo (-ρ) ρ, ∀ a b : ℝ,
    α (X !₂[t, y, h t y l]) (fun _ => mfderiv (𝓡 3) (𝓡 3) X !₂[t, y, h t y l]
      !₂[a, b, fderiv ℝ (fun p : ℝ × ℝ => h p.1 p.2 l) (t, y) (a, b)]) = 0
  /-- The leaf through the axis contains the axis. -/
  apply_zero : ∀ t ∈ Ioo (-ρ) (1 + ρ), h t 0 0 = 0
  /-- Near the plane `t = 0` the leaves are horizontal. -/
  eq_self : ∀ t ∈ Ioo (-ρ) ρ, ∀ y ∈ Ioo (-ρ) ρ, ∀ l ∈ Ioo (-ρ) ρ, h t y l = l
  /-- The heights are Lipschitz in all variables. -/
  lipschitzOnWith : LipschitzOnWith L (fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2)
    (Ioo (-ρ) (1 + ρ) ×ˢ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ)
  /-- Different leaves do not approach each other. -/
  sub_le : ∀ t ∈ Ioo (-ρ) (1 + ρ), ∀ y ∈ Ioo (-ρ) ρ, ∀ l ∈ Ioo (-ρ) ρ, ∀ l' ∈ Ioo (-ρ) ρ, l ≤ l' →
    l' - l ≤ L * (h t y l' - h t y l)

end FurtherProofs.TautFoliation
