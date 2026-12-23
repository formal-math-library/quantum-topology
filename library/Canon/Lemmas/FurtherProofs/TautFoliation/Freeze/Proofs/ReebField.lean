/-
Where a field lies in the kernel of the differential of a one-form.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TunnelCut
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.SteepChart
import Canon.Manifold3.Contact

/-!
# Vertical one-forms

A one-form is vertical at a point for a field `X` if `X` lies in the kernel of its differential
there.  A contact form is changed in small sets so that it becomes vertical on them.  The new form
is near to the old one, and its Reeb vectors are near to the cones spanned by `X` and the old ones.

## Main definitions

* `FurtherProofs.TautFoliation.verticalSet`: the points where a one-form is vertical;
* `FurtherProofs.TautFoliation.IsNear`: how near the new form is to the old one;
* `FurtherProofs.TautFoliation.IsReebField`: a field in the kernel of the differential of a
  contact form, with bounds;
* `FurtherProofs.TautFoliation.slab`: the closed slabs of a steep chart.
-/

open Canon Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Space M] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The closed slab between two heights of a steep chart. -/
def slab (φ : OpenPartialHomeomorph M Space) (a b : ℝ) : Set M :=
  {x ∈ φ.source | |φ x 0| ≤ 3 / 2 ∧ |φ x 1| ≤ 3 / 2 ∧ φ x 2 ∈ Icc a b}

variable [IsManifold (𝓡 3) ∞ M]

/-- The points where the field `X` lies in the kernel of the differential of `l`. -/
def verticalSet (X : M → Space) (l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Set M :=
  {x | ∀ w, Manifold.extDeriv (𝓡 3) l x ![X x, w] = 0}

/-- The one-form `l'` is near to `l`, and its Reeb vectors are near to the cones spanned by `X` and
the Reeb vectors of `l`.  Tangent vectors are measured by their images under `e`. -/
structure IsNear (e : M → E) (ε : ℝ) (X : M → Space)
    (l l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  abs_sub_le : ∀ x (v : Space), |l' x ![v] - l x ![v]| ≤ ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖
  exists_add : ∀ x (v : Space), v ∈ reebAt l' x → ∃ a ≥ (0 : ℝ), ∃ u : Space,
    (u = 0 ∨ u ∈ reebAt l x) ∧ ‖differential (𝓡 3) 𝓘(ℝ, E) e x (v - a • X x - u)‖ ≤
      ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖

/-- The field `X` lies in the kernel of the differential of the contact form `l`, and `l` is bounded
by `K`, and on `X` it is at least `k` times the length. -/
structure IsReebField (o : Manifold.Orientation (𝓡 3) M) (e : M → E) (k K : ℝ) (X : M → Space)
    (l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  isContactForm : Manifold3.IsContactForm o l
  extDeriv_eq_zero : ∀ x w, Manifold.extDeriv (𝓡 3) l x ![X x, w] = 0
  pos : ∀ x, 0 < l x ![X x]
  le_apply : ∀ x, k * ‖differential (𝓡 3) 𝓘(ℝ, E) e x (X x)‖ ≤ l x ![X x]
  abs_apply_le : ∀ x (v : Space), |l x ![v]| ≤ K * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖

theorem IsReebField.mono {o : Manifold.Orientation (𝓡 3) M} {e : M → E} {k k' K K' : ℝ}
    {X : M → Space} {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsReebField o e k K X l) (hk : k' ≤ k) (hK : K ≤ K') : IsReebField o e k' K' X l where
  __ := h
  le_apply x := (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans (h.le_apply x)
  abs_apply_le x v := (h.abs_apply_le x v).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

end FurtherProofs.TautFoliation
