/-
Cones of tangent vectors over a one-form, and charts in which they are steep.
-/
import Canon.Manifold.DifferentialForm
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Steep charts

On a three-manifold a one-form `α` and a number `c > 0` give a field of convex cones: the vectors on
which `α` is at least `c` times the length.  In a small chart that is stretched across the kernel of
`α` these vectors are nearly vertical.  So a curve which steers in the cones has to climb, and it
comes to the top of the chart before it leaves the chart through the sides.

## Main definitions

* `FurtherProofs.TautFoliation.coneAt`: the cones;
* `FurtherProofs.TautFoliation.reebAt`: the positive vectors in the kernel of `dl`;
* `FurtherProofs.TautFoliation.IsSteepChart`: a chart in which a given field is vertical and the
  vectors of the cones are steep.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The tangent vectors on which `α` is at least `c` times the length of the image under `e`. -/
def coneAt (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (e : M → E) (c : ℝ) (x : M) :
    Set (TangentSpace (𝓡 3) x) :=
  {v | c * norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e x v) ≤ α x ![v]}

/-- The vectors in the kernel of the differential of `l` on which `l` is positive. -/
def reebAt [IsManifold (𝓡 3) ∞ M] (l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) :
    Set (TangentSpace (𝓡 3) x) :=
  {v | 0 < l x ![v] ∧ ∀ w, Manifold.extDeriv (𝓡 3) l x ![v, w] = 0}

/-- A chart over a box of fixed size in which the field `X` is vertical with constant speed, and the
horizontal parts of the vectors of the cones are much smaller than the vertical ones. -/
structure IsSteepChart (X : M → EuclideanSpace ℝ (Fin 3))
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (e : M → E) (c : ℝ)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) : Prop where
  mem_maximalAtlas : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  exists_vertical : ∃ k > 0, ∀ x ∈ φ.source,
    mfderiv (𝓡 3) (𝓡 3) φ x (X x) = EuclideanSpace.single 2 k
  subset_target : {y | |y 0| ≤ 3 ∧ |y 1| ≤ 3 ∧ |y 2| ≤ 4} ⊆ φ.target
  steep : ∀ x ∈ φ.source, ∀ v ∈ coneAt α e c x, ∀ u : EuclideanSpace ℝ (Fin 3),
    u = mfderiv (𝓡 3) (𝓡 3) φ x v → 16 * |u 0| ≤ u 2 ∧ 16 * |u 1| ≤ u 2

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {e : M → E} {c c' : ℝ} {x : M}
  {v w : TangentSpace (𝓡 3) x}

theorem coneAt_subset (h : c ≤ c') : coneAt α e c' x ⊆ coneAt α e c x := fun _ hv =>
  (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans hv

theorem add_mem_coneAt (hc : 0 ≤ c) (hv : v ∈ coneAt α e c x) (hw : w ∈ coneAt α e c x) :
    v + w ∈ coneAt α e c x := by
  have h := (α x).map_update_add ![v] 0 v w
  have hu : ∀ u : TangentSpace (𝓡 3) x, Function.update ![v] 0 u = ![u] := fun u => by
    ext i
    simp [Subsingleton.elim i 0]
  rw [hu, hu, hu] at h
  calc c * norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e x (v + w))
      ≤ c * (norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e x v) +
          norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e x w)) := by
        rw [map_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le (E := E) _ _) hc
    _ ≤ α x ![v + w] := by
        rw [h, mul_add]
        exact add_le_add hv hw

theorem smul_mem_coneAt {a : ℝ} (ha : 0 ≤ a) (hv : v ∈ coneAt α e c x) :
    a • v ∈ coneAt α e c x := by
  have h := (α x).map_update_smul ![v] 0 a v
  have hu : ∀ u : TangentSpace (𝓡 3) x, Function.update ![v] 0 u = ![u] := fun u => by
    ext i
    simp [Subsingleton.elim i 0]
  rw [hu, hu, smul_eq_mul] at h
  have h1 : norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e x (a • v)) =
      a * norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e x v) := by
    rw [map_smul]
    exact (norm_smul (α := ℝ) (β := E) a _).trans (by rw [Real.norm_of_nonneg ha])
  have h2 : c * norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e x v) ≤ α x ![v] := hv
  change c * norm (E := E) (mfderiv (𝓡 3) 𝓘(ℝ, E) e x (a • v)) ≤ α x ![a • v]
  rw [h, h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 ha]

end FurtherProofs.TautFoliation
