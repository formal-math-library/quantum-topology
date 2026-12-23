/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.Convex.ExposedFace
import Canon.Published3.Convex.FacePoint
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dimension of the face through a point of a polyhedron

Near a point `x` of a polyhedron only the inequalities count that are equalities at `x`.  Their
functionals determine the dimension of the face that has `x` in its relative interior.

## Main results

* `Published3.Links.mem_facePoints_iff_finrank`: it is the dimension of the common kernel of the
  functionals.
* `Published3.Links.mem_facePoints_iff`: it is the dimension of the space less the rank of the
  functionals.
-/

open Set Topology Module

namespace Published3.Links

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- Let `x` be a point of `P` at which the functionals of a finite set `T` take their largest
values on `P`, let the points near `x` with no larger values lie in `P`, and let `V` be the common
kernel of `T`.  Then `x` is inside a face of dimension `k` exactly when `V` has dimension `k`. -/
theorem mem_facePoints_iff_finrank {P : Set E} {x : E} {T : Finset (Dual ℝ E)} {k : ℕ}
    {V : Submodule ℝ E} (hx : x ∈ P) (hle : ∀ a ∈ T, ∀ y ∈ P, a y ≤ a x)
    (hnear : ∀ᶠ y in 𝓝 x, (∀ a ∈ T, a y ≤ a x) → y ∈ P)
    (hV : ∀ v, v ∈ V ↔ ∀ a ∈ T, a v = 0) :
    x ∈ facePoints P k ↔ finrank ℝ V = k := by
  rw [← exists_isExposed_iff_finrank hx hle hnear hV]
  exact exists_congr fun F => ⟨fun ⟨⟨_, h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨⟨x, intrinsicInterior_subset h3⟩, h1, h2⟩, h3⟩⟩

/-- Let `x` be a point of `P` at which the functionals of a finite set `T` take their largest
values on `P`, and let the points near `x` with no larger values lie in `P`.  Then `x` is inside a
face of dimension `k` exactly when `k` and the rank of `T` add up to the dimension of the space. -/
theorem mem_facePoints_iff {P : Set E} {x : E} {T : Finset (Dual ℝ E)} {k : ℕ} (hx : x ∈ P)
    (hle : ∀ a ∈ T, ∀ y ∈ P, a y ≤ a x)
    (hnear : ∀ᶠ y in 𝓝 x, (∀ a ∈ T, a y ≤ a x) → y ∈ P) :
    x ∈ facePoints P k ↔
      finrank ℝ (Submodule.span ℝ (T : Set (Dual ℝ E))) + k = finrank ℝ E := by
  set W := Submodule.span ℝ (T : Set (Dual ℝ E)) with hW
  rw [mem_facePoints_iff_finrank (V := W.dualCoannihilator) hx hle hnear fun v => ?_,
    ← Subspace.finrank_add_finrank_dualCoannihilator_eq W, add_right_inj, eq_comm]
  rw [Submodule.mem_dualCoannihilator]
  refine ⟨fun h a ha => h a (Submodule.subset_span ha), fun h φ hφ => ?_⟩
  induction hφ using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => rfl
  | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
  | smul c a _ ha => rw [LinearMap.smul_apply, ha, smul_zero]

end Published3.Links
