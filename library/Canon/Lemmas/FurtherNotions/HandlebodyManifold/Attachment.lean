/-
2-handles attached to a 4-manifold with boundary, without corners.
-/
import Canon.Lemmas.Kirby.DiscPoint
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Attaching 2-handles

A 2-handle is attached to a 4-manifold `B` with boundary along a half tube: an embedding in `B` of
the product of the circle and a half-space of dimension three, whose core is the attaching circle.
No corners arise when the handle is put in the place of the attaching circle: half-spheres round
this circle are discs `D²`, and the product of the circle and the half-space without its origin is
the product of `ℂ` without the origin and `D²`.  So the result is a manifold `X` with boundary which
without the cocores `0 × D²` of its handles `ℂ × D²` is `B` without the attaching circles.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsHalfTubeFamily`: disjoint half tubes.
* `FurtherNotions.RelativeHandlebody.attachingCircles`: their cores.
* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment`: the manifold `X` arises from `B` by
  attaching 2-handles.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}

/-- Disjoint half tubes `S¹ × ℝ³₊` in a 4-manifold with boundary. -/
structure IsHalfTubeFamily (T : Fin n → Circle × EuclideanHalfSpace 3 → B) : Prop where
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ (T i)
  injective : ∀ i j p q, T i p = T j q → i = j ∧ p = q

/-- The attaching circles, the cores of the half tubes. -/
def attachingCircles (T : Fin n → Circle × EuclideanHalfSpace 3 → B) : Set B :=
  {x | ∃ i u, T i (u, ⟨0, le_rfl⟩) = x}

/-- The point of the half-sphere of radius `|r|` given by the point `v` of the unit disc, by
stereographic projection. -/
def bowl (r : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 3 :=
  ⟨!₂[|r * (1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2)|, 2 * r * v 0 / (1 + ‖v‖ ^ 2),
    2 * r * v 1 / (1 + ‖v‖ ^ 2)], abs_nonneg _⟩

/-- The 4-manifold `X` arises from `B` by attaching 2-handles along the half tubes `T`: `X` without
the cocores `0 × D²` of the handles `ℂ × D²` is `B` without the attaching circles. -/
structure IsTwoHandleAttachment (T : Fin n → Circle × EuclideanHalfSpace 3 → B) (f : B → X)
    (h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X) : Prop where
  isLocalDiffeomorphAt : ∀ x ∉ attachingCircles T, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x
  injOn : InjOn f (attachingCircles T)ᶜ
  handle_isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡∂ 2)) (𝓡∂ 4) ∞ (h i)
  handle_eq : ∀ i (u : Circle) (r : ℝ) v, 0 < r → h i (r * u, v) = f (T i (u, bowl r v.val))
  cocore_injective : ∀ i j v w, h i (0, v) = h j (0, w) → i = j ∧ v = w
  compl_image : (f '' (attachingCircles T)ᶜ)ᶜ = {x | ∃ i v, h i (0, v) = x}

/-- The points of the bowl of radius `r` have norm `|r|`. -/
theorem norm_bowl (r : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ‖(bowl r v).1‖ = |r| := by
  have h0 : 1 + ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq]
  have h2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [bowl, Fin.sum_univ_three, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, sq_abs]
  field_simp
  linear_combination (4 * r ^ 2) * (-h2)

namespace IsHalfTubeFamily

variable {T : Fin n → Circle × EuclideanHalfSpace 3 → B}

/-- A point of a half tube lies on an attaching circle if and only if it lies on the core. -/
theorem apply_mem_attachingCircles_iff (hT : IsHalfTubeFamily T) {i : Fin n} {u : Circle}
    {w : EuclideanHalfSpace 3} : T i (u, w) ∈ attachingCircles T ↔ w.1 = 0 := by
  constructor
  · rintro ⟨j, u', e⟩
    obtain ⟨-, e'⟩ := hT.injective _ _ _ _ e
    exact (congrArg (fun p => p.2.1) e').symm
  · intro h
    exact ⟨i, u, congrArg (fun w => T i (u, w)) (Subtype.ext h.symm)⟩

/-- The attaching circles form a compact set. -/
theorem isCompact_attachingCircles (hT : IsHalfTubeFamily T) :
    IsCompact (attachingCircles T) := by
  have h : attachingCircles T = ⋃ i, range fun u => T i (u, ⟨0, le_rfl⟩) := by
    ext x
    simp [attachingCircles]
  rw [h]
  exact isCompact_iUnion fun i => isCompact_range
    ((hT.isLocalDiffeomorph i).contMDiff.continuous.comp (by fun_prop))

/-- The attaching circles form a closed set. -/
theorem isClosed_attachingCircles [T2Space B] (hT : IsHalfTubeFamily T) :
    IsClosed (attachingCircles T) :=
  hT.isCompact_attachingCircles.isClosed

end IsHalfTubeFamily

end FurtherNotions.RelativeHandlebody

end
