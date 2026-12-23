/-
Local equations of the plane, of the unit sphere and of the closed unit disk in Euclidean
3-space.
-/
import Canon.Lemmas.Geometry.RoundCircle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Equations of the plane, of the unit sphere and of the disk

The plane `z = 0` of Euclidean 3-space is the zero set of the third coordinate, and the unit
sphere is the zero set of `x ↦ ‖x‖ ^ 2 - 1`.  Both functions are smooth, and their derivatives
do not vanish at the points of the plane and of the sphere: these are the local equations that
make the two sets surfaces embedded in the space.  The closed unit disk of the plane is the part
`0 ≤ 1 - ‖x‖ ^ 2` of the plane, a surface with boundary.
-/

open scoped InnerProductSpace ContDiff

noncomputable section

namespace EuclideanSurface

/-- The third coordinate is a smooth function on Euclidean 3-space. -/
theorem contDiff_apply_two : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 2 :=
  (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

/-- The derivative of the third coordinate does not vanish. -/
theorem fderiv_apply_two_ne_zero (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => x 2) p ≠ 0 := by
  have h : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => x 2) p =
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).fderiv
  rw [h]
  intro h0
  have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L !₂[0, 0, 1]) h0
  simp at h1

/-- The plane `z = 0` is cut out by a smooth equation with non-vanishing derivative: near each
of its points it is the zero set of the third coordinate.  It has no boundary: the second
function, of which the surface is the part `0 ≤ g`, is the constant `1`. -/
theorem exists_equation_plane (p : EuclideanSpace ℝ (Fin 3)) (_hp : p ∈ plane) :
    ∃ (f g : EuclideanSpace ℝ (Fin 3) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ fderiv ℝ f p ≠ 0 ∧
        (g p = 0 → ∃ v, fderiv ℝ f p v = 0 ∧ fderiv ℝ g p v ≠ 0) ∧
        IsOpen U ∧ p ∈ U ∧ plane ∩ U = {x ∈ U | f x = 0 ∧ 0 ≤ g x} :=
  ⟨fun x => x 2, fun _ => 1, Set.univ, contDiff_apply_two, contDiff_const,
    fderiv_apply_two_ne_zero p, fun h => absurd h one_ne_zero, isOpen_univ, Set.mem_univ p,
    by ext x; simp [plane]⟩

/-- The function `x ↦ ‖x‖ ^ 2 - 1` is smooth. -/
theorem contDiff_norm_sq_sub_one :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 - 1 :=
  (contDiff_norm_sq ℝ).sub contDiff_const

/-- The derivative of `x ↦ ‖x‖ ^ 2 - 1` at a point of the unit sphere does not vanish: in the
direction of the point it is `2`. -/
theorem fderiv_norm_sq_sub_one_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 - 1) p ≠ 0 := by
  have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 - 1)
      (2 • innerSL ℝ p) p := (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const 1
  rw [h.fderiv]
  intro h0
  have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L p) h0
  simp [hp] at h1

/-- The unit sphere is cut out by a smooth equation with non-vanishing derivative: it is the
zero set of `x ↦ ‖x‖ ^ 2 - 1`.  It has no boundary: the second function is the constant `1`. -/
theorem exists_equation_sphere (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (f g : EuclideanSpace ℝ (Fin 3) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ fderiv ℝ f p ≠ 0 ∧
        (g p = 0 → ∃ v, fderiv ℝ f p v = 0 ∧ fderiv ℝ g p v ≠ 0) ∧
        IsOpen U ∧ p ∈ U ∧
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ U = {x ∈ U | f x = 0 ∧ 0 ≤ g x} := by
  refine ⟨fun x => ‖x‖ ^ 2 - 1, fun _ => 1, Set.univ, contDiff_norm_sq_sub_one, contDiff_const,
    fderiv_norm_sq_sub_one_ne_zero (mem_sphere_zero_iff_norm.1 hp),
    fun h => absurd h one_ne_zero, isOpen_univ, Set.mem_univ p, ?_⟩
  ext x
  simp only [Set.inter_univ, mem_sphere_iff_norm, sub_zero, Set.mem_univ, true_and,
    Set.mem_ofPred_eq, sub_eq_zero, zero_le_one, and_true]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    have h0 : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg (‖x‖ + 1)]

/-- The derivative of the third coordinate is the third coordinate. -/
theorem fderiv_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => x 2) p =
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).fderiv

/-- The function `x ↦ 1 - ‖x‖ ^ 2` is smooth. -/
theorem contDiff_one_sub_norm_sq :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => 1 - ‖x‖ ^ 2 :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

/-- At a point of the unit circle of the plane `z = 0` the derivative of `x ↦ 1 - ‖x‖ ^ 2` does
not vanish on the plane: in the direction of the point, which the derivative of the third
coordinate kills, it is `-2`. -/
theorem exists_fderiv_one_sub_norm_sq_ne_zero {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1}) (h0 : 1 - ‖p‖ ^ 2 = 0) :
    ∃ v, fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => x 2) p v = 0 ∧
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => 1 - ‖x‖ ^ 2) p v ≠ 0 := by
  have hn : ‖p‖ ^ 2 = 1 := by linarith
  refine ⟨p, ?_, ?_⟩
  · rw [fderiv_apply_two]
    exact hp.1
  · have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => 1 - ‖x‖ ^ 2)
        (-(2 • innerSL ℝ p)) p := (hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_sub 1
    rw [h.fderiv]
    simp [hn]

/-- The closed unit disk of the plane `z = 0` is the part `0 ≤ 1 - ‖x‖ ^ 2` of the zero set of
the third coordinate. -/
theorem disk_inter_univ :
    {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1} ∩ Set.univ =
      {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) | x 2 = 0 ∧ 0 ≤ 1 - ‖x‖ ^ 2} := by
  ext x
  simp only [Set.inter_univ, Set.mem_univ, true_and, Set.mem_ofPred_eq, sub_nonneg]
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by nlinarith⟩

/-- The closed unit disk of the plane `z = 0` is cut out by a smooth equation and a smooth
inequality: it is the part `0 ≤ 1 - ‖x‖ ^ 2` of the zero set of the third coordinate, and at
the points of its boundary circle the derivative of `x ↦ 1 - ‖x‖ ^ 2` does not vanish on the
plane. -/
theorem exists_equation_disk (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1}) :
    ∃ (f g : EuclideanSpace ℝ (Fin 3) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ fderiv ℝ f p ≠ 0 ∧
        (g p = 0 → ∃ v, fderiv ℝ f p v = 0 ∧ fderiv ℝ g p v ≠ 0) ∧
        IsOpen U ∧ p ∈ U ∧
        {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1} ∩ U = {x ∈ U | f x = 0 ∧ 0 ≤ g x} :=
  ⟨fun x => x 2, fun x => 1 - ‖x‖ ^ 2, Set.univ, contDiff_apply_two, contDiff_one_sub_norm_sq,
    fderiv_apply_two_ne_zero p, exists_fderiv_one_sub_norm_sq_ne_zero hp, isOpen_univ,
    Set.mem_univ p, disk_inter_univ⟩

end EuclideanSurface
