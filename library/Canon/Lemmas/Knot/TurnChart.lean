/-
The chart of a crossing after a half-turn about the first axis.
-/
import Canon.Knot.SkeinTriple
import Canon.Lemmas.Skein.Kauffman.StandardQuadruple

/-!
# The chart of a crossing after a half-turn about the first axis

The half-turn `(x, y, z) ↦ (x, -y, -z)` of `ℝ³` about the first axis exchanges the standard
crossing with the crossing with the other strand on top, reversing the strand along the second
axis, and exchanges the two standard smoothings.  The chart `Knot.turnChart q₀ ε η` is the affine
chart `Skein.KauffmanSphere.boxChart q₀ ε η` after this half-turn; in it a negative crossing in
standard position is the mirror image of the standard positive crossing.

## Main definitions and results

* `Knot.turnChart`: the chart.
* `Knot.isOrientedBall_turnChart`: it is an oriented coordinate ball of `ℝ³`.
* `Knot.turnChart_image_crossingArcs`, `Knot.turnChart_image_smoothingArcs`: the pictures.
-/

open scoped Manifold ContDiff

open Set Skein Skein.KauffmanSphere

noncomputable section

namespace Knot

variable {q₀ : EuclideanSpace ℝ (Fin 3)} {ε η : ℝ}

/-- The affine chart `boxChart q₀ ε η` after the half-turn `(x, y, z) ↦ (x, -y, -z)` about the
first axis. -/
def turnChart (q₀ : EuclideanSpace ℝ (Fin 3)) (ε η : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  boxChart q₀ ε η !₂[p 0, -p 1, -p 2]

/-- The turned chart in coordinates: the `k`-th coordinate is scaled by `ε`, `-ε`, `-η`. -/
theorem turnChart_apply (q₀ : EuclideanSpace ℝ (Fin 3)) (ε η : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    turnChart q₀ ε η p k = q₀ k + ![ε, -ε, -η] k * p k := by
  fin_cases k <;> simp [turnChart, boxChart]

/-- The turned chart is the affine chart at the turned point, and conversely. -/
theorem boxChart_eq_turnChart (q₀ : EuclideanSpace ℝ (Fin 3)) (ε η : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    boxChart q₀ ε η p = turnChart q₀ ε η !₂[p 0, -p 1, -p 2] := by
  refine ext3 ?_ ?_ ?_ <;> simp [turnChart]

/-- The turned chart is smooth. -/
theorem contDiff_turnChart (q₀ : EuclideanSpace ℝ (Fin 3)) (ε η : ℝ) :
    ContDiff ℝ ∞ (turnChart q₀ ε η) := by
  rw [contDiff_euclidean]
  intro k
  simp only [turnChart_apply]
  exact contDiff_const.add (contDiff_const.mul
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)

/-- The derivative of the turned chart scales the coordinates by `ε`, `-ε`, `-η`. -/
theorem fderiv_turnChart_apply (q₀ : EuclideanSpace ℝ (Fin 3)) (ε η : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    fderiv ℝ (turnChart q₀ ε η) x v k = ![ε, -ε, -η] k * v k := by
  have hd : DifferentiableAt ℝ (turnChart q₀ ε η) x :=
    (contDiff_turnChart q₀ ε η).differentiable (by simp) x
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => turnChart q₀ ε η y k)
      (![ε, -ε, -η] k • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
    simp only [turnChart_apply]
    exact (hp.const_mul _).const_add _
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h3
  simpa using h4

/-- The turned chart with positive scales preserves the standard orientation of `ℝ³`. -/
theorem preserves_turnChart (q₀ : EuclideanSpace ℝ (Fin 3)) (hε : 0 < ε) (hη : 0 < η) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (turnChart q₀ ε η) := by
  intro x
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (turnChart q₀ ε η) x (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.diagonal ![ε, -ε, -η] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [fderiv_turnChart_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Module.Basis.det_apply, hM, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have : ε * -ε * -η = ε * ε * η := by ring
  rw [this]
  positivity

/-- The turned chart with nonzero scales is injective. -/
theorem turnChart_injective (hε : ε ≠ 0) (hη : η ≠ 0) :
    Function.Injective (turnChart q₀ ε η) := by
  intro p q h
  have h' := boxChart_injective (q₀ := q₀) hε hη h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    neg_inj] at h0 h1 h2
  exact ext3 h0 h1 h2

/-- The turned chart with positive scales is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_turnChart (q₀ : EuclideanSpace ℝ (Fin 3)) (hε : 0 < ε) (hη : 0 < η) :
    IsOrientedBall (Manifold.Orientation.euclidean 3) (turnChart q₀ ε η) :=
  ⟨(contDiff_turnChart q₀ ε η).contMDiff, preserves_turnChart q₀ hε hη,
    (turnChart_injective hε.ne' hη.ne').injOn⟩

/-- The image under the turned chart of a set `A` is the image under the affine chart of a set
`B`, when the half-turn about the first axis carries the points of `A` to those of `B`. -/
theorem turnChart_image_eq {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ A ↔ !₂[p 0, -p 1, -p 2] ∈ B) :
    turnChart q₀ ε η '' A = boxChart q₀ ε η '' B := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, (h p).1 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨!₂[p 0, -p 1, -p 2], (h _).2 ?_, (boxChart_eq_turnChart q₀ ε η p).symm⟩
    have e : (!₂[(!₂[p 0, -p 1, -p 2] : EuclideanSpace ℝ (Fin 3)) 0,
        -(!₂[p 0, -p 1, -p 2] : EuclideanSpace ℝ (Fin 3)) 1,
        -(!₂[p 0, -p 1, -p 2] : EuclideanSpace ℝ (Fin 3)) 2] : EuclideanSpace ℝ (Fin 3)) = p := by
      refine ext3 ?_ ?_ ?_ <;> simp
    rw [e]
    exact hp

/-- The turned chart has the same standard ball. -/
theorem turnChart_image_standardBall :
    turnChart q₀ ε η '' standardBall = boxChart q₀ ε η '' standardBall := by
  refine turnChart_image_eq fun p => ?_
  simp [mem_standardBall_iff]

/-- In the turned chart the standard crossing is the crossing with the other strand on top. -/
theorem turnChart_image_crossingArcs :
    turnChart q₀ ε η '' (crossingArcs ∩ standardBall) =
      boxChart q₀ ε η '' (oppositeArcs ∩ standardBall) := by
  refine turnChart_image_eq fun p => ?_
  simp only [crossingArcs, oppositeArcs, mem_inter_iff, mem_union, mem_ofPred_eq,
    mem_standardBall_iff, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, abs_neg, neg_eq_zero, hill_neg, neg_inj]
  constructor
  · rintro ⟨h | h, hb⟩
    · exact ⟨Or.inl ⟨h.1, by rw [h.2]⟩, hb⟩
    · exact ⟨Or.inr ⟨h.1, by rw [h.2, neg_neg]⟩, hb⟩
  · rintro ⟨h | h, hb⟩
    · exact ⟨Or.inl ⟨h.1, by linarith [h.2]⟩, hb⟩
    · exact ⟨Or.inr ⟨h.1, by linarith [h.2]⟩, hb⟩

/-- In the turned chart the standard smoothing is the `∞`-smoothing. -/
theorem turnChart_image_smoothingArcs :
    turnChart q₀ ε η '' (smoothingArcs ∩ standardBall) =
      boxChart q₀ ε η '' (inftyArcs ∩ standardBall) := by
  refine turnChart_image_eq fun p => ?_
  simp only [smoothingArcs, inftyArcs, mem_inter_iff, mem_ofPred_eq,
    mem_standardBall_iff, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, abs_neg, neg_eq_zero]
  have e1 : |p 0 + -p 1| = |p 1 - p 0| := by
    rw [← abs_neg]
    congr 1
    ring
  have e2 : smoothAbs (-p 1 - p 0) = smoothAbs (p 0 + p 1) := by
    rw [← smoothAbs_neg]
    congr 1
    ring
  rw [e1, e2]

/-- The upper strand in the turned chart. -/
theorem turnChart_overArc (t : ℝ) :
    turnChart q₀ ε η (overArc t) = boxChart q₀ ε η (mirrorMap (overArc t)) := by
  refine ext3 ?_ ?_ ?_ <;> simp [turnChart, overArc, mirrorMap_apply]

/-- The lower strand in the turned chart. -/
theorem turnChart_underArc (t : ℝ) :
    turnChart q₀ ε η (underArc t) = boxChart q₀ ε η (mirrorMap (underArc (-t))) := by
  refine ext3 ?_ ?_ ?_ <;> simp [turnChart, underArc, mirrorMap_apply, hill_neg]

/-- The mirror image of the upper strand in the turned chart. -/
theorem turnChart_mirrorMap_overArc (t : ℝ) :
    turnChart q₀ ε η (mirrorMap (overArc t)) = boxChart q₀ ε η (overArc t) := by
  refine ext3 ?_ ?_ ?_ <;> simp [turnChart, overArc, mirrorMap_apply]

/-- The mirror image of the lower strand in the turned chart. -/
theorem turnChart_mirrorMap_underArc (t : ℝ) :
    turnChart q₀ ε η (mirrorMap (underArc t)) = boxChart q₀ ε η (underArc (-t)) := by
  refine ext3 ?_ ?_ ?_ <;> simp [turnChart, underArc, mirrorMap_apply, hill_neg]

end Knot
