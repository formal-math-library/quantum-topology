import Canon.Lemmas.Links3.Proofs.Hyperbolic.FutureNull
import Canon.Published3.Hyperbolic.HyperboloidHoroball

/-!
# Horoballs of null vectors

Some proofs take the horoball of a null vector in the upper half-space, through the coordinates of
its points on the hyperboloid. The coordinates identify the upper half-space isometrically with the
upper sheet, and the horoball becomes the official one. The proofs write the same set for an
arbitrary vector, but only a future null vector has a horoball.

## Main results

* `Published3.Links.NullHoroball.dist_eq`: the coordinates are an isometry.
* `Published3.Links.NullHoroball.horoball_eq_preimage`: horoballs in the two models.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord Hyperboloid

namespace Published3.Links.NullHoroball

variable {d : ℕ}

theorem minkowskiForm_cons (z w : ℝ × EuclideanSpace ℝ (Fin (d + 1))) :
    minkowskiForm (Fin.cons z.1 z.2.ofLp : Fin (d + 2) → ℝ) (Fin.cons w.1 w.2.ofLp) =
      -lorentzProd z w := by
  rw [lorentzProd_apply, PiLp.inner_apply, neg_sub, sub_eq_neg_add]
  simp [minkowskiForm, mul_comm]

/-- A point of the upper half-space as the point of the upper sheet with its coordinates. -/
noncomputable def toSheet : HalfSpaceModel d ≃ upperSheet (d + 1) :=
  .ofBijective (fun x => ⟨Fin.cons (hyperboloid x).1 (hyperboloid x).2.ofLp, by
    refine ⟨?_, time_pos _⟩
    rw [minkowskiForm_cons, lorentzProd_hyperboloid, dist_self, Real.cosh_zero]⟩) <| by
    refine ⟨fun x y h => isModel_coord.injective (PiLp.ext fun i => ?_), fun v => ?_⟩
    · exact congrFun (congrArg Subtype.val h) i.succ
    · obtain ⟨x, hx⟩ := coord_surjective (WithLp.toLp 2 (Fin.tail v.1))
      refine ⟨x, Subtype.ext (funext (Fin.cases ?_ fun i => congrFun (congrArg WithLp.ofLp hx) i))⟩
      have h := v.2.1
      change time (coord x) = v.1 0
      rw [hx, time, Real.sqrt_eq_iff_eq_sq (by positivity) v.2.2.le, EuclideanSpace.real_norm_sq_eq]
      simp only [minkowskiForm, ← sq] at h
      change 1 + ∑ i : Fin (d + 1), v.1 i.succ ^ 2 = _
      linarith

/-- The coordinates are an isometry from the upper half-space to the upper sheet. -/
theorem dist_eq (x y : HalfSpaceModel d) :
    dist x y = hyperbolicDist (toSheet x).1 (toSheet y).1 := by
  change _ = Real.arcosh (-minkowskiForm (Fin.cons _ _) (Fin.cons _ _))
  rw [minkowskiForm_cons, neg_neg, lorentzProd_hyperboloid, Real.arcosh_cosh dist_nonneg]

/-- **The horoball of a null vector.** A point of the upper half-space lies in the horoball of a
future null vector exactly when its coordinates lie in the official horoball of this vector. -/
theorem horoball_eq_preimage {n : ℝ × EuclideanSpace ℝ (Fin (d + 1))}
    (hn : LowDimensionalTopology.IsFutureNull n) :
    LowDimensionalTopology.horoball n = toSheet ⁻¹' HyperboloidModel.horoball
      ⟨Fin.cons n.1 n.2.ofLp, (isFutureNull_iff_mem_lightCone n).1 hn⟩ := by
  ext x
  change lorentzProd (hyperboloid x) n < 1 ↔ -minkowskiForm (Fin.cons _ _) (Fin.cons _ _) < 1
  rw [minkowskiForm_cons, neg_neg]

end Published3.Links.NullHoroball
