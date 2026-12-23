/-
Complex conjugation and the self-dual two-forms on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.SelfDual
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Conjugation

/-!
# Complex conjugation and self-dual two-forms

Off a point of the middle circle of latitude the odd bundle of the projective plane is isomorphic to
the bundle of functions and self-dual two-forms.  Complex conjugation acts on the forms.  On the odd
bundle this is a half turn in the gauge of the tube about the circle.

## Main result

* `FurtherProofs.InstantonKnot.exists_isCovered_selfDualAlgebra_latitudeFrame`
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Matrix InnerProductSpace
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

/-- The space whose lines are the points of the plane. -/
private abbrev Three : Type := EuclideanSpace ℂ (Fin 3)

private theorem axisDistance_conjCoords (u : Three) :
    axisDistance (conjCoords u) = axisDistance u := by
  have h (i : Fin 3) : conjCoords u i = conj (u i) := rfl
  simp only [axisDistance, h, ← map_sub, Complex.norm_conj]

private theorem axisVector_conjCoords (u : Three) :
    axisVector (conjCoords u) = conjCoords (axisVector u) := by
  rw [axisVector, axisDistance_conjCoords]
  ext i
  fin_cases i <;> simp [axisVector, conjCoords]

private theorem crossVector_conjCoords (u : Three) :
    crossVector (conjCoords u) = conjCoords (crossVector u) := by
  rw [crossVector, axisDistance_conjCoords]
  ext i
  fin_cases i <;> simp [crossVector, conjCoords]

section

variable {L L' : Three ≃ₗᵢ[ℂ] Three}
  (h : ∀ a, conjCoords (L a) = L' !₂[conj (a 0), -conj (a 1), conj (a 2)])
include h

private theorem complementCoord_conjCoords (d : Three) :
    complementCoord L' (conjCoords d) = -jTurn (complementCoord L d) := by
  have h1 : L' (EuclideanSpace.single 1 1) = -conjCoords (L (EuclideanSpace.single 1 1)) := by
    rw [h, ← map_neg]
    refine congrArg _ ?_
    ext i
    fin_cases i <;> simp
  have h2 : L' (EuclideanSpace.single 2 1) = conjCoords (L (EuclideanSpace.single 2 1)) := by
    rw [h]
    refine congrArg _ ?_
    ext i
    fin_cases i <;> simp
  rw [complementCoord, complementCoord, h1, h2, inner_neg_left, inner_conjCoords, inner_conjCoords]
  ext <;> simp [-inner_conj_symm]

/-- The two lifts of conjugation agree. -/
private theorem complementTurn_jTurn (p : ℍ[ℝ]) :
    complementTurn L' (jTurn p) = jTurn (complementTurn L p) := by
  have h1 : L' (EuclideanSpace.single 0 1) = conjCoords (L (EuclideanSpace.single 0 1)) := by
    rw [h]
    refine congrArg _ ?_
    ext i
    fin_cases i <;> simp
  have h2 : ofPair ⟨(jTurn p).re, (jTurn p).imI⟩ 0 = jTurn (ofPair ⟨p.re, p.imI⟩ 0) := by
    ext <;> simp
  have h3 : ofPair ⟨(jTurn p).imJ, -(jTurn p).imK⟩ 0 =
      jTurn (ofPair ⟨p.imJ, -p.imK⟩ 0) := by
    ext <;> simp
  have h4 (q : ℍ[ℝ]) : star (jTurn q) = jTurn (star q) := by
    ext <;> simp
  simp only [complementTurn, h1, axisVector_conjCoords, crossVector_conjCoords,
    complementCoord_conjCoords h, h2, h3, star_neg, h4, neg_mul, mul_neg, jTurn_mul, map_add]
  noncomm_ring

end

private theorem quaternionTurn_diagonal (p : ℍ[ℝ]) :
    PropertyP.quaternionTurn (Matrix.diagonal turnedSign) p = jTurn p := by
  ext <;> simp [PropertyP.quaternionTurn, PropertyP.selfDualTurn, PropertyP.minor, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, turnedSign, Matrix.diagonal]

/-- Only the line in the middle of the circle contains `(1, 1, 0)`. -/
private theorem axisDistance_lift_ne_zero {k : latitudeCover.Index} {x : ProjectivePlane}
    (hk : x ∈ latitudeCover.source k) (hx : x ≠ latitudeMap (1 / 2) 0) :
    axisDistance (latitudeCover.lift k x planeBasis.point) ≠ 0 := fun h0 => by
  set u := latitudeCover.lift k x planeBasis.point
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h0
  have h3 : u 2 = 0 := by simpa using h1
  have h4 : u 0 = u 1 := by simpa [sub_eq_zero] using h2
  have hy : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 / 8 := by simp
  obtain ⟨-, -, h5, h6⟩ := exists_latitudeMap_eq_mk (t := 1 / 2) (by norm_num) hy 0
    (a := 1 / 2) (c := 1 / 2) (ρ := 1) (by simp) (by norm_num) (by norm_num)
  have h7 := latitudeMap_mem_source (t := 1 / 2) (by norm_num) hy 0
  have h8 : (√(1 / 2)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h9 : (√2 * √(1 / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have h10 : latitudeCover.lift (none : latitudeCover.Index) (latitudeMap (1 / 2) 0)
      planeBasis.point = !₂[(√(1 / 2) : ℂ), √(1 / 2), 0] := by
    refine (congrArg (fun y => latitudeCover.lift (none : latitudeCover.Index) y planeBasis.point)
      h6).trans ((latitudeCover_lift_none (by positivity) (by positivity) (by norm_num [h8]) one_pos
        (by simp) (by simp) h5 _).trans ?_)
    ext i
    fin_cases i <;> simp [planeBasis]
  refine hx (eq_of_lift_latitudeCover_eq hk h7 (a := √2 * u 0) ?_)
  refine Eq.trans ?_ (congrArg ((√2 * u 0 : ℂ) • ·) h10).symm
  ext i
  fin_cases i
  · show u 0 = √2 * u 0 * √(1 / 2)
    linear_combination -u 0 * h9
  · show u 1 = √2 * u 0 * √(1 / 2)
    linear_combination -u 0 * h9 - h4
  · show u 2 = √2 * u 0 * 0
    rw [h3, mul_zero]

/-- **The odd bundle and self-dual two-forms.**  The half turn in the gauge of the tube about the
circle of latitude corresponds to the action of complex conjugation on the forms. -/
theorem exists_isCovered_selfDualAlgebra_latitudeFrame :
    ∃ V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, V x (p * q) = V x p * V x q) ∧
      latitudeBundle.IsCovered latitudeFrame.selfDualAlgebra.toMetricBundle
        (OpenPartialHomeomorph.ofSet {latitudeMap (1 / 2) 0}ᶜ isClosed_singleton.isOpen_compl) V ∧
      ∀ x ∈ latitudeCover.source none, x ≠ latitudeMap (1 / 2) 0 → ∀ p q,
        latitudeBundle.turn (none : latitudeCover.Index) (conjugate x) q =
          jTurn (latitudeBundle.turn (none : latitudeCover.Index) x p) →
        V (conjugate x) q = PropertyP.quaternionTurn
          (latitudeFrame.derivMatrix latitudeFrame conjugate x)ᵀ (V x p) := by
  obtain ⟨V, h1, h2, h3⟩ := latitudeCover.exists_isCovered_selfDualAlgebra (by simp)
    (isClosed_singleton (x := latitudeMap (1 / 2) 0)).isOpen_compl fun k x hk hx =>
      axisDistance_lift_ne_zero hk hx
  refine ⟨V, h1, h2, fun x hx hx' p q hpq => ?_⟩
  set T := latitudeFrame
  set D := T.derivMatrix T conjugate x
  have hD : Dᵀ ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    transpose_mem (derivMatrix_conjugate_mem x)
  have h4 : T.turn (none : latitudeCover.Index) (conjugate x) * Dᵀ =
      Matrix.diagonal turnedSign * T.turn (none : latitudeCover.Index) x := by
    have h5 := congrArg (Matrix.diagonal turnedSign * · * Dᵀ) (turn_mul_derivMatrix_conjugate hx)
    have h6 : D * Dᵀ = 1 := by
      rw [← transpose_mul_of_mem hD, Matrix.transpose_transpose]
    simp only [← Matrix.mul_assoc, diagonal_turnedSign_mul_self, one_mul] at h5
    rw [← h5, Matrix.mul_assoc, h6, mul_one]
  have h7 : conjugate x ≠ latitudeMap (1 / 2) 0 := fun h8 => by
    refine hx' ((conjugate_conjugate x).symm.trans ((congrArg conjugate h8).trans
      ((conjugate_latitudeMap _ _).trans (congrArg (latitudeMap (1 / 2)) (Prod.ext neg_zero ?_)))))
    ext i
    fin_cases i <;> simp
  refine (T.selfDualAlgebra.turn (none : latitudeCover.Index) (conjugate x)).injective ?_
  refine (h3 none _ (conjugate_mem_source hx) h7 q).trans ((congrArg _ hpq).trans
    ((complementTurn_jTurn (conjCoords_lift hx) _).trans
      ((congrArg jTurn ((h3 none x hx hx' p).symm.trans
        (T.selfDualAlgebra_turn (none : latitudeCover.Index) x _))).trans ?_)))
  refine Eq.trans ?_ ((T.selfDualAlgebra_turn (none : latitudeCover.Index) (conjugate x) _).trans
    ((quaternionTurn_mul_apply (T.turn_mem (none : latitudeCover.Index) _) hD _).symm.trans
      ((congrArg (PropertyP.quaternionTurn · _) h4).trans
        (quaternionTurn_mul_apply diagonal_turnedSign_mem (T.turn_mem _ _) _)))).symm
  exact (quaternionTurn_diagonal _).symm

end FurtherProofs.InstantonKnot
