import Canon.Lemmas.Links2.Proofs.Hyperbolic.HalfSpace
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Coordinates

/-!
# Closed ideal tetrahedra: the proofs' version and the official one

The proofs give the four ideal vertices of a tetrahedron by homogeneous coordinates, four vectors of
`ℂ²`, and describe the tetrahedron `Canon.IdealTetrahedron.closedCell` by the signs of the
coordinates of a point. The official tetrahedron `UpperHalfSpace.IdealTetrahedron.toSet` is the
hyperbolic convex hull of four points of `ℂ ∪ {∞}` with independent null forms. For such vertices
the two sets are the same, and every official tetrahedron arises. For other vertices, on a common
circle, there is no official tetrahedron, and the set of the proofs is the whole space.

## Main results

* `Published2.Links.IdealTetrahedron.image_toSet_tetrahedron`: the two sets are the same.
* `Published2.Links.IdealTetrahedron.exists_tetrahedron_eq`: every official tetrahedron arises.
* `Published2.Links.IdealTetrahedron.closedCell_eq_univ`: the default for dependent null forms.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate OnePoint

namespace Published2.Links.IdealTetrahedron

open Canon.IdealTetrahedron (IsIndependent nullForm nullSum closedCell coord pointCoord)
open UpperHalfSpace (idealPointMatrix hermitianMatrix)
open HalfSpace (point)

/-- The point of `ℂ ∪ {∞}` with the homogeneous coordinates `v`. -/
def endpoint (v : Fin 2 → ℂ) : OnePoint ℂ :=
  if v 1 = 0 then ∞ else ((v 0 / v 1 : ℂ) : OnePoint ℂ)

/-- The null form of a non-zero vector is a positive multiple of the null matrix of its point at
infinity. -/
theorem exists_nullForm_eq {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ nullForm v = c • idealPointMatrix (endpoint v) := by
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i <;> assumption)
    refine ⟨Complex.normSq (v 0), Complex.normSq_pos.2 h0, ?_⟩
    rw [endpoint, if_pos h]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nullForm, vecMulVec_apply, idealPointMatrix, h, Complex.mul_conj]
  · refine ⟨Complex.normSq (v 1), Complex.normSq_pos.2 h, ?_⟩
    rw [endpoint, if_neg h]
    have hc : conj (v 1) ≠ 0 := (map_ne_zero _).2 h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nullForm, vecMulVec_apply, idealPointMatrix, ← Complex.mul_conj] <;> field_simp

/-- The matrix of a point is the same in the two models. -/
theorem toHermitian_point (p : UpperHalfSpace) : (point p).toHermitian = hermitianMatrix p := by
  have ht : (p.1 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.height_pos.ne'
  have hb : (point p).base = p.1 0 + p.1 1 * Complex.I := Complex.mk_eq_add_mul_I _ _
  have hm : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) = x + y * Complex.I := Complex.mk_eq_add_mul_I
  rw [Canon.UpperHalfSpace3.toHermitian, hb, show (point p).height = p.1 2 from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermitianMatrix, hm]
  all_goals field_simp
  all_goals ring_nf
  simp

/-- Vectors with independent null forms are not zero. -/
theorem ne_zero_of_isIndependent {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v) (k : Fin 4) :
    v k ≠ 0 :=
  fun e => hv.ne_zero k (by simp [e, nullForm])

/-- The official ideal tetrahedron whose vertices have given homogeneous coordinates with
independent null forms. -/
def tetrahedron (v : Fin 4 → Fin 2 → ℂ) (hv : IsIndependent v) :
    UpperHalfSpace.IdealTetrahedron where
  vertex k := endpoint (v k)
  linearIndependent := by
    choose c hc h using fun k => exists_nullForm_eq (ne_zero_of_isIndependent hv k)
    convert hv.units_smul fun k => (Units.mk0 (c k) (hc k).ne')⁻¹ using 1
    funext k
    simp [h, Units.smul_def, smul_smul, (hc k).ne']

/-- **The closed ideal tetrahedra are equal**: for vertices with independent null forms, the points
with non-negative coordinates form the hyperbolic convex hull of the vertices. -/
theorem image_toSet_tetrahedron {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v) :
    point '' (tetrahedron v hv).toSet = closedCell v := by
  choose c hc h using fun k => exists_nullForm_eq (ne_zero_of_isIndependent hv k)
  ext q
  obtain ⟨p, rfl⟩ := point.surjective q
  rw [point.injective.mem_set_image]
  constructor
  · rintro ⟨a, ha, hp⟩ k
    have e : (point p).toHermitian = nullSum v fun k => a k / c k := by
      rw [toHermitian_point, hp, Canon.IdealTetrahedron.nullSum_eq_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h, smul_smul, div_mul_cancel₀ _ (hc k).ne']
      rfl
    rw [pointCoord, e, Canon.IdealTetrahedron.coord_nullSum hv]
    exact div_nonneg (ha k) (hc k).le
  · intro hq
    refine ⟨fun k => pointCoord v (point p) k * c k, fun k => mul_nonneg (hq k) (hc k).le, ?_⟩
    rw [← toHermitian_point, ← Canon.IdealTetrahedron.nullSum_coord hv
      (Canon.IdealTetrahedron.isHermitian_toHermitian (point p)),
      Canon.IdealTetrahedron.nullSum_eq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h, smul_smul]
    rfl

/-- Every official ideal tetrahedron has vertices with homogeneous coordinates whose null forms are
independent. -/
theorem exists_tetrahedron_eq (T : UpperHalfSpace.IdealTetrahedron) :
    ∃ v hv, tetrahedron v hv = T := by
  have key : ∀ x : OnePoint ℂ, ∃ v : Fin 2 → ℂ, endpoint v = x ∧
      nullForm v = idealPointMatrix x := by
    intro x
    induction x using OnePoint.rec with
    | infty =>
      refine ⟨![1, 0], by simp [endpoint], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [nullForm, vecMulVec_apply, idealPointMatrix]
    | coe z =>
      refine ⟨![z, 1], by simp [endpoint], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [nullForm, vecMulVec_apply, idealPointMatrix, Complex.mul_conj]
  choose v hv h using fun k => key (T.vertex k)
  refine ⟨v, by simpa only [IsIndependent, h] using T.linearIndependent, ?_⟩
  obtain ⟨w, hw⟩ := T
  obtain rfl : (fun k => endpoint (v k)) = w := funext hv
  rfl

/-- For dependent null forms, where there is no official tetrahedron, the set of the proofs is the
whole space. -/
theorem closedCell_eq_univ {v : Fin 4 → Fin 2 → ℂ} (hv : ¬ IsIndependent v) :
    closedCell v = Set.univ := by
  have hu : ¬ IsUnit (Canon.IdealTetrahedron.hermitianEntries ∘ₗ
      Canon.IdealTetrahedron.nullSumLinear v : Module.End ℝ (Fin 4 → ℝ)) := fun hu => by
    have hi := ((Module.End.isUnit_iff _).1 hu).injective
    rw [LinearMap.coe_comp] at hi
    exact hv (linearIndependent_iff_injective_fintypeLinearCombination.2 hi.of_comp)
  ext p
  simp [closedCell, pointCoord, coord, Ring.inverse_non_unit _ hu]

end Published2.Links.IdealTetrahedron

end
