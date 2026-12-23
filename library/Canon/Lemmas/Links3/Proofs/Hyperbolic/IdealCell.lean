import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Hyperbolic.IdealSimplex
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Coordinates

/-!
# The cell of four vectors and ideal tetrahedra

Some proofs describe an ideal tetrahedron by four vectors of `ℂ²`: its cell consists of the points
that are given by positive weights on them (`Canon.IdealTetrahedron.cell`). The vectors are
homogeneous coordinates of points at infinity. When their null forms are independent, the cell is
the interior of the official ideal simplex with these vertices, whose closure is the whole simplex.
So the official ideal tetrahedra are the closures of the cells of independent vectors.

## Main results

* `Published3.Links.IdealCell.cell_eq_interior_idealSimplex`
* `Published3.Links.IdealCell.closure_cell_eq_idealSimplex`
* `Published3.Links.IdealCell.isIdealTetrahedron_iff_exists_cell`
-/

noncomputable section

open Canon.IdealTetrahedron Filter Matrix Set Topology
open Hyperbolic (idealPointMatrix idealSimplex IsIdealTetrahedron)
open scoped OnePoint

namespace Published3.Links.IdealCell

/-- The point at infinity with the homogeneous coordinates `w`. -/
def idealPoint (w : Fin 2 → ℂ) : OnePoint ℂ :=
  if w 1 = 0 then ∞ else (w 0 / w 1 : ℂ)

/-- The null form of a vector is a positive multiple of the null matrix of its point at infinity. -/
theorem exists_nullForm_eq_smul {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ nullForm w = r • idealPointMatrix (idealPoint w) := by
  by_cases h : w 1 = 0
  · have h0 : w 0 ≠ 0 := fun h0 => hw (funext fun a => by fin_cases a <;> assumption)
    refine ⟨Complex.normSq (w 0), Complex.normSq_pos.2 h0, ?_⟩
    rw [idealPoint, if_pos h]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [nullForm_apply, idealPointMatrix, h, Complex.mul_conj]
  · refine ⟨Complex.normSq (w 1), Complex.normSq_pos.2 h, ?_⟩
    have h' : (starRingEnd ℂ) (w 1) ≠ 0 := by simpa using h
    rw [idealPoint, if_neg h]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [nullForm_apply, idealPointMatrix, Complex.normSq_eq_conj_mul_self] <;> field_simp

variable {v : Fin 4 → Fin 2 → ℂ}

/-- The coordinates of the point given by weights are a positive multiple of the weights. -/
theorem pointCoord_formPoint (hv : IsIndependent v) {w : Fin 4 → ℝ}
    (h : 0 < (nullSum v w 1 1).re ∧ 0 < (nullSum v w).det.re) :
    pointCoord v (formPoint (nullSum v w)) = (√(nullSum v w).det.re)⁻¹ • w := by
  rw [pointCoord, toHermitian_formPoint (isHermitian_nullSum v w) h.1 h.2, map_smul,
    coord_nullSum hv]

/-- The weights of a point are its coordinates. -/
theorem nullSum_pointCoord (hv : IsIndependent v) (p : Canon.UpperHalfSpace3) :
    nullSum v (pointCoord v p) = p.toHermitian :=
  nullSum_coord hv (isHermitian_toHermitian p)

/-- A point is given by its coordinates as weights. -/
theorem formPoint_nullSum_pointCoord (hv : IsIndependent v) (p : Canon.UpperHalfSpace3) :
    formPoint (nullSum v (pointCoord v p)) = p :=
  formPoint_eq_of_eq_smul one_pos (by rw [nullSum_pointCoord hv, one_smul])

/-- The cell consists of the points with positive coordinates. -/
theorem mem_cell_iff (hv : IsIndependent v) {p : Canon.UpperHalfSpace3} :
    p ∈ cell v ↔ ∀ k, 0 < pointCoord v p k := by
  constructor
  · rintro ⟨w, hw, rfl⟩ k
    have h := nullSum_pos (v := v) (fun k => (hw k).le) (hw 0) (hw 1)
      (sub_ne_zero.1 (vecDet_ne_zero hv (by decide : (0 : Fin 4) ≠ 1)))
    rw [pointCoord_formPoint hv h]
    exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 h.2)) (hw k)
  · exact fun h => ⟨pointCoord v p, h, formPoint_nullSum_pointCoord hv p⟩

/-- Moving the coordinates of a point a little in one direction gives nearby points, whose
coordinates are positive multiples of the moved ones. -/
theorem tendsto_formPoint_add (hv : IsIndependent v) (p : Canon.UpperHalfSpace3)
    (u : Fin 4 → ℝ) :
    Tendsto (fun ε : ℝ => formPoint (nullSum v (pointCoord v p + ε • u))) (𝓝[>] 0) (𝓝 p) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ c : ℝ, 0 < c ∧
        pointCoord v (formPoint (nullSum v (pointCoord v p + ε • u))) =
          c • (pointCoord v p + ε • u) := by
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun ε => nullSum v (pointCoord v p + ε • u)
  have hF : Continuous F := by
    simp only [F, ← nullSumLinear_apply]
    exact (nullSumLinear v).continuous_of_finiteDimensional.comp (by fun_prop)
  have hpos : IsOpen {M : Matrix (Fin 2) (Fin 2) ℂ | 0 < (M 1 1).re ∧ 0 < M.det.re} :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.matrix_elem 1 1))).and
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_id.matrix_det))
  have h0 : F 0 = p.toHermitian := by simp [F, nullSum_pointCoord hv]
  have hmem : F 0 ∈ {M : Matrix (Fin 2) (Fin 2) ℂ | 0 < (M 1 1).re ∧ 0 < M.det.re} := by
    have h := smul_toHermitian_pos one_pos p
    rw [one_smul] at h
    exact ⟨h0 ▸ h.1, by rw [h0, h.2]; norm_num⟩
  refine ⟨?_, ?_⟩
  · have h := (continuousOn_formPoint.continuousAt (hpos.mem_nhds hmem)).comp hF.continuousAt
    have hp : formPoint (F 0) = p := by
      rw [h0]
      exact formPoint_eq_of_eq_smul one_pos (one_smul ℝ _).symm
    have h' : Tendsto (formPoint ∘ F) (𝓝 0) (𝓝 p) := hp ▸ h.tendsto
    exact h'.mono_left nhdsWithin_le_nhds
  · filter_upwards [nhdsWithin_le_nhds ((hpos.preimage hF).mem_nhds hmem)] with ε hε
    exact ⟨_, inv_pos.2 (Real.sqrt_pos.2 hε.2), pointCoord_formPoint hv hε⟩

/-- The closure of the cell is the closed cell. -/
theorem closure_cell (hv : IsIndependent v) : closure (cell v) = closedCell v := by
  refine (closure_minimal (fun p hp k => ((mem_cell_iff hv).1 hp k).le)
    (isClosed_closedCell v)).antisymm fun p hp => ?_
  obtain ⟨hlim, hev⟩ := tendsto_formPoint_add hv p 1
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hev, self_mem_nhdsWithin] with ε ⟨c, hc, h⟩ (hε : 0 < ε)
  refine (mem_cell_iff hv).2 fun k => ?_
  rw [h]
  exact mul_pos hc (add_pos_of_nonneg_of_pos (hp k) (by simpa using hε))

/-- The interior of the closed cell is the cell. -/
theorem interior_closedCell (hv : IsIndependent v) : interior (closedCell v) = cell v := by
  refine Subset.antisymm (fun p hp => (mem_cell_iff hv).2 fun k => ?_)
    (interior_maximal (fun p hp k => ((mem_cell_iff hv).1 hp k).le) ?_)
  · refine lt_of_le_of_ne (interior_subset hp k) fun h0 => ?_
    obtain ⟨hlim, hev⟩ := tendsto_formPoint_add hv p (-Pi.single k 1)
    obtain ⟨ε, ⟨hmem, c, hc, h⟩, hε⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 hp)).and
      hev |>.and self_mem_nhdsWithin).exists
    have hk : 0 ≤ pointCoord v (formPoint (nullSum v (pointCoord v p + ε • -Pi.single k 1))) k :=
      hmem k
    rw [h] at hk
    simp only [Pi.smul_apply, Pi.add_apply, ← h0, Pi.neg_apply, Pi.single_eq_same, smul_eq_mul,
      mul_neg, mul_one, zero_add] at hk
    exact absurd hk (not_le.2 (neg_neg_of_pos (mul_pos hc hε)))
  · rw [show cell v = ⋂ k, {p | 0 < pointCoord v p k} from
      Set.ext fun p => by rw [mem_cell_iff hv, mem_iInter]; rfl]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const ((continuous_apply k).comp (continuous_pointCoord v))

/-- The matrix of a point is the same in the two models of the half-space. -/
theorem toHermitian_toOther (p : Hyperbolic.UpperHalfSpace) :
    (Hyperbolic.UpperHalfSpace.toOther p).toHermitian = Hyperbolic.HalfSpaceAux.herm p.z p.t := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Canon.UpperHalfSpace3.toHermitian, Hyperbolic.HalfSpaceAux.herm, Complex.mul_conj,
      div_eq_inv_mul]

/-- The closed cell is the official ideal simplex whose vertices have the vectors as homogeneous
coordinates. -/
theorem preimage_closedCell (hv : IsIndependent v) :
    Hyperbolic.UpperHalfSpace.toOther ⁻¹' closedCell v =
      idealSimplex fun k => idealPoint (v k) := by
  have hne : ∀ k, v k ≠ 0 := fun k h => hv.ne_zero k (by ext a b; simp [nullForm_apply, h])
  choose r hr hvr using fun k => exists_nullForm_eq_smul (hne k)
  have hsum : ∀ w : Fin 4 → ℝ,
      nullSum v w = ∑ k, (w k * r k) • idealPointMatrix (idealPoint (v k)) := fun w => by
    simp only [nullSum_eq_sum, hvr, smul_smul]
  ext p
  constructor
  · intro hp
    refine ⟨fun k => pointCoord v (Hyperbolic.UpperHalfSpace.toOther p) k * r k,
      fun k => mul_nonneg (hp k) (hr k).le, ?_⟩
    rw [← toHermitian_toOther, ← hsum, nullSum_pointCoord hv]
  · rintro ⟨c, hc, h⟩ k
    have hc' : nullSum v (fun k => c k / r k) =
        (Hyperbolic.UpperHalfSpace.toOther p).toHermitian := by
      rw [toHermitian_toOther, h, hsum]
      exact Finset.sum_congr rfl fun k _ => by rw [div_mul_cancel₀ _ (hr k).ne']
    rw [pointCoord, ← hc', coord_nullSum hv]
    exact div_nonneg (hc k) (hr k).le

/-- **The cell of four vectors with independent null forms is the interior of the official ideal
simplex** whose vertices have the vectors as homogeneous coordinates. -/
theorem cell_eq_interior_idealSimplex (hv : IsIndependent v) :
    Hyperbolic.UpperHalfSpace.toOther ⁻¹' cell v =
      interior (idealSimplex fun k => idealPoint (v k)) := by
  rw [← preimage_closedCell hv, ← interior_closedCell hv]
  exact Hyperbolic.UpperHalfSpace.toOther.toHomeomorph.preimage_interior _

/-- **The closure of the cell is the official ideal simplex.** -/
theorem closure_cell_eq_idealSimplex (hv : IsIndependent v) :
    closure (Hyperbolic.UpperHalfSpace.toOther ⁻¹' cell v) =
      idealSimplex fun k => idealPoint (v k) := by
  rw [← preimage_closedCell hv, ← closure_cell hv]
  exact (Hyperbolic.UpperHalfSpace.toOther.toHomeomorph.preimage_closure _).symm

/-- **The official ideal tetrahedra are the closures of the cells** of four vectors with independent
null forms. -/
theorem isIdealTetrahedron_iff_exists_cell {T : Set Hyperbolic.UpperHalfSpace} :
    IsIdealTetrahedron T ↔ ∃ v : Fin 4 → Fin 2 → ℂ, IsIndependent v ∧
      T = closure (Hyperbolic.UpperHalfSpace.toOther ⁻¹' cell v) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hvec : ∀ x : OnePoint ℂ, ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ idealPoint w = x ∧
        nullForm w = idealPointMatrix x := fun x => by
      induction x using OnePoint.rec with
      | infty =>
        refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), by simp [idealPoint], ?_⟩
        ext a b
        fin_cases a <;> fin_cases b <;> simp [nullForm_apply, idealPointMatrix]
      | coe z =>
        refine ⟨![z, 1], fun h => one_ne_zero (congrFun h 1), by simp [idealPoint], ?_⟩
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [nullForm_apply, idealPointMatrix, Complex.mul_conj]
    choose v hv hva hvn using fun k => hvec (a k)
    have hI : IsIndependent v := by simpa only [IsIndependent, hvn] using ha
    exact ⟨v, hI, by simp only [closure_cell_eq_idealSimplex hI, hva]⟩
  · rintro ⟨v, hv, rfl⟩
    have hne : ∀ k, v k ≠ 0 := fun k h => hv.ne_zero k (by ext a b; simp [nullForm_apply, h])
    choose r hr hvr using fun k => exists_nullForm_eq_smul (hne k)
    refine ⟨fun k => idealPoint (v k), ?_, closure_cell_eq_idealSimplex hv⟩
    have h := hv.units_smul fun k => Units.mk0 (r k)⁻¹ (inv_ne_zero (hr k).ne')
    convert h using 1
    funext k
    exact ((inv_smul_eq_iff₀ (hr k).ne').2 (hvr k)).symm

end Published3.Links.IdealCell
