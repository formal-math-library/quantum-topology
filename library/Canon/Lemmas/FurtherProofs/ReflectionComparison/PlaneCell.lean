import Canon.Lemmas.HomotopyGroup.Sphere
import Canon.Lemmas.Kirby.ProjectivePlane

/-!
# The cell of dimension four of the complex projective plane

The cube `[0, 1]³` with its boundary collapsed is the unit sphere of `ℂ²`, and the cone on it maps
onto the complex projective plane: `(r, (c, a))` goes to `[r a : r c : √(1 - r²)]`.  This map is
injective for `0 < r < 1`, takes the vertex `r = 0` to `[0 : 0 : 1]` and is the Hopf map for
`r = 1`.

## Main results

* `FurtherProofs.ReflectionComparison.cubeSphere`: the collapse of the cube to the sphere.
* `FurtherProofs.ReflectionComparison.coneCell`: the map onto the projective plane.
* `FurtherProofs.ReflectionComparison.surjective_coneCell`,
  `FurtherProofs.ReflectionComparison.eq_of_coneCell_eq`: it is onto, and what it identifies.
-/

open Kirby Kirby.ProjectivePlane Set Topology
open scoped unitInterval

noncomputable section

namespace FurtherProofs.ReflectionComparison

/-- The collapse of the cube `[0, 1]³` to the unit sphere of `ℂ²`. -/
def cubeSphere (t : Fin 3 → I) : ℂ × ℂ :=
  toR4.symm (SphereCollapse.collapse 3 t).1

/-- The collapse is continuous. -/
theorem continuous_cubeSphere : Continuous cubeSphere :=
  toR4.symm.continuous.comp
    (continuous_subtype_val.comp (SphereCollapse.collapse 3).1.continuous)

/-- The collapse takes its values in the unit sphere. -/
theorem normSq_cubeSphere (t : Fin 3 → I) :
    Complex.normSq (cubeSphere t).1 + Complex.normSq (cubeSphere t).2 = 1 := by
  have h := norm_toR4_sq (cubeSphere t)
  rw [cubeSphere, toR4.apply_symm_apply,
    mem_sphere_zero_iff_norm.1 (SphereCollapse.collapse 3 t).2, one_pow] at h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact h.symm

/-- The boundary of the cube goes to the point `(1, 0)`. -/
theorem cubeSphere_of_mem_boundary {t : Fin 3 → I} (ht : t ∈ Cube.boundary (Fin 3)) :
    cubeSphere t = (1, 0) := by
  have h : SphereCollapse.collapse 3 t = SphereCollapse.northPole 3 :=
    (SphereCollapse.collapse 3).2 t ht
  rw [cubeSphere, h, toR4_symm_apply]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [SphereCollapse.northPole]

/-- Only points of the boundary of the cube are identified. -/
theorem eq_of_cubeSphere_eq {t t' : Fin 3 → I} (h : cubeSphere t = cubeSphere t') :
    (t ∈ Cube.boundary (Fin 3) ∧ t' ∈ Cube.boundary (Fin 3)) ∨ t = t' :=
  SphereCollapse.eq_of_collapse_eq (Subtype.ext (toR4.symm.injective h))

/-- The collapse is onto the unit sphere. -/
theorem exists_cubeSphere_eq {q : ℂ × ℂ} (hq : Complex.normSq q.1 + Complex.normSq q.2 = 1) :
    ∃ t, cubeSphere t = q := by
  have h : toR4 q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    have h1 := norm_toR4_sq q
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hq] at h1
    exact mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1)
  obtain ⟨t, ht⟩ := SphereCollapse.collapse_surjective (k := 3) (by norm_num) ⟨toR4 q, h⟩
  exact ⟨t, by rw [cubeSphere, ht, toR4.symm_apply_apply]⟩

/-- Homogeneous coordinates of the points of the cell of dimension four. -/
def coneVec (z : I × (Fin 3 → I)) : Fin 3 → ℂ :=
  ![((z.1 : ℝ) : ℂ) * (cubeSphere z.2).2, ((z.1 : ℝ) : ℂ) * (cubeSphere z.2).1,
    (√(1 - (z.1 : ℝ) ^ 2) : ℝ)]

/-- The homogeneous coordinates are continuous. -/
theorem continuous_coneVec : Continuous coneVec := by
  have h0 : Continuous fun z : I × (Fin 3 → I) => ((z.1 : ℝ) : ℂ) := by fun_prop
  have h1 := continuous_cubeSphere.comp (continuous_snd (X := I))
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact h0.mul (continuous_snd.comp h1)
  · exact h0.mul (continuous_fst.comp h1)
  · exact Complex.continuous_ofReal.comp (by fun_prop)

/-- The number under the square root is not negative. -/
theorem one_sub_sq_nonneg (r : I) : 0 ≤ 1 - (r : ℝ) ^ 2 :=
  sub_nonneg.2 (pow_le_one₀ r.2.1 r.2.2)

/-- The homogeneous coordinates have norm one. -/
theorem sum_normSq_coneVec (z : I × (Fin 3 → I)) : ∑ i, Complex.normSq (coneVec z i) = 1 := by
  have h := normSq_cubeSphere z.2
  have h1 : Complex.normSq ((√(1 - (z.1 : ℝ) ^ 2) : ℝ) : ℂ) = 1 - (z.1 : ℝ) ^ 2 := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (one_sub_sq_nonneg z.1)]
  rw [Fin.sum_univ_three]
  change Complex.normSq (((z.1 : ℝ) : ℂ) * (cubeSphere z.2).2) +
    Complex.normSq (((z.1 : ℝ) : ℂ) * (cubeSphere z.2).1) +
      Complex.normSq ((√(1 - (z.1 : ℝ) ^ 2) : ℝ) : ℂ) = 1
  rw [h1, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
  linear_combination (z.1 : ℝ) * z.1 * h

/-- The homogeneous coordinates are not all zero. -/
theorem coneVec_ne_zero (z : I × (Fin 3 → I)) : coneVec z ≠ 0 := fun h => by
  have := sum_normSq_coneVec z
  simp [h] at this

/-- The map of the cone on the cube onto the projective plane. -/
def coneCell (z : I × (Fin 3 → I)) : ProjectivePlane :=
  mk ⟨coneVec z, coneVec_ne_zero z⟩

/-- The map of the cone is continuous. -/
theorem continuous_coneCell : Continuous coneCell :=
  continuous_mk.comp (continuous_coneVec.subtype_mk _)

/-- Two points of the cone with the same image have the same height, and the same point of the
sphere unless the height is `0` or `1`. -/
theorem eq_of_coneCell_eq {z z' : I × (Fin 3 → I)} (h : coneCell z = coneCell z') :
    z.1 = z'.1 ∧ (z.1 ≠ 0 → z.1 ≠ 1 → cubeSphere z.2 = cubeSphere z'.2) := by
  obtain ⟨l, hl⟩ := mk_eq_mk_iff.1 h
  have hl' : ∀ i, l * coneVec z' i = coneVec z i := fun i => congrFun hl i
  have hn : Complex.normSq l = 1 := by
    have h1 := sum_normSq_coneVec z
    simp only [← hl', Complex.normSq_mul, ← Finset.mul_sum, sum_normSq_coneVec, mul_one] at h1
    exact h1
  have h2 : l * ((√(1 - (z'.1 : ℝ) ^ 2) : ℝ) : ℂ) = ((√(1 - (z.1 : ℝ) ^ 2) : ℝ) : ℂ) := hl' 2
  have hr : z.1 = z'.1 := by
    have h3 := congrArg Complex.normSq h2
    rw [Complex.normSq_mul, hn, one_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
      Real.mul_self_sqrt (one_sub_sq_nonneg _), Real.mul_self_sqrt (one_sub_sq_nonneg _)] at h3
    exact Subtype.ext ((pow_left_inj₀ z.1.2.1 z'.1.2.1 two_ne_zero).1 (by linarith))
  refine ⟨hr, fun h0 h1 => ?_⟩
  have hs : ((√(1 - (z.1 : ℝ) ^ 2) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (one_sub_sq_nonneg _), sub_eq_zero, eq_comm,
      pow_eq_one_iff_of_nonneg z.1.2.1 two_ne_zero]
    exact fun e => h1 (Subtype.ext e)
  rw [← hr] at h2
  have hl1 : l = 1 := mul_right_cancel₀ hs (h2.trans (one_mul _).symm)
  have h0' : ((z.1 : ℝ) : ℂ) ≠ 0 := fun e => h0 (Subtype.ext (Complex.ofReal_eq_zero.1 e))
  have ha : ((z'.1 : ℝ) : ℂ) * (cubeSphere z'.2).2 = ((z.1 : ℝ) : ℂ) * (cubeSphere z.2).2 := by
    have h3 := hl' 0
    rwa [hl1, one_mul] at h3
  have hc : ((z'.1 : ℝ) : ℂ) * (cubeSphere z'.2).1 = ((z.1 : ℝ) : ℂ) * (cubeSphere z.2).1 := by
    have h3 := hl' 1
    rwa [hl1, one_mul] at h3
  rw [← hr] at ha hc
  exact Prod.ext (mul_left_cancel₀ h0' hc).symm (mul_left_cancel₀ h0' ha).symm

/-- Every point has homogeneous coordinates of norm one, the last one real and nonnegative. -/
theorem exists_mk_eq_and_nonneg (p : ProjectivePlane) :
    ∃ (w : { w : Fin 3 → ℂ // w ≠ 0 }) (s : ℝ), 0 ≤ s ∧ w.1 2 = s ∧
      ∑ i, Complex.normSq (w.1 i) = 1 ∧ mk w = p := by
  obtain ⟨v, rfl⟩ := surjective_mk p
  obtain ⟨u, s, hs, hu, hu0⟩ : ∃ (u : ℂ) (s : ℝ), 0 ≤ s ∧ u * v.1 2 = s ∧ u ≠ 0 := by
    by_cases h : v.1 2 = 0
    · exact ⟨1, 0, le_rfl, by simp [h], one_ne_zero⟩
    · exact ⟨(v.1 2)⁻¹, 1, zero_le_one, by simp [h], inv_ne_zero h⟩
  have hN : 0 < ∑ i, Complex.normSq (u * v.1 i) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 v.2
    exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.2 (mul_ne_zero hu0 hi)⟩
  set N := ∑ i, Complex.normSq (u * v.1 i) with hNdef
  have hN' : (((√N)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 hN).ne')
  refine ⟨⟨(((√N)⁻¹ : ℝ) * u : ℂ) • v.1, smul_ne_zero (mul_ne_zero hN' hu0) v.2⟩, (√N)⁻¹ * s,
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) hs, ?_, ?_, mk_eq_mk_iff.2 ⟨_, rfl⟩⟩
  · change (((√N)⁻¹ : ℝ) * u : ℂ) * v.1 2 = _
    rw [mul_assoc, hu, Complex.ofReal_mul]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp only [Complex.normSq_mul ((√N)⁻¹ : ℝ), ← Finset.mul_sum]
    rw [← hNdef, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hN.le,
      inv_mul_cancel₀ hN.ne']

/-- The cone covers the projective plane. -/
theorem surjective_coneCell : Function.Surjective coneCell := by
  intro p
  obtain ⟨w, s, hs, hw, hn, rfl⟩ := exists_mk_eq_and_nonneg p
  rw [Fin.sum_univ_three, hw, Complex.normSq_ofReal] at hn
  have h0 := Complex.normSq_nonneg (w.1 0)
  have h1 := Complex.normSq_nonneg (w.1 1)
  let r : I := ⟨√(1 - s ^ 2), Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by nlinarith)⟩
  have hr : (r : ℝ) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hrs : √(1 - (r : ℝ) ^ 2) = s := by rw [hr, sub_sub_cancel, Real.sqrt_sq hs]
  obtain ⟨t, ht0, ht1⟩ : ∃ t, ((r : ℝ) : ℂ) * (cubeSphere t).2 = w.1 0 ∧
      ((r : ℝ) : ℂ) * (cubeSphere t).1 = w.1 1 := by
    by_cases h : (r : ℝ) = 0
    · have h2 : Complex.normSq (w.1 0) + Complex.normSq (w.1 1) = 0 := by
        rw [h] at hr
        nlinarith
      refine ⟨fun _ => 0, ?_, ?_⟩
      · rw [h, Complex.ofReal_zero, zero_mul, eq_comm, ← Complex.normSq_eq_zero]
        linarith
      · rw [h, Complex.ofReal_zero, zero_mul, eq_comm, ← Complex.normSq_eq_zero]
        linarith
    · have h' : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
      obtain ⟨t, ht⟩ := exists_cubeSphere_eq
        (q := (((r : ℝ) : ℂ)⁻¹ * w.1 1, ((r : ℝ) : ℂ)⁻¹ * w.1 0)) (by
          simp only [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal]
          rw [← mul_add, inv_mul_eq_iff_eq_mul₀ (mul_self_ne_zero.2 h)]
          nlinarith)
      exact ⟨t, by rw [ht, mul_inv_cancel_left₀ h'], by rw [ht, mul_inv_cancel_left₀ h']⟩
  refine ⟨(r, t), congrArg mk (Subtype.ext (funext fun i => ?_))⟩
  fin_cases i
  · exact ht0
  · exact ht1
  · exact (congrArg Complex.ofReal hrs).trans hw.symm

end FurtherProofs.ReflectionComparison
