/-
Rotations of four-space and of its spinors.
-/
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Regauge

/-!
# Rotations of vectors and spinors

Every rotation of the quaternions is `v ↦ a v b⁻¹` with unit quaternions `a` and `b`, which are
unique up to a common sign.  For the basis `e` of `1, i, j, k` and any quaternion `u` the sum of the
products `(a e b⁻¹) u e⁻¹` is a real multiple of `a`.  So `a` and `b` can be chosen measurably.

## Main results

* `FurtherProofs.MonopoleKnot.exists_toQuaternion_mulVec`: the two unit quaternions.
* `FurtherProofs.MonopoleKnot.exists_spinTurn`: measurable rotations of the frames of a manifold
  come with measurable rotations of the spinors.
-/

open scoped Quaternion Matrix
open Set MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A rotation of vectors is given by two unit quaternions. -/
theorem exists_toQuaternion_mulVec {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) : ∃ a b : ℍ[ℝ], ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      ∀ v : PiLp 2 fun _ : Fin 4 => ℝ,
        toQuaternion (toLp 2 (R.mulVec v)) = a * toQuaternion v * star b := by
  have hv (v : Fin 4 → ℝ) : (toQuaternion (toLp 2 v)).re = v 0 ∧
      (toQuaternion (toLp 2 v)).imI = v 1 ∧ (toQuaternion (toLp 2 v)).imJ = v 2 ∧
        (toQuaternion (toLp 2 v)).imK = v 3 := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨q, h0, h1, h2, h3⟩ : ∃ q : ℍ[ℝ], q.re = R 0 0 ∧ q.imI = R 1 0 ∧ q.imJ = R 2 0 ∧
    q.imK = R 3 0 := ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
  have hRR := transpose_mul_of_mem hR
  have hq : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    have h := congrFun (congrFun hRR 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.one_apply_eq] at h
    rw [h0, h1, h2, h3]
    linear_combination h
  -- left multiplication with the conjugate of `q`
  let L : Matrix (Fin 4) (Fin 4) ℝ := !![q.re, q.imI, q.imJ, q.imK; -q.imI, q.re, q.imK, -q.imJ;
    -q.imJ, -q.imK, q.re, q.imI; -q.imK, q.imJ, -q.imI, q.re]
  have hL (v : Fin 4 → ℝ) : toQuaternion (toLp 2 (L.mulVec v)) =
      star q * toQuaternion (toLp 2 v) := by
    ext
    · simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, hv]
      simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp only [Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, hv]
      simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    · simp only [Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, hv]
      simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    · simp only [Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, hv]
      simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
  have hLL : Lᵀ * L = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_four] <;>
      first | linear_combination hq | ring
  have hLd : L.det = 1 := by
    have : L.det = (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 2 := by
      simp [L, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [this, hq, one_pow]
  -- the rotation that is left fixes the first vector
  set S := L * R with hS
  have hSS : Sᵀ * S = 1 := by
    rw [hS, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᵀ, hLL, Matrix.one_mul, hRR]
  have hS0 : S 0 0 = 1 := by
    rw [hS, Matrix.mul_apply, Fin.sum_univ_four, ← h0, ← h1, ← h2, ← h3]
    simp only [L, Matrix.of_apply, Matrix.cons_val]
    linear_combination hq
  have hcol (i : Fin 3) : S i.succ 0 = 0 := by
    have h := congrFun (congrFun hSS 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
    simp only [Matrix.transpose_apply, Matrix.one_apply_eq, hS0, one_mul, add_eq_left] at h
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h i
      (Finset.mem_univ i))
  have hrow (i : Fin 3) : S 0 i.succ = 0 := by
    have h := congrFun (congrFun hSS 0) i.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_ne (Fin.succ_ne_zero i).symm] at h
    simpa [hS0, hcol] using h
  have hsub : S.submatrix Fin.succ Fin.succ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    refine Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 ?_, ?_⟩
    · ext i j
      have h := congrFun (congrFun hSS i.succ) j.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
      simp only [Matrix.transpose_apply, hrow, zero_mul, zero_add] at h
      refine Eq.trans ?_ (h.trans ?_)
      · rfl
      · simp [Matrix.one_apply]
    · have h : S.det = 1 := by
        rw [hS, Matrix.det_mul, hLd, (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2, one_mul]
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ] at h
      simpa [hS0, hcol] using h
  obtain ⟨c, hc, hcS⟩ := Gauge.exists_rotationMatrix_eq hsub
  have hc1 : c.re ^ 2 + c.imI ^ 2 + c.imJ ^ 2 + c.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hc, one_mul]
  have hSc (i j : Fin 3) : S i.succ j.succ = Gauge.rotationMatrix c i j :=
    (congrFun (congrFun hcS i) j).symm
  have hSv (v : Fin 4 → ℝ) : toQuaternion (toLp 2 (S.mulVec v)) =
      c * toQuaternion (toLp 2 v) * star c := by
    have hw0 : S.mulVec v 0 = v 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3), hS0, hrow]
    have hw (i : Fin 3) : S.mulVec v i.succ = Gauge.rotationMatrix c i 0 * v 1 +
        Gauge.rotationMatrix c i 1 * v 2 + Gauge.rotationMatrix c i 2 * v 3 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hcol, zero_mul, zero_add,
        Fin.sum_univ_three, hSc, hSc, hSc]
      rfl
    have hw1 := hw 0
    have hw2 := hw 1
    have hw3 := hw 2
    simp only [Gauge.rotationMatrix, Matrix.of_apply, Matrix.cons_val] at hw1 hw2 hw3
    ext
    · simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hv, hw0]
      linear_combination (-v 0) * hc1
    · simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hv]
      refine hw1.trans ?_
      ring
    · simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hv]
      refine hw2.trans ?_
      ring
    · simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hv]
      refine hw3.trans ?_
      ring
  have hq1 : q * star q = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_def', hq, Quaternion.coe_one]
  have hqn : ‖q‖ = 1 := by
    have h : ‖q‖ * ‖q‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', hq]
    exact (mul_self_eq_one_iff.1 h).resolve_right fun h => by linarith [norm_nonneg q]
  refine ⟨q * c, c, by rw [norm_mul, hqn, hc, one_mul], hc, fun v => ?_⟩
  have h := hL (R.mulVec v)
  rw [Matrix.mulVec_mulVec, ← hS, hSv] at h
  rw [mul_assoc q, mul_assoc q, h, ← mul_assoc, hq1, one_mul]

/-- The quaternions `1, i, j, k`. -/
private def unitQuaternion (i : Fin 4) : ℍ[ℝ] := toQuaternion (EuclideanSpace.single i 1)

private theorem unitQuaternion_coord (i : Fin 4) :
    (unitQuaternion i).re = (if i = 0 then 1 else 0) ∧
      (unitQuaternion i).imI = (if i = 1 then 1 else 0) ∧
        (unitQuaternion i).imJ = (if i = 2 then 1 else 0) ∧
          (unitQuaternion i).imK = (if i = 3 then 1 else 0) := by
  have h (v : PiLp 2 fun _ : Fin 4 => ℝ) : (toQuaternion v).re = v 0 ∧ (toQuaternion v).imI = v 1 ∧
      (toQuaternion v).imJ = v 2 ∧ (toQuaternion v).imK = v 3 := ⟨rfl, rfl, rfl, rfl⟩
  simp only [unitQuaternion, h]
  simp [eq_comm]

private theorem sum_conj_unitQuaternion (p : ℍ[ℝ]) :
    ∑ m, unitQuaternion m * p * star (unitQuaternion m) = ((4 * p.re : ℝ) : ℍ[ℝ]) := by
  rw [Fin.sum_univ_four]
  ext
  · simp [unitQuaternion_coord]
    ring
  all_goals simp [unitQuaternion_coord]

private theorem sum_smul_unitQuaternion (R : Matrix (Fin 4) (Fin 4) ℝ) (m : Fin 4) :
    toQuaternion (toLp 2 (R.mulVec (EuclideanSpace.single m 1))) =
      ∑ i, R i m • unitQuaternion i := by
  have h (v : PiLp 2 fun _ : Fin 4 => ℝ) : (toQuaternion v).re = v 0 ∧ (toQuaternion v).imI = v 1 ∧
      (toQuaternion v).imJ = v 2 ∧ (toQuaternion v).imK = v 3 := ⟨rfl, rfl, rfl, rfl⟩
  rw [Fin.sum_univ_four]
  ext <;> simp [unitQuaternion_coord, h]

/-- Measurable rotations of vectors come from measurable rotations of the spinors. -/
theorem exists_spinTurn {M : Type*} [TopologicalSpace M] {R : M → Matrix (Fin 4) (Fin 4) ℝ}
    (hR : ∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hm : ∀ i j, Measurable[borel M] fun x => R x i j) :
    ∃ A : SpinTurn M, A.matrix = R ∧ ∀ x, R x = 1 → A.left x = 1 ∧ A.right x = 1 := by
  classical
  borelize M ℍ[ℝ]
  let c (m : Fin 4) (x : M) : ℍ[ℝ] := ∑ i, R x i m • unitQuaternion i
  have hc (m : Fin 4) : StronglyMeasurable (c m) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ => (hm i m).stronglyMeasurable.smul_const _
  let s (l : Fin 4) (x : M) : ℍ[ℝ] := ∑ m, c m x * unitQuaternion l * star (unitQuaternion m)
  have hs (l : Fin 4) : Measurable (s l) :=
    (Finset.stronglyMeasurable_fun_sum _ fun m _ => ((hc m).mul_const _).mul_const _).measurable
  let t (x : M) : ℍ[ℝ] := if s 0 x = 0 then if s 1 x = 0 then if s 2 x = 0 then s 3 x else s 2 x
    else s 1 x else s 0 x
  have h0 (l : Fin 4) : MeasurableSet {x | s l x = 0} := hs l (measurableSet_singleton 0)
  have ht : Measurable t :=
    .ite (h0 0) (.ite (h0 1) (.ite (h0 2) (hs 3) (hs 2)) (hs 1)) (hs 0)
  let a (x : M) : ℍ[ℝ] := ‖t x‖⁻¹ • t x
  have ha : StronglyMeasurable a := (ht.norm.inv.stronglyMeasurable).smul ht.stronglyMeasurable
  let b (x : M) : ℍ[ℝ] := star (c 0 x) * a x
  have hb : StronglyMeasurable b := (hc 0).star.mul ha
  have hu : unitQuaternion 0 = 1 := by ext <;> simp [unitQuaternion_coord]
  have key (x : M) : ∃ (p q : ℍ[ℝ]) (ε : ℝ), ε * ε = 1 ∧ ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ a x = ε • p ∧
      b x = ε • q ∧ ∀ v : PiLp 2 fun _ : Fin 4 => ℝ,
        toQuaternion (toLp 2 ((R x).mulVec v)) = p * toQuaternion v * star q := by
    obtain ⟨p, q, hp, hq, h⟩ := exists_toQuaternion_mulVec (hR x)
    have h1 (m : Fin 4) : c m x = p * unitQuaternion m * star q :=
      (sum_smul_unitQuaternion (R x) m).symm.trans (h _)
    have h2 (l : Fin 4) : s l x = (4 * (star q * unitQuaternion l).re) • p := by
      have h3 (m : Fin 4) : c m x * unitQuaternion l * star (unitQuaternion m) =
          p * (unitQuaternion m * (star q * unitQuaternion l) * star (unitQuaternion m)) := by
        rw [h1]
        simp only [mul_assoc]
      simp only [s, h3, ← Finset.mul_sum, sum_conj_unitQuaternion]
      rw [Quaternion.mul_coe_eq_smul]
    have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
    have h4 (l : Fin 4) : s l x = 0 ↔ (star q * unitQuaternion l).re = 0 := by
      rw [h2, smul_eq_zero, or_iff_left hp0, mul_eq_zero, or_iff_right (by norm_num)]
    have h5 : ∃ r : ℝ, r ≠ 0 ∧ t x = r • p := by
      have h6 (l : Fin 4) (hl : s l x ≠ 0) : ∃ r : ℝ, r ≠ 0 ∧ s l x = r • p :=
        ⟨_, mul_ne_zero (by norm_num) fun h => hl ((h4 l).2 h), h2 l⟩
      by_cases e0 : s 0 x = 0
      · by_cases e1 : s 1 x = 0
        · by_cases e2 : s 2 x = 0
          · have e3 : s 3 x ≠ 0 := fun e3 => by
              rw [h4] at e0 e1 e2 e3
              simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
                Quaternion.imJ_star, Quaternion.imK_star, unitQuaternion_coord] at e0 e1 e2 e3
              have : q = 0 := Quaternion.ext _ _ (by simpa using e0) (by simpa using e1)
                (by simpa using e2) (by simpa using e3)
              rw [this, norm_zero] at hq
              exact zero_ne_one hq
            simpa only [t, if_pos e0, if_pos e1, if_pos e2] using h6 3 e3
          · simpa only [t, if_pos e0, if_pos e1, if_neg e2] using h6 2 e2
        · simpa only [t, if_pos e0, if_neg e1] using h6 1 e1
      · simpa only [t, if_neg e0] using h6 0 e0
    obtain ⟨r, hr, htx⟩ := h5
    have hax : a x = (|r|⁻¹ * r) • p := by
      simp only [a, htx, norm_smul, hp, mul_one, Real.norm_eq_abs, smul_smul]
    have hε : (|r|⁻¹ * r) * (|r|⁻¹ * r) = 1 := by
      have : |r| ≠ 0 := abs_ne_zero.2 hr
      field_simp
      rw [sq_abs]
    refine ⟨p, q, |r|⁻¹ * r, hε, hp, hq, hax, ?_, h⟩
    have hpp : star p * p = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp, one_mul,
        Quaternion.coe_one]
    simp only [b, h1, hu, mul_one, star_mul, star_star, hax, mul_smul_comm]
    rw [mul_assoc, hpp, mul_one]
  have hU {p : ℍ[ℝ]} (hp : ‖p‖ = 1) : p ∈ unitary ℍ[ℝ] := by
    rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self, hp, one_mul, Quaternion.coe_one]
    exact ⟨rfl, rfl⟩
  have hab (x : M) : a x ∈ unitary ℍ[ℝ] ∧ b x ∈ unitary ℍ[ℝ] ∧ ∀ v : PiLp 2 fun _ : Fin 4 => ℝ,
      toQuaternion (toLp 2 ((R x).mulVec v)) = a x * toQuaternion v * star (b x) := by
    obtain ⟨p, q, ε, hε, hp, hq, hax, hbx, h⟩ := key x
    have hε1 : ‖ε‖ = 1 := by
      rw [Real.norm_eq_abs]
      exact (abs_eq one_pos.le).2 (mul_self_eq_one_iff.1 hε)
    refine ⟨hU (by rw [hax, norm_smul, hε1, hp, one_mul]), hU (by rw [hbx, norm_smul, hε1, hq,
      one_mul]), fun v => ?_⟩
    rw [h, hax, hbx, Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      hε, one_smul]
  refine ⟨⟨R, hR, hm, fun x => ⟨a x, (hab x).1⟩, ha.measurable, fun x => ⟨b x, (hab x).2.1⟩,
    hb.measurable, fun x => (hab x).2.2⟩, rfl, fun x hx => ?_⟩
  have h1 (m : Fin 4) : c m x = unitQuaternion m := by
    simp [c, hx, Matrix.one_apply]
  have h2 : s 0 x = ((4 : ℝ) : ℍ[ℝ]) := by
    have h := sum_conj_unitQuaternion 1
    rw [Quaternion.re_one, mul_one] at h
    simp only [s, h1, hu, h]
  have h3 : a x = 1 := by
    have h4 : s 0 x ≠ 0 := by
      rw [h2, ← Quaternion.coe_zero, ne_eq, Quaternion.coe_inj]
      norm_num
    simp only [a, t, if_neg h4]
    rw [h2, Quaternion.norm_coe, Quaternion.smul_coe]
    norm_num
  exact ⟨Subtype.ext h3, Subtype.ext (by
    show star (c 0 x) * a x = 1
    rw [h1, hu, h3, star_one, one_mul])⟩

end FurtherProofs.MonopoleKnot
