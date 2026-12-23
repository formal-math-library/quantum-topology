/-
The modes of a section along an invariant disc.
-/
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.LaurentTail
import Mathlib.Analysis.Complex.MeanValue

/-!
# The modes of a section along a disc

The modes of a holomorphic section over the punctured disc are averages over a circle.  The circle
acts on them by characters.  A section that extends to the disc has no singular modes, and the modes
of a section with tangent boundary values satisfy the equations of the tangent space of the brane.

## Main results

* `FurtherNotions.TorusKnotBrane.sectionMode_sectionRotation`: the action of the circle on the modes.
* `FurtherNotions.TorusKnotBrane.sectionMode_tangent`: the modes of tangent boundary values.
-/

noncomputable section

namespace FurtherNotions.TorusKnotBrane

open Complex ComplexConjugate Metric Real GromovWitten.TorusKnotBrane

/-- The average of a power over a circle about `0`. -/
theorem circleAverage_zpow {R : ℝ} (hR : 0 < R) (n : ℤ) :
    circleAverage (fun t : ℂ => t ^ n) 0 R = if n = 0 then 1 else 0 := by
  have h : (∮ t in C(0, R), (t - 0)⁻¹ • t ^ n) = ∮ t in C(0, R), (t - 0) ^ (n - 1) :=
    circleIntegral.integral_congr hR.le fun t ht => by
      have h0 : t ≠ 0 := norm_pos_iff.1 (mem_sphere_zero_iff_norm.1 ht ▸ hR)
      simp only [sub_zero, smul_eq_mul]
      rw [sub_eq_neg_add, zpow_add₀ h0, zpow_neg_one]
  rw [circleAverage_eq_circleIntegral hR.ne', h]
  split_ifs with h0
  · simp only [h0, zero_sub, zpow_neg_one]
    rw [circleIntegral.integral_sub_center_inv 0 hR.ne', smul_eq_mul,
      inv_mul_cancel₀ two_pi_I_ne_zero]
  · rw [circleIntegral.integral_sub_zpow_of_ne (by omega), smul_zero]

/-- The averages of a holomorphic function over the circles of an annulus agree. -/
theorem circleAverage_eq_of_annulus {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hc : ContinuousOn f (closedBall 0 R \ ball 0 r))
    (hd : ∀ t ∈ ball (0 : ℂ) R \ closedBall 0 r, DifferentiableAt ℂ f t) :
    circleAverage f 0 R = circleAverage f 0 r := by
  have h0 {t : ℂ} (ht : r ≤ ‖t‖) : t - 0 ≠ 0 := by
    rw [sub_zero]
    exact norm_pos_iff.1 (hr.trans_le ht)
  rw [circleAverage_eq_circleIntegral hr.ne', circleAverage_eq_circleIntegral (hr.trans_le hR).ne',
    circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hR Set.countable_empty]
  · exact ((continuousOn_id.sub continuousOn_const).inv₀ fun t ht =>
      h0 (not_lt.1 (mt mem_ball_zero_iff.2 ht.2))).smul hc
  · intro t ht
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z - 0) t := differentiableAt_id.sub_const 0
    exact (h1.inv (h0 (not_le.1 (mt mem_closedBall_zero_iff.2 ht.1.2)).le)).smul (hd t ht.1)

/-- The functions on the circle `‖t‖ = 1 / 2` in the definition of the modes. -/
theorem circleIntegrable_mode (s : puncturedSections) (i : Fin 3) (n : ℤ) :
    CircleIntegrable (fun t => t ^ n * s.1 t i) 0 (1 / 2) := by
  refine ContinuousOn.circleIntegrable (by norm_num) fun t ht => ?_
  rw [mem_sphere_zero_iff_norm] at ht
  have h0 : t ≠ 0 := norm_pos_iff.1 (ht ▸ by norm_num)
  have h1 := (s.2.1.differentiableAt (isOpen_puncturedDisc.mem_nhds
    (mem_puncturedDisc.2 ⟨ht ▸ by norm_num, h0⟩))).continuousAt
  exact ((continuousAt_zpow₀ t n (Or.inl h0)).mul (continuousAt_pi.1 h1 i)).continuousWithinAt

/-- The mode `k` of a coordinate of a section over the punctured disc. -/
def sectionMode (P Q μ : ℕ) (i : Fin 3) (k : ℤ) : puncturedSections →ₗ[ℝ] ℂ where
  toFun s := circleAverage (fun t => t ^ (-(k + discWeight P Q μ i)) * s.1 t i) 0 (1 / 2)
  map_add' s t := by
    rw [← circleAverage_add (circleIntegrable_mode s i _) (circleIntegrable_mode t i _)]
    congr 1
    ext u
    exact mul_add _ _ _
  map_smul' a s := by
    rw [RingHom.id_apply, ← circleAverage_smul]
    congr 1
    ext u
    exact mul_smul_comm a (u ^ (-(k + discWeight P Q μ i))) (s.1 u i)

/-- The modes of a section given by its modes. -/
theorem sectionMode_modeSection (P Q μ : ℕ) (c : Fin 3 → ℤ → ℂ) (i : Fin 3) {k : ℤ}
    (hk : k ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ)) :
    sectionMode P Q μ i k (modeSection P Q μ c) = c i k := by
  have h : circleAverage (fun t => t ^ (-(k + discWeight P Q μ i)) * (modeSection P Q μ c).1 t i) 0
      (1 / 2) = circleAverage (fun t => ∑ l ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ),
        c i l • t ^ (l - k)) 0 (1 / 2) := by
    refine circleAverage_congr_sphere fun t ht => ?_
    rw [mem_sphere_zero_iff_norm, abs_of_pos (by norm_num)] at ht
    have h0 : t ≠ 0 := norm_pos_iff.1 (ht ▸ by norm_num)
    rw [modeSection_apply _ (mem_puncturedDisc.2 ⟨ht ▸ by norm_num, h0⟩), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm, ← zpow_add₀ h0, smul_eq_mul]
    congr 2
    ring
  refine h.trans ?_
  rw [circleAverage_fun_sum]
  · simp only [circleAverage_fun_smul]
    rw [Finset.sum_eq_single k]
    · rw [sub_self, circleAverage_zpow (by norm_num), if_pos rfl, smul_eq_mul, mul_one]
    · intro l _ hl
      rw [circleAverage_zpow (by norm_num), if_neg (sub_ne_zero.2 hl), smul_zero]
    · exact fun h => absurd hk h
  · refine fun l _ => ContinuousOn.circleIntegrable (by norm_num) fun t ht => ?_
    have h0 : t ≠ 0 := norm_pos_iff.1 (mem_sphere_zero_iff_norm.1 ht ▸ by norm_num)
    exact ((continuousAt_zpow₀ t (l - k) (Or.inl h0)).const_smul (c i l)).continuousWithinAt

/-- A section that extends to the disc has no modes that are singular at `0`. -/
theorem sectionMode_eq_zero {P Q μ : ℕ} {s : puncturedSections}
    (hs : s ∈ (interiorSections P Q μ).toSubmodule) {i : Fin 3} {k : ℤ}
    (hk : k + discWeight P Q μ i < 0) : sectionMode P Q μ i k s = 0 := by
  obtain ⟨F, hF, hs⟩ := hs
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := -(k + discWeight P Q μ i) - 1) (by omega)
  have h1 : DifferentiableOn ℂ (fun t => t ^ (m + 1) * F t i) (ball 0 1) :=
    (differentiableOn_id.pow _).mul (differentiableOn_pi.1 hF i)
  have h2 : closedBall (0 : ℂ) |1 / 2| ⊆ ball 0 1 :=
    closedBall_subset_ball (by rw [abs_of_pos] <;> norm_num)
  have h3 : circleAverage (fun t => t ^ (-(k + discWeight P Q μ i)) * s.1 t i) 0 (1 / 2) =
      circleAverage (fun t => t ^ (m + 1) * F t i) 0 (1 / 2) := by
    refine circleAverage_congr_sphere fun t ht => ?_
    rw [mem_sphere_zero_iff_norm, abs_of_pos (by norm_num)] at ht
    have h0 : t ≠ 0 := norm_pos_iff.1 (ht ▸ by norm_num)
    rw [hs (mem_puncturedDisc.2 ⟨ht ▸ by norm_num, h0⟩),
      show -(k + discWeight P Q μ i) = ((m + 1 : ℕ) : ℤ) by push_cast; omega, zpow_natCast]
  refine h3.trans (((h1.diffContOnCl_ball h2).circleAverage).trans ?_)
  rw [zero_pow m.succ_ne_zero, zero_mul]

/-- The circle acts on the modes by characters. -/
theorem sectionMode_sectionRotation (P Q μ : ℕ) (a : Circle) (s : puncturedSections) (i : Fin 3)
    (k : ℤ) : sectionMode P Q μ i k (sectionRotation P Q μ a s) =
      (a : ℂ) ^ (-k) * sectionMode P Q μ i k s := by
  have h (θ : ℝ) : circleMap 0 (1 / 2) (θ + arg a) = a * circleMap 0 (1 / 2) θ := by
    rw [circleMap_zero, circleMap_zero, ofReal_add, add_mul, Complex.exp_add,
      ← Circle.coe_exp (arg a), Circle.exp_arg]
    ring
  have h1 (t : ℂ) : ((a : ℂ) * t) ^ (-(k + discWeight P Q μ i)) *
      (sectionRotation P Q μ a s).1 (a * t) i =
        (a : ℂ) ^ (-k) • (t ^ (-(k + discWeight P Q μ i)) * s.1 t i) := by
    have h2 : (sectionRotation P Q μ a s).1 (a * t) i =
        (a : ℂ) ^ discWeight P Q μ i * s.1 ((a⁻¹ : Circle) * (a * t)) i :=
      rotation_pow_apply P Q μ a _ i
    rw [h2, ← mul_assoc (a⁻¹ : Circle).1, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul,
      mul_zpow, neg_add, zpow_add₀ a.coe_ne_zero, zpow_neg _ (discWeight P Q μ i), smul_eq_mul]
    have h3 : (a : ℂ) ^ discWeight P Q μ i ≠ 0 := zpow_ne_zero _ a.coe_ne_zero
    field_simp
  change circleAverage (fun t => t ^ (-(k + discWeight P Q μ i)) *
    (sectionRotation P Q μ a s).1 t i) 0 (1 / 2) = (a : ℂ) ^ (-k) •
      circleAverage (fun t => t ^ (-(k + discWeight P Q μ i)) * s.1 t i) 0 (1 / 2)
  rw [circleAverage_eq_integral_add (arg a), ← circleAverage_fun_smul]
  simp only [h, h1, circleAverage]

/-- A relation between the boundary values of a section and their conjugates is one between its
modes. -/
theorem sum_sectionMode_eq_zero {P Q μ : ℕ} {s : puncturedSections} {F : ℂ → Fin 3 → ℂ}
    (hF : ContinuousOn F (closedBall 0 1 \ {0})) (hs : Set.EqOn s.1 F puncturedDisc)
    {c d : Fin 3 → ℝ}
    (h : ∀ z : Circle, ∑ i, (c i * ((z : ℂ) ^ (-discWeight P Q μ i) * F z i) +
      d i * conj ((z : ℂ) ^ (-discWeight P Q μ i) * F z i)) = 0) (k : ℤ) :
    ∑ i, (c i * sectionMode P Q μ i k s + d i * conj (sectionMode P Q μ i (-k) s)) = 0 := by
  have hci (i : Fin 3) (n : ℤ) : ContinuousOn (fun t => t ^ n * F t i) (closedBall 0 1 \ {0}) :=
    (continuousOn_id.zpow₀ n fun t ht => Or.inl ht.2).mul (continuousOn_pi.1 hF i)
  have hcs (i : Fin 3) (n : ℤ) : ContinuousOn (fun t => t ^ n * F t i) (sphere 0 1) :=
    (hci i n).mono fun t ht => ⟨sphere_subset_closedBall ht, fun h0 => by
      simp [Set.mem_singleton_iff.1 h0] at ht⟩
  have hm (i : Fin 3) (k : ℤ) : sectionMode P Q μ i k s =
      circleAverage (fun t => t ^ (-(k + discWeight P Q μ i)) * F t i) 0 1 := by
    have h1 := circleAverage_eq_of_annulus (f := fun t => t ^ (-(k + discWeight P Q μ i)) * F t i)
      (r := 1 / 2) (R := 1) (by norm_num) (by norm_num)
      ((hci i _).mono fun t ht => ⟨ht.1, fun h0 => ht.2 (by simp [Set.mem_singleton_iff.1 h0])⟩) ?_
    · rw [h1]
      change circleAverage (fun t => t ^ (-(k + discWeight P Q μ i)) * s.1 t i) 0 (1 / 2) = _
      refine circleAverage_congr_sphere fun t ht => ?_
      rw [mem_sphere_zero_iff_norm, abs_of_pos (by norm_num)] at ht
      have h0 : t ≠ 0 := norm_pos_iff.1 (ht ▸ by norm_num)
      rw [hs (mem_puncturedDisc.2 ⟨ht ▸ by norm_num, h0⟩)]
    · intro t ht
      have h2 : t ∈ puncturedDisc := mem_puncturedDisc.2 ⟨mem_ball_zero_iff.1 ht.1, fun h0 =>
        ht.2 (by simp [h0])⟩
      have h3 := (s.2.1.differentiableAt (isOpen_puncturedDisc.mem_nhds h2)).congr_of_eventuallyEq
        (f₁ := F) (by
          filter_upwards [isOpen_puncturedDisc.mem_nhds h2] with v hv using (hs hv).symm)
      exact (differentiableAt_zpow.2 (Or.inl (mem_puncturedDisc.1 h2).2)).mul
        (differentiableAt_pi.1 h3 i)
  have hconj (i : Fin 3) : conj (sectionMode P Q μ i (-k) s) =
      circleAverage (fun t => conj (t ^ (-(-k + discWeight P Q μ i)) * F t i)) 0 1 := by
    rw [hm]
    exact (ContinuousLinearMap.circleAverage_comp_comm conjCLE.toContinuousLinearMap
      ((hcs i _).circleIntegrable zero_le_one)).symm
  have hsum : ∑ i, (c i * sectionMode P Q μ i k s + d i * conj (sectionMode P Q μ i (-k) s)) =
      circleAverage (fun t => ∑ i, ((c i : ℂ) • (t ^ (-(k + discWeight P Q μ i)) * F t i) +
        (d i : ℂ) • conj (t ^ (-(-k + discWeight P Q μ i)) * F t i))) 0 1 := by
    have h1 (i : Fin 3) : CircleIntegrable
        (fun t => (c i : ℂ) • (t ^ (-(k + discWeight P Q μ i)) * F t i)) 0 1 :=
      ((hcs i _).const_smul (c i : ℂ)).circleIntegrable zero_le_one
    have h2 (i : Fin 3) : CircleIntegrable
        (fun t => (d i : ℂ) • conj (t ^ (-(-k + discWeight P Q μ i)) * F t i)) 0 1 :=
      ((continuous_conj.comp_continuousOn (hcs i _)).const_smul (d i : ℂ)).circleIntegrable
        zero_le_one
    rw [circleAverage_fun_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [circleAverage_fun_add (h1 i) (h2 i), circleAverage_fun_smul, circleAverage_fun_smul, hm,
        hconj]
      rfl
    · exact fun i _ => (h1 i).add (h2 i)
  rw [hsum]
  have h0 : circleAverage (fun _ : ℂ => (0 : ℂ)) 0 1 = 0 := circleAverage_const 0 0 1
  refine (circleAverage_congr_sphere fun t ht => ?_).trans h0
  rw [mem_sphere_zero_iff_norm, abs_of_pos one_pos] at ht
  have h1 := congrArg (t ^ (-k) * ·) (h ⟨t, mem_sphere_zero_iff_norm.2 ht⟩)
  dsimp only at h1 ⊢
  rw [mul_zero, Finset.mul_sum] at h1
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
  have h2 : t ≠ 0 := norm_pos_iff.1 (ht ▸ one_pos)
  have h3 : conj t = t⁻¹ := by rw [inv_def, normSq_eq_norm_sq, ht]; simp
  simp only [map_mul, map_zpow₀, h3, smul_eq_mul, inv_zpow', neg_add, neg_neg, zpow_add₀ h2]
  ring

/-- The boundary values of a section with tangent boundary values, turned back to `(1, 1, 0)`. -/
theorem turned_mem_braneTangent {P Q μ : ℕ} {ε : ℝ} {z : Circle} {v : Fin 3 → ℂ}
    (hv : v ∈ braneTangent P Q ε (discMap P Q μ z)) :
    (fun i => (z : ℂ) ^ (-discWeight P Q μ i) * v i) ∈ braneTangent P Q ε ![1, 1, 0] := by
  have h := rotation_mem_tangent (z⁻¹ ^ μ) hv
  have h1 : discMap P Q μ 1 = ![1, 1, 0] := by simp [discMap]
  rw [rotation_discMap, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, h1] at h
  convert h using 1
  ext i
  rw [rotation_pow_apply, Circle.coe_inv, inv_zpow']

/-- The modes of a section with tangent boundary values are tangent. -/
theorem sectionMode_tangent {P Q μ : ℕ} {ε κ₀ κ₁ : ℝ}
    (hT : ∀ v : Fin 3 → ℂ, v ∈ braneTangent P Q ε ![1, 1, 0] ↔
      κ₀ * (v 0).re = -P * (v 2).re ∧ κ₀ * (v 1).re = Q * (v 2).re ∧
        -P * (v 0).im + Q * (v 1).im + κ₁ * (v 2).im = 0)
    {s : puncturedSections} (hs : s ∈ (boundarySections P Q ε μ).toSubmodule) (k : ℤ) :
    κ₀ * (sectionMode P Q μ 0 k s + conj (sectionMode P Q μ 0 (-k) s)) =
      -P * (sectionMode P Q μ 2 k s + conj (sectionMode P Q μ 2 (-k) s)) ∧
    κ₀ * (sectionMode P Q μ 1 k s + conj (sectionMode P Q μ 1 (-k) s)) =
      Q * (sectionMode P Q μ 2 k s + conj (sectionMode P Q μ 2 (-k) s)) ∧
    -P * (sectionMode P Q μ 0 k s - conj (sectionMode P Q μ 0 (-k) s)) +
      Q * (sectionMode P Q μ 1 k s - conj (sectionMode P Q μ 1 (-k) s)) +
      κ₁ * (sectionMode P Q μ 2 k s - conj (sectionMode P Q μ 2 (-k) s)) = 0 := by
  obtain ⟨F, hF, hs, hFT⟩ := hs
  have h (z : Circle) := (hT _).1 (turned_mem_braneTangent (hFT z))
  have h3 (x : ℂ) : x + conj x = 2 * x.re := by simpa using add_conj x
  have h4 (x : ℂ) : x - conj x = 2 * x.im * I := by simpa using sub_conj x
  refine ⟨?_, ?_, ?_⟩
  · have h0 (v : Fin 3 → ℂ) (h : κ₀ * (v 0).re = -P * (v 2).re) :
        ∑ i, ((![κ₀, 0, P] : Fin 3 → ℝ) i * v i + (![κ₀, 0, P] : Fin 3 → ℝ) i * conj (v i)) =
          0 := by
      have h2 := congrArg (fun x : ℝ => (x : ℂ)) h
      push_cast at h2
      simp [Fin.sum_univ_three]
      linear_combination κ₀ * h3 (v 0) + P * h3 (v 2) + 2 * h2
    have h1 := sum_sectionMode_eq_zero (P := P) (Q := Q) (μ := μ) hF hs
      (fun z => h0 _ (h z).1) k
    simp [Fin.sum_univ_three] at h1
    linear_combination h1
  · have h0 (v : Fin 3 → ℂ) (h : κ₀ * (v 1).re = Q * (v 2).re) :
        ∑ i, ((![0, κ₀, -Q] : Fin 3 → ℝ) i * v i + (![0, κ₀, -Q] : Fin 3 → ℝ) i * conj (v i)) =
          0 := by
      have h2 := congrArg (fun x : ℝ => (x : ℂ)) h
      push_cast at h2
      simp [Fin.sum_univ_three]
      linear_combination κ₀ * h3 (v 1) - Q * h3 (v 2) + 2 * h2
    have h1 := sum_sectionMode_eq_zero (P := P) (Q := Q) (μ := μ) hF hs
      (fun z => h0 _ (h z).2.1) k
    simp [Fin.sum_univ_three] at h1
    linear_combination h1
  · have h0 (v : Fin 3 → ℂ) (h : -P * (v 0).im + Q * (v 1).im + κ₁ * (v 2).im = 0) :
        ∑ i, ((![-P, Q, κ₁] : Fin 3 → ℝ) i * v i + (![P, -Q, -κ₁] : Fin 3 → ℝ) i * conj (v i)) =
          0 := by
      have h2 := congrArg (fun x : ℝ => (x : ℂ)) h
      push_cast at h2
      simp [Fin.sum_univ_three]
      linear_combination -P * h4 (v 0) + Q * h4 (v 1) + κ₁ * h4 (v 2) + 2 * I * h2
    have h1 := sum_sectionMode_eq_zero (P := P) (Q := Q) (μ := μ) hF hs
      (fun z => h0 _ (h z).2.2) k
    simp [Fin.sum_univ_three] at h1
    linear_combination h1

/-- A section without singular modes extends to the disc. -/
theorem modeSection_mem_interiorSections {P Q μ : ℕ} {c : Fin 3 → ℤ → ℂ}
    (hc : ∀ i, ∀ k ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ),
      k + discWeight P Q μ i < 0 → c i k = 0) :
    modeSection P Q μ c ∈ (interiorSections P Q μ).toSubmodule := by
  refine ⟨fun t i => ∑ k ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ),
    c i k * t ^ (k + discWeight P Q μ i).toNat, differentiableOn_pi.2 fun i =>
      DifferentiableOn.fun_sum fun k _ => (differentiableOn_id.pow _).const_mul (c i k),
    fun t ht => funext fun i => ?_⟩
  rw [modeSection_apply c ht]
  refine Finset.sum_congr rfl fun k hk => ?_
  rcases lt_or_ge (k + discWeight P Q μ i) 0 with h | h
  · rw [hc i k hk h, zero_mul, zero_mul]
  · rw [← zpow_natCast, Int.toNat_of_nonneg h]

/-- The conjugate of a trigonometric polynomial. -/
theorem conj_sum_zpow (N : ℤ) (c : ℤ → ℂ) (z : Circle) :
    conj (∑ k ∈ Finset.Ioo (-N) N, c k * (z : ℂ) ^ k) =
      ∑ k ∈ Finset.Ioo (-N) N, conj (c (-k)) * (z : ℂ) ^ k := by
  rw [map_sum]
  refine Finset.sum_nbij' (fun k => -k) (fun k => -k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ioo] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ioo] at hk ⊢
    omega
  · exact fun k _ => neg_neg k
  · exact fun k _ => neg_neg k
  · intro k _
    rw [neg_neg, map_mul, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow']

/-- A section with tangent modes has tangent boundary values. -/
theorem modeSection_mem_boundarySections {P Q μ : ℕ} {ε κ₀ κ₁ : ℝ}
    (hT : ∀ v : Fin 3 → ℂ, v ∈ braneTangent P Q ε ![1, 1, 0] ↔
      κ₀ * (v 0).re = -P * (v 2).re ∧ κ₀ * (v 1).re = Q * (v 2).re ∧
        -P * (v 0).im + Q * (v 1).im + κ₁ * (v 2).im = 0)
    {c : Fin 3 → ℤ → ℂ}
    (hc : ∀ k, κ₀ * (c 0 k + conj (c 0 (-k))) = -P * (c 2 k + conj (c 2 (-k))) ∧
      κ₀ * (c 1 k + conj (c 1 (-k))) = Q * (c 2 k + conj (c 2 (-k))) ∧
      -P * (c 0 k - conj (c 0 (-k))) + Q * (c 1 k - conj (c 1 (-k))) +
        κ₁ * (c 2 k - conj (c 2 (-k))) = 0) :
    modeSection P Q μ c ∈ (boundarySections P Q ε μ).toSubmodule := by
  refine ⟨fun t i => ∑ k ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ),
    c i k * t ^ (k + discWeight P Q μ i), continuousOn_pi.2 fun i => continuousOn_finsetSum _
      fun k _ => continuousOn_const.mul (continuousOn_id.zpow₀ _ fun t ht => Or.inl ht.2),
    fun t ht => funext fun i => modeSection_apply c ht i, fun z => ?_⟩
  set v : Fin 3 → ℂ := fun i => ∑ k ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ),
    c i k * (z : ℂ) ^ k with hv
  have h1 : (fun i => ∑ k ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ),
      c i k * (z : ℂ) ^ (k + discWeight P Q μ i)) =
        fun i => (z : ℂ) ^ discWeight P Q μ i * v i := by
    ext i
    rw [hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [zpow_add₀ z.coe_ne_zero]; ring
  refine (congrArg (· ∈ braneTangent P Q ε (discMap P Q μ z)) h1).mpr
    (mem_braneTangent_discMap ((hT v).2 ⟨?_, ?_, ?_⟩))
  · have h2 : κ₀ * (v 0 + conj (v 0)) = -P * (v 2 + conj (v 2)) := by
      simp only [hv, conj_sum_zpow, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination (z : ℂ) ^ k * (hc k).1
    have h3 := congrArg Complex.re h2
    simp at h3
    linarith
  · have h2 : κ₀ * (v 1 + conj (v 1)) = Q * (v 2 + conj (v 2)) := by
      simp only [hv, conj_sum_zpow, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination (z : ℂ) ^ k * (hc k).2.1
    have h3 := congrArg Complex.re h2
    simp at h3
    linarith
  · have h2 : -P * (v 0 - conj (v 0)) + Q * (v 1 - conj (v 1)) + κ₁ * (v 2 - conj (v 2)) = 0 := by
      simp only [hv, conj_sum_zpow, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      linear_combination (z : ℂ) ^ k * (hc k).2.2
    have h3 := congrArg Complex.im h2
    simp at h3
    linarith

/-- Sections with given modes form a linear family. -/
theorem modeSection_sub (P Q μ : ℕ) (c d : Fin 3 → ℤ → ℂ) :
    modeSection P Q μ (c - d) = modeSection P Q μ c - modeSection P Q μ d := by
  refine Subtype.ext (funext fun t => ?_)
  by_cases ht : t ∈ puncturedDisc
  · ext i
    have h : (modeSection P Q μ c - modeSection P Q μ d).1 t i =
      (modeSection P Q μ c).1 t i - (modeSection P Q μ d).1 t i := rfl
    rw [h, modeSection_apply _ ht, modeSection_apply _ ht, modeSection_apply _ ht,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => sub_mul _ _ _
  · rw [(modeSection P Q μ (c - d)).2.2 t ht,
      (modeSection P Q μ c - modeSection P Q μ d).2.2 t ht]

end FurtherNotions.TorusKnotBrane
