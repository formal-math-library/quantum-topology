/-
Sums over the angles of three maps to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.Weights
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.Window

/-!
# Sums over angles

Let `z` be a number whose fourth power is the square of a map to the circle.  A window selects four
of the angles of a point, such that every twisted sum over them is a product of two sums.

## Main definitions

* `FurtherProofs.PropertyP.angleWindow`: the window.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-- A bump function at the number zero. -/
def rootBump : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- A bump function for the angles of numbers which are not near to one. -/
def angleBump : ContDiffBump Real.pi :=
  ⟨Real.pi - 1 / 2, Real.pi - 1 / 4, by linarith [Real.two_le_pi], by linarith⟩

/-- One half of the window for angles `a`: half the sum of `a 0` and `θ` is an angle of `z`. -/
def halfWindow (θ : ℝ) (y : (Fin 3 → ℝ) × ℂ) : ℝ :=
  tent (y.1 1 - (y.1 0 + θ) / 2) * tent ((y.1 0 + θ) / 2) *
    (rootBump (exp (((y.1 0 + θ) / 2 : ℝ) * I) - y.2) * angleBump (y.1 2))

/-- **The window for angles.** -/
def angleWindow (y : (Fin 3 → ℝ) × ℂ) : ℝ := halfWindow 0 y + halfWindow Real.pi y

theorem contDiff_halfWindow (θ : ℝ) : ContDiff ℝ ∞ (halfWindow θ) := by
  have h : ∀ i, ContDiff ℝ ∞ fun y : (Fin 3 → ℝ) × ℂ => y.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have h0 : ContDiff ℝ ∞ fun y : (Fin 3 → ℝ) × ℂ => (y.1 0 + θ) / 2 :=
    ((h 0).add contDiff_const).div_const 2
  refine ((contDiff_tent.comp ((h 1).sub h0)).mul (contDiff_tent.comp h0)).mul
    ((rootBump.contDiff.comp (ContDiff.sub ?_ contDiff_snd)).mul (angleBump.contDiff.comp (h 2)))
  exact ((ofRealCLM.contDiff.comp h0).mul contDiff_const).cexp

theorem contDiff_angleWindow : ContDiff ℝ ∞ angleWindow :=
  (contDiff_halfWindow 0).add (contDiff_halfWindow Real.pi)

/-- A fourth root of unity which is near to one is one. -/
theorem eq_one_of_pow_four {u : ℂ} (hu : u ^ 4 = 1) (h : ‖u - 1‖ < 1) : u = 1 := by
  have h1 : normSq (u - 1) < 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) h two_ne_zero
  rcases mul_self_eq_one_iff.1 (show u ^ 2 * u ^ 2 = 1 by rw [← pow_add, hu]) with h2 | h2
  · rcases mul_self_eq_one_iff.1 ((sq u).symm.trans h2) with rfl | rfl
    · rfl
    · norm_num [normSq_apply] at h1
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h2.trans I_sq.symm) with rfl | rfl <;>
      norm_num [normSq_apply] at h1

/-- Every number of norm one has an angle between `0` and `2 π`. -/
theorem exists_angle_mem_Ico {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ q ∈ Ico 0 (2 * Real.pi), exp (q * I) = z := by
  have h := norm_mul_exp_arg_mul_I z
  rw [hz, ofReal_one, one_mul] at h
  rcases le_or_gt 0 (arg z) with h1 | h1
  · exact ⟨arg z, ⟨h1, by linarith [arg_le_pi z, Real.pi_pos]⟩, h⟩
  · refine ⟨arg z + 2 * Real.pi, ⟨by linarith [neg_pi_lt_arg z], by linarith⟩, ?_⟩
    push_cast
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one, h]

/-- The angles of a number between `-2 π` and `2 π`. -/
theorem eq_or_eq_sub_of_exp_eq {p q : ℝ} (hq : q ∈ Ico 0 (2 * Real.pi)) (hp : |p| < 2 * Real.pi)
    (h : exp (p * I) = exp (q * I)) : ∃ j : Fin 2, p = q - 2 * Real.pi * j := by
  rcases le_or_gt 0 p with h1 | h1
  · refine ⟨0, ?_⟩
    rw [eq_of_exp_eq h (abs_lt.2 ⟨by linarith [hq.2], by linarith [hq.1, (abs_lt.1 hp).2]⟩)]
    simp
  · refine ⟨1, ?_⟩
    have h2 : exp ((p + 2 * Real.pi : ℝ) * I) = exp (q * I) := by
      push_cast
      rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one, h]
    have h3 := eq_of_exp_eq h2 (abs_lt.2 ⟨by linarith [hq.2, (abs_lt.1 hp).1], by linarith [hq.1]⟩)
    simp only [Fin.val_one, Nat.cast_one, mul_one]
    linarith

variable {a : Fin 3 → ℝ} {z : ℂ}

/-- The angles in the window are bounded. -/
theorem abs_lt_of_halfWindow_ne_zero {θ : ℝ} (h : halfWindow θ (a, z) ≠ 0) :
    |(a 0 + θ) / 2| < 2 * Real.pi ∧ |a 1 - (a 0 + θ) / 2| < 2 * Real.pi ∧
      |a 2 - Real.pi| < Real.pi - 1 / 4 := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h1
  refine ⟨abs_lt_of_tent_ne_zero h4, abs_lt_of_tent_ne_zero h3, not_le.1 fun h5 => ?_⟩
  exact (mul_ne_zero_iff.1 h2).2 (angleBump.zero_of_le_dist h5)

/-- Half the first angle, with the shift, is an angle of `z`. -/
theorem exp_of_halfWindow_ne_zero {θ : ℝ} (h : halfWindow θ (a, z) ≠ 0) (hz : ‖z‖ = 1)
    (hθ : exp (θ * I) ^ 2 = 1) (ha : exp (a 0 * I) ^ 2 = z ^ 4) :
    exp (((a 0 + θ) / 2 : ℝ) * I) = z := by
  have h5 := (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h).2).1
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by simp [hz])
  have h7 : ‖exp (((a 0 + θ) / 2 : ℝ) * I) - z‖ < 1 := by
    by_contra! h7
    exact h5 (rootBump.zero_of_le_dist (by rw [dist_zero_right]; exact h7))
  have h8 : exp (((a 0 + θ) / 2 : ℝ) * I) ^ 4 = z ^ 4 := by
    have h9 : exp (((a 0 + θ) / 2 : ℝ) * I) ^ 2 = exp (a 0 * I) * exp (θ * I) := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      push_cast
      ring
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h9, mul_pow, hθ, mul_one, ha]
  refine (div_eq_one_iff_eq hz0).1 (eq_one_of_pow_four ?_ ?_)
  · rw [div_pow, h8, div_self (pow_ne_zero 4 hz0)]
  · rwa [← div_self hz0, ← sub_div, norm_div, hz, div_one]

/-- The values of one half of the window. -/
theorem halfWindow_apply (θ p q : ℝ) {r : ℝ} (hr : |r - Real.pi| ≤ Real.pi - 1 / 2) :
    halfWindow θ (![2 * q - θ, p + q, r], exp (q * I)) = tent p * tent q := by
  have h1 : (2 * q - θ + θ) / 2 = q := by ring
  simp only [halfWindow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, h1, add_sub_cancel_right, sub_self]
  rw [rootBump.one_of_mem_closedBall (Metric.mem_closedBall_self rootBump.rIn_pos.le),
    angleBump.one_of_mem_closedBall hr, mul_one, mul_one]

theorem exp_sq_eq_one {θ : ℝ} (hθ : θ = 0 ∨ θ = Real.pi) : exp (θ * I) ^ 2 = 1 := by
  rcases hθ with rfl | rfl
  · simp
  · rw [exp_pi_mul_I]
    norm_num

/-- **The values of the window.** -/
theorem angleWindow_apply {θ : ℝ} (hθ : θ = 0 ∨ θ = Real.pi) (p q : ℝ) {r : ℝ}
    (hr : |r - Real.pi| ≤ Real.pi - 1 / 2) :
    angleWindow (![2 * q - θ, p + q, r], exp (q * I)) = tent p * tent q := by
  have h3 : ∀ θ', θ' = 0 ∨ θ' = Real.pi → θ' ≠ θ →
      halfWindow θ' (![2 * q - θ, p + q, r], exp (q * I)) = 0 := fun θ' hθ' hne => by
    by_contra h
    have h4 := exp_of_halfWindow_ne_zero h (norm_exp_ofReal_mul_I q) (exp_sq_eq_one hθ') (by
      rw [← exp_nat_mul, ← exp_nat_mul]
      have h5 := exp_sq_eq_one hθ
      rw [← exp_nat_mul] at h5
      rw [← mul_one (exp _), ← h5, ← exp_add]
      congr 1
      simp only [Matrix.cons_val_zero]
      push_cast
      ring)
    have h5 := eq_of_exp_eq h4 (by
      simp only [Matrix.cons_val_zero]
      rw [abs_lt]
      have := Real.pi_pos
      rcases hθ with rfl | rfl <;> rcases hθ' with rfl | rfl <;> constructor <;> linarith)
    simp only [Matrix.cons_val_zero] at h5
    exact hne (by linarith)
  rw [angleWindow]
  rcases hθ with rfl | rfl
  · rw [halfWindow_apply 0 p q hr, h3 Real.pi (.inr rfl) Real.pi_ne_zero, add_zero]
  · rw [halfWindow_apply Real.pi p q hr, h3 0 (.inl rfl) Real.pi_ne_zero.symm, zero_add]

/-- A number which is not near to one has an angle which is not near to zero. -/
theorem exists_angle_of_le {z : ℂ} (hz : ‖z‖ = 1) (h : 1 / 2 ≤ ‖z - 1‖) :
    ∃ r : ℝ, |r - Real.pi| ≤ Real.pi - 1 / 2 ∧ exp (r * I) = z := by
  obtain ⟨r, hr, rfl⟩ := exists_angle_mem_Ico hz
  have h1 : ∀ s : ℝ, exp (s * I) = exp (r * I) → 1 / 2 ≤ |s| := fun s hs => by
    rw [← hs, mul_comm] at h
    exact h.trans Real.norm_exp_I_mul_ofReal_sub_one_le
  refine ⟨r, ?_, rfl⟩
  have h2 := h1 r rfl
  have h3 := h1 (r - 2 * Real.pi) (by
    push_cast
    rw [sub_mul, exp_sub, exp_two_pi_mul_I, div_one])
  rw [abs_of_nonneg hr.1] at h2
  rw [abs_of_neg (by linarith [hr.2])] at h3
  rw [abs_le]
  constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [BoundarylessManifold J M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace J x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ : M} {O : Set M} {c : Fin 3 → M → ℂ}

/-- **Sums without zeros.**  The sums over the paths to `x` are twisted by real numbers `t i`.  Over
the fourth roots `z` of the square of the first map they vanish only if `t 1` or `2 t 0 + t 1` is
one half modulo integers. -/
theorem exists_sectionWeights (he : IsLocalFrameOn J E ∞ e univ) (ht : IsTwist e q)
    (hc : ∀ i, ContMDiff J 𝓘(ℝ, ℂ) ∞ (c i)) (hc1 : ∀ i x, ‖c i x‖ = 1) (hx₀ : x₀ ∈ O)
    (hOc : IsClopen O) (hO : IsPreconnected (angleCover O c x₀)) :
    ∃ (n : ℕ) (γ : Fin n → PathSystem e G x₀) (a : Fin n → M → Fin 3 → ℝ)
      (w : Fin n → ℂ × M → ℝ) (L : Fin n → Set M), (∀ k, (γ k).HasTurn c (a k) ∧ IsCompact (L k) ∧
        L k ⊆ (γ k).source ∩ O ∧ ContMDiff (𝓘(ℝ, ℂ).prod J) 𝓘(ℝ) ∞ (w k) ∧
        ∀ z, z.2 ∉ L k → w k z = 0) ∧
      ∀ z, ∀ x ∈ O, z ^ 4 = c 0 x ^ 2 → 1 / 2 ≤ ‖c 2 x - 1‖ → ∀ t : Fin 3 → ℝ,
        |Real.cos (Real.pi * t 1)| * |Real.cos (Real.pi * (2 * t 0 + t 1))| ≤
          ‖∑ k, w k (z, x) • exp ((∑ i, t i * a k x i : ℝ) * I)‖ := by
  let θ : Fin 3 → ℝ := fun i => arg (c i x₀)
  have hθ : ∀ i, exp (θ i * I) = c i x₀ := fun i => by
    have h := norm_mul_exp_arg_mul_I (c i x₀)
    rwa [hc1, ofReal_one, one_mul] at h
  let K : Set (Fin 3 → ℝ) := Metric.closedBall 0 (7 * Real.pi)
  let C : (Fin 3 → ℝ) × ℂ → ℝ := fun y => angleWindow (y.1 + θ, y.2)
  have hC : ContDiff ℝ ∞ C :=
    contDiff_angleWindow.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  have hθπ : ∀ i, |θ i| ≤ Real.pi := fun i => abs_arg_le_pi _
  have hwin : ∀ {a : Fin 3 → ℝ} {z : ℂ}, angleWindow (a, z) ≠ 0 →
      ∃ s, (s = 0 ∨ s = Real.pi) ∧ halfWindow s (a, z) ≠ 0 := fun {a z} h => by
    by_contra! h1
    exact h (by rw [angleWindow, h1 0 (.inl rfl), h1 Real.pi (.inr rfl), add_zero])
  have hCK : ∀ y, y.1 ∉ K → C y = 0 := fun y hy => by
    by_contra h
    obtain ⟨s, hs, h1⟩ := hwin h
    obtain ⟨h2, h3, h4⟩ := abs_lt_of_halfWindow_ne_zero h1
    refine hy (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_))
    have h5 : 0 ≤ s ∧ s ≤ Real.pi := by
      have := Real.pi_pos
      rcases hs with rfl | rfl <;> constructor <;> linarith
    simp only [Pi.add_apply, abs_lt] at h2 h3 h4
    have h6 := fun i => abs_le.1 (hθπ i)
    have := Real.pi_pos
    rw [Real.norm_eq_abs, abs_le]
    fin_cases i <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [(h6 0).1, (h6 0).2, (h6 1).1, (h6 1).2, (h6 2).1, (h6 2).2]
  obtain ⟨n, γ, a, w, L, h1, h2⟩ := exists_angleWeights he ht hc hc1 hx₀ hOc hO
    (isCompact_closedBall (0 : Fin 3 → ℝ) (7 * Real.pi)) hC hCK
  refine ⟨n, γ, a, w, L, h1, fun z x hx hz hz2 t => ?_⟩
  have hz1 : ‖z‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg z) four_ne_zero).1 ?_
    rw [← norm_pow, hz, norm_pow, hc1, one_pow]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by simp [hz1])
  -- the angles of `x`
  obtain ⟨r, hr, hrx⟩ := exists_angle_of_le (hc1 2 x) hz2
  obtain ⟨u, hu, huz⟩ := exists_angle_mem_Ico hz1
  obtain ⟨p, hp, hpz⟩ := exists_angle_mem_Ico (z := c 1 x / z) (by rw [norm_div, hc1, hz1, div_one])
  obtain ⟨s, hs, hsx⟩ : ∃ s : ℝ, (s = 0 ∨ s = Real.pi) ∧ exp ((2 * u - s : ℝ) * I) = c 0 x := by
    have h3 : exp ((2 * u : ℝ) * I) = z ^ 2 := by
      rw [← huz, ← exp_nat_mul]
      congr 1
      push_cast
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (z ^ 2) ^ 2 = c 0 x ^ 2 by rw [← pow_mul, hz])
      with h4 | h4
    · exact ⟨0, .inl rfl, by rw [sub_zero, h3, h4]⟩
    · refine ⟨Real.pi, .inr rfl, ?_⟩
      rw [ofReal_sub, sub_mul, exp_sub, h3, h4, exp_pi_mul_I]
      norm_num
  let b : Fin 2 × Fin 2 → Fin 3 → ℝ := fun j =>
    ![2 * (u - 2 * Real.pi * j.2) - s, (p - 2 * Real.pi * j.1) + (u - 2 * Real.pi * j.2), r] - θ
  have hper : ∀ (v : ℝ) (j : Fin 2), exp ((v - 2 * Real.pi * j : ℝ) * I) = exp (v * I) :=
    fun v j => by
      fin_cases j
      · simp
      · push_cast
        rw [mul_one, sub_mul, exp_sub, exp_two_pi_mul_I, div_one]
  have hpi := Real.pi_pos
  have hbi : Function.Injective b := fun j j' h => by
    have h3 := congrFun h 0
    have h4 := congrFun h 1
    simp only [b, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h3 h4
    have h5 : 2 * Real.pi * ((j.2 : ℕ) : ℝ) = 2 * Real.pi * ((j'.2 : ℕ) : ℝ) := by linarith
    have h6 : 2 * Real.pi * ((j.1 : ℕ) : ℝ) = 2 * Real.pi * ((j'.1 : ℕ) : ℝ) := by linarith
    exact Prod.ext (Fin.ext (Nat.cast_injective (mul_left_cancel₀ Real.two_pi_pos.ne' h6)))
      (Fin.ext (Nat.cast_injective (mul_left_cancel₀ Real.two_pi_pos.ne' h5)))
  have hcx : ∀ {y : Fin 3 → ℝ}, (y, x) ∈ angleCover O c x₀ ↔
      ∀ i, exp (((y + θ) i : ℝ) * I) = c i x := fun {y} => by
    refine (and_iff_right hx).trans (forall_congr' fun i => ?_)
    rw [← hθ, ← exp_add, Pi.add_apply, ofReal_add, add_mul, add_comm, eq_comm]
  have hbθ : ∀ j, b j + θ = ![2 * (u - 2 * Real.pi * j.2) - s,
      (p - 2 * Real.pi * j.1) + (u - 2 * Real.pi * j.2), r] := fun j => sub_add_cancel _ _
  have hbx : ∀ j, (b j, x) ∈ angleCover O c x₀ := fun j => hcx.2 fun i => by
    rw [hbθ]
    fin_cases i
    · refine Eq.trans ?_ hsx
      rw [← hper (2 * u - s) j.2, ← hper (2 * u - s - 2 * Real.pi * j.2) j.2]
      congr 3
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      ring
    · show exp (((p - 2 * Real.pi * j.1) + (u - 2 * Real.pi * j.2) : ℝ) * I) = c 1 x
      rw [ofReal_add, add_mul, exp_add, hper, hper, hpz, huz, div_mul_cancel₀ _ hz0]
    · exact hrx
  have hbC : ∀ y, (y, x) ∈ angleCover O c x₀ → C (y, z) ≠ 0 → y ∈ range b := fun y hy hyC => by
    obtain ⟨s', hs', h3⟩ := hwin hyC
    obtain ⟨h4, h5, h6⟩ := abs_lt_of_halfWindow_ne_zero h3
    have h7 := hcx.1 hy
    have h8 := exp_of_halfWindow_ne_zero h3 hz1 (exp_sq_eq_one hs') (by rw [h7 0, hz])
    set v := ((y + θ) 0 + s') / 2 with hv
    obtain ⟨j₂, hj₂⟩ := eq_or_eq_sub_of_exp_eq hu h4 (h8.trans huz.symm)
    obtain ⟨j₁, hj₁⟩ := eq_or_eq_sub_of_exp_eq hp h5 (by
      rw [ofReal_sub, sub_mul, exp_sub, h7 1, h8, hpz])
    have h9 : s = s' := by
      have h10 : exp ((2 * u - s' : ℝ) * I) = exp ((2 * u - s : ℝ) * I) := by
        rw [hsx, ← h7 0, ← hper (2 * u - s') j₂, ← hper (2 * u - s' - 2 * Real.pi * j₂) j₂]
        congr 3
        linarith
      have h11 := eq_of_exp_eq h10 (by
        rw [abs_lt]
        rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> constructor <;> linarith)
      linarith
    refine ⟨(j₁, j₂), sub_eq_iff_eq_add.2 (funext fun i => ?_)⟩
    fin_cases i
    · show 2 * (u - 2 * Real.pi * j₂) - s = (y + θ) 0
      linarith
    · show (p - 2 * Real.pi * j₁) + (u - 2 * Real.pi * j₂) = (y + θ) 1
      linarith
    · show r = (y + θ) 2
      refine eq_of_exp_eq (hrx.trans (h7 2).symm) ?_
      have h10 := abs_le.1 hr
      have h11 := abs_lt.1 h6
      rw [abs_lt]
      constructor <;> linarith
  rw [h2 z x hx (fun y => exp ((∑ i, t i * y i : ℝ) * I)) b hbi hbx hbC]
  have hCb : ∀ j, C (b j, z) = tent (p - 2 * Real.pi * j.1) * tent (u - 2 * Real.pi * j.2) :=
    fun j => by
      show angleWindow (b j + θ, z) = _
      rw [hbθ, ← huz, ← hper u j.2, angleWindow_apply hs _ _ hr]
  set S : ℝ := t 0 * (2 * u - s - θ 0) + t 1 * (p + u - θ 1) + t 2 * (r - θ 2) with hS
  have hE : ∀ j, exp ((∑ i, t i * b j i : ℝ) * I) = exp (S * I) *
      (exp ((2 * Real.pi * -t 1 : ℝ) * I) ^ (j.1 : ℕ) *
        exp ((2 * Real.pi * -(2 * t 0 + t 1) : ℝ) * I) ^ (j.2 : ℕ)) := fun j => by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
    congr 1
    simp only [Fin.sum_univ_three, b, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hS]
    push_cast
    ring
  have key : ∑ j, C (b j, z) • exp ((∑ i, t i * b j i : ℝ) * I) = exp (S * I) *
      (((tent p : ℂ) + tent (p - 2 * Real.pi) * exp ((2 * Real.pi * -t 1 : ℝ) * I)) *
        ((tent u : ℂ) + tent (u - 2 * Real.pi) *
          exp ((2 * Real.pi * -(2 * t 0 + t 1) : ℝ) * I))) := by
    simp only [hCb, hE, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero, pow_zero, pow_one, one_mul,
      real_smul, ofReal_mul]
    ring
  rw [key, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
  · rw [← Real.cos_neg, ← mul_neg]
    exact abs_cos_le_norm_tent ⟨hp.1, hp.2.le⟩ _
  · rw [← Real.cos_neg, ← mul_neg]
    exact abs_cos_le_norm_tent ⟨hu.1, hu.2.le⟩ _

end FurtherProofs.PropertyP
