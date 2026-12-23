/-
Combinations of peak functions with jets that are not too small.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Choice

/-!
# Generic combinations of peak functions

Some combinations of peak functions have a local form at every point of a Stein domain and jets that
are not too small at all points of the boundary and of the walls of the charts.

## Main definition

* `FurtherProofs.ContactClass.Stein.IsGeneric A t F`: these properties.

## Main results

* `FurtherProofs.ContactClass.Stein.eventually_exists_isGeneric`: they hold for some coefficients
  and for all neighbouring ones.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass.Stein

variable {V : Type*} [TopologicalSpace V] [T2Space V] [ChartedSpace (ℂ × ℂ) V]
  {ρ : V → ℝ} {c : ℝ}

/-- A function on a Stein domain with a local form at each point, at the scale `1 / t ^ 40`, whose
jets are not too small on the boundary and on the walls of the charts. -/
structure IsGeneric (A : PotentialAtlas ρ c) (t : ℝ) (F : V → ℂ) : Prop where
  /-- The local forms. -/
  hasGauge : ∀ (i : Fin A.card) (x : V), x ∈ (A.chart i).source → ‖A.chart i x‖ ≤ 1 →
    HasGauge A (t ^ 40) (t ^ 6) (t ^ 800)⁻¹ i (A.chart i x) F
  /-- The value and the derivative along the complex tangent line of the boundary. -/
  boundary : ∀ (i : Fin A.card) (x : V), x ∈ (A.chart i).source → ‖A.chart i x‖ ≤ 1 → ρ x = c →
    (t ^ 30)⁻¹ / 2 ≤ ‖![jet A (t ^ 40) i (A.chart i x) F 1 0,
      jet A (t ^ 40) i (A.chart i x) F 0 (complexTangent A i (A.chart i x))]‖
  /-- The derivative on the walls. -/
  wall : ∀ (i j : Fin A.card) (x : V), x ∈ (A.chart i).source → ‖A.chart i x‖ ≤ 1 →
    x ∈ (A.chart j).source → |sqNorm (A.chart j x) - 4| ≤ 2 / t ^ 320 →
    (t ^ 160)⁻¹ / 2 ≤ ‖![jet A (t ^ 40) i (A.chart i x) F 0 (1, 0),
      jet A (t ^ 40) i (A.chart i x) F 0 (0, 1)]‖

/-- Powers absorb constants. -/
theorem mul_inv_pow_succ_le {K t : ℝ} (ht : 0 < t) (hK : K ≤ t) (n : ℕ) :
    K * (t ^ (n + 1))⁻¹ ≤ (t ^ n)⁻¹ := by
  have h : K * (t ^ (n + 1))⁻¹ = (t ^ n)⁻¹ * (K / t) := by
    rw [pow_succ]
    field_simp
  rw [h]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one ht).2 hK)

/-- The norm of a pair is changed little by small changes. -/
theorem norm_vec_le_add {a b a' b' : ℂ} {e : ℝ} (ha : ‖a‖ ≤ ‖a'‖ + e) (hb : ‖b‖ ≤ ‖b'‖ + e) :
    ‖![a, b]‖ ≤ ‖![a', b']‖ + e := by
  have h0 := norm_le_pi_norm ![a', b'] 0
  have h1 := norm_le_pi_norm ![a', b'] 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  refine (pi_norm_le_iff_of_nonneg ?_).2 fun k => ?_
  · exact (norm_nonneg a).trans (ha.trans (add_le_add h0 le_rfl))
  · fin_cases k
    · exact ha.trans (add_le_add h0 le_rfl)
    · exact hb.trans (add_le_add h1 le_rfl)

variable (A : PotentialAtlas ρ c)

/-- **Generic combinations exist.** -/
theorem eventually_exists_isGeneric (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) :
    ∀ᶠ ℓ : ℕ in atTop, ∃ N : Finset (ℂ × ℂ), IsNet ((ℓ : ℝ) ^ 40) N ∧
      ∃ q : Fin A.card × N → Fin 3 → ℂ, ∀ᶠ q' in 𝓝 q,
        IsGeneric A ℓ (combination A (ℓ ^ 40) (ℓ ^ 320) q') := by
  obtain ⟨C₄, hC₄, hg⟩ := exists_hasGauge_combination A hρ
  obtain ⟨C₅, hC₅, hf⟩ := exists_hasGauge_combination_of_far A hρ
  have hB := A.one_le_bound
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * (C₄ + C₅) + 100 * A.bound ^ 2 + 5 := ⟨_, rfl⟩
  have hexp : ∀ᶠ ℓ : ℕ in atTop, K * Real.exp (-(ℓ : ℝ)) ≤ ((ℓ : ℝ) ^ 2000)⁻¹ := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2000).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hK0 : 0 < K⁻¹ := by
      rw [hK]
      positivity
    filter_upwards [h1.eventually_lt_const hK0, eventually_gt_atTop 0] with ℓ h hℓ
    have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    have h2 : (ℓ : ℝ) ^ 2000 * Real.exp (-(ℓ : ℝ)) ≤ K⁻¹ := h.le
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), mul_right_comm, mul_assoc]
    calc K * ((ℓ : ℝ) ^ 2000 * Real.exp (-(ℓ : ℝ))) ≤ K * K⁻¹ :=
          mul_le_mul_of_nonneg_left h2 (inv_pos.1 hK0).le
      _ = 1 := mul_inv_cancel₀ (inv_pos.1 hK0).ne'
  filter_upwards [eventually_exists_lt_norm_jet A hρ, hexp, eventually_ge_atTop ⌈K⌉₊] with
    ℓ ⟨N, hN, q, hq, hev⟩ hexp hℓ
  refine ⟨N, hN, q, ?_⟩
  filter_upwards [hev, Metric.ball_mem_nhds q one_pos] with q' h hqq
  obtain ⟨t, htℓ⟩ : ∃ t : ℝ, t = ℓ := ⟨_, rfl⟩
  have ht : K ≤ t := htℓ ▸ (Nat.ceil_le.1 hℓ)
  simp only [← htℓ] at hN h hexp ⊢
  have hB2 : A.bound ≤ A.bound ^ 2 := by nlinarith
  have ht5 : 5 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hR1 : 1 ≤ t ^ 40 := one_le_pow₀ ht1
  have hRt : t ≤ t ^ 40 := le_self_pow₀ ht1 (by norm_num)
  have hT4 : 4 ≤ t ^ 320 := (by linarith : (4 : ℝ) ≤ t).trans (le_self_pow₀ ht1 (by norm_num))
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-t) := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ Real.exp_pos _
  rw [← he] at hexp
  have he5 : Real.exp (-(t ^ 40 / 5)) ≤ e := by
    rw [he, Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by norm_num)]
    calc t * 5 ≤ t * t := by gcongr
      _ = t ^ 2 := by ring
      _ ≤ t ^ 40 := pow_le_pow_right₀ ht1 (by norm_num)
  have hsmall : ∀ C : ℝ, 0 ≤ C → 3 * C ≤ K → ∀ n m : ℕ, n + m ≤ 2000 →
      C * (3 * (t ^ n * e)) ≤ (t ^ m)⁻¹ := fun C hC hCK n m hnm => by
    have h1 : 3 * C * e ≤ (t ^ 2000)⁻¹ := (by gcongr : 3 * C * e ≤ K * e).trans hexp
    calc C * (3 * (t ^ n * e)) = t ^ n * (3 * C * e) := by ring
      _ ≤ t ^ n * (t ^ 2000)⁻¹ := by gcongr
      _ ≤ t ^ n * (t ^ (n + m))⁻¹ := by gcongr
      _ = (t ^ m)⁻¹ := by rw [pow_add]; field_simp
  have hε : ∀ C : ℝ, 0 ≤ C → 3 * C ≤ K →
      C * ((t ^ 320) ^ 2 * (3 * ((t ^ 40) ^ 4 * Real.exp (-(t ^ 40 / 5))))) ≤ (t ^ 1000)⁻¹ :=
    fun C hC hCK => by
      refine le_trans ?_ (hsmall C hC hCK 800 1000 (by norm_num))
      calc C * ((t ^ 320) ^ 2 * (3 * ((t ^ 40) ^ 4 * Real.exp (-(t ^ 40 / 5)))))
          ≤ C * ((t ^ 320) ^ 2 * (3 * ((t ^ 40) ^ 4 * e))) := by gcongr
        _ = _ := by ring
  have hq3 : ∀ p, ‖q' p‖ ≤ 3 := fun p => by
    have h1 := norm_le_norm_add_norm_sub' (q' p) (q p)
    have h2 := norm_le_pi_norm (q' - q) p
    have h3 := mem_ball_iff_norm.1 hqq
    simp only [Pi.sub_apply] at h2
    linarith [hq p]
  have hgauge : ∀ (i : Fin A.card) (x : V), x ∈ (A.chart i).source → ‖A.chart i x‖ ≤ 1 →
      HasGauge A (t ^ 40) (t ^ 6) (t ^ 1000)⁻¹ i (A.chart i x)
        (combination A (t ^ 40) (t ^ 320) q') := fun i x hx hx1 => by
    refine (hg (t := t) (by linarith) hT4 (by norm_num) (by linarith) hN hq3 i hx hx1).mono ?_
      (hε C₄ (zero_le_one.trans hC₄) (by linarith))
    have h1 := hsmall C₄ (zero_le_one.trans hC₄) (by linarith) 160 0 (by norm_num)
    rw [← he]
    calc C₄ * (3 * (t ^ 5 + (t ^ 40) ^ 4 * e))
        = 3 * C₄ * t ^ 5 + C₄ * (3 * (t ^ 160 * e)) := by ring
      _ ≤ 3 * C₄ * t ^ 5 + t ^ 5 := by
          gcongr
          exact h1.trans (by simpa using one_le_pow₀ ht1)
      _ = (3 * C₄ + 1) * t ^ 5 := by ring
      _ ≤ t * t ^ 5 := by gcongr; linarith
      _ = t ^ 6 := by ring
  -- the terms away from a cell are small in the cell
  have hfar : ∀ (p : Fin A.card × N) (x : V), x ∈ (A.chart p.1).source → ‖A.chart p.1 x‖ ≤ 1 →
      ‖A.chart p.1 x - p.2‖ ≤ 1 / t ^ 40 → ∀ z : ℂ × ℂ, ‖z - A.chart p.1 x‖ < 1 / t ^ 40 →
      ∀ (α : ℂ) (v : ℂ × ℂ), ‖α‖ ≤ 1 → ‖v‖ ≤ A.bound → ∀ m,
      ‖jet A (t ^ 40) p.1 z (combination A (t ^ 40) (t ^ 320) q') α v‖ ≤ m →
      ‖jet A (t ^ 40) p.1 z (combination A (t ^ 40) (t ^ 320) (nearPart A (t ^ 40) t p q')) α v‖ ≤
        m + (t ^ 900)⁻¹ := fun p x hx hx1 hxp z hz α v hα hv m hm => by
    obtain ⟨g, e', -, hgM, heM, hF⟩ := (hf (t := t) (by linarith) hT4 (by norm_num : (0 : ℝ) ≤ 3)
      (by linarith) hN (q := q' - nearPart A (t ^ 40) t p q') (fun r => by
        simp only [Pi.sub_apply, nearPart]
        split_ifs
        · simp
        · simpa using hq3 r) p.1 hx hx1 (fun j a hxj hxa => by
          have hnear : IsNear A (t ^ 40) t p (j, a) :=
            ⟨A.chart p.1 x, mem_closedBall_iff_norm.2 hxp, by rwa [(A.chart p.1).left_inv hx], by
              rwa [(A.chart p.1).left_inv hx]⟩
          simp [nearPart, hnear])).mono (he ▸ (by
            have := hsmall C₅ (zero_le_one.trans hC₅) (by linarith) 160 1000 (by norm_num)
            rwa [← pow_mul]) : _ ≤ (t ^ 1000)⁻¹) (hε C₅ (zero_le_one.trans hC₅) (by linarith))
    have h1R : 1 / t ^ 40 ≤ 1 := (div_le_one (by positivity)).2 hR1
    have hz4 : z ∈ closedBall (0 : ℂ × ℂ) 4 := by
      have h := norm_le_norm_add_norm_sub' z (A.chart p.1 x)
      exact mem_closedBall_zero_iff.2 (by linarith)
    rw [jet_nearPart (le_trans (by norm_num) hT4) p q' hz4]
    refine (norm_sub_le _ _).trans (add_le_add hm ?_)
    refine (norm_jet_le hρ (mem_closedBall_zero_iff.2 (hx1.trans (by norm_num))) hz4 hR1
      (hgM.add isOpen_ball heM) hF hz α v).trans ?_
    have h8 : ‖α‖ + 3 * A.bound * t ^ 40 * ‖v‖ ≤ 4 * A.bound ^ 2 * t ^ 40 := by
      have h9 : 3 * A.bound * t ^ 40 * ‖v‖ ≤ 3 * A.bound * t ^ 40 * A.bound := by gcongr
      have h10 : 1 ≤ A.bound ^ 2 * t ^ 40 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hR1
      linarith
    calc ((t ^ 1000)⁻¹ + (t ^ 1000)⁻¹) * (‖α‖ + 3 * A.bound * t ^ 40 * ‖v‖)
        ≤ ((t ^ 1000)⁻¹ + (t ^ 1000)⁻¹) * (4 * A.bound ^ 2 * t ^ 40) := by gcongr
      _ = 8 * A.bound ^ 2 * (t ^ (959 + 1))⁻¹ := by field_simp; ring
      _ ≤ (t ^ 959)⁻¹ := mul_inv_pow_succ_le ht0 (by linarith) _
      _ ≤ (t ^ 900)⁻¹ := by gcongr; norm_num
  -- a point of the net near a given point
  have hcell : ∀ (i : Fin A.card) (x : V), ‖A.chart i x‖ ≤ 1 →
      ∃ a : N, ‖A.chart i x - a‖ ≤ 1 / t ^ 40 := fun i x hx1 => by
    obtain ⟨a, ha, hxa⟩ := hN.exists_near _ hx1
    exact ⟨⟨a, ha⟩, hxa⟩
  have h1R : 1 / t ^ 40 ≤ 1 := (div_le_one (by positivity)).2 hR1
  -- the data at a test point near a given point
  have htest : ∀ (i : Fin A.card) (x : V), x ∈ (A.chart i).source → ‖A.chart i x‖ ≤ 1 →
      ∀ (z : ℂ × ℂ) (n : ℕ), 41 ≤ n → ‖A.chart i x - z‖ ≤ (t ^ n)⁻¹ →
        A.chart i x ∈ closedBall (0 : ℂ × ℂ) 4 ∧ z ∈ closedBall (0 : ℂ × ℂ) 4 ∧
        ‖z - A.chart i x‖ < 1 / t ^ 40 ∧ ‖z - A.chart i x‖ ≤ (t ^ n)⁻¹ ∧
        ∃ G : ℂ × ℂ → ℂ,
          IsScaledBound ((t ^ 40) ^ 2) (2 * t ^ 6) (ball (A.chart i x) (1 / t ^ 40)) G ∧
          ∀ w ∈ ball (A.chart i x) (1 / t ^ 40), combination A (t ^ 40) (t ^ 320) q'
            ((A.chart i).symm w) = peak ((t ^ 40) ^ 2) (A.convexPart i) (A.pot i) (A.chart i x) w *
              G w := fun i x hx hx1 z n hn hz => by
    rw [norm_sub_rev] at hz
    have hz' : ‖z - A.chart i x‖ < 1 / t ^ 40 := by
      refine hz.trans_lt ?_
      rw [one_div]
      exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by linarith) (by omega))
    have h := norm_le_norm_add_norm_sub' z (A.chart i x)
    obtain ⟨g, e', -, hgM, heM, hF⟩ := hgauge i x hx hx1
    refine ⟨mem_closedBall_zero_iff.2 (hx1.trans (by norm_num)), mem_closedBall_zero_iff.2
        (by linarith), hz',
      hz, fun w => g w + e' w, (hgM.add isOpen_ball heM).mono ?_, hF⟩
    have h1 : (t ^ 1000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht1)
    have h2 : 1 ≤ t ^ 6 := one_le_pow₀ ht1
    exact (add_le_add le_rfl (h1.trans h2)).trans_eq (two_mul _).symm
  refine ⟨fun i x hx hx1 => (hgauge i x hx hx1).mono le_rfl (by gcongr; norm_num),
    fun i x hx hx1 hxc => ?_, fun i j x hx hx1 hxj hxs => ?_⟩
  · obtain ⟨a, ha⟩ := hcell i x hx1
    obtain ⟨z, hz, hlt⟩ := (h (i, a)).1 (A.chart i x) ha (by rwa [(A.chart i).left_inv hx])
    obtain ⟨hb4, hz4, hzb, hzs, G, hG, hF⟩ := htest i x hx hx1 z 77 (by norm_num) hz
    obtain ⟨k1, k2⟩ := norm_jet_boundary_le hρ hb4 hz4 hR1 (by positivity) hG hF hzb hzs
    have h1 : 2 * t ^ 6 * (t ^ 40 * (t ^ 77)⁻¹) * (4 * A.bound ^ 2) + (t ^ 900)⁻¹ ≤
        (t ^ 30)⁻¹ / 2 := by
      have h2 : (t ^ 900)⁻¹ ≤ (t ^ (30 + 1))⁻¹ := by gcongr; norm_num
      have h3 := mul_inv_pow_succ_le ht0 (K := 2 * (8 * A.bound ^ 2 + 1)) (by linarith) 30
      have h4 : 2 * t ^ 6 * (t ^ 40 * (t ^ 77)⁻¹) * (4 * A.bound ^ 2) =
          8 * A.bound ^ 2 * (t ^ (30 + 1))⁻¹ := by field_simp; ring
      rw [h4]
      linarith
    have h5 := hlt.le.trans (norm_vec_le_add
      ((hfar (i, a) x hx hx1 ha z hzb 1 0 (by simp) (by simp; exact zero_le_one.trans hB) _
          k1).trans_eq
        (add_assoc _ _ _))
      ((hfar (i, a) x hx hx1 ha z hzb 0 (complexTangent A i z) (by simp)
        (norm_complexTangent_le hz4) _ k2).trans_eq (add_assoc _ _ _)))
    linarith
  · obtain ⟨a, ha⟩ := hcell i x hx1
    obtain ⟨z, hz, hlt⟩ := (h (i, a)).2 j (A.chart i x) ha (by rwa [(A.chart i).left_inv hx])
      (by rwa [(A.chart i).left_inv hx])
    obtain ⟨hb4, hz4, hzb, hzs, G, hG, hF⟩ := htest i x hx hx1 z 247 (by norm_num) hz
    have h1 : 2 * t ^ 6 * (t ^ 40 * (t ^ 247)⁻¹) * (9 * A.bound * t ^ 40) + (t ^ 900)⁻¹ ≤
        (t ^ 160)⁻¹ / 2 := by
      have h2 : (t ^ 900)⁻¹ ≤ (t ^ (160 + 1))⁻¹ := by gcongr; norm_num
      have h3 := mul_inv_pow_succ_le ht0 (K := 2 * (18 * A.bound + 1)) (by linarith) 160
      have h4 : 2 * t ^ 6 * (t ^ 40 * (t ^ 247)⁻¹) * (9 * A.bound * t ^ 40) =
          18 * A.bound * (t ^ (160 + 1))⁻¹ := by field_simp; ring
      rw [h4]
      linarith
    have hone : ∀ v : ℂ × ℂ, ‖v‖ ≤ 1 → _ := fun v hv =>
      (hfar (i, a) x hx hx1 ha z hzb 0 v (by simp) (hv.trans hB) _
        (norm_jet_wall_le hρ hb4 hz4 hR1 (by positivity) hG hF hzb hzs hv)).trans_eq
          (add_assoc _ _ _)
    have h5 := hlt.le.trans (norm_vec_le_add (hone (1, 0) (by simp [Prod.norm_def]))
      (hone (0, 1) (by simp [Prod.norm_def])))
    linarith

end FurtherProofs.ContactClass.Stein
