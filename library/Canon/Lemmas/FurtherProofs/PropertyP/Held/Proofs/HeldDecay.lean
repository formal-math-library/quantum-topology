/-
The decay of gradient lines which are held at their limit.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HalfLine

/-!
# The decay of held gradient lines

If the levels of the flat connections are multiples of a number, then the energy of a held gradient
line before a time of little energy is near such a multiple.  Where it is near zero, the line decays
exponentially, at a rate which does not depend on the size of the perturbation.

## Main definitions

* `FurtherProofs.PropertyP.HasFlatLevels e q d`: the levels are multiples of `d`.

## Main results

* `FurtherProofs.PropertyP.HasFlatLevels.energy_le_or`: the energy before a time of little energy.
* `FurtherProofs.PropertyP.HasFlatLevels.exists_velocity_decay`: the exponential decay.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner vectorField starCurvature
  chernSimons)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A number which is a limit of multiples of `d` is a multiple of `d`. -/
theorem exists_eq_mul_of_near {d x : ℝ} (hd : 0 < d) (h : ∀ ζ > 0, ∃ n : ℤ, |x - n * d| ≤ ζ) :
    ∃ n : ℤ, x = n * d := by
  refine ⟨round (x / d), ?_⟩
  have h1 : |x / d - round (x / d)| ≤ 0 := le_of_forall_pos_le_add fun ζ hζ => by
    obtain ⟨n, hn⟩ := h (ζ * d) (by positivity)
    rw [zero_add]
    refine (round_le _ n).trans ?_
    rw [div_sub' hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd, mul_comm d]
    exact hn
  have h2 := sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  rwa [div_eq_iff hd.ne'] at h2

/-- A function whose derivative bounds it grows exponentially. -/
theorem le_mul_exp_of_le_deriv {g g' : ℝ → ℝ} {K b : ℝ} (hK : 0 < K)
    (hg : ∀ t ≤ b, HasDerivAt g (g' t) t) (h : ∀ t ≤ b, g t ≤ K * g' t) {t : ℝ} (ht : t ≤ b) :
    g t ≤ g b * Real.exp (-(b - t) / K) := by
  have h1 : ∀ s ≤ b, HasDerivAt (fun s => Real.exp (-s / K) * g s)
      (Real.exp (-s / K) * (-1 / K) * g s + Real.exp (-s / K) * g' s) s := fun s hs =>
    ((hasDerivAt_neg s).div_const K).exp.mul (hg s hs)
  have h2 : MonotoneOn (fun s => Real.exp (-s / K) * g s) (Iic b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic b)
      (fun s hs => (h1 s hs).continuousAt.continuousWithinAt)
      (fun s hs => (h1 s (interior_subset (s := Iic b) hs)).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    have hs : s ≤ b := interior_subset (s := Iic b) hs
    rw [(h1 s hs).deriv]
    have h3 : Real.exp (-s / K) * (-1 / K) * g s + Real.exp (-s / K) * g' s =
        Real.exp (-s / K) / K * (K * g' s - g s) := by
      field_simp
      ring
    rw [h3]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (h s hs))
  have h3 := h2 (show t ∈ Iic b from ht) (mem_Iic.2 le_rfl) ht
  have h4 : Real.exp (-(b - t) / K) = Real.exp (-b / K) / Real.exp (-t / K) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [h4, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
  linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {G : Type*} [Group G] [MulAction G M]
  {P : PerturbationFamily e} {π : P.Element} {q : G → ℍ[ℝ]} {m δ d : ℝ}

/-- The values of the Chern-Simons function at the flat connections are multiples of `d`. -/
def HasFlatLevels (e : OrientedFrame o) (q : G → ℍ[ℝ]) (d : ℝ) : Prop :=
  ∀ a, IsConnection (𝓡 3) q a → starCurvature e a = 0 → ∃ n : ℤ, chernSimons e a = n * d

variable [CompactSpace M] [T2Space M] [ConnectedSpace M] [Finite G]

/-- The levels near held lines. -/
theorem HasFlatLevels.exists_near (hl : HasFlatLevels e q d) (hd : 0 < d)
    (hc : HasCommutingHarmonicForms e q) (ht : IsTwist e.toFun q) (hπ : IsHighest π q m δ)
    (N : ℕ → ℝ) :
    ∃ K > 0, ∀ θ > 0, ∃ ε > 0, ∃ κ₀ > 0, ∀ κ ≤ κ₀, ∀ k b C, IsHeldLine π q N κ m k b C →
      ∃ L, Tendsto (lineHeight π m k C) atBot (𝓝 L) ∧ (∀ t < b, L ≤ lineHeight π m k C t) ∧
        ∀ t ≤ b - 1,
          ∫ s in Icc (t - 1) (t + 1), l2Inner e (formVelocity C s) (formVelocity C s) ≤ ε →
            ∃ n : ℤ, |lineHeight π m k C t - L - n * (2 * Real.pi ^ 2 * d)| ≤ θ ∧
              lineHeight π m k C t - L - n * (2 * Real.pi ^ 2 * d) ≤
                K * l2Inner e (formVelocity C t) (formVelocity C t) := by
  obtain ⟨K, hK, hlev⟩ := hc.exists_near_level ht hπ N
  refine ⟨K, hK, fun θ hθ => ?_⟩
  obtain ⟨ε, hε, κ₀, hκ₀, hlev⟩ := hlev θ hθ
  refine ⟨ε, hε, κ₀, hκ₀, fun κ hκ k b C h => ?_⟩
  obtain ⟨L, hL, hLb⟩ := h.exists_tendsto_lineHeight hπ
  refine ⟨L, hL, hLb, ?_⟩
  set D := 2 * Real.pi ^ 2 * d
  have hD : 0 < D := by positivity
  have hlim : ∃ n : ℤ, L = n * D := exists_eq_mul_of_near hD fun ζ hζ => by
    have h1 : Tendsto (fun t => lineHeight π m k C (t + 1) - lineHeight π m k C (t - 1)) atBot
        (𝓝 0) := by
      have h2 := (hL.comp (tendsto_atBot_add_const_right _ (1 : ℝ) tendsto_id)).sub
        (hL.comp (tendsto_atBot_add_const_right _ (-1 : ℝ) tendsto_id))
      rw [sub_self] at h2
      exact h2
    obtain ⟨a, ha⟩ := eventually_atBot.1 ((h1.eventually (ge_mem_nhds hε)).and
      (((h.tendsto_energy hπ).eventually (ge_mem_nhds (show 0 < ζ / (4 * K) by positivity))).and
        ((hL.eventually (Metric.closedBall_mem_nhds L (half_pos hζ))).and
          (eventually_le_atBot (b - 2)))))
    obtain ⟨t, hta, htm⟩ := h.exists_sub_le (ζ / (4 * K)) (by positivity) a
    obtain ⟨h2, h3, h4, h5⟩ := ha t hta
    obtain ⟨c, hcq, hc0, -, h6, -⟩ := hlev κ hκ k b C h t (by linarith)
      ((h.integral_le_sub hπ (by linarith) (by linarith)).trans h2)
    obtain ⟨n, hn⟩ := hl c hcq hc0
    refine ⟨-n, ?_⟩
    have h7 : K * (l2Inner e (formVelocity C t) (formVelocity C t) + (m - P.eval π (C t))) ≤
        ζ / 2 := by
      refine (mul_le_mul_of_nonneg_left (add_le_add h3 htm) hK.le).trans_eq ?_
      field_simp
      ring
    have h8 : |lineHeight π m k C t - L| ≤ ζ / 2 := h4
    have h9 := h6.trans h7
    rw [hn, show 2 * Real.pi ^ 2 * (n * d) = n * D by simp only [D]; ring] at h9
    rw [abs_le] at h8 h9 ⊢
    push_cast
    constructor <;> linarith
  obtain ⟨n₀, hn₀⟩ := hlim
  intro t ht hE
  obtain ⟨c, hcq, hc0, h1, -, h2⟩ := hlev κ hκ k b C h t ht hE
  obtain ⟨n, hn⟩ := hl c hcq hc0
  rw [hn, show 2 * Real.pi ^ 2 * (n * d) = n * D by simp only [D]; ring] at h1 h2
  refine ⟨-n - n₀, ?_⟩
  have h3 : lineHeight π m k C t - L - (-n - n₀ : ℤ) * D = lineHeight π m k C t + n * D := by
    rw [hn₀]
    push_cast
    ring
  rw [h3]
  exact ⟨h1, h2⟩

/-- **The energy of a held line before a time of little energy** is near zero or at least one
level. -/
theorem HasFlatLevels.energy_le_or (hl : HasFlatLevels e q d) (hd : 0 < d)
    (hc : HasCommutingHarmonicForms e q) (ht : IsTwist e.toFun q) (hπ : IsHighest π q m δ)
    (N : ℕ → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε > 0, ∃ κ₀ > 0, ∀ κ ≤ κ₀, ∀ k b C, IsHeldLine π q N κ m k b C → ∀ t ≤ b - 1,
      ∫ s in Icc (t - 1) (t + 1), l2Inner e (formVelocity C s) (formVelocity C s) ≤ ε →
        (∀ a, ∫ s in Icc a t, l2Inner e (formVelocity C s) (formVelocity C s) ≤ θ) ∨
          ∃ a, 2 * Real.pi ^ 2 * d - θ ≤
            ∫ s in Icc a t, l2Inner e (formVelocity C s) (formVelocity C s) := by
  obtain ⟨W, hW0, hW⟩ := exists_sub_eval_le π m
  obtain ⟨K, hK, hlev⟩ := hl.exists_near hd hc ht hπ N
  set D := 2 * Real.pi ^ 2 * d
  have hD : 0 < D := by positivity
  obtain ⟨ε, hε, κ₀, hκ₀, hlev⟩ := hlev (min (θ / 3) (D / 2)) (by positivity)
  refine ⟨ε, hε, min κ₀ (θ / (3 * (W + 1))), by positivity, fun κ hκ k b C h t htb hE => ?_⟩
  obtain ⟨L, hL, hLb, hlev⟩ := hlev κ (hκ.trans (min_le_left _ _)) k b C h
  obtain ⟨n, hn, -⟩ := hlev t htb hE
  have hκW : κ * W ≤ θ / 3 := by
    have h1 := hκ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : κ * W ≤ κ * (W + 1) ∨ κ < 0 := by
      rcases lt_or_ge κ 0 with h3 | h3
      exacts [Or.inr h3, Or.inl (mul_le_mul_of_nonneg_left (by linarith) h3)]
    rcases h2 with h2 | h2
    · linarith
    · nlinarith
  have h0 := hLb t (by linarith)
  rw [abs_le] at hn
  have h1 := hn.1.trans' (neg_le_neg (min_le_left _ _))
  have h2 := hn.2.trans (min_le_left _ _)
  have h3 := hn.2.trans (min_le_right _ _)
  have h3' := hn.1.trans' (neg_le_neg (min_le_right _ _))
  rcases le_or_gt n 0 with hn0 | hn0
  · left
    intro a
    have h4 : (n : ℝ) * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn0) hD.le
    rcases le_or_gt a t with hat | hat
    · linarith [h.integral_le_sub hπ hat (by linarith), hLb a (by linarith)]
    · rw [Icc_eq_empty (not_le.2 hat), setIntegral_empty]
      exact hθ.le
  · right
    have h4 : D ≤ n * D := le_mul_of_one_le_left hD.le (by exact_mod_cast hn0)
    obtain ⟨a, ha⟩ := ((hL.eventually (ge_mem_nhds (show L < L + θ / 3 by linarith))).and
      (eventually_le_atBot t)).exists
    refine ⟨a, ?_⟩
    linarith [h.sub_le_integral hW0 (fun A hA => hW A hA.closed) ha.2 (show t < b by linarith)]

/-- **The exponential decay of held lines** which come with little energy. -/
theorem HasFlatLevels.exists_velocity_decay (hl : HasFlatLevels e q d) (hd : 0 < d)
    (hc : HasCommutingHarmonicForms e q) (ht : IsTwist e.toFun q) (hπ : IsHighest π q m δ)
    (N : ℕ → ℝ) :
    ∃ r > 0, ∀ ζ > 0, ∃ ε > 0, ∃ κ₀ > 0, ∀ κ ≤ κ₀, ∀ k b C, IsHeldLine π q N κ m k b C →
      (∀ a, ∫ s in Icc a b, l2Inner e (formVelocity C s) (formVelocity C s) ≤ ε) →
        ∀ t ≤ b - 3, ∀ i y, ‖formVelocity C t i y‖ ≤ ζ * Real.exp (-r * (b - t)) := by
  obtain ⟨W, hW0, hW⟩ := exists_sub_eval_le π m
  obtain ⟨K, hK, hlev⟩ := hl.exists_near hd hc ht hπ N
  obtain ⟨ε₁, hε₁, K₁, hK₁, hslow⟩ := exists_slow_of_isHeldLine (q := q) π m N
  set D := 2 * Real.pi ^ 2 * d
  have hD : 0 < D := by positivity
  obtain ⟨ε₂, hε₂, κ₁, hκ₁, hlev⟩ := hlev (D / 3) (by positivity)
  refine ⟨1 / (10 * K), by positivity, fun ζ hζ => ?_⟩
  set η := min (min ε₁ (D / 3)) (ζ ^ 10 / (K₁ * Real.exp (3 / K)))
  have hη : 0 < η := by positivity
  refine ⟨min ε₂ (η / 2), by positivity, min κ₁ (η / (2 * (W + 1))), by positivity,
    fun κ hκ k b C h hE t htb i y => ?_⟩
  obtain ⟨L, hL, hLb, hlev⟩ := hlev κ (hκ.trans (min_le_left _ _)) k b C h
  have hκW : κ * W ≤ η / 2 := by
    have h1 := hκ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [(h.mem_Icc 0).1.trans (h.mem_Icc 0).2]
  have hEs : ∀ a, ∀ s ≤ b, ∫ r in Icc a s, l2Inner e (formVelocity C r) (formVelocity C r) ≤
      min ε₂ (η / 2) := fun a s hs =>
    (setIntegral_mono_set h.continuous_energy.integrableOn_Icc
      (.of_forall fun s => l2Inner_self_nonneg _) (Icc_subset_Icc le_rfl hs).eventuallyLE).trans
        (hE a)
  -- the height is small
  have hsmall : ∀ s < b, lineHeight π m k C s - L ≤ η := fun s hs => by
    refine le_of_tendsto (hL.const_sub _) ((eventually_le_atBot s).mono fun a ha => ?_)
    linarith [h.sub_le_integral hW0 (fun A hA => hW A hA.closed) ha hs,
      (hEs a s hs.le).trans (min_le_right _ _)]
  have hlow : ∀ s ≤ b - 1, lineHeight π m k C s - L ≤
      K * (l2Inner e (formVelocity C s) (formVelocity C s) -
        deriv k s * (m - P.eval π (C s))) := fun s hs => by
    obtain ⟨n, h1, h2⟩ := hlev s hs ((hEs _ _ (by linarith)).trans (min_le_left _ _))
    have h3 := hLb s (by linarith)
    have h4 := (hsmall s (by linarith)).trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [abs_le] at h1
    have hn : n = 0 := by
      have h5 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (a := D) (by linarith) hD.le
      have h6 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right (a := D) (by linarith) hD.le
      have h7 : n < 1 := by exact_mod_cast h5
      have h8 : -1 < n := by exact_mod_cast h6
      omega
    rw [hn, Int.cast_zero, zero_mul, sub_zero] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left (le_sub_self_iff _ |>.2 ?_) hK.le)
    exact mul_nonpos_of_nonpos_of_nonneg h.antitone.deriv_nonpos
      (sub_nonneg.2 (hπ.eval_le (h.isConnectionPath.isConnection s)))
  -- the decay of the height
  have hdec : ∀ s ≤ b - 1, lineHeight π m k C s - L ≤ η * Real.exp (-(b - 1 - s) / K) :=
    fun s hs => (le_mul_exp_of_le_deriv (g := fun s => lineHeight π m k C s - L) hK
      (fun s hs => (h.hasDerivAt_lineHeight (by linarith)).sub_const L) hlow hs).trans
        (mul_le_mul_of_nonneg_right (hsmall _ (by linarith)) (Real.exp_pos _).le)
  set E := η * Real.exp (-(b - 1 - (t + 1)) / K)
  have hE1 : E ≤ η := mul_le_of_le_one_right hη.le (Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hK.le))
  have h1 := hslow κ k b C h t (by linarith) E (by positivity)
    (hE1.trans ((min_le_left _ _).trans (min_le_left _ _)))
    ((h.integral_le_sub hπ (by linarith) (by linarith)).trans
      (by linarith [hdec (t + 1) (by linarith), hLb (t - 1) (by linarith)])) t (by norm_num) i y
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (show (10 : ℕ) ≠ 0 by norm_num)).1
    (h1.trans ?_)
  have h2 : η * (K₁ * Real.exp (3 / K)) ≤ ζ ^ 10 := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have h3 : Real.exp (-(b - 1 - (t + 1)) / K) ≤
      Real.exp (3 / K) * Real.exp (-(1 / (10 * K)) * (b - t)) ^ 10 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [show 3 / K + (10 : ℕ) * (-(1 / (10 * K)) * (b - t)) = (3 - (b - t)) / K by
      push_cast
      field_simp
      ring]
    gcongr
    linarith
  calc K₁ * E ≤ K₁ * (η * (Real.exp (3 / K) * Real.exp (-(1 / (10 * K)) * (b - t)) ^ 10)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hη.le) hK₁.le
    _ = η * (K₁ * Real.exp (3 / K)) * Real.exp (-(1 / (10 * K)) * (b - t)) ^ 10 := by ring
    _ ≤ ζ ^ 10 * Real.exp (-(1 / (10 * K)) * (b - t)) ^ 10 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := (mul_pow _ _ _).symm

end FurtherProofs.PropertyP
