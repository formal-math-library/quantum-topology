/-
Two more binding circles about a meridian of the binding of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairField
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairTube
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.TurningFlow

/-!
# Two more binding circles

About a meridian of its binding an open book can be changed so that it has two more binding circles,
the meridian and a parallel one with the opposite direction.

## Main results

* `FurtherProofs.ContactClass.IsTurnedBook.exists_isPairBook`: the new open book.
-/

open Set Filter Function Topology Metric FarFloer.Contact
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} {σ : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- A whole arc on which the point stays in a disc does not pass through the coordinate `1`. -/
theorem ne_one_of_norm_pairPoint_le {r ψ u : ℝ} (hu : u ≠ 0)
    (h : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖pairPoint (r * Complex.exp ((ψ + y * u : ℝ) * Complex.I))‖ ≤ 7 / 2) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : (r : ℂ) * Complex.exp ((ψ + y * u : ℝ) * Complex.I) ≠ 1 := by
  intro h1
  have hu' := abs_pos.2 hu
  obtain ⟨d, hd, hd0, hd1⟩ : ∃ d : ℝ, y + d ∈ Icc (0 : ℝ) 1 ∧ d ≠ 0 ∧ |d * u| ≤ 1 / 4 := by
    have h2 : 0 < min (1 / 2) (1 / (4 * |u|)) := by positivity
    have h3 : min (1 / 2) (1 / (4 * |u|)) * |u| ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hu'.le).trans (by field_simp; rfl)
    have h4 := min_le_left (1 / 2) (1 / (4 * |u|))
    rcases le_total y (1 / 2) with h5 | h5
    · exact ⟨_, ⟨by linarith [hy.1], by linarith⟩, h2.ne', by rwa [abs_mul, abs_of_pos h2]⟩
    · exact ⟨_, ⟨by linarith, by linarith [hy.2]⟩, neg_ne_zero.2 h2.ne', by
        rwa [abs_mul, abs_neg, abs_of_pos h2]⟩
  have h2 : (r : ℂ) * Complex.exp ((ψ + (y + d) * u : ℝ) * Complex.I) =
      Complex.exp (Complex.I * (d * u : ℝ)) := by
    rw [← one_mul (Complex.exp (Complex.I * _)), ← h1, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h3 := h _ hd
  rw [h2, pairPoint, norm_div, norm_mul, Complex.norm_I, one_mul] at h3
  have h4 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := d * u)
  have h5 : 0 < ‖Complex.exp (Complex.I * (d * u : ℝ)) - 1‖ := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_pos_iff]
    have h6 := abs_le.1 hd1
    refine mul_ne_zero two_ne_zero ((Real.sin_eq_zero_iff_of_lt_of_lt
      (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])).not.2 ?_)
    exact div_ne_zero (mul_ne_zero hd0 hu) two_ne_zero
  rw [div_le_iff₀ h5] at h3
  have h6 := norm_sub_le (Complex.exp (Complex.I * (d * u : ℝ)) + 1)
    (Complex.exp (Complex.I * (d * u : ℝ)) - 1)
  rw [add_sub_sub_cancel, one_add_one_eq_two, Complex.norm_two] at h6
  rw [Real.norm_eq_abs] at h4
  linarith

/-- **Two more binding circles.**  About any point of its binding an open book can be changed into
one with two more binding circles. -/
theorem IsTurnedBook.exists_isPairBook (h : IsTurnedBook o T ρ H) (j : Fin n) (t₀ : ℝ)
    (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) : ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L')
      (ρ' : M → ℂ) (H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (e : Fin n → Fin n') (a b : Fin n'),
      IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b := by
  obtain ⟨L', T', q, hT', hq0, hq1, hq, ha, hb⟩ :=
    exists_pairTube h.preservesOrientation j t₀ hσ hσ1
  obtain ⟨v, hv, hvr, hvt, hvρ⟩ := exists_pairField (j := j) (t₀ := t₀) h hσ hσ1
  have hm1 : ∀ m : ℂ, ‖m‖ < 1 / 2 → m ≠ 1 := fun m h1 h2 => by
    rw [h2, norm_one] at h1
    norm_num at h1
  have hold : ∀ i t (w : ℂ), ∀ ζ θ, ‖ζ‖ ≤ 36 → roundMap T j t₀ σ ζ θ ≠ T i (t, q ‖w‖ * w) :=
    fun i t w ζ θ hζ => (apply_ne_roundMap hσ (hq w).1 hζ i t θ).symm
  -- the binding
  have hLe : ∀ (i : Fin n) t, L' i.castSucc.castSucc t = L i t := fun i t => by
    rw [← T'.core, (hq 0).2, mul_zero, T.core]
  have hLa : ∀ t, L' (Fin.last n).castSucc t = roundMap T j t₀ σ (-Complex.I) t := fun t => by
    obtain ⟨k, -, -, -, h1⟩ := ha t 0
    rw [← T'.core, h1]
    simp [pairPoint, div_neg]
  have hLb : ∀ t, L' (Fin.last (n + 1)) t = roundMap T j t₀ σ Complex.I (-t) := fun t => by
    obtain ⟨k, -, -, -, h1⟩ := hb t 0
    rw [← T'.core, h1]
    simp [pairPoint, div_neg]
  have hL : ∀ x ∉ L'.carrier, x ∉ L.carrier ∧
      x ∉ roundImage T j t₀ σ {Complex.I, -Complex.I} := fun x hx => by
    constructor
    · intro h1
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h1
      exact hx (mem_iUnion.2 ⟨_, t, hLe i t⟩)
    · rintro ⟨ζ, rfl | rfl, θ, rfl⟩
      · exact hx (mem_iUnion.2 ⟨_, -θ, by rw [hLb, neg_neg]⟩)
      · exact hx (mem_iUnion.2 ⟨_, θ, hLa θ⟩)
  have hring : ∀ {c : ℝ → ℂ} {ζ θ}, ‖ζ‖ < 3 → c 0 = ζ → HasDerivAt c (-(1 + ζ ^ 2) / 2) 0 →
      v (roundMap T j t₀ σ ζ θ) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => roundMap T j t₀ σ (c u) θ) 0 (1 : ℝ) :=
    fun {c ζ θ} hζ h0 hc => by
      rw [hvr ζ θ (hζ.le.trans (by norm_num))]
      exact (one_smul ℝ _).symm.trans
        (DFunLike.congr_fun (hasMFDerivAt_ring h0 hc).mfderiv (1 : ℝ)).symm
  -- the field rotates the discs of the tubes
  have hvT : ∀ i p, ‖p.2‖ ≤ 1 → v (T' i p) = turningVelocity T' i p := by
    rintro i ⟨t, w⟩ hw
    have hexp : ∀ u : ℝ, ‖(Circle.exp u : ℂ) * w‖ = ‖w‖ := fun u => by
      rw [norm_mul, Circle.norm_coe, one_mul]
    have hturn : ∀ m : ℂ, m ≠ 1 → HasDerivAt
        (fun u : ℝ => pairPoint (Complex.exp (u * Complex.I) * m)) (-(1 + pairPoint m ^ 2) / 2) 0 :=
      fun m h1 => hasDerivAt_turn_pairPoint h1 (by simp) (by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
          Complex.I).cexp.mul_const m)
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨k, -, hk, hk2, h1⟩ := hb t w
      have h2 := norm_disc_lt (w := conj (k * w)) (by rwa [Complex.norm_conj]) t
      rw [h1, hring (c := fun u => -pairPoint (Complex.exp ((-u : ℝ) * Complex.I) *
        (1 / 4 * conj (k * w) * Complex.exp (-t * Complex.I)))) (by
          rw [norm_neg]
          exact norm_pairPoint_lt h2) (by simp) (by
          refine (((hturn _ (hm1 _ h2)).scomp_of_eq (0 : ℝ) (hasDerivAt_neg 0)
            neg_zero.symm).neg).congr_deriv ?_
          rw [neg_one_smul, neg_neg, neg_sq])]
      have h3 : turningCurve T' (Fin.last (n + 1)) (t, w) = fun u => roundMap T j t₀ σ
          (-pairPoint (Complex.exp ((-u : ℝ) * Complex.I) *
            (1 / 4 * conj (k * w) * Complex.exp (-t * Complex.I)))) (-t) := funext fun u => by
        obtain ⟨l, -, hl, -, h4⟩ := hb t (Circle.exp u * w)
        rw [turningCurve, h4, hl ((hexp u).trans_le hw), hk hw, map_mul, map_mul, map_mul,
          Circle.coe_exp, ← Complex.exp_conj]
        congr 3
        simp
        ring
      rw [turningVelocity, h3]
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        obtain ⟨k, -, hk, hk2, h1⟩ := ha t w
        have h2 := norm_disc_lt hk2 t
        rw [h1, hring (norm_pairPoint_lt h2) (by simp) (hturn _ (hm1 _ h2))]
        have h3 : turningCurve T' (Fin.last n).castSucc (t, w) = fun u : ℝ => roundMap T j t₀ σ
            (pairPoint (Complex.exp (u * Complex.I) *
              (1 / 4 * (k * w) * Complex.exp (-t * Complex.I)))) t := funext fun u => by
          obtain ⟨l, -, hl, -, h4⟩ := ha t (Circle.exp u * w)
          rw [turningCurve, h4, hl ((hexp u).trans_le hw), hk hw, Circle.coe_exp]
          congr 2
          ring
        rw [turningVelocity, h3]
      | cast i =>
        rw [(hq w).2, hvt _ fun ⟨ζ, hζ, θ, h1⟩ => hold i t w ζ θ
          ((mem_closedBall_zero_iff.1 hζ).trans (by norm_num)) h1]
        have h1 : turningCurve T' i.castSucc.castSucc (t, w) = fun u => H u (T i (t, q ‖w‖ * w)) :=
          funext fun u => by
            rw [turningCurve, (hq _).2, hexp, h.turn_tube _ _ ((hq w).1.le.trans (by linarith)),
              mul_left_comm]
        rw [turningVelocity, h1]
        rfl
  -- the angle is that of the disc coordinate
  have hρ : ∀ i t (w : ℂ), w ≠ 0 → pairAngle T j t₀ σ ρ (T' i (t, w)) = w / (‖w‖ : ℂ) := by
    intro i t w hw
    have hw' : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    have hn : ∀ k : ℝ, 0 < k → ∀ z : ℂ, ‖z‖ = ‖w‖ →
        ‖1 / 4 * (k * z) * Complex.exp (-t * Complex.I)‖ = 1 / 4 * (k * ‖w‖) := fun k hk z hz => by
      rw [norm_mul, norm_mul, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
        mul_one, Complex.norm_of_nonneg hk.le, hz, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨k, hk0, -, hk2, h1⟩ := hb t w
      have h2 := norm_disc_lt (w := conj (k * w)) (by rwa [Complex.norm_conj]) t
      have hk : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0.ne'
      have hc : conj w ≠ 0 := (map_ne_zero _).2 hw
      rw [map_mul, Complex.conj_ofReal] at h1 h2
      have h0 : 1 / 4 * (k * conj w) * Complex.exp (-t * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hk hc)) (Complex.exp_ne_zero _)
      have h3 := norm_pairPoint_lt h2
      rw [← norm_neg, ← pairPoint_inv h0] at h3
      rw [h1, ← pairPoint_inv h0, pairAngle_pairPoint h hσ hσ1 (inv_eq_one.not.2 (hm1 _ h2))
        (h3.le.trans (by norm_num)), norm_inv, hn k hk0 _ (Complex.norm_conj w)]
      have h4 : w * conj w = (‖w‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h5 := Complex.exp_ne_zero (-t * Complex.I)
      push_cast
      field_simp
      rw [← h4, mul_comm]
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        obtain ⟨k, hk0, -, hk2, h1⟩ := ha t w
        have h2 := norm_disc_lt hk2 t
        have hk : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0.ne'
        rw [h1, pairAngle_pairPoint h hσ hσ1 (hm1 _ h2)
          ((norm_pairPoint_lt h2).le.trans (by norm_num)), hn k hk0 w rfl, neg_mul, Complex.exp_neg]
        have h3 := Complex.exp_ne_zero (t * Complex.I)
        push_cast
        field_simp
      | cast i =>
        rw [(hq w).2, pairAngle_eq h hσ hσ1 fun ⟨ζ, hζ, θ, h1⟩ => hold i t w ζ θ
          ((mem_closedBall_zero_iff.1 hζ).trans (by norm_num)) h1,
          h.angle_tube i t _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (hq0 _).ne') hw), norm_mul,
          Complex.norm_of_nonneg (hq0 _).le, Complex.ofReal_mul,
          mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (hq0 _).ne')]
  have hsm := fun x hx => contMDiffAt_pairAngle (j := j) (t₀ := t₀) h hσ hσ1 (hL x hx).1 (hL x hx).2
  obtain ⟨H', hH', hadd, hturn, htube, hint⟩ := exists_turningFlow hv hvT
    (fun x hx => (hsm x hx).1.mdifferentiableAt (by simp)) fun x hx => hvρ x (hL x hx).1 (hL x hx).2
  refine ⟨n + 1 + 1, L', T', pairAngle T j t₀ σ ρ, H', fun i => i.castSucc.castSucc,
    (Fin.last n).castSucc, Fin.last (n + 1),
    ⟨⟨fun x hx => (hsm x hx).1, fun x hx => (hsm x hx).2, hT', hρ, hH', hadd, hturn, htube⟩,
      ?_, ?_, ?_, ⟨σ, hσ, fun i t w hw => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (Fin.castSucc_injective _).comp (Fin.castSucc_injective _)
  · exact (Fin.castSucc_lt_last _).ne
  · ext i
    induction i using Fin.lastCases with
    | last => simp [Fin.castSucc_ne_last]
    | cast i =>
      induction i using Fin.lastCases with
      | last => simp [Fin.castSucc_ne_last]
      | cast i => simp [Fin.castSucc_ne_last]
  · rw [(hq w).2, hq1 _ hw, Complex.ofReal_one, one_mul]
  · refine ⟨1 / 4, by norm_num, fun t w hw => ?_⟩
    obtain ⟨k, -, hk, -, h1⟩ := ha t w
    rw [h1, hk hw]
    norm_num
  · refine ⟨1 / 4, by norm_num, fun t w hw => ?_⟩
    obtain ⟨k, -, hk, -, h1⟩ := hb t w
    rw [h1, hk hw]
    norm_num
  · exact fun ζ θ hζ _ => pairAngle_roundMap h hσ hσ1 hζ θ
  · rintro x hx
    refine pairAngle_eq h hσ hσ1 ?_
    rintro ⟨ζ, hζ, θ, h1⟩
    exact hx ζ θ ((mem_closedBall_zero_iff.1 hζ).trans (by norm_num)) h1
  · intro u x hx
    have h1 : x ∉ roundImage T j t₀ σ (closedBall 0 4) := fun ⟨ζ, hζ, θ, h1⟩ =>
      hx ζ θ ((mem_closedBall_zero_iff.1 hζ).trans (by norm_num)) h1
    have h2 : IsMIntegralCurve (I := 𝓡 3) (fun u => H u x) v := fun s => by
      have h3 := h.isMIntegralCurve_turn x s
      have h4 := (turn_mem_roundImage h hσ hσ1 (O := closedBall 0 4)
        (fun ζ hζ => (mem_closedBall_zero_iff.1 hζ).trans (by norm_num)) s).not.2 h1
      exact h3.congr_mfderiv (congrArg _ (hvt _ h4).symm)
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hv.of_le (by simp))
      (hint x) h2 ((hturn.2.1 x).trans (h.turn_zero x).symm)) u
  · intro r ψ θ u hr hu
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [add_zero]
      exact hturn.2.1 _
    set m : ℝ → ℂ := fun s => r * Complex.exp ((ψ + s : ℝ) * Complex.I) with hmd
    have hmd' : ∀ s, HasDerivAt m (Complex.I * m s) s := fun s => by
      refine ((((Complex.ofRealCLM.hasDerivAt.scomp s ((hasDerivAt_id s).const_add ψ)).mul_const
        Complex.I).cexp).const_mul (r : ℂ)).congr_deriv ?_
      simp [hmd]
      ring
    have hO : IsOpen {s : ℝ | m s ≠ 1 ∧ ‖pairPoint (m s)‖ < 15 / 4} :=
      isOpen_iff_mem_nhds.2 fun s hs => (((hmd' s).continuousAt.eventually_ne hs.1).and
        ((((contDiffAt_pairPoint hs.1).continuousAt.comp (hmd' s).continuousAt).norm).eventually_lt
          continuousAt_const hs.2))
    have hK : uIcc 0 u ⊆ {s : ℝ | m s ≠ 1 ∧ ‖pairPoint (m s)‖ < 15 / 4} := fun s hs => by
      have h1 : s / u ∈ Icc (0 : ℝ) 1 := by
        rcases mem_uIcc.1 hs with h1 | h1
        · exact ⟨div_nonneg h1.1 (h1.1.trans h1.2), div_le_one_of_le₀ h1.2 (h1.1.trans h1.2)⟩
        · exact ⟨div_nonneg_of_nonpos h1.2 (h1.1.trans h1.2),
            (div_le_one_of_neg ((h1.1.trans h1.2).lt_of_ne hu0)).2 h1.1⟩
      have h2 := ne_one_of_norm_pairPoint_le hu0 hu h1
      have h3 := hu _ h1
      rw [div_mul_cancel₀ s hu0] at h2 h3
      exact ⟨h2, h3.trans_lt (by norm_num)⟩
    obtain ⟨δ, hδ, hδO⟩ := isCompact_uIcc.exists_thickening_subset_open hO hK
    have hI : Ioo (min 0 u - δ) (max 0 u + δ) ⊆ thickening δ (uIcc 0 u) := fun s hs => by
      rw [mem_thickening_iff]
      rcases lt_or_ge s (min 0 u) with h1 | h1
      · exact ⟨_, ⟨le_rfl, min_le_max⟩, by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.1]⟩
      rcases lt_or_ge (max 0 u) s with h2 | h2
      · exact ⟨_, ⟨min_le_max, le_rfl⟩, by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.2]⟩
      · exact ⟨s, ⟨h1, h2⟩, by rwa [dist_self]⟩
    have h1 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) (I := 𝓡 3)
      (γ := fun s => H' s (roundMap T j t₀ σ (pairPoint (m 0)) θ))
      (γ' := fun s => roundMap T j t₀ σ (pairPoint (m s)) θ)
      (show (0 : ℝ) ∈ Ioo (min 0 u - δ) (max 0 u + δ) from
        ⟨by linarith [min_le_left 0 u], by linarith [le_max_left 0 u]⟩) (hv.of_le (by simp))
      ((hint _).isMIntegralCurveOn _) (fun s hs => ?_) (hturn.2.1 _)
    · have h2 := h1 (show u ∈ Ioo (min 0 u - δ) (max 0 u + δ) from
        ⟨by linarith [min_le_right 0 u], by linarith [le_max_right 0 u]⟩)
      simp only [hmd, add_zero] at h2
      exact h2
    · obtain ⟨h2, h3⟩ := hδO (hI hs)
      refine HasMFDerivAt.hasMFDerivWithinAt ?_
      rw [hvr _ _ h3.le]
      exact hasMFDerivAt_ring rfl (hasDerivAt_turn_pairPoint h2 rfl (hmd' s))

end FurtherProofs.ContactClass
