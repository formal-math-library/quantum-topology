/-
Squeezing the region of a push to the neck and the puck.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Model

/-!
# Squeezing the region of a push

The region in which a model push acts can be squeezed, by a path of diffeomorphisms fixed near
the neck, the puck and the wall above the cap, into any neighbourhood of the neck and the puck.

## Main definitions and results

* `HandleCalculus.Gamma4.pushNeck`, `HandleCalculus.Gamma4.pushBody`,
  `HandleCalculus.Gamma4.pushWall`
* `HandleCalculus.Gamma4.exists_regionSqueeze`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace HandleCalculus.Gamma4

open Canon.Alexander (capProfile cylinder capBelow)

/-- The neck: the solid cylinder from the cap to the top of the region. -/
def pushNeck : Set (ℂ × ℝ) := closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) (5 / 2)

/-- The neck and the puck. -/
def pushBody : Set (ℂ × ℝ) := pushNeck ∪ puckBall

/-- The cap below height `2` and the wall above it. -/
def pushWall : Set (ℂ × ℝ) := capBelow 2 ∪ cylinder (Ici 2)

/-- The radius profile of the neck and the puck. -/
def bodyProfile (z : ℝ) : ℝ := capProfile (-3 - z)

/-- It is smooth. -/
theorem contDiff_bodyProfile : ContDiff ℝ ∞ bodyProfile :=
  Canon.Alexander.contDiff_capProfile.comp (contDiff_const.sub contDiff_id)

/-- It is one from `-3` up. -/
theorem bodyProfile_eq_one {z : ℝ} (h : -3 ≤ z) : bodyProfile z = 1 :=
  Canon.Alexander.capProfile_of_nonpos (by linarith)

/-- It is not negative from `-4` up. -/
theorem bodyProfile_nonneg {z : ℝ} (h : -4 ≤ z) : 0 ≤ bodyProfile z := by
  rw [bodyProfile, Canon.Alexander.capProfile_eq_mul]
  exact mul_nonneg (by linarith) (Canon.Alexander.capFactor_pos _).le

/-- The neck and the puck are within the profile. -/
theorem of_mem_pushBody {p : ℂ × ℝ} (hp : p ∈ pushBody) :
    -4 ≤ p.2 ∧ p.2 ≤ 5 / 2 ∧ ‖p.1‖ ^ 2 ≤ bodyProfile p.2 := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨by linarith [h2.1], h2.2, ?_⟩
    rw [bodyProfile_eq_one (by linarith [h2.1]), sq_le_one_iff₀ (norm_nonneg _)]
    exact mem_closedBall_zero_iff.1 h1
  · exact ⟨h1.1, by linarith [h1.2], h2.trans
      (mul_le_of_le_one_right (bodyProfile_nonneg h1.1) (Canon.Alexander.capProfile_le_one _))⟩

/-- The profile sweeps out the neck and the puck. -/
theorem mem_pushBody {p : ℂ × ℝ} (h1 : -4 ≤ p.2) (h2 : p.2 ≤ 5 / 2)
    (h3 : ‖p.1‖ ^ 2 ≤ bodyProfile p.2) : p ∈ pushBody := by
  rcases le_or_gt (-2) p.2 with h | h
  · refine Or.inl ⟨mem_closedBall_zero_iff.2 ?_, h, h2⟩
    rw [← sq_le_one_iff₀ (norm_nonneg _)]
    exact h3.trans (Canon.Alexander.capProfile_le_one _)
  · refine Or.inr ⟨⟨h1, by linarith⟩, ?_⟩
    rw [Canon.Alexander.capProfile_of_nonpos (show p.2 + 2 ≤ 0 by linarith), mul_one]
    exact h3

/-- The neck and the puck are compact. -/
theorem isCompact_pushBody : IsCompact pushBody := by
  refine ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).union ?_
  refine ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (-4 : ℝ)) (b := -1))
    ).of_isClosed_subset ((isClosed_Icc.preimage continuous_snd).inter
      (isClosed_le (continuous_fst.norm.pow 2) ?_)) fun p hp => ⟨?_, hp.1⟩
  · exact (Canon.Alexander.contDiff_capProfile.continuous.comp
      (continuous_const.sub continuous_snd)).mul
      (Canon.Alexander.contDiff_capProfile.continuous.comp (continuous_snd.add continuous_const))
  · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _)]
    exact (of_mem_pushBody (Or.inr hp)).2.2.trans (Canon.Alexander.capProfile_le_one _)

/-- A neighbourhood of the neck and the puck holds the set within a slightly larger profile. -/
theorem exists_profile_subset {O : Set (ℂ × ℝ)} (hO : IsOpen O) (hBO : pushBody ⊆ O) :
    ∃ δ > 0, δ ≤ 1 / 4 ∧ ∀ p : ℂ × ℝ, -4 - 2 * δ ≤ p.2 → p.2 ≤ 5 / 2 →
      ‖p.1‖ ^ 2 ≤ max (bodyProfile p.2) 0 + 2 * δ → p ∈ O := by
  set g : ℂ × ℝ → ℝ := fun p => max (-4 - p.2) (‖p.1‖ ^ 2 - max (bodyProfile p.2) 0)
  have hg : Continuous g := (continuous_const.sub continuous_snd).max
    ((continuous_fst.norm.pow 2).sub
      ((contDiff_bodyProfile.continuous.comp continuous_snd).max continuous_const))
  set C := (closedBall (0 : ℂ) 2 ×ˢ Icc (-5 : ℝ) (5 / 2)) \ O
  have hC : IsCompact C := ((isCompact_closedBall _ _).prod isCompact_Icc).diff hO
  obtain ⟨ε, hε, hεC⟩ : ∃ ε > 0, ∀ p ∈ C, ε ≤ g p := by
    rcases C.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hC.exists_isMinOn h hg.continuousOn
    refine ⟨g p₀, ?_, fun p hp => hmin hp⟩
    by_contra hle
    obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 hle)
    have h4 : -4 ≤ p₀.2 := by linarith
    exact hp₀.2 (hBO (mem_pushBody h4 hp₀.1.2.2
      (by rw [max_eq_left (bodyProfile_nonneg h4)] at h2; linarith)))
  refine ⟨min (ε / 3) (1 / 4), lt_min (by linarith) (by norm_num), min_le_right _ _,
    fun p h1 h2 h3 => ?_⟩
  by_contra hp
  have hd1 := min_le_left (ε / 3) (1 / 4)
  have hd2 := min_le_right (ε / 3) (1 / 4)
  have hb : max (bodyProfile p.2) 0 ≤ 1 :=
    max_le (Canon.Alexander.capProfile_le_one _) zero_le_one
  have hmem : p ∈ C := ⟨⟨mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg p.1]),
    by linarith, h2⟩, hp⟩
  linarith [hεC p hmem, max_le (show -4 - p.2 ≤ 2 * (ε / 3) by linarith)
    (show ‖p.1‖ ^ 2 - max (bodyProfile p.2) 0 ≤ 2 * (ε / 3) by linarith)]

/-- The stretch inverse to a squeeze: it fixes what lies within `δ / 2` of the profile and throws
what lies beyond `2 δ` out of the region. -/
theorem exists_stretchPath {δ : ℝ} (hδ : 0 < δ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ (Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (c : ℝ → ℂ × ℝ → ℝ) (d : ℝ → ℝ → ℝ),
      IsDiffeoPath Φ ∧ (∀ t p, Φ t p = ((1 + L * c t p) • p.1, p.2 - d t p.2)) ∧
      (∀ t p, 0 ≤ c t p) ∧ (∀ t z, 0 ≤ d t z) ∧
      (∀ t p, ‖p.1‖ ^ 2 ≤ bodyProfile p.2 + δ / 2 → c t p = 0) ∧
      (∀ t z, -4 - δ / 2 ≤ z → d t z = 0) ∧ (∀ p, c 0 p = 0) ∧ (∀ z, d 0 z = 0) ∧
      (∀ p, bodyProfile p.2 + 2 * δ ≤ ‖p.1‖ ^ 2 → c 1 p = 1) ∧
      ∀ z, z ≤ -4 - 2 * δ → d 1 z = 1 := by
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  set c : ℝ → ℂ × ℝ → ℝ := fun t p => σ t * σ ((‖p.1‖ ^ 2 - bodyProfile p.2 - δ / 2) / δ)
  set d : ℝ → ℝ → ℝ := fun t z => σ t * σ ((-4 - δ / 2 - z) / δ)
  have hc0 : ∀ t p, 0 ≤ c t p := fun t p =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hcs : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => c q.1 q.2 :=
    (hσ.comp contDiff_fst).mul (hσ.comp (((((contDiff_norm_sq ℝ).comp contDiff_snd.fst).sub
      (contDiff_bodyProfile.comp contDiff_snd.snd)).sub contDiff_const).div_const _))
  have hds : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => d q.1 q.2.2 :=
    (hσ.comp contDiff_fst).mul
      (hσ.comp ((contDiff_const.sub contDiff_snd.snd).div_const _))
  have hmono : ∀ x, 0 ≤ deriv σ x := fun x => Real.smoothTransition.monotone.deriv_nonneg
  -- the height and the radius increase
  have hzd : ∀ t z, ∃ e ≥ (1 : ℝ), HasDerivAt (fun z => z - d t z) e z := fun t z => by
    set y := (-4 - δ / 2 - z) / δ
    refine ⟨1 - σ t * (deriv σ y * (-1 / δ)), ?_, ?_⟩
    · have : 0 ≤ σ t * (deriv σ y * (1 / δ)) :=
        mul_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg (hmono _) (by positivity))
      have e : -1 / δ = -(1 / δ) := by ring
      rw [e, mul_neg, mul_neg, sub_neg_eq_add]
      linarith
    · have hσy : HasDerivAt σ (deriv σ y) y := (hσ.differentiable (by simp) y).hasDerivAt
      have hy : HasDerivAt (fun w => (-4 - δ / 2 - w) / δ) (-1 / δ) z :=
        ((hasDerivAt_id' z).const_sub (-4 - δ / 2)).div_const δ
      have hdt : HasDerivAt (d t) (σ t * (deriv σ y * (-1 / δ))) z :=
        (HasDerivAt.comp (h := fun w => (-4 - δ / 2 - w) / δ) z hσy hy).const_mul (σ t)
      exact (hasDerivAt_id' z).sub hdt
  have hzm : ∀ t, StrictMono fun z => z - d t z := fun t =>
    strictMono_of_deriv_pos fun z => by
      obtain ⟨e, he, hd⟩ := hzd t z
      rw [hd.deriv]
      linarith
  set f : ℝ → ℂ × ℝ → ℂ × ℝ := fun t p => ((1 + L * c t p) • p.1, p.2 - d t p.2)
  have hcpos : ∀ t p, 0 < 1 + L * c t p := fun t p => by
    linarith [mul_nonneg hL (hc0 t p)]
  have hrad : ∀ t z (x y : ℂ), ‖x‖ < ‖y‖ →
      (1 + L * c t (x, z)) * ‖x‖ < (1 + L * c t (y, z)) * ‖y‖ := fun t z x y h => by
    refine mul_lt_mul' ?_ h (norm_nonneg x) (hcpos t (y, z))
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.smoothTransition.monotone ?_) (Real.smoothTransition.nonneg t)) hL)
    exact div_le_div_of_nonneg_right
      (by linarith [pow_le_pow_left₀ (norm_nonneg x) h.le 2]) hδ.le
  have hbij : ∀ t, Bijective (f t) := fun t => by
    refine ⟨fun p q e => ?_, fun q => ?_⟩
    · obtain ⟨x, z⟩ := p
      obtain ⟨y, z'⟩ := q
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain rfl : z = z' := (hzm t).injective e2
      have hn := congrArg (‖·‖) e1
      simp only [norm_smul, Real.norm_of_nonneg (hcpos t _).le] at hn
      have hxy : ‖x‖ = ‖y‖ := by
        rcases lt_trichotomy ‖x‖ ‖y‖ with h | h | h
        · exact absurd hn (hrad t z x y h).ne
        · exact h
        · exact absurd hn (hrad t z y x h).ne'
      have hc : c t (x, z) = c t (y, z) := by simp only [c, hxy]
      simp only [hc] at e1
      rw [smul_right_injective ℂ (hcpos t _).ne' e1]
    · obtain ⟨y, w⟩ := q
      obtain ⟨z, hz⟩ : ∃ z, z - d t z = w := by
        have hd1 : ∀ z, d t z ∈ Icc (0 : ℝ) 1 := fun z =>
          ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
            mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
              (Real.smoothTransition.le_one _)⟩
        obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show w - 1 ≤ w + 1 by linarith)
          (Continuous.continuousOn (f := fun z => z - d t z) (continuous_id.sub
            (continuous_const.mul (hσ.continuous.comp
              ((continuous_const.sub continuous_id).div_const _)))))
          (show w ∈ Icc (w - 1 - d t (w - 1)) (w + 1 - d t (w + 1)) from
            ⟨by linarith [(hd1 (w - 1)).1], by linarith [(hd1 (w + 1)).2]⟩)
        exact ⟨z, hz⟩
      have hcont : Continuous fun s : ℝ => s * (1 + L * c t (s • y, z)) :=
        continuous_id.mul (continuous_const.add (continuous_const.mul (hcs.continuous.comp
          (continuous_const.prodMk
            ((continuous_id.smul continuous_const).prodMk continuous_const)))))
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) hcont.continuousOn
        (show (1 : ℝ) ∈ Icc ((0 : ℝ) * (1 + L * c t ((0 : ℝ) • y, z)))
          (1 * (1 + L * c t ((1 : ℝ) • y, z))) by
            rw [zero_mul, one_mul]
            exact ⟨zero_le_one, by linarith [mul_nonneg hL (hc0 t ((1 : ℝ) • y, z))]⟩)
      refine ⟨(s • y, z), Prod.ext ?_ hz⟩
      show (1 + L * c t (s • y, z)) • s • y = y
      rw [smul_smul, mul_comm, show s * (1 + L * c t (s • y, z)) = 1 from hs, one_smul]
  have hd : ∀ t p, Injective (fderiv ℝ (f t) p) := fun t p => by
    obtain ⟨x, z⟩ := p
    obtain ⟨e, he, hdz⟩ := hzd t z
    set Y := (‖x‖ ^ 2 - bodyProfile z - δ / 2) / δ
    have hsnd : HasFDerivAt (Prod.snd : ℂ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℂ ℝ) (x, z) :=
      hasFDerivAt_snd
    have hσY : HasDerivAt σ (deriv σ Y) Y := (hσ.differentiable (by simp) Y).hasDerivAt
    have hbp : HasDerivAt bodyProfile (deriv bodyProfile z) (Prod.snd (x, z)) :=
      (contDiff_bodyProfile.differentiable (by simp) z).hasDerivAt
    have hY : HasFDerivAt (fun q : ℂ × ℝ => (‖q.1‖ ^ 2 - bodyProfile q.2 - δ / 2) / δ)
        (δ⁻¹ • (((2 : ℕ) • innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) -
          deriv bodyProfile z • ContinuousLinearMap.snd ℝ ℂ ℝ)) (x, z) := by
      refine (((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.comp (x, z) hasFDerivAt_fst).sub
        (hbp.comp_hasFDerivAt (x, z) hsnd)).sub_const (δ / 2)).const_mul δ⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun q => ?_)
      exact div_eq_inv_mul _ _
    have hc : HasFDerivAt (c t) (σ t • deriv σ Y • (δ⁻¹ •
        (((2 : ℕ) • innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) -
          deriv bodyProfile z • ContinuousLinearMap.snd ℝ ℂ ℝ))) (x, z) :=
      (HasDerivAt.comp_hasFDerivAt (f := fun q : ℂ × ℝ =>
        (‖q.1‖ ^ 2 - bodyProfile q.2 - δ / 2) / δ) (x, z) hσY hY).const_mul (σ t)
    have hf : HasFDerivAt (f t) (((1 + L * c t (x, z)) • ContinuousLinearMap.fst ℝ ℂ ℝ +
        (L • (σ t • deriv σ Y • (δ⁻¹ • (((2 : ℕ) • innerSL ℝ x).comp
          (ContinuousLinearMap.fst ℝ ℂ ℝ) -
            deriv bodyProfile z • ContinuousLinearMap.snd ℝ ℂ ℝ)))).smulRight x).prod
        (e • ContinuousLinearMap.snd ℝ ℂ ℝ)) (x, z) :=
      (((hc.const_mul L).const_add 1).smul hasFDerivAt_fst).prodMk
        ((show HasDerivAt (fun z => z - d t z) e (Prod.snd (x, z)) from hdz).comp_hasFDerivAt
          (x, z) hsnd)
    rw [hf.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := Prod.mk_eq_zero.1 hv
    have hv2' : v.2 = 0 := by
      have h : e * v.2 = 0 := hv2
      exact (mul_eq_zero.1 h).resolve_left (by linarith)
    set k := L * (σ t * (deriv σ Y * δ⁻¹)) * 2
    have hk : 0 ≤ k := mul_nonneg (mul_nonneg hL (mul_nonneg (Real.smoothTransition.nonneg _)
      (mul_nonneg (hmono _) (inv_nonneg.2 hδ.le)))) zero_le_two
    have hv1' : (1 + L * c t (x, z)) • v.1 + (k * ⟪x, v.1⟫) • x = 0 := by
      refine Eq.trans ?_ hv1
      show _ = (1 + L * c t (x, z)) • v.1 + (L * (σ t * (deriv σ Y * (δ⁻¹ *
        ((2 : ℕ) • (⟪x, v.1⟫ : ℝ) - deriv bodyProfile z * v.2))))) • x
      rw [hv2', mul_zero, sub_zero, nsmul_eq_mul, Nat.cast_ofNat]
      congr 2
      simp only [k]
      ring
    have hin := congrArg (fun w => (⟪x, w⟫ : ℝ)) hv1'
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at hin
    have h0 : (⟪x, v.1⟫ : ℝ) = 0 := by
      have h : (1 + L * c t (x, z) + k * ‖x‖ ^ 2) * ⟪x, v.1⟫ = 0 := by linarith
      exact (mul_eq_zero.1 h).resolve_left
        (add_pos_of_pos_of_nonneg (hcpos t _) (mul_nonneg hk (sq_nonneg _))).ne'
    rw [h0, mul_zero, zero_smul, add_zero, smul_eq_zero, or_iff_right (hcpos t _).ne'] at hv1'
    exact Prod.ext hv1' hv2'
  obtain ⟨Φ, hΦ, hΦf⟩ := exists_isDiffeoPath (f := f)
    (((contDiff_const.add (contDiff_const.mul hcs)).smul contDiff_snd.fst).prodMk
      (contDiff_snd.snd.sub hds)) hbij hd
  refine ⟨Φ, c, d, hΦ, hΦf, hc0, fun t z => mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _), fun t p h => ?_, fun t z h => ?_, fun p => ?_, fun z => ?_,
    fun p h => ?_, fun z h => ?_⟩
  · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
  · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
  · simp [c, σ]
  · simp [d, σ]
  · simp only [c, σ, Real.smoothTransition.one, one_mul]
    exact Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  · simp only [d, σ, Real.smoothTransition.one, one_mul]
    exact Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))

/-- The wall and the cap are within the profile. -/
theorem of_mem_pushWall {p : ℂ × ℝ} (hp : p ∈ pushWall) :
    -3 ≤ p.2 ∧ ‖p.1‖ ^ 2 ≤ bodyProfile p.2 := by
  rcases hp with hp | hp
  · obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hp
    refine ⟨by linarith [h1.1], ?_⟩
    rwa [bodyProfile_eq_one (by linarith [h1.1]), sq_le_one_iff₀ (norm_nonneg _)]
  · have h : (2 : ℝ) ≤ p.2 := hp.2
    refine ⟨by linarith, ?_⟩
    rw [bodyProfile_eq_one (by linarith), hp.1]
    norm_num

/-- **Squeezing the region.** A path of diffeomorphisms, fixed near the neck and the puck and on
the wall, keeps the region inside itself and ends by taking it into a given neighbourhood of the
neck and the puck. -/
theorem exists_regionSqueeze {O : Set (ℂ × ℝ)} (hO : IsOpen O) (hBO : pushBody ⊆ O) :
    ∃ S : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath S ∧
      (∃ U, IsOpen U ∧ pushBody ⊆ U ∧ ∀ t, ∀ p ∈ U, S t p = p) ∧
      (∀ t, ∀ p ∈ pushWall, S t p = p) ∧ (∀ t, MapsTo (S t) pushRegion pushRegion) ∧
      (∀ p, S 0 p = p) ∧ MapsTo (S 1) pushRegion O := by
  obtain ⟨δ, hδ, hδ4, hδO⟩ := exists_profile_subset hO hBO
  obtain ⟨Φ, c, d, hΦ, hΦf, hc, hd, hc0, hd0, hc00, hd00, hc1, hd1⟩ :=
    exists_stretchPath hδ (L := 2 / δ) (by positivity)
  have hfix : ∀ t p, -4 - δ / 2 ≤ p.2 → ‖p.1‖ ^ 2 ≤ bodyProfile p.2 + δ / 2 →
      (Φ t).symm p = p := fun t p h1 h2 => by
    conv_lhs => rw [show p = Φ t p by rw [hΦf, hc0 t p h2, hd0 t p.2 h1]; simp]
    exact (Φ t).symm_apply_apply p
  set U : Set (ℂ × ℝ) := {p | -4 - δ / 2 < p.2 ∧ ‖p.1‖ ^ 2 < bodyProfile p.2 + δ / 2}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_fst.norm.pow 2)
      ((contDiff_bodyProfile.continuous.comp continuous_snd).add continuous_const))
  refine ⟨fun t => (Φ t).symm, hΦ.symm, ⟨U, hU, fun p hp => ?_, fun t p hp =>
    hfix t p hp.1.le hp.2.le⟩, fun t p hp => ?_, fun t p hp => ?_, fun p => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, -, h3⟩ := of_mem_pushBody hp
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := of_mem_pushWall hp
    exact hfix t p (by linarith) (by linarith)
  · obtain ⟨q, rfl⟩ : ∃ q, Φ t q = p := ⟨_, (Φ t).apply_symm_apply p⟩
    show (Φ t).symm (Φ t q) ∈ pushRegion
    rw [(Φ t).symm_apply_apply]
    rw [hΦf, pushRegion, mem_prod, mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg (by nlinarith [mul_nonneg (div_nonneg zero_le_two hδ.le) (hc t q)]),
      mem_Ioo] at hp
    refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ hp.1), by linarith [hp.2.1, hd t q.2], ?_⟩
    · nlinarith [mul_nonneg (mul_nonneg (div_nonneg zero_le_two hδ.le) (hc t q)) (norm_nonneg q.1)]
    · rcases le_or_gt (-4 - δ / 2) q.2 with h | h
      · linarith [hp.2.2, hd0 t q.2 h]
      · linarith
  · conv_lhs => rw [show p = Φ 0 p by rw [hΦf, hc00, hd00]; simp]
    exact (Φ 0).symm_apply_apply p
  · obtain ⟨q, rfl⟩ : ∃ q, Φ 1 q = p := ⟨_, (Φ 1).apply_symm_apply p⟩
    show (Φ 1).symm (Φ 1 q) ∈ O
    rw [(Φ 1).symm_apply_apply]
    rw [hΦf, pushRegion, mem_prod, mem_ball_zero_iff, norm_smul, mem_Ioo] at hp
    have hz : -4 - 2 * δ < q.2 := by
      by_contra h
      rw [hd1 q.2 (not_lt.1 h)] at hp
      linarith [hp.2.1, not_lt.1 h]
    have hz' : q.2 ≤ 5 / 2 := by
      rcases le_or_gt (-4 - δ / 2) q.2 with h | h
      · linarith [hp.2.2, hd0 1 q.2 h]
      · linarith
    refine hδO q hz.le hz' (not_lt.1 fun h => ?_)
    have h1 : bodyProfile q.2 + 2 * δ ≤ ‖q.1‖ ^ 2 := by
      linarith [le_max_left (bodyProfile q.2) 0]
    rw [hc1 q h1, mul_one, Real.norm_of_nonneg (by positivity)] at hp
    have h2 : 2 * δ ≤ ‖q.1‖ ^ 2 := by linarith [le_max_right (bodyProfile q.2) 0]
    have h3 : (2 / δ * ‖q.1‖) ^ 2 < (3 / 2) ^ 2 := by
      refine pow_lt_pow_left₀ (lt_of_le_of_lt ?_ hp.1) (by positivity) two_ne_zero
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h4 : 8 / δ ≤ (2 / δ * ‖q.1‖) ^ 2 := by
      have : (2 / δ) ^ 2 * (2 * δ) = 8 / δ := by field_simp; ring
      rw [mul_pow, ← this]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have : 8 ≤ 8 / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    linarith

end HandleCalculus.Gamma4

end
