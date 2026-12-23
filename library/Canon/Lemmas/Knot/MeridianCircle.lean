/-
A small circle around a closed curve links it once, with the sign of the frame.
-/
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Knot.LinkingJump
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Small circles around a closed curve

Let `K` be a closed curve of period `2π` in `ℝ³`, injective modulo the period, and let
`T = K'(t₀)` be nonzero.

* `Knot.exists_pos_forall_add_smul_eq`: a short multiple of a vector of a compact set `C` that
  contains no multiple of `T` other than `0`, added to `K t₀`, lies on the curve only if it is
  zero.
* `Knot.exists_pos_linkingIntegral_circle`: the small circle in the plane of two orthonormal
  vectors `a`, `b` with `(T, a, b)` a positive frame and `a`, `b` normal to `T` has linking number
  `1` with `K`.
-/

open Set Filter
open scoped Topology RealInnerProductSpace

noncomputable section

namespace Knot

variable {K : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}

/-- Near its point `K t₀` a closed curve stays away from every cone that contains no multiple of
its velocity. -/
theorem exists_pos_forall_add_smul_eq (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi))
    (hinj : ∀ s t, K s = K t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) (hT : deriv K t₀ ≠ 0)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    (hCT : ∀ c ∈ C, ∀ r : ℝ, c = r • deriv K t₀ → c = 0)
    (hC0 : ∀ c ∈ C, c ≠ 0 → ⟪c, deriv K t₀⟫ = 0 ∨ 0 ∉ C) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ t, ∀ c ∈ C,
      K t = K t₀ + ε • c → c = 0 ∧ ∃ k : ℤ, t - t₀ = k * (2 * Real.pi) := by
  set T := deriv K t₀ with hTdef
  have hT0 : 0 < ‖T‖ := norm_pos_iff.2 hT
  have hd : HasDerivAt K T t₀ := (hK.differentiable one_ne_zero t₀).hasDerivAt
  -- a radius on which the chord from `K t₀` avoids the cone
  obtain ⟨δ, hδ, hloc⟩ : ∃ δ > 0, ∀ h : ℝ, |h| < δ → h ≠ 0 → ∀ ε : ℝ, 0 < ε → ∀ c ∈ C,
      K (t₀ + h) ≠ K t₀ + ε • c := by
    rcases C.eq_empty_or_nonempty with hCe | hCne
    · exact ⟨1, one_pos, fun h _ _ ε _ c hc => by simp [hCe] at hc⟩
    obtain ⟨B, hB⟩ := hC.isBounded.exists_norm_le
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ C
    · -- the cone lies in the normal plane of `T`
      have hperp : ∀ c ∈ C, ⟪c, T⟫ = 0 := fun c hc => by
        rcases eq_or_ne c 0 with rfl | hne
        · simp
        · exact (hC0 c hc hne).resolve_right (not_not.2 h0)
      obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1
        (hd.isLittleO.def (half_pos hT0))
      refine ⟨δ, hδ, fun h hh hne ε hε c hc heq => ?_⟩
      have hb := hsmall (show dist (t₀ + h) t₀ < δ by simpa [Real.dist_eq] using hh)
      rw [add_sub_cancel_left, heq, add_sub_cancel_left] at hb
      have hi : ⟪ε • c - h • T, T⟫ = -(h * ‖T‖ ^ 2) := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hperp c hc,
          real_inner_self_eq_norm_sq]
        ring
      have h1 := abs_real_inner_le_norm (ε • c - h • T) T
      rw [hi, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖T‖)] at h1
      rw [Real.norm_eq_abs] at hb
      have h2 : |h| * ‖T‖ ^ 2 ≤ ‖T‖ / 2 * |h| * ‖T‖ :=
        h1.trans (mul_le_mul_of_nonneg_right hb hT0.le)
      have h3 : 0 < |h| := abs_pos.2 hne
      nlinarith [mul_pos h3 (mul_pos hT0 hT0)]
    · -- the cone has positive distance from the line of `T`
      have hL : IsClosed ((ℝ ∙ T : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) := Submodule.closed_of_finiteDimensional _
      obtain ⟨ρ, hρ, hsep⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ c ∈ C, ∀ r : ℝ, ρ ≤ ‖c - r • T‖ := by
        obtain ⟨ρ, hρ, h⟩ := Metric.exists_pos_forall_lt_edist hC hL
          (Set.disjoint_left.2 fun c hc hcL => by
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hcL
            exact h0 (hCT _ hc r rfl ▸ hc))
        refine ⟨(ρ : ℝ), by exact_mod_cast hρ, fun c hc r => ?_⟩
        have h1 := (h c hc (r • T) (Submodule.mem_span_singleton.2 ⟨r, rfl⟩)).le
        rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h1
      set η : ℝ := min (‖T‖ / 2) (ρ * ‖T‖ / (4 * (|B| + 1))) with hη
      have hη0 : 0 < η := lt_min (half_pos hT0) (by positivity)
      obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1 (hd.isLittleO.def hη0)
      refine ⟨δ, hδ, fun h hh hne ε hε c hc heq => ?_⟩
      have hb := hsmall (show dist (t₀ + h) t₀ < δ by simpa [Real.dist_eq] using hh)
      rw [add_sub_cancel_left, heq, add_sub_cancel_left, Real.norm_eq_abs] at hb
      have h3 : 0 < |h| := abs_pos.2 hne
      have hlow : ε * ρ ≤ η * |h| := by
        refine le_trans ?_ hb
        have e : ε • c - h • T = ε • (c - (h / ε) • T) := by
          rw [smul_sub, smul_smul, mul_div_cancel₀ _ hε.ne']
        rw [e, norm_smul, Real.norm_of_nonneg hε.le]
        exact mul_le_mul_of_nonneg_left (hsep c hc _) hε.le
      have hup : |h| * ‖T‖ ≤ ε * (|B| + 1) + η * |h| := by
        calc |h| * ‖T‖ = ‖h • T‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = ‖ε • c - (ε • c - h • T)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖ε • c‖ + ‖ε • c - h • T‖ := norm_sub_le _ _
          _ ≤ _ := by
            refine add_le_add ?_ hb
            rw [norm_smul, Real.norm_of_nonneg hε.le]
            exact mul_le_mul_of_nonneg_left
              ((hB c hc).trans ((le_abs_self B).trans (by linarith))) hε.le
      have hη1 : η * |h| ≤ ‖T‖ / 2 * |h| := mul_le_mul_of_nonneg_right (min_le_left _ _) h3.le
      have hη2 : η * (4 * (|B| + 1)) ≤ ρ * ‖T‖ := by
        have := min_le_right (‖T‖ / 2) (ρ * ‖T‖ / (4 * (|B| + 1)))
        rw [le_div_iff₀ (by positivity)] at this
        exact this
      have h4 : |h| * ‖T‖ ≤ 2 * (ε * (|B| + 1)) := by nlinarith
      have hB1 : 0 < |B| + 1 := by positivity
      have h5 : η * |h| * (4 * (|B| + 1)) ≤ ρ * (2 * (ε * (|B| + 1))) := by
        calc η * |h| * (4 * (|B| + 1)) = η * (4 * (|B| + 1)) * |h| := by ring
          _ ≤ ρ * ‖T‖ * |h| := mul_le_mul_of_nonneg_right hη2 h3.le
          _ = ρ * (|h| * ‖T‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 hρ.le
      nlinarith [mul_pos (mul_pos hε hρ) hB1]
  -- away from `t₀` the curve keeps a positive distance from `K t₀`
  obtain ⟨m, hm, hfar⟩ : ∃ m > 0, ∀ h ∈ Icc (-Real.pi) Real.pi, δ ≤ |h| →
      m ≤ ‖K (t₀ + h) - K t₀‖ := by
    have hc : IsCompact {h ∈ Icc (-Real.pi) Real.pi | δ ≤ |h|} :=
      isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
    rcases Set.eq_empty_or_nonempty {h ∈ Icc (-Real.pi) Real.pi | δ ≤ |h|} with he | hne
    · exact ⟨1, one_pos, fun h hh hhδ => ((Set.eq_empty_iff_forall_notMem.1 he) h ⟨hh, hhδ⟩).elim⟩
    · have hcont : Continuous fun h => ‖K (t₀ + h) - K t₀‖ :=
        ((hK.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).norm
      obtain ⟨h₀, hh₀, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
      refine ⟨‖K (t₀ + h₀) - K t₀‖, norm_pos_iff.2 (sub_ne_zero.2 fun heq => ?_),
        fun h hh hhδ => hmin ⟨hh, hhδ⟩⟩
      obtain ⟨k, hk⟩ := hinj _ _ heq
      rw [add_sub_cancel_left] at hk
      have hk1 : |(k : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hk]
        exact abs_le.2 hh₀.1
      have hk0 : k = 0 := by
        by_contra hne'
        have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne'
        nlinarith [Real.pi_pos]
      rw [hk0, Int.cast_zero, zero_mul] at hk
      have hge := hh₀.2
      rw [hk, abs_zero] at hge
      linarith
  obtain ⟨B, hB⟩ := hC.isBounded.exists_norm_le
  refine ⟨m / (|B| + 1), by positivity, fun ε hε hεlt t c hc heq => ?_⟩
  -- reduce `t` to the period interval around `t₀`
  obtain ⟨t', ht', hKt'⟩ := hp.exists_mem_Ico Real.two_pi_pos t (t₀ - Real.pi)
  obtain ⟨k, hk⟩ := hinj t t' hKt'
  rw [hKt', ← add_sub_cancel t₀ t'] at heq
  have hmem : t' - t₀ ∈ Icc (-Real.pi) Real.pi :=
    ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  rcases lt_or_ge |t' - t₀| δ with hnear | haway
  · by_cases hzero : t' - t₀ = 0
    · rw [hzero, add_zero, left_eq_add, smul_eq_zero] at heq
      exact ⟨heq.resolve_left hε.ne', k, by linarith⟩
    · exact absurd heq (hloc _ hnear hzero ε hε c hc)
  · have h1 := hfar _ hmem haway
    rw [heq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le] at h1
    have h2 : ε * ‖c‖ ≤ ε * (|B| + 1) :=
      mul_le_mul_of_nonneg_left ((hB c hc).trans ((le_abs_self B).trans (by linarith))) hε.le
    rw [lt_div_iff₀ (by positivity)] at hεlt
    linarith

/-- **A small circle around a closed curve links it once.**  For orthonormal `a`, `b` normal to
the velocity of `K` at `t₀` that form a positive frame after it, the circle
`θ ↦ K t₀ + ε (cos θ a + sin θ b)` has Gauss linking integral `4π` with `K`, for small `ε`. -/
theorem exists_pos_linkingIntegral_circle (hK : ContDiff ℝ 2 K)
    (hp : Function.Periodic K (2 * Real.pi))
    (hinj : ∀ s t, K s = K t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {a b : EuclideanSpace ℝ (Fin 3)} (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1) (hab : ⟪a, b⟫ = 0)
    (haT : ⟪a, deriv K t₀⟫ = 0) (hbT : ⟪b, deriv K t₀⟫ = 0)
    (hpos : 0 < tripleProduct (deriv K t₀) a b) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      linkingIntegral K (fun θ => K t₀ + ε • (Real.cos θ • a + Real.sin θ • b)) = 4 * Real.pi := by
  set T := deriv K t₀ with hTdef
  have hT : T ≠ 0 := fun h => by
    rw [h] at hpos
    simp [tripleProduct, Matrix.det_fin_three] at hpos
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab]
  -- the family of circles `w + e^{iθ}` in the plane of `a`, `b`
  let d : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun w θ => Real.cos θ • a + (Real.sin θ + w) • b
  have hdb : ∀ w θ, ⟪b, d w θ⟫ = Real.sin θ + w := fun w θ => by
    simp [d, inner_add_right, inner_smul_right, hba, hb, -inner_self_eq_norm_sq_to_K]
  have hda : ∀ w θ, ⟪a, d w θ⟫ = Real.cos θ := fun w θ => by
    simp [d, inner_add_right, inner_smul_right, ha, hab, -inner_self_eq_norm_sq_to_K]
  have hdcont : Continuous fun q : ℝ × ℝ => d q.1 q.2 := by fun_prop
  let C := (fun q : ℝ × ℝ => d q.1 q.2) '' (Icc 0 2 ×ˢ Icc 0 (2 * Real.pi))
  have hdmem : ∀ w ∈ Icc (0 : ℝ) 2, ∀ θ, d w θ ∈ C := fun w hw θ => by
    have hper : Function.Periodic (d w) (2 * Real.pi) := fun θ => by simp [d]
    obtain ⟨θ', hθ', he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
    exact ⟨(w, θ'), ⟨hw, hθ'.1, hθ'.2.le⟩, he.symm⟩
  have hperpC : ∀ c ∈ C, ⟪c, T⟫ = 0 := by
    rintro c ⟨⟨w, θ⟩, -, rfl⟩
    simp [d, inner_add_left, real_inner_smul_left, haT, hbT]
  have hC : IsCompact C := (isCompact_Icc.prod isCompact_Icc).image hdcont
  obtain ⟨ε₀, hε₀, havoid⟩ := exists_pos_forall_add_smul_eq (C := C) (t₀ := t₀)
    (hK.of_le (by norm_num)) hp hinj hT hC
    (fun c hc r hr => by
      have h := hperpC c hc
      rw [hr, real_inner_smul_left] at h
      rcases mul_eq_zero.1 h with h | h
      · rw [hr, h, zero_smul]
      · exact absurd (inner_self_eq_zero.1 h) hT)
    (fun c hc _ => Or.inl (hperpC c hc))
  refine ⟨ε₀, hε₀, fun ε hε hεlt => ?_⟩
  have h₁ : ContDiff ℝ 2 (fun q : ℝ × ℝ => K q.2) := hK.comp contDiff_snd
  -- the point does not link
  have hzero : linkingIntegral K (fun _ => K t₀ + ε • ((2 : ℝ) • b)) = 0 :=
    linkingIntegral_const_right _ _
  -- shrink the circle about the point `K t₀ + 2 ε b`
  let h₂f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun r θ =>
    K t₀ + ε • ((r * Real.cos θ) • a + (r * Real.sin θ + 2) • b)
  have hshrink : linkingIntegral K (fun θ => K t₀ + ε • d 2 θ) =
      linkingIntegral K (h₂f 0) := by
    have hh₂ : ContDiff ℝ 2 (fun q : ℝ × ℝ => h₂f q.1 q.2) := by fun_prop
    have h := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ => K) (g₂ := h₂f) h₁ hh₂
      (fun _ => hp) (fun r θ => by simp [h₂f]) (u := 1) (u' := 0) (fun r hr s θ heq => by
        rw [uIcc_of_ge zero_le_one] at hr
        -- the point lies in the cone: it is `d w θ'` for suitable parameters
        have hc : ⟪b, (r * Real.cos θ) • a + (r * Real.sin θ + 2) • b⟫ = r * Real.sin θ + 2 := by
          simp [inner_add_right, inner_smul_right, hba, hb, -inner_self_eq_norm_sq_to_K]
        have hmem : (r * Real.cos θ) • a + (r * Real.sin θ + 2) • b ∈ C := by
          set x := r * Real.cos θ with hx
          have hx1 : |x| ≤ 1 := by
            rw [hx, abs_mul, abs_of_nonneg hr.1]
            exact mul_le_one₀ hr.2 (abs_nonneg _) (Real.abs_cos_le_one θ)
          obtain ⟨hxl, hxu⟩ := abs_le.1 hx1
          set w := r * Real.sin θ + 2 - Real.sqrt (1 - x ^ 2) with hw
          have hsq : 1 - x ^ 2 = r ^ 2 * Real.sin θ ^ 2 + (1 - r ^ 2) := by
            rw [hx]; nlinarith [Real.sin_sq_add_cos_sq θ]
          have hs1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by
            rw [Real.sqrt_le_one]; nlinarith
          have hs2 : r * Real.sin θ ≤ Real.sqrt (1 - x ^ 2) := by
            refine Real.le_sqrt_of_sq_le ?_
            rw [hsq]; nlinarith [hr.1, hr.2]
          have hsin : -1 ≤ r * Real.sin θ := by nlinarith [Real.neg_one_le_sin θ, hr.1, hr.2]
          have he : (r * Real.cos θ) • a + (r * Real.sin θ + 2) • b = d w (Real.arccos x) := by
            simp [d, w, Real.cos_arccos hxl hxu, Real.sin_arccos, x]
          rw [he]
          exact hdmem w ⟨by linarith, by linarith⟩ _
        have h0 := (havoid ε hε hεlt s _ hmem heq).1
        rw [h0, inner_zero_right] at hc
        nlinarith [Real.neg_one_le_sin θ, hr.1, hr.2])
    have e : h₂f 1 = fun θ => K t₀ + ε • d 2 θ := by
      funext θ
      simp [h₂f, d]
    rw [← e]
    exact h
  have hconst : h₂f 0 = fun _ => K t₀ + ε • ((2 : ℝ) • b) := by
    funext θ
    simp [h₂f]
  -- the crossing
  let g₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u θ => K t₀ + ε • d (1 - u) θ
  have hg₂ : ContDiff ℝ 2 (fun q : ℝ × ℝ => g₂ q.1 q.2) := by fun_prop
  have hθ₀ : d 1 (3 * Real.pi / 2) = 0 := by
    have e : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    simp [d, e, Real.sin_add_pi, Real.cos_add_pi]
  have hd1 : HasDerivAt (g₂ 0) (ε • a) (3 * Real.pi / 2) := by
    have e : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    have h := ((((Real.hasDerivAt_cos (3 * Real.pi / 2)).smul_const a).add
      (((Real.hasDerivAt_sin (3 * Real.pi / 2)).add_const (1 : ℝ)).smul_const b)).const_smul
        ε).const_add (K t₀)
    simpa [g₂, d, e, Real.sin_add_pi, Real.cos_add_pi] using h
  have hd2 : HasDerivAt (fun v => g₂ v (3 * Real.pi / 2)) (-(ε • b)) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_sub 1).const_add
      (Real.sin (3 * Real.pi / 2))).smul_const b).const_add (Real.cos (3 * Real.pi / 2) • a)
    simpa [g₂, d, smul_neg] using (h.const_smul ε).const_add (K t₀)
  have htriple : 0 < tripleProduct (deriv K t₀) (ε • a) (ε • b) := by
    have e : tripleProduct (deriv K t₀) (ε • a) (ε • b) = ε ^ 2 * tripleProduct T a b := by
      simp [tripleProduct, Matrix.det_fin_three, T]
      ring
    rw [e]
    positivity
  have hjump := linkingIntegral_sub_eq_of_crossing (g₁ := fun _ => K) (g₂ := g₂)
    (a := -1) (b := 1) (s₀ := t₀) (t₀ := 3 * Real.pi / 2) (by norm_num) one_pos h₁ hg₂
    (fun _ => hp) (fun u θ => by simp [g₂, d]) (by simp [g₂, hθ₀])
    (fun u hu s θ heq => by
      obtain ⟨h0, hk⟩ := havoid ε hε hεlt s _
        (hdmem _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ θ) heq
      have hc0 : Real.cos θ = 0 := by rw [← hda (1 - u) θ, h0, inner_zero_right]
      have hs0 : Real.sin θ + (1 - u) = 0 := by rw [← hdb (1 - u) θ, h0, inner_zero_right]
      have hs1 : Real.sin θ = -1 := by
        have h1 : Real.sin θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
        rcases sq_eq_one_iff.1 h1 with h | h
        · linarith [hu.2]
        · exact h
      obtain ⟨k, hk'⟩ := hk
      obtain ⟨j, hj⟩ := Real.sin_eq_neg_one_iff.1 hs1
      exact ⟨by linarith, ⟨k, by linarith⟩, j - 1, by push_cast; linarith⟩)
    (by rw [hd1.deriv, hd2.deriv, deriv_const, zero_sub, neg_neg]; exact htriple.ne')
  rw [hd1.deriv, hd2.deriv, deriv_const, zero_sub, neg_neg, Real.sign_of_pos htriple, mul_one]
    at hjump
  have e1 : g₂ 1 = fun θ => K t₀ + ε • (Real.cos θ • a + Real.sin θ • b) := by
    funext θ
    simp [g₂, d]
  have e2 : g₂ (-1) = fun θ => K t₀ + ε • d 2 θ := by
    funext θ
    simp only [g₂]
    norm_num
  rw [e1, e2, hshrink, hconst, hzero, sub_zero] at hjump
  exact hjump

end Knot
