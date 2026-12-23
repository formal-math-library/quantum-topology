/-
The transfer linking number of two loops of a surface through nudges off it.
-/
import Canon.Lemmas.GordonLitherland.Increments
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Knot.GordonLitherland.Transfer
import Canon.Lemmas.Knot.LinkingJump

/-!
# Nudging loops off a surface

Let `x`, `x'` be loops of a surface `F` and `N'` a periodic normal field along `x'`, possibly with
zeros, which has none at the times at which `x'` meets `x`.  The sum of the solid angles of `x` at
the points `x' ± r ν` is an even, continuous function of `r`, so the transfer linking number
`lk (x, τ x')` is `lk (x, x' + ε N') + lk (x, x' - ε N')`.  If `x` carries such a field `N` with
the same values at the common points, the second term is `lk (x', x + ε N)` by translating both.

## Main results

* `Knot.GordonLitherland.eventually_curveLinkingNumber_push`: a small push of a disjoint curve.
* `Knot.GordonLitherland.eventually_transfer_eq_add_nudge`.
* `Knot.GordonLitherland.eventually_transfer_eq_nudge_add_nudge`.
-/

open Set Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace AddCircle

variable {p : ℝ}

/-- Run twice, a periodic circle-valued function increases twice as much. -/
theorem liftIncrease_comp_two_mul {Φ : ℝ → AddCircle p} {T : ℝ} (hT : 0 ≤ T) (hΦ : Continuous Φ)
    (hper : Function.Periodic Φ T) :
    liftIncrease (fun t => Φ (2 * t)) 0 T = 2 * liftIncrease Φ 0 T := by
  obtain ⟨θ, hθ, hlift⟩ := exists_lift_uIcc (a := 0) (b := T + T) hΦ.continuousOn
  have hadd := liftIncrease_add_adjacent hT (by linarith : T ≤ T + T) hΦ.continuousOn
  have hshift := liftIncrease_periodic hΦ hper T 0
  rw [zero_add] at hshift
  rw [liftIncrease_eq (Φ := Φ) (a := 0) (b := T + T) (c := 0) hθ fun t ht => by
    rw [hlift t ht, add_zero]] at hadd
  have hmem : ∀ t ∈ uIcc 0 T, 2 * t ∈ uIcc 0 (T + T) := fun t ht => by
    rw [uIcc_of_le hT, mem_Icc] at ht
    rw [uIcc_of_le (by linarith), mem_Icc]
    constructor <;> linarith
  rw [liftIncrease_eq (Φ := fun t => Φ (2 * t)) (c := 0) (θ := fun t => θ (2 * t))
    (hθ.comp (by fun_prop) hmem) fun t ht => by rw [hlift _ (hmem t ht), add_zero],
    mul_zero, two_mul T, ← hadd, hshift]
  ring

end AddCircle

namespace Knot.GordonLitherland

variable {F C : Set E3} {x x' y N N' : ℝ → E3}

/-- A continuous periodic condition that holds on a period holds everywhere. -/
theorem exists_mem_Icc_eq (hx : Function.Periodic x (2 * Real.pi))
    (hN : Function.Periodic N (2 * Real.pi)) (t : ℝ) :
    ∃ s ∈ Icc (0 : ℝ) (2 * Real.pi), x s = x t ∧ N s = N t := by
  have h : x.Periodic (2 * Real.pi) ∧ N.Periodic (2 * Real.pi) := ⟨hx, hN⟩
  refine ⟨toIcoMod Real.two_pi_pos 0 t, ?_, ?_, ?_⟩
  · have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  all_goals rw [toIcoMod]
  · exact h.1.sub_zsmul_eq _
  · exact h.2.sub_zsmul_eq _

/-- Curves that do not meet still do not meet after a small push. -/
theorem eventually_forall_ne_add_smul (hy : Continuous y) (hpy : Function.Periodic y (2 * Real.pi))
    (hx : Continuous x) (hpx : Function.Periodic x (2 * Real.pi)) (hN : Continuous N)
    (hpN : Function.Periodic N (2 * Real.pi)) (hne : ∀ s t, y s ≠ x t) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s t, y s ≠ x t + ε • N t := by
  have h := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun ε q => y q.1 ≠ x q.2 + ε • N q.2) fun q _ => by
      have hc : Continuous fun z : ℝ × ℝ × ℝ => y z.2.1 - (x z.2.2 + z.1 • N z.2.2) := by fun_prop
      refine ((hc.continuousAt (x := (0, q))).eventually_ne ?_).mono fun z hz => sub_ne_zero.1 hz
      simpa [sub_eq_zero] using hne q.1 q.2
  filter_upwards [h] with ε hε s t
  obtain ⟨s', hs', hys, -⟩ := exists_mem_Icc_eq hpy hpy s
  obtain ⟨t', ht', hxt, hNt⟩ := exists_mem_Icc_eq hpx hpN t
  rw [← hys, ← hxt, ← hNt]
  exact hε (s', t') ⟨hs', ht'⟩

/-- Pushing a curve a little does not change its linking with a curve that misses it. -/
theorem eventually_curveLinkingNumber_push (hy : ContDiff ℝ ∞ y)
    (hpy : Function.Periodic y (2 * Real.pi)) (hx : ContDiff ℝ ∞ x)
    (hpx : Function.Periodic x (2 * Real.pi)) (hN : ContDiff ℝ ∞ N)
    (hpN : Function.Periodic N (2 * Real.pi)) (hne : ∀ s t, y s ≠ x t) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ s t, y s ≠ x t + ε • N t) ∧
      curveLinkingNumber y (fun t => x t + ε • N t) = curveLinkingNumber y x := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (eventually_forall_ne_add_smul hy.continuous
    hpy hx.continuous hpx hN.continuous hpN hne)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with ε hε
  have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ => y)
    (g₂ := fun v t => x t + v • N t) ((hy.comp contDiff_snd).of_le ENat.LEInfty.out)
    (((hx.comp contDiff_snd).add (contDiff_fst.smul (hN.comp contDiff_snd))).of_le
      ENat.LEInfty.out) (fun _ => hpy) (fun v t => by simp only [hpx t, hpN t])
    (u := ε) (u' := 0) fun v hv s t => h (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
      rw [Real.dist_eq, sub_zero]
      calc |v| ≤ |ε| := by
            rcases mem_uIcc.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases v <;>
              rcases abs_cases ε <;> linarith
        _ < r := hε) s t
  refine ⟨h hε, ?_⟩
  simp only [zero_smul, add_zero] at key
  rw [curveLinkingNumber, curveLinkingNumber, key]

/-- Near each point of a surface with edge there is a strictly differentiable function, zero on
the surface, whose differential vanishes on no nonzero normal vector. -/
theorem exists_strictFDeriv_ne_zero_of_normal (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) {p : E3} (hp : p ∈ F) :
    ∃ (f : E3 → ℝ) (D : E3 →L[ℝ] ℝ) (U : Set E3), U ∈ 𝓝 p ∧ HasStrictFDerivAt f D p ∧
      (∀ q ∈ U ∩ F, f q = 0) ∧
      ∀ v : E3, v ≠ 0 → (∀ w ∈ tangentConeAt ℝ F p, ⟪v, w⟫ = 0) → D v ≠ 0 := by
  have main : ∀ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, p ∈ φ.source →
      (∀ q ∈ φ.source ∩ F, φ q 0 = 0) →
      (∀ w, fderiv ℝ φ p w 0 = 0 → w ∈ tangentConeAt ℝ F p) →
      ∃ (f : E3 → ℝ) (D : E3 →L[ℝ] ℝ) (U : Set E3), U ∈ 𝓝 p ∧ HasStrictFDerivAt f D p ∧
        (∀ q ∈ U ∩ F, f q = 0) ∧
        ∀ v : E3, v ≠ 0 → (∀ w ∈ tangentConeAt ℝ F p, ⟪v, w⟫ = 0) → D v ≠ 0 := by
    intro φ hφ hps h0 hcone
    have hsm : ContDiffAt ℝ ∞ φ p :=
      (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_of_mem_maximalAtlas hφ hps))
    refine ⟨fun q => φ q 0, (EuclideanSpace.proj (0 : Fin 3)).comp (fderiv ℝ φ p), φ.source,
      φ.open_source.mem_nhds hps,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasStrictFDerivAt.comp p
        (hsm.hasStrictFDerivAt (by simp)), h0, fun v hv hn hD => hv ?_⟩
    exact inner_self_eq_zero.1 (hn v (hcone v hD))
  by_cases hpC : p ∈ C
  · obtain ⟨φ, hφ, hps, hF, -⟩ := hedge p hpC
    exact main φ hφ hps (fun q hq => (hF.subset (mem_image_of_mem φ hq)).2.1)
      fun w hw => (mem_tangentConeAt_iff_of_edgeChart hφ hF hps hp).2 hw
  · obtain ⟨φ, hφ, hps, hF⟩ := hint p ⟨hp, hpC⟩
    exact main φ hφ hps (fun q hq => (hF.subset (mem_image_of_mem φ hq)).2)
      fun w hw => (mem_tangentConeAt_iff_of_surfaceChart hφ hF hps hp).2 hw

/-- Two loops of a surface translated along normal fields that agree, without zero, at their
common points do not meet while the difference of the translations stays short. -/
theorem eventually_forall_translate_ne (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) (hx : IsLoopIn F x) (hx' : IsLoopIn F x')
    (hN : Continuous N) (hpN : Function.Periodic N (2 * Real.pi))
    (hN' : Continuous N') (hpN' : Function.Periodic N' (2 * Real.pi))
    (hnormal : ∀ t, ∀ w ∈ tangentConeAt ℝ F (x t), ⟪N t, w⟫ = 0)
    (hcommon : ∀ s t, x s = x' t → N s = N' t ∧ N s ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t,
      x s + (u * ε) • N s ≠ x' t + ((u - 1) * ε) • N' t := by
  have hxc := hx.contDiff.continuous
  have hxc' := hx'.contDiff.continuous
  have h := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)))).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun ε q => 0 < ε →
      x q.2.1 + (q.1 * ε) • N q.2.1 ≠ x' q.2.2 + ((q.1 - 1) * ε) • N' q.2.2) fun q _ => by
      by_cases hq : x q.2.1 = x' q.2.2
      · obtain ⟨hNN, hN0⟩ := hcommon _ _ hq
        obtain ⟨f, D, U, hU, hf, hfU, hD⟩ :=
          exists_strictFDeriv_ne_zero_of_normal hint hedge (hx.mem q.2.1)
        have hDN := hD _ hN0 (hnormal q.2.1)
        set c := |D (N q.2.1)| / (2 * ‖N q.2.1‖) with hc
        have hc0 : 0 < c := div_pos (abs_pos.2 hDN) (by positivity)
        have hG : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
            (1 - z.2.1) • N' z.2.2.2 + z.2.1 • N z.2.2.1 := by fun_prop
        have hG0 : (1 - q.1) • N' q.2.2 + q.1 • N q.2.1 = N q.2.1 := by rw [← hNN]; module
        have hlt : c * ‖N q.2.1‖ < |D (N q.2.1)| := by
          rw [hc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [mul_pos (abs_pos.2 hDN) (norm_pos_iff.2 hN0)]
        have h1 : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, q),
            c * ‖(1 - z.2.1) • N' z.2.2.2 + z.2.1 • N z.2.2.1‖ <
              |D ((1 - z.2.1) • N' z.2.2.2 + z.2.1 • N z.2.2.1)| :=
          (isOpen_lt (continuous_const.mul hG.norm) (D.continuous.comp hG).abs).mem_nhds
            (by
              show c * ‖(1 - q.1) • N' q.2.2 + q.1 • N q.2.1‖ <
                |D ((1 - q.1) • N' q.2.2 + q.1 • N q.2.1)|
              rwa [hG0])
        have hpair : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (x z.2.2.1, x' z.2.2.2)) (𝓝 (0, q))
            (𝓝 (x q.2.1, x q.2.1)) := by
          conv in (x q.2.1, x q.2.1) => arg 2; rw [hq]
          exact (hxc.comp (by fun_prop)).continuousAt.prodMk
            (hxc'.comp (by fun_prop)).continuousAt
        have h2 := hpair.eventually ((hf.isLittleO.def hc0).and (prod_mem_nhds hU hU))
        filter_upwards [h1, h2] with z hz1 hz2 hε hmeet
        obtain ⟨hz2, hzU, hzU'⟩ := hz2
        have hdiff : x z.2.2.1 - x' z.2.2.2 =
            (-z.1) • ((1 - z.2.1) • N' z.2.2.2 + z.2.1 • N z.2.2.1) := by
          rw [eq_sub_iff_add_eq.2 hmeet]; module
        simp only [hfU _ ⟨hzU, hx.mem _⟩, hfU _ ⟨hzU', hx'.mem _⟩, sub_self, zero_sub, norm_neg,
          hdiff, map_smul, norm_smul, Real.norm_eq_abs] at hz2
        have : 0 < |z.1| := abs_pos.2 hε.ne'
        nlinarith
      · have hcont : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
            x z.2.2.1 + (z.2.1 * z.1) • N z.2.2.1 -
              (x' z.2.2.2 + ((z.2.1 - 1) * z.1) • N' z.2.2.2) := by fun_prop
        refine ((hcont.continuousAt (x := (0, q))).eventually_ne ?_).mono
          fun z hz _ => sub_ne_zero.1 hz
        simpa [sub_eq_zero] using hq
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with ε hε hε0 u hu s t
  obtain ⟨s', hs', hxs, hNs⟩ := exists_mem_Icc_eq hx.periodic hpN s
  obtain ⟨t', ht', hxt, hNt⟩ := exists_mem_Icc_eq hx'.periodic hpN' t
  rw [← hxs, ← hNs, ← hxt, ← hNt]
  exact hε (u, s', t') ⟨hu, hs', ht'⟩ hε0

/-- A normal vector is a multiple of a unit normal at the same point. -/
theorem eq_inner_smul_of_normal (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) {p : E3} (hp : p ∈ F) {a v : E3}
    (ha : ‖a‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F p, ⟪a, w⟫ = 0)
    (hv : ∀ w ∈ tangentConeAt ℝ F p, ⟪v, w⟫ = 0) : v = ⟪v, a⟫ • a := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · obtain ⟨U, n, -, hpU, -, -, hn⟩ := exists_localNormal hint hedge hp
    have hmem : ‖v‖⁻¹ • v ∈ ({n p, -n p} : Set E3) := (hn p ⟨hpU, hp⟩).2 ▸
      ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)],
        fun w hw => by rw [real_inner_smul_left, hv w hw, mul_zero]⟩
    have ha' : a ∈ ({n p, -n p} : Set E3) := (hn p ⟨hpU, hp⟩).2 ▸ ha
    obtain ⟨k, hk⟩ : ∃ k : ℝ, v = k • a := by
      have hv' : v = ‖v‖ • ‖v‖⁻¹ • v := by rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hv0)]
      rcases hmem with h | h <;> rcases ha' with rfl | rfl
      · exact ⟨‖v‖, by rw [← h, ← hv']⟩
      · exact ⟨-‖v‖, by rw [neg_smul_neg, ← h, ← hv']⟩
      · exact ⟨-‖v‖, by rw [neg_smul, ← smul_neg, ← h, ← hv']⟩
      · exact ⟨‖v‖, by rw [← h, ← hv']⟩
    rw [hk, real_inner_smul_left, real_inner_self_eq_norm_sq, ha.1, one_pow, mul_one]

/-- **The transfer linking number through one nudge and its opposite.** -/
theorem eventually_transfer_eq_add_nudge (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hx : IsLoopIn F x) (hx' : IsLoopIn F x') (hN : ContDiff ℝ ∞ N')
    (hpN : Function.Periodic N' (2 * Real.pi))
    (hnormal : ∀ t, ∀ w ∈ tangentConeAt ℝ F (x' t), ⟪N' t, w⟫ = 0)
    (hzero : ∀ s t, x s = x' t → N' t ≠ 0) {m : ℤ} (hm : IsTransferLinkingNumber F x x' m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ s t, x s ≠ x' t + ε • N' t ∧ x s ≠ x' t - ε • N' t) ∧
      m = curveLinkingNumber x (fun t => x' t + ε • N' t) +
        curveLinkingNumber x (fun t => x' t - ε • N' t) := by
  obtain ⟨ν, hν, hmν⟩ := hm
  obtain ⟨δ, hδ, hoff⟩ := exists_pos_forall_add_smul_normal_notMem hF hint hedge
  have hxC : ContDiff ℝ 1 x := hx.contDiff.of_le ENat.LEInfty.out
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hN.continuous.continuousOn
  have hbound : ∀ t, ‖N' t‖ ≤ max M 1 := fun t => by
    obtain ⟨s, hs, -, h⟩ := exists_mem_Icc_eq hx'.periodic hpN t
    rw [← h]
    exact (hM s hs).trans (le_max_left _ _)
  have hN' : ∀ t, N' t = ⟪N' t, ν t⟫ • ν t := fun t =>
    eq_inner_smul_of_normal hint hedge (hx'.mem t) (hν.2 t) (hnormal t)
  have hoff' : ∀ t r, r ≠ 0 → |r| < δ → x' t + r • ν t ∉ range x := by
    rintro t r hr hrδ ⟨s, hs⟩
    rcases lt_or_gt_of_ne hr with h | h
    · refine hoff (x' t) (hx'.mem t) (-ν t) ⟨by simpa using (hν.2 t).1,
        fun w hw => by simp [(hν.2 t).2 w hw]⟩ (-r) ⟨by linarith, by rwa [abs_of_neg h] at hrδ⟩ ?_
      rw [neg_smul_neg, ← hs]
      exact hx.mem s
    · exact hoff (x' t) (hx'.mem t) (ν t) (hν.2 t) r ⟨h, by rwa [abs_of_pos h] at hrδ⟩
        (hs ▸ hx.mem s)
  have hpos : 0 < δ / max M 1 := div_pos hδ (lt_of_lt_of_le one_pos (le_max_right _ _))
  filter_upwards [hmν, Ioo_mem_nhdsGT hpos] with ε hεm hε
  obtain ⟨hε0, hεδ⟩ := hε
  have hεM : ε * max M 1 < δ := by
    rwa [lt_div_iff₀ (lt_of_lt_of_le one_pos (le_max_right _ _))] at hεδ
  have hne : ∀ σ : ℝ, |σ| = 1 → ∀ s t, x s ≠ x' t + (σ * ε) • N' t := by
    intro σ hσ s t h
    rw [hN' t, smul_smul] at h
    by_cases h0 : σ * ε * ⟪N' t, ν t⟫ = 0
    · rw [h0, zero_smul, add_zero] at h
      refine hzero s t h ?_
      rw [hN' t, (mul_eq_zero.1 h0).resolve_left, zero_smul]
      exact mul_ne_zero (fun h => by simp [h] at hσ) hε0.ne'
    · refine hoff' t _ h0 ?_ ⟨s, h⟩
      rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hε0]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (by rw [(hν.2 t).1, mul_one]; exact hbound t)) hε0.le) hεM
  have hsepm : ∀ s t, x s ≠ x' t + (-ε) • N' t := fun s t => by
    simpa using hne (-1) (by simp) s t
  have hsepp : ∀ s t, x s ≠ x' t + ε • N' t := fun s t => by
    simpa using hne 1 abs_one s t
  refine ⟨fun s t => ⟨hsepp s t, by rw [sub_eq_add_neg, ← neg_smul]; exact hsepm s t⟩, ?_⟩
  set Ω := solidAngleAt x with hΩdef
  have hΩ : ContinuousOn Ω (range x)ᶜ := continuousOn_solidAngleAt hxC hx.periodic
  set H : ℝ → ℝ → AddCircle (4 * Real.pi) := fun u t =>
    Ω (x' (2 * t) + ((1 - u) * ε + u * |ε * ⟪N' (2 * t), ν (2 * t)⟫|) • ν (2 * t)) +
      Ω (x' (2 * t) + (-((1 - u) * ε + u * |ε * ⟪N' (2 * t), ν (2 * t)⟫|)) • ν (2 * t))
    with hH
  have hmap : ∀ σ : ℝ, |σ| = 1 → MapsTo (fun q : ℝ × ℝ => x' (2 * q.2) +
      (σ * ((1 - q.1) * ε + q.1 * |ε * ⟪N' (2 * q.2), ν (2 * q.2)⟫|)) • ν (2 * q.2))
      (Icc 0 1 ×ˢ uIcc 0 (2 * Real.pi)) (range x)ᶜ := by
    rintro σ hσ ⟨u, t⟩ ⟨⟨hu0, hu1⟩, -⟩
    simp only at hu0 hu1
    set r := (1 - u) * ε + u * |ε * ⟪N' (2 * t), ν (2 * t)⟫| with hr
    have hr0 : 0 ≤ r := by have := abs_nonneg (ε * ⟪N' (2 * t), ν (2 * t)⟫); positivity
    rcases hr0.eq_or_lt with h | h
    · have hu : u = 1 := by
        by_contra hne1
        have : 0 < (1 - u) * ε := mul_pos (sub_pos.2 (lt_of_le_of_ne hu1 hne1)) hε0
        nlinarith [abs_nonneg (ε * ⟪N' (2 * t), ν (2 * t)⟫)]
      subst hu
      rw [hr, sub_self, zero_mul, zero_add, one_mul, eq_comm, abs_eq_zero] at h
      rintro ⟨s, hs⟩
      simp only [sub_self, zero_mul, h, abs_zero, mul_zero, zero_smul, add_zero] at hs
      exact hzero s _ hs (by rw [hN' (2 * t), (mul_eq_zero.1 h).resolve_left hε0.ne', zero_smul])
    · refine hoff' _ _ (mul_ne_zero (fun h0 => by simp [h0] at hσ) h.ne') ?_
      rw [abs_mul, hσ, one_mul, abs_of_pos h]
      refine lt_of_le_of_lt ?_ hεM
      have h1 : |ε * ⟪N' (2 * t), ν (2 * t)⟫| ≤ ε * max M 1 := by
        rw [abs_mul, abs_of_pos hε0]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (by rw [(hν.2 _).1, mul_one]; exact hbound _)) hε0.le
      rw [hr]
      nlinarith [mul_le_mul_of_nonneg_left h1 hu0, mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right hε0.le (le_max_right M 1)) (sub_nonneg.2 hu1)]
  have hνc := hν.1.continuous
  have hxc' := hx'.contDiff.continuous
  have hNc := hN.continuous
  have hcont : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2) (Icc 0 1 ×ˢ uIcc 0 (2 * Real.pi)) := by
    have h1 := hΩ.comp (by fun_prop) (hmap 1 abs_one)
    have h2 := hΩ.comp (by fun_prop) (hmap (-1) (by simp))
    simp only [one_mul, neg_one_mul] at h1 h2
    exact h1.add h2
  have hν2 : ν (2 * (2 * Real.pi)) = ν 0 := by
    simpa using hν.periodic_double hint hedge hx'.mem hx'.periodic 0
  have hends : ∀ u ∈ Icc (0 : ℝ) 1, H u 0 = H u (2 * Real.pi) := fun u _ => by
    have ex : x' (2 * (2 * Real.pi)) = x' 0 := by rw [two_mul (2 * Real.pi), hx'.periodic,
      hx'.periodic.eq]
    have eN : N' (2 * (2 * Real.pi)) = N' 0 := by rw [two_mul (2 * Real.pi), hpN, hpN.eq]
    simp only [hH, mul_zero, hν2, ex, eN]
  have key := AddCircle.liftIncrease_eq_of_homotopy hcont hends
  -- the two ends of the deformation
  have hper2 : ∀ {z : ℝ → E3}, Function.Periodic z (2 * Real.pi) →
      Function.Periodic (fun t => z (2 * t)) (2 * Real.pi) := fun {z} hz t => by
    show z (2 * (t + 2 * Real.pi)) = z (2 * t)
    rw [mul_add, two_mul (2 * Real.pi), ← add_assoc, hz, hz]
  have hside : ∀ σ : ℝ, |σ| = 1 →
      AddCircle.liftIncrease (fun t => Ω (x' (2 * t) + (σ * ε) • ν (2 * t))) 0 (2 * Real.pi) =
        4 * Real.pi * curveLinkingNumber x (fun t => x' (2 * t) + (σ * ε) • ν (2 * t)) := by
    intro σ hσ
    refine liftIncrease_solidAngleAt_eq_mul hxC hx.periodic
      (((hx'.contDiff.comp (contDiff_const.mul contDiff_id)).add
        ((hν.1.comp (contDiff_const.mul contDiff_id)).const_smul _)).of_le ENat.LEInfty.out)
      (fun t => by
        simp only [show x' (2 * (t + 2 * Real.pi)) = x' (2 * t) from hper2 hx'.periodic t,
          show ν (2 * (t + 2 * Real.pi)) = ν (2 * t) from
            hν.periodic_double hint hedge hx'.mem hx'.periodic t]) fun s t h => ?_
    refine hoff' (2 * t) (σ * ε) (mul_ne_zero (fun h => by simp [h] at hσ) hε0.ne') ?_ ⟨s, h⟩
    rw [abs_mul, hσ, one_mul, abs_of_pos hε0]
    nlinarith [le_max_right M 1]
  have hN1 : ∀ σ : ℝ, |σ| = 1 →
      AddCircle.liftIncrease (fun t => Ω (x' (2 * t) + (σ * ε) • N' (2 * t))) 0 (2 * Real.pi) =
        2 * (4 * Real.pi * curveLinkingNumber x (fun t => x' t + (σ * ε) • N' t)) := by
    intro σ hσ
    have hper : Function.Periodic (fun t => x' t + (σ * ε) • N' t) (2 * Real.pi) := fun t => by
      simp only [hx'.periodic t, hpN t]
    rw [← liftIncrease_solidAngleAt_eq_mul hxC hx.periodic
      ((hx'.contDiff.add (hN.const_smul _)).of_le ENat.LEInfty.out) hper (hne σ hσ)]
    exact AddCircle.liftIncrease_comp_two_mul (Φ := fun t => Ω (x' t + (σ * ε) • N' t))
      Real.two_pi_pos.le (hΩ.comp_continuous (by fun_prop) fun t ⟨s, hs⟩ => hne σ hσ s t hs)
      fun t => congrArg Ω (hper t)
  have hcont' : ∀ σ : ℝ, |σ| = 1 → ∀ u ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t => Ω (x' (2 * t) +
      (σ * ((1 - u) * ε + u * |ε * ⟪N' (2 * t), ν (2 * t)⟫|)) • ν (2 * t)))
      (uIcc 0 (2 * Real.pi)) := fun σ hσ u hu =>
    hΩ.comp (by fun_prop) fun t ht => hmap σ hσ (x := (u, t)) ⟨hu, ht⟩
  have h0 : H 0 = fun t => Ω (x' (2 * t) + (1 * ε) • ν (2 * t)) +
      Ω (x' (2 * t) + ((-1) * ε) • ν (2 * t)) := by
    funext t
    simp [hH]
  have h1 : H 1 = fun t => Ω (x' (2 * t) + (1 * ε) • N' (2 * t)) +
      Ω (x' (2 * t) + ((-1) * ε) • N' (2 * t)) := by
    funext t
    simp only [hH, sub_self, zero_mul, zero_add, one_mul, neg_one_mul]
    conv_rhs => rw [hN' (2 * t), smul_smul, smul_smul, neg_mul]
    rcases abs_choice (ε * ⟪N' (2 * t), ν (2 * t)⟫) with h | h <;> rw [h]
    rw [neg_neg, add_comm]
  have hc0 : ∀ σ : ℝ, |σ| = 1 →
      ContinuousOn (fun t => Ω (x' (2 * t) + (σ * ε) • ν (2 * t))) (uIcc 0 (2 * Real.pi)) :=
    fun σ hσ => by simpa using hcont' σ hσ 0 (left_mem_Icc.2 zero_le_one)
  have hc1 : ∀ σ : ℝ, |σ| = 1 →
      ContinuousOn (fun t => Ω (x' (2 * t) + (σ * ε) • N' (2 * t))) (uIcc 0 (2 * Real.pi)) :=
    fun σ hσ => hΩ.comp (by fun_prop) fun t _ ⟨s, hs⟩ => hne σ hσ s _ hs
  rw [h0, h1, AddCircle.liftIncrease_add (hc0 1 abs_one) (hc0 (-1) (by simp)),
    AddCircle.liftIncrease_add (hc1 1 abs_one) (hc1 (-1) (by simp)), hside 1 abs_one,
    hside (-1) (by simp), hN1 1 abs_one, hN1 (-1) (by simp)] at key
  simp only [one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg] at key
  have key' : ((2 * m : ℤ) : ℝ) = ((2 * (curveLinkingNumber x (fun t => x' t + ε • N' t) +
      curveLinkingNumber x (fun t => x' t - ε • N' t)) : ℤ) : ℝ) := by
    rw [← hεm]
    push_cast
    refine mul_left_cancel₀ (mul_ne_zero four_ne_zero Real.pi_ne_zero) ?_
    linarith
  have := Int.cast_injective key'
  omega

/-- **The transfer linking number as two nudges to one side.**  If normal fields `N`, `N'` along
`x`, `x'` agree without zero at their common points, then `lk (x, τ x')` is
`lk (x, x' + ε N') + lk (x', x + ε N)`. -/
theorem eventually_transfer_eq_nudge_add_nudge (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hx : IsLoopIn F x) (hx' : IsLoopIn F x') (hN : ContDiff ℝ ∞ N)
    (hpN : Function.Periodic N (2 * Real.pi))
    (hnormal : ∀ t, ∀ w ∈ tangentConeAt ℝ F (x t), ⟪N t, w⟫ = 0) (hN' : ContDiff ℝ ∞ N')
    (hpN' : Function.Periodic N' (2 * Real.pi))
    (hnormal' : ∀ t, ∀ w ∈ tangentConeAt ℝ F (x' t), ⟪N' t, w⟫ = 0)
    (hcommon : ∀ s t, x s = x' t → N s = N' t ∧ N s ≠ 0)
    {m : ℤ} (hm : IsTransferLinkingNumber F x x' m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ s t, x s ≠ x' t + ε • N' t ∧ x' t ≠ x s + ε • N s) ∧
      m = curveLinkingNumber x (fun t => x' t + ε • N' t) +
        curveLinkingNumber x' (fun t => x t + ε • N t) := by
  filter_upwards [eventually_transfer_eq_add_nudge hF hint hedge hx hx' hN' hpN' hnormal'
      (fun s t h => (hcommon s t h).1 ▸ (hcommon s t h).2) hm,
    eventually_forall_translate_ne hint hedge hx hx' hN.continuous hpN hN'.continuous hpN' hnormal
      hcommon] with ε hε htr
  have h1 : ∀ s t, x' t ≠ x s + ε • N s := fun s t h =>
    htr 1 (right_mem_Icc.2 zero_le_one) s t (by simpa using h.symm)
  have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun v s => x s + (v * ε) • N s)
    (g₂ := fun v t => x' t + ((v - 1) * ε) • N' t)
    (((hx.contDiff.comp contDiff_snd).add ((contDiff_fst.mul contDiff_const).smul
      (hN.comp contDiff_snd))).of_le ENat.LEInfty.out)
    (((hx'.contDiff.comp contDiff_snd).add (((contDiff_fst.sub contDiff_const).mul
      contDiff_const).smul (hN'.comp contDiff_snd))).of_le ENat.LEInfty.out)
    (fun v s => by simp only [hx.periodic s, hpN s])
    (fun v t => by simp only [hx'.periodic t, hpN' t]) (u := 0) (u' := 1)
    fun v hv s t => htr v (by rwa [uIcc_of_le zero_le_one] at hv) s t
  simp only [zero_mul, zero_smul, add_zero, zero_sub, neg_one_mul, neg_smul, ← sub_eq_add_neg,
    one_mul, sub_self] at key
  rw [linkingIntegral_symm ((hx.contDiff.add (hN.const_smul ε)).of_le ENat.LEInfty.out)
    (hx'.contDiff.of_le ENat.LEInfty.out) fun s t h => h1 s t h.symm] at key
  refine ⟨fun s t => ⟨(hε.1 s t).1, h1 s t⟩, ?_⟩
  rw [hε.2]
  congr 1
  rw [curveLinkingNumber, curveLinkingNumber, key]

end Knot.GordonLitherland
