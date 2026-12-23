/-
Valid levels of a path of marked balls stay valid for nearby times.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.LevelsIsotopy
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Tangency

/-!
# Validity of levels is open

Along a path of balls with regular levels an isotopy keeping the levels carries each boundary to
the later ones, hence sheets to sheets. Since tangencies vary upper semicontinuously with their
signs and sheets are open in the boundary, valid levels stay valid nearby.

## Main results

* `HandleCalculus.Gamma4.exists_levels_diffeoPath`
* `HandleCalculus.Gamma4.image_sheet`, `HandleCalculus.Gamma4.sheet_mem_nhdsWithin`
* `HandleCalculus.Gamma4.eventually_isRegularLevel`, `HandleCalculus.Gamma4.eventually_isValid`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm contDiff_sqNorm)

variable {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {A : Finset ℝ}

/-- The slice differential of the function of a path of markings. -/
theorem fderiv_ballFun_path (hΦ : IsDiffeoPath Φ) (t : ℝ) (x v : ℂ × ℝ) :
    fderiv ℝ (fun q : ℝ × (ℂ × ℝ) => ballFun (Φ q.1) q.2) (t, x) (0, v) =
      fderiv ℝ (ballFun (Φ t)) x v := by
  have h := (hΦ.contDiff_ballFun.differentiable (by simp) (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  rw [show fderiv ℝ (ballFun (Φ t)) x = _ from h.fderiv]
  rfl

/-- The slice differentials along a path vary continuously. -/
theorem IsDiffeoPath.continuous_fderiv_ballFun (hΦ : IsDiffeoPath Φ) (v : ℂ × ℝ) :
    Continuous fun q : ℝ × (ℂ × ℝ) => fderiv ℝ (ballFun (Φ q.1)) q.2 v :=
  ((hΦ.contDiff_ballFun.continuous_fderiv (by simp)).clm_apply continuous_const).congr
    fun q => fderiv_ballFun_path hΦ q.1 q.2 v

/-- The balls of a path lie in one compact set for compact sets of times. -/
theorem IsDiffeoPath.exists_compact (hΦ : IsDiffeoPath Φ) {I : Set ℝ} (hI : IsCompact I) :
    ∃ K, IsCompact K ∧ ∀ t ∈ I, ∀ p, ballFun (Φ t) p ≤ 0 → p ∈ K :=
  ⟨_, (hI.prod isCompact_unitBall).image hΦ.contDiff.continuous, fun t ht p hp =>
    ⟨(t, (Φ t).symm p), ⟨ht, sub_nonpos.1 (show sqNorm ((Φ t).symm p) - 1 ≤ 0 from hp)⟩,
      (Φ t).apply_symm_apply p⟩⟩

/-- **An isotopy keeping regular levels follows a path of balls.** -/
theorem exists_levels_diffeoPath (hΦ : IsDiffeoPath Φ)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ A, IsRegularLevel (Φ t '' unitBall) a) :
    ∃ Θ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Θ ∧ (∀ p, Θ 0 p = p) ∧
      (∃ L, IsCompact L ∧ ∀ s, ∀ p ∉ L, Θ s p = p) ∧
      (∀ s p, ∀ a ∈ A, ((Θ s p).2 = a ↔ p.2 = a) ∧ ((Θ s p).2 < a ↔ p.2 < a)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Θ s '' frontier (Φ 0 '' unitBall) = frontier (Φ s '' unitBall) ∧
        Θ s '' (Φ 0 '' unitBall) = Φ s '' unitBall := by
  obtain ⟨K, hK, hKmem⟩ := hΦ.exists_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨θ, θi, hθ, hθi, hl, hr, h0, hlev, hsupp, hsign⟩ :=
    exists_levels_isotopy hΦ.contDiff_ballFun A hK (fun s hs p hp => hKmem s hs p hp.le)
      (fun s hs p hp hpA => by
        obtain ⟨a, ha⟩ := isRegularLevel_image_iff.1 (hreg s hs _ hpA) p.1 hp
        exact ⟨a, by rwa [fderiv_ballFun_path hΦ]⟩)
      (fun s hs p hp => by
        by_contra! h
        exact fderiv_ballFun_ne_zero (Φ s) hp
          (ContinuousLinearMap.ext fun v => (fderiv_ballFun_path hΦ s p v).symm.trans (h v)))
  let Θ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun s =>
    { toEquiv := ⟨θ s, θi s, hl s, hr s⟩
      contMDiff_toFun := (hθ.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hθi.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨Θ, ⟨hθ, hθi⟩, h0, hsupp, hlev, fun s hs => ⟨?_, ?_⟩⟩
  · rw [frontier_image_unitBall, frontier_image_unitBall]
    refine Set.ext fun p => ⟨?_, fun hp => ⟨θi s p, ?_, hr s p⟩⟩
    · rintro ⟨q, hq, rfl⟩
      exact (hsign s hs q).1.1 hq
    · refine (hsign s hs _).1.2 ?_
      rw [hr]
      exact hp
  · rw [image_unitBall_eq, image_unitBall_eq]
    refine Set.ext fun p => ⟨?_, fun hp => ⟨θi s p, ?_, hr s p⟩⟩
    · rintro ⟨q, hq, rfl⟩
      exact (show ballFun (Φ 0) q ≤ 0 from hq).lt_or_eq.elim (fun h => ((hsign s hs q).2.1 h).le)
        fun h => ((hsign s hs q).1.1 h).le
    · refine (show ballFun (Φ s) p ≤ 0 from hp).lt_or_eq.elim (fun h => ((hsign s hs _).2.2 ?_).le)
        fun h => ((hsign s hs _).1.2 ?_).le <;> simp only [hr] <;> exact h

/-- A diffeomorphism keeping the levels carries sheets to sheets. -/
theorem image_sheet {Θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {B B' : Set (ℂ × ℝ)}
    (hlev : ∀ p, ∀ a ∈ A, (Θ p).2 = a ↔ p.2 = a) (hB : Θ '' frontier B = frontier B')
    {x : ℂ × ℝ} (hx : x ∈ frontier B) (hxA : x.2 ∉ A) :
    Θ '' sheet A B x = sheet A B' (Θ x) := by
  have hA : ∀ p, (Θ p).2 ∈ A ↔ p.2 ∈ A := fun p =>
    ⟨fun h => ((hlev p _ h).1 rfl).symm ▸ h, fun h => ((hlev p _ h).2 rfl).symm ▸ h⟩
  have hS : Θ '' (frontier B ∩ {p | p.2 ∉ A}) = frontier B' ∩ {p | p.2 ∉ A} := by
    rw [← hB]
    refine Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨q, ⟨hq, hqA⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hq, fun h => hqA ((hA q).1 h)⟩
    · rintro ⟨⟨q, hq, rfl⟩, hqA⟩
      exact ⟨q, ⟨hq, fun h => hqA ((hA q).2 h)⟩, rfl⟩
  have h : x ∈ frontier B ∩ {p | p.2 ∉ A} := ⟨hx, hxA⟩
  unfold sheet
  rw [← hS]
  exact Θ.toHomeomorph.image_connectedComponentIn h

/-- Sheets are open in the boundary. -/
theorem sheet_mem_nhdsWithin (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) {x : ℂ × ℝ}
    (hx : x ∈ frontier (φ '' unitBall)) (hxA : x.2 ∉ A) :
    sheet A (φ '' unitBall) x ∈ 𝓝[frontier (φ '' unitBall)] x := by
  rw [frontier_image_unitBall] at hx
  have hq1 : sqNorm (φ.symm x) = 1 := sub_eq_zero.1 hx
  set S := frontier (φ '' unitBall) ∩ {p : ℂ × ℝ | p.2 ∉ A}
  let r : ℂ × ℝ → ℂ × ℝ := fun q => φ ((Real.sqrt (sqNorm q))⁻¹ • q)
  have hrS : ∀ q, 0 < sqNorm q → r q ∈ frontier (φ '' unitBall) := fun q hq => by
    rw [frontier_image_unitBall]
    show sqNorm (φ.symm (φ _)) - 1 = 0
    rw [φ.symm_apply_apply, sub_eq_zero]
    simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul,
      mul_pow, sq_abs, ← mul_add]
    change (Real.sqrt (sqNorm q))⁻¹ ^ 2 * sqNorm q = 1
    rw [inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
  have hrid : ∀ y ∈ frontier (φ '' unitBall), r (φ.symm y) = y := fun y hy => by
    rw [frontier_image_unitBall] at hy
    simp [r, show sqNorm (φ.symm y) = 1 from sub_eq_zero.1 hy]
  have hrc : ∀ q, 0 < sqNorm q → ContinuousAt r q := fun q hq =>
    φ.continuous.continuousAt.comp (((Real.continuous_sqrt.comp
      contDiff_sqNorm.continuous).continuousAt.inv₀ (Real.sqrt_pos.2 hq).ne').smul continuousAt_id)
  have hrx : r (φ.symm x) = x := hrid x (by rw [frontier_image_unitBall]; exact hx)
  have hA : IsOpen {p : ℂ × ℝ | p.2 ∉ A} :=
    A.finite_toSet.isClosed.isOpen_compl.preimage continuous_snd
  have hev : ∀ᶠ q in 𝓝 (φ.symm x), 0 < sqNorm q ∧ (r q).2 ∉ A :=
    (contDiff_sqNorm.continuous.continuousAt.eventually_const_lt (by rw [hq1]; norm_num)).and
      ((hrc _ (by rw [hq1]; norm_num)).preimage_mem_nhds
        (hA.mem_nhds (show (r (φ.symm x)).2 ∉ A by rw [hrx]; exact hxA)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hconn : IsPreconnected (r '' Metric.ball (φ.symm x) δ) :=
    (convex_ball _ _).isPreconnected.image r
      fun q hq => (hrc q (hball q hq).1).continuousWithinAt
  have hsub : r '' Metric.ball (φ.symm x) δ ⊆ sheet A (φ '' unitBall) x := by
    refine hconn.subset_connectedComponentIn ⟨φ.symm x, Metric.mem_ball_self hδ, hrx⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hrS q (hball q hq).1, (hball q hq).2⟩
  refine mem_of_superset (inter_mem_nhdsWithin _
    (φ.symm.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (φ.symm x) hδ))) ?_
  rintro y ⟨hy, hyb⟩
  exact hsub ⟨φ.symm y, hyb, hrid y hy⟩

/-- Regular levels stay regular for nearby times. -/
theorem eventually_isRegularLevel (hΦ : IsDiffeoPath Φ) {t₀ a : ℝ}
    (h : IsRegularLevel (Φ t₀ '' unitBall) a) :
    ∀ᶠ t in 𝓝 t₀, IsRegularLevel (Φ t '' unitBall) a := by
  obtain ⟨K, hK, hKmem⟩ := hΦ.exists_compact (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1))
  let R : ℝ × (ℂ × ℝ) → ℝ := fun q => |ballFun (Φ q.1) q.2| +
    |fderiv ℝ (ballFun (Φ q.1)) q.2 (1, 0)| + |fderiv ℝ (ballFun (Φ q.1)) q.2 (Complex.I, 0)|
  have hR : Continuous R := (hΦ.contDiff_ballFun.continuous.abs.add
    (hΦ.continuous_fderiv_ballFun _).abs).add (hΦ.continuous_fderiv_ballFun _).abs
  have hhor : ∀ t (x : ℂ × ℝ), R (t, x) = 0 ↔ ballFun (Φ t) x = 0 ∧
      ∀ b : ℂ, fderiv ℝ (ballFun (Φ t)) x (b, 0) = 0 := fun t x => by
    constructor
    · intro h0
      simp only [R] at h0
      have hs : ballFun (Φ t) x = 0 ∧ fderiv ℝ (ballFun (Φ t)) x (1, 0) = 0 ∧
          fderiv ℝ (ballFun (Φ t)) x (Complex.I, 0) = 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> refine abs_eq_zero.1 ?_ <;>
          linarith [abs_nonneg (ballFun (Φ t) x),
            abs_nonneg (fderiv ℝ (ballFun (Φ t)) x (1, 0)),
            abs_nonneg (fderiv ℝ (ballFun (Φ t)) x (Complex.I, 0))]
      refine ⟨hs.1, fun b => ?_⟩
      rw [show ((b, 0) : ℂ × ℝ) = b.re • ((1 : ℂ), (0 : ℝ)) + b.im • (Complex.I, (0 : ℝ)) by simp,
        map_add, map_smul, map_smul, hs.2.1, hs.2.2]
      simp
    · rintro ⟨h1, h2⟩
      simp [R, h1, h2]
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K ∩ Prod.snd ⁻¹' {a}, R (t, x) ≠ 0 := by
    refine (hK.inter_right (isClosed_singleton.preimage continuous_snd))
      |>.eventually_forall_of_forall_eventually fun x hx => ?_
    refine hR.continuousAt.eventually_ne fun h0 => ?_
    obtain ⟨hx0, hh⟩ := (hhor t₀ x).1 h0
    have hxz : x.2 = a := hx.2
    obtain ⟨b, hb⟩ := isRegularLevel_image_iff.1 h x.1 (by rw [← hxz]; exact hx0)
    rw [← hxz] at hb
    exact hb (hh b)
  filter_upwards [hev, Metric.closedBall_mem_nhds t₀ one_pos] with t ht hti x τ hx hxz
  obtain ⟨hx0, hh, -⟩ := isTangency_image_iff.1 hx
  rw [Real.closedBall_eq_Icc] at hti
  exact ht x ⟨hKmem t hti x hx0.le, hxz⟩ ((hhor t x).2 ⟨hx0, hh⟩)

/-- A limit of tangencies is a tangency, with the sign of the vertical derivative. -/
theorem isTangency_of_tendsto (hΦ : IsDiffeoPath Φ) {t : ℕ → ℝ} {w : ℕ → ℂ × ℝ} {ρ : ℕ → ℝ}
    {t₀ : ℝ} {z : ℂ × ℝ} (hw : ∀ n, IsTangency (Φ (t n) '' unitBall) (w n) (ρ n))
    (hl : Tendsto (fun n => (t n, w n)) atTop (𝓝 (t₀, z))) :
    IsTangency (Φ t₀ '' unitBall) z (fderiv ℝ (ballFun (Φ t₀)) z (0, 1)) := by
  have lim : ∀ g : ℝ × (ℂ × ℝ) → ℝ, Continuous g → (∀ n, g (t n, w n) = 0) → g (t₀, z) = 0 :=
    fun g hg h0 => tendsto_nhds_unique ((hg.tendsto (t₀, z)).comp hl)
      (tendsto_const_nhds.congr fun n => (h0 n).symm)
  have h0 : ballFun (Φ t₀) z = 0 :=
    lim (fun q => ballFun (Φ q.1) q.2) hΦ.contDiff_ballFun.continuous
      fun n => (isTangency_image_iff.1 (hw n)).1
  have hh : ∀ b : ℂ, fderiv ℝ (ballFun (Φ t₀)) z (b, 0) = 0 := fun b =>
    lim (fun q => fderiv ℝ (ballFun (Φ q.1)) q.2 (b, 0)) (hΦ.continuous_fderiv_ballFun (b, 0))
      fun n => (isTangency_image_iff.1 (hw n)).2.1 b
  refine isTangency_image_iff.2 ⟨h0, hh, mul_self_pos.2 fun hv => ?_⟩
  refine fderiv_ballFun_ne_zero _ h0 (ContinuousLinearMap.ext fun v => ?_)
  rw [show v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) by simp, map_add, map_smul, hh, hv]
  simp

/-- Near a time at which all levels are regular the boundaries are carried to the one at that time
by diffeomorphisms keeping the levels. -/
theorem exists_transport (hΦ : IsDiffeoPath Φ) {t₀ δ : ℝ} (hδ : 0 < δ)
    (hreg : ∀ s ∈ Metric.ball t₀ δ, ∀ a ∈ A, IsRegularLevel (Φ s '' unitBall) a) :
    ∃ T : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), Continuous (fun q : ℝ × (ℂ × ℝ) => T q.1 q.2) ∧
      (∀ p, T t₀ p = p) ∧ ∀ s ∈ Metric.closedBall t₀ (δ / 2),
        (∀ p, ∀ a ∈ A, (T s p).2 = a ↔ p.2 = a) ∧
        T s '' frontier (Φ s '' unitBall) = frontier (Φ t₀ '' unitBall) := by
  set σ : ℝ → ℝ := fun u => t₀ + (2 * u - 1) * (δ / 2)
  have hσ : ContDiff ℝ ∞ σ :=
    contDiff_const.add (((contDiff_const.mul contDiff_id).sub contDiff_const).mul contDiff_const)
  obtain ⟨Θ, hΘ, -, -, hlev, himg⟩ :=
    exists_levels_diffeoPath (hΦ.reparam hσ) (A := A) fun u hu a ha => by
      refine hreg _ ?_ a ha
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hδ)]
      calc |2 * u - 1| * (δ / 2) ≤ 1 * (δ / 2) := by
            gcongr; exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
        _ < δ := by linarith
  set u : ℝ → ℝ := fun s => ((s - t₀) / (δ / 2) + 1) / 2
  have hσu : ∀ s, σ (u s) = s := fun s => by
    simp only [σ, u]; field_simp; ring
  have hu : ∀ s ∈ Metric.closedBall t₀ (δ / 2), u s ∈ Icc (0 : ℝ) 1 := fun s hs => by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs
    simp only [u, mem_Icc, le_div_iff₀ (two_pos (α := ℝ)), div_le_one (two_pos (α := ℝ)),
      div_add_one (half_pos hδ).ne', le_div_iff₀ (half_pos hδ), div_le_iff₀ (half_pos hδ)]
    constructor <;> linarith
  refine ⟨fun s => (Θ (u s)).symm.trans (Θ (u t₀)), ?_, fun p => (Θ (u t₀)).apply_symm_apply p,
    fun s hs => ⟨fun p a ha => ?_, ?_⟩⟩
  · refine (Θ (u t₀)).continuous.comp (hΘ.contDiff_symm.continuous.comp
      (Continuous.prodMk ?_ continuous_snd))
    fun_prop
  · show (Θ (u t₀) ((Θ (u s)).symm p)).2 = a ↔ _
    rw [(hlev _ _ a ha).1, ← (hlev (u s) _ a ha).1, Diffeomorph.apply_symm_apply]
  · have h1 := (himg (u s) (hu s hs)).1
    have h2 := (himg (u t₀) (hu t₀ (Metric.mem_closedBall_self (half_pos hδ).le))).1
    simp only [hσu] at h1 h2
    rw [← h1, ← h2, Diffeomorph.coe_trans, image_comp]
    congr 1
    exact (Θ (u s)).toEquiv.symm_image_image _

/-- Transported points near a point of a boundary lie in its sheet. -/
theorem eventually_transport_mem_sheet {T : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hT : Continuous fun q : ℝ × (ℂ × ℝ) => T q.1 q.2) {t₀ : ℝ} (hT0 : ∀ p, T t₀ p = p)
    {t : ℕ → ℝ} {w : ℕ → ℂ × ℝ} {z : ℂ × ℝ}
    (hl : Tendsto (fun n => (t n, w n)) atTop (𝓝 (t₀, z)))
    (hw : ∀ n, T (t n) (w n) ∈ frontier (Φ t₀ '' unitBall))
    (hz : z ∈ frontier (Φ t₀ '' unitBall)) (hzA : z.2 ∉ A) :
    ∀ᶠ n in atTop, T (t n) (w n) ∈ sheet A (Φ t₀ '' unitBall) z := by
  have hlim : Tendsto (fun n => T (t n) (w n)) atTop (𝓝[frontier (Φ t₀ '' unitBall)] z) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa [hT0, comp_def] using (hT.tendsto (t₀, z)).comp hl, .of_forall hw⟩
  exact hlim.eventually (sheet_mem_nhdsWithin _ hz hzA)

/-- A sheet which is not one-signed holds two tangencies of opposite signs. -/
theorem exists_pair_of_not_isOneSigned {B : Set (ℂ × ℝ)} {x : ℂ × ℝ}
    (h : ¬ IsOneSigned A B x) :
    ∃ y τ y' τ', IsTangency B y τ ∧ IsTangency B y' τ' ∧ τ * τ' < 0 ∧ y' ∈ sheet A B y := by
  by_contra! hno
  refine h ?_
  by_cases hex : ∃ y ∈ sheet A B x, ∃ τ, IsTangency B y τ
  · obtain ⟨y, hy, τ, hτ⟩ := hex
    refine ⟨τ, fun y' hy' τ' hτ' => ?_⟩
    by_contra! hle
    refine hno y τ y' τ' hτ hτ' (lt_of_le_of_ne hle ?_) ?_
    · obtain ⟨_, -, -, -, h1⟩ := hτ
      obtain ⟨_, -, -, -, h2⟩ := hτ'
      exact mul_ne_zero (left_ne_zero_of_mul h1.ne') (left_ne_zero_of_mul h2.ne')
    · rwa [sheet, ← connectedComponentIn_eq hy]
  · exact ⟨1, fun y hy τ hτ => absurd ⟨y, hy, τ, hτ⟩ hex⟩

/-- Tangencies of a valid ball on one sheet have one sign. -/
theorem mul_pos_of_isValid {B : Set (ℂ × ℝ)} (h : IsValid A B) {y y' : ℂ × ℝ} {τ τ' : ℝ}
    (hy : IsTangency B y τ) (hy' : IsTangency B y' τ') (hf : y ∈ frontier B)
    (hs : y' ∈ sheet A B y) : 0 < τ * τ' := by
  have hA : y.2 ∉ A := fun hA => h.1 _ hA y τ hy rfl
  obtain ⟨σ, hσ⟩ := h.2 y hf hA
  have h1 := hσ y (mem_connectedComponentIn ⟨hf, hA⟩) τ hy
  have h1' := hσ y' hs τ' hy'
  exact (mul_pos_iff_of_pos_left (mul_self_pos.2 (left_ne_zero_of_mul h1.ne'))).1
    (by nlinarith [mul_pos h1 h1'])

/-- **Valid levels stay valid for nearby times.** -/
theorem eventually_isValid (hΦ : IsDiffeoPath Φ) {t₀ : ℝ}
    (h : IsValid A (Φ t₀ '' unitBall)) : ∀ᶠ t in 𝓝 t₀, IsValid A (Φ t '' unitBall) := by
  have hevreg : ∀ᶠ t in 𝓝 t₀, ∀ a ∈ A, IsRegularLevel (Φ t '' unitBall) a :=
    A.eventually_all.2 fun a ha => eventually_isRegularLevel hΦ (h.1 a ha)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hevreg
  obtain ⟨T, hTc, hT0, hT⟩ := exists_transport hΦ hδ hball
  by_contra hcon
  rw [not_eventually] at hcon
  have hfreq : ∃ᶠ t in 𝓝 t₀, (∃ y τ y' τ', IsTangency (Φ t '' unitBall) y τ ∧
      IsTangency (Φ t '' unitBall) y' τ' ∧ τ * τ' < 0 ∧
      y' ∈ sheet A (Φ t '' unitBall) y) ∧ t ∈ Metric.ball t₀ (δ / 2) := by
    refine (hcon.and_eventually (Metric.ball_mem_nhds t₀ (half_pos hδ))).mono
      fun t ⟨hinv, ht⟩ => ⟨?_, ht⟩
    by_contra hno
    exact hinv ⟨hball t (Metric.ball_subset_ball (half_le_self hδ.le) ht), fun x _ _ =>
      by_contra fun h1 => hno (exists_pair_of_not_isOneSigned h1)⟩
  obtain ⟨t, htt, ht⟩ := exists_seq_forall_of_frequently hfreq
  choose hyp htball using ht
  choose y τ y' τ' hy hy' hττ hsheet using hyp
  obtain ⟨K, hK, hKmem⟩ := hΦ.exists_compact (isCompact_closedBall t₀ (δ / 2))
  have hmem : ∀ n, (y n, y' n) ∈ K ×ˢ K := fun n =>
    ⟨hKmem _ (Metric.ball_subset_closedBall (htball n)) _ (isTangency_image_iff.1 (hy n)).1.le,
      hKmem _ (Metric.ball_subset_closedBall (htball n)) _ (isTangency_image_iff.1 (hy' n)).1.le⟩
  obtain ⟨⟨z, z'⟩, -, k, hk, hlim⟩ := (hK.prod hK).tendsto_subseq hmem
  have hlimz : Tendsto (fun n => (t (k n), y (k n))) atTop (𝓝 (t₀, z)) :=
    (htt.comp hk.tendsto_atTop).prodMk_nhds ((continuous_fst.tendsto _).comp hlim)
  have hlimz' : Tendsto (fun n => (t (k n), y' (k n))) atTop (𝓝 (t₀, z')) :=
    (htt.comp hk.tendsto_atTop).prodMk_nhds ((continuous_snd.tendsto _).comp hlim)
  have hzT := isTangency_of_tendsto hΦ (fun n => hy (k n)) hlimz
  have hzT' := isTangency_of_tendsto hΦ (fun n => hy' (k n)) hlimz'
  have hfr : ∀ (s : ℝ) (p : ℂ × ℝ) (ρ : ℝ), IsTangency (Φ s '' unitBall) p ρ →
      p ∈ frontier (Φ s '' unitBall) := fun s p ρ hp => by
    rw [frontier_image_unitBall]; exact (isTangency_image_iff.1 hp).1
  have hzA : ∀ (p : ℂ × ℝ) (ρ : ℝ), IsTangency (Φ t₀ '' unitBall) p ρ → p.2 ∉ A :=
    fun p ρ hp hA => h.1 _ hA p ρ hp rfl
  have hTw : ∀ (w : ℕ → ℂ × ℝ) (ρ : ℕ → ℝ), (∀ n, IsTangency (Φ (t n) '' unitBall) (w n) (ρ n)) →
      ∀ n, T (t (k n)) (w (k n)) ∈ frontier (Φ t₀ '' unitBall) := fun w ρ hw n => by
    rw [← (hT _ (Metric.ball_subset_closedBall (htball (k n)))).2]
    exact mem_image_of_mem _ (hfr _ _ _ (hw (k n)))
  have e1 := eventually_transport_mem_sheet hTc hT0 hlimz (hTw y τ hy) (hfr _ _ _ hzT)
    (hzA _ _ hzT)
  have e2 := eventually_transport_mem_sheet hTc hT0 hlimz' (hTw y' τ' hy') (hfr _ _ _ hzT')
    (hzA _ _ hzT')
  set v := fderiv ℝ (ballFun (Φ t₀)) z (0, 1)
  set v' := fderiv ℝ (ballFun (Φ t₀)) z' (0, 1)
  have e3 : ∀ᶠ n in atTop, 0 < v * fderiv ℝ (ballFun (Φ (t (k n)))) (y (k n)) (0, 1) :=
    ((((hΦ.continuous_fderiv_ballFun (0, 1)).tendsto _).comp hlimz).const_mul v).eventually_const_lt
      (isTangency_image_iff.1 hzT).2.2
  have e4 : ∀ᶠ n in atTop, 0 < v' * fderiv ℝ (ballFun (Φ (t (k n)))) (y' (k n)) (0, 1) :=
    ((((hΦ.continuous_fderiv_ballFun (0, 1)).tendsto _).comp hlimz').const_mul v')
      |>.eventually_const_lt (isTangency_image_iff.1 hzT').2.2
  obtain ⟨n, hn, hn', hneg, hneg'⟩ := (e1.and (e2.and (e3.and e4))).exists
  set s := t (k n)
  have hs := Metric.ball_subset_closedBall (htball (k n))
  have hyA : (y (k n)).2 ∉ A := fun hA =>
    hball s (Metric.ball_subset_ball (half_le_self hδ.le) (htball (k n))) _ hA _ _ (hy (k n)) rfl
  have h2 : T s (y' (k n)) ∈ sheet A (Φ t₀ '' unitBall) (T s (y (k n))) := by
    rw [← image_sheet (hT s hs).1 (hT s hs).2 (hfr _ _ _ (hy (k n))) hyA]
    exact mem_image_of_mem _ (hsheet (k n))
  have hz'z : z' ∈ sheet A (Φ t₀ '' unitBall) z := by
    unfold sheet at hn hn' h2 ⊢
    rw [connectedComponentIn_eq hn, connectedComponentIn_eq h2, ← connectedComponentIn_eq hn']
    exact mem_connectedComponentIn ⟨hfr _ _ _ hzT', hzA _ _ hzT'⟩
  have h3 : 0 < v * v' := mul_pos_of_isValid h hzT hzT' (hfr _ _ _ hzT) hz'z
  have h4 : 0 < fderiv ℝ (ballFun (Φ s)) (y (k n)) (0, 1) *
      fderiv ℝ (ballFun (Φ s)) (y' (k n)) (0, 1) :=
    (mul_pos_iff_of_pos_left h3).1 (by nlinarith [mul_pos hneg hneg'])
  nlinarith [mul_pos (isTangency_image_iff.1 (hy (k n))).2.2
    (isTangency_image_iff.1 (hy' (k n))).2.2, mul_neg_of_neg_of_pos (hττ (k n)) h4]

end HandleCalculus.Gamma4

end
