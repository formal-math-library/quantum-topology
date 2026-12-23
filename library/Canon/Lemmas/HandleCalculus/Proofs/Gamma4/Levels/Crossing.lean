/-
Near a time with finitely many tangencies small shifts at them move every nearby tangency by the
amount of its point, and non-degenerate ones stay single.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.PointShifts
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Open

/-!
# Separating tangencies at one height

Let a ball of a path have finitely many tangencies. Shifts of space at these points, by small
amounts, carry each tangency of a nearby ball to a tangency raised by the amount of its point and
create no others. Two non-degenerate tangencies at one height are thus separated in either order
by two amounts, for all nearby times at once.

## Main results

* `HandleCalculus.Gamma4.eventually_near_tangency`
* `HandleCalculus.Gamma4.eventually_unique_tangency`
* `HandleCalculus.Gamma4.exists_shifts`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- Tangencies move with a translation of space near them. -/
theorem isTangency_image_translate {φ V : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {y v : ℂ × ℝ} {τ : ℝ}
    (hV : ∀ᶠ p in 𝓝 y, V p = p + v) :
    IsTangency (V '' (φ '' unitBall)) (y + v) τ ↔ IsTangency (φ '' unitBall) y τ := by
  have hVi : ∀ᶠ p in 𝓝 (y + v), V.symm p = p - v := by
    have ht : Tendsto (fun p => p - v) (𝓝 (y + v)) (𝓝 y) :=
      (continuous_id.sub continuous_const).tendsto' _ _ (add_sub_cancel_right y v)
    filter_upwards [ht.eventually hV] with p hp
    rw [sub_add_cancel] at hp
    exact (congrArg V.symm hp.symm).trans (V.symm_apply_apply (p - v))
  have he : ballFun (φ.trans V) =ᶠ[𝓝 (y + v)] fun p => ballFun φ (p - v) := by
    filter_upwards [hVi] with p hp
    show Canon.Alexander.sqNorm (φ.symm (V.symm p)) - 1 = _
    rw [hp]
    rfl
  rw [← image_trans, isTangency_image_iff, isTangency_image_iff, he.eq_of_nhds, he.fderiv_eq,
    fderiv_comp_sub]
  simp

/-- Near a tangency its sign persists. -/
theorem eventually_sign_tangency (hΦ : IsDiffeoPath Φ) {t₀ : ℝ} {x : ℂ × ℝ} {τ : ℝ}
    (hx : IsTangency (Φ t₀ '' unitBall) x τ) :
    ∀ᶠ q in 𝓝 (t₀, x), ∀ υ, IsTangency (Φ q.1 '' unitBall) q.2 υ → 0 < τ * υ := by
  have hpos := (isTangency_image_iff.1 hx).2.2
  filter_upwards [((continuous_const.mul (hΦ.continuous_fderiv_ballFun (0, 1))).continuousAt
    (x := (t₀, x))).eventually_const_lt hpos] with q hq υ hυ
  have h1 := mul_pos hq (isTangency_image_iff.1 hυ).2.2
  set d := fderiv ℝ (ballFun (Φ q.1)) q.2 (0, 1)
  have hd : d ≠ 0 := fun h0 => by
    change 0 < τ * d at hq
    rw [h0, mul_zero] at hq
    exact lt_irrefl _ hq
  exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hd)).1 (by
    rwa [show τ * υ * (d * d) = τ * d * (υ * d) by ring])

/-- A non-degenerate tangency has no other tangency near it at nearby times. -/
theorem eventually_unique_tangency (hΦ : IsDiffeoPath Φ) {t₀ : ℝ} {x : ℂ × ℝ}
    (hnd : ∀ w : ℂ × ℝ, fderiv ℝ (ballFun (Φ t₀)) x w = 0 →
      (∀ v : ℂ, fderiv ℝ (fderiv ℝ (ballFun (Φ t₀))) x w (v, 0) = 0) → w = 0) :
    ∃ N ∈ 𝓝 x, ∀ᶠ t in 𝓝 t₀, ∀ y τ y' τ', IsTangency (Φ t '' unitBall) y τ →
      IsTangency (Φ t '' unitBall) y' τ' → y ∈ N → y' ∈ N → y = y' := by
  set Ψ : ℝ × (ℂ × ℝ) → ℝ := fun q => ballFun (Φ q.1) q.2
  have hΨ : ContDiff ℝ ∞ Ψ := hΦ.contDiff_ballFun
  let h : ℂ → ℝ × (ℂ × ℝ) → ℝ := fun v q => fderiv ℝ Ψ q (0, (v, 0))
  have hh : ∀ v, ContDiff ℝ ∞ (h v) := fun v =>
    (hΨ.fderiv_right (by simp)).clm_apply contDiff_const
  let G : ℝ × (ℂ × ℝ) → ℝ × (ℂ × ℝ) := fun q =>
    (q.1, (h 1 q • (1 : ℂ) + h Complex.I q • Complex.I, Ψ q))
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk
    ((((hh _).smul contDiff_const).add ((hh _).smul contDiff_const)).prodMk hΨ)
  set L := fderiv ℝ G (t₀, x)
  have hL1 : L = (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ)).prod
      (((fderiv ℝ (h 1) (t₀, x)).smulRight (1 : ℂ) +
        (fderiv ℝ (h Complex.I) (t₀, x)).smulRight Complex.I).prod (fderiv ℝ Ψ (t₀, x))) :=
    (hasFDerivAt_fst.prodMk ((((hh 1).differentiable (by simp) _).hasFDerivAt.smul_const (1 : ℂ)
      |>.fun_add (((hh Complex.I).differentiable (by simp) _).hasFDerivAt.smul_const
        Complex.I)).prodMk (hΨ.differentiable (by simp) _).hasFDerivAt)).fderiv
  have hslice : ∀ v : ℂ, ∀ w, fderiv ℝ (h v) (t₀, x) (0, w) =
      fderiv ℝ (fderiv ℝ (ballFun (Φ t₀))) x w (v, 0) := fun v w => by
    have h1 : HasFDerivAt (fun p => h v (t₀, p))
        ((fderiv ℝ (h v) (t₀, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℝ))) x :=
      ((hh v).differentiable (by simp) _).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t₀ x)
    have h2 : HasFDerivAt (fun p => fderiv ℝ (ballFun (Φ t₀)) p (v, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((v, 0) : ℂ × ℝ)).comp
          (fderiv ℝ (fderiv ℝ (ballFun (Φ t₀))) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ ((v, 0) : ℂ × ℝ)).hasFDerivAt.comp x
        ((((contDiff_ballFun (Φ t₀)).fderiv_right (m := ∞) (by simp)).differentiable
          (by simp) x).hasFDerivAt)
    have he : (fun p => h v (t₀, p)) = fun p => fderiv ℝ (ballFun (Φ t₀)) p (v, 0) :=
      funext fun p => fderiv_ballFun_path hΦ t₀ p (v, 0)
    rw [he] at h1
    exact (DFunLike.congr_fun (h1.unique h2) w :)
  have hinj : Injective L.toLinearMap := by
    refine (injective_iff_map_eq_zero L.toLinearMap).2 fun ⟨dt, w⟩ h0 => ?_
    change L (dt, w) = 0 at h0
    rw [hL1] at h0
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', _root_.add_apply,
      ContinuousLinearMap.smulRight_apply, Prod.mk_eq_zero, Complex.real_smul, mul_one] at h0
    obtain ⟨rfl, h12, h3⟩ := h0
    have ha : fderiv ℝ (h 1) (t₀, x) (0, w) = 0 := by
      simpa using congrArg Complex.re h12
    have hb : fderiv ℝ (h Complex.I) (t₀, x) (0, w) = 0 := by
      simpa using congrArg Complex.im h12
    rw [hslice] at ha hb
    rw [fderiv_ballFun_path hΦ] at h3
    refine Prod.ext rfl (hnd w h3 fun v => ?_)
    rw [show ((v, 0) : ℂ × ℝ) = v.re • ((1 : ℂ), (0 : ℝ)) + v.im • (Complex.I, (0 : ℝ)) by simp,
      map_add, map_smul, map_smul, ha, hb]
    simp
  let e : (ℝ × (ℂ × ℝ)) ≃L[ℝ] ℝ × (ℂ × ℝ) :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
  have hd : HasFDerivAt G (e : ℝ × (ℂ × ℝ) →L[ℝ] ℝ × (ℂ × ℝ)) (t₀, x) :=
    (hG.differentiable (by simp) _).hasFDerivAt
  let P := hG.contDiffAt.toOpenPartialHomeomorph G hd (by simp)
  have hsrc : (t₀, x) ∈ P.source := hG.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  obtain ⟨N₁, hN₁, N₂, hN₂, hsub⟩ := mem_nhds_prod_iff.1 (P.open_source.mem_nhds hsrc)
  refine ⟨N₂, hN₂, Filter.eventually_of_mem hN₁ fun t ht y τ y' τ' hy hy' hyN hy'N => ?_⟩
  have hG0 : ∀ z ρ, IsTangency (Φ t '' unitBall) z ρ → G (t, z) = (t, 0) := fun z ρ hz => by
    obtain ⟨h0, hh0, -⟩ := isTangency_image_iff.1 hz
    simp [G, h, Ψ, fderiv_ballFun_path hΦ, h0, hh0]
  exact (Prod.ext_iff.1 (P.injOn (hsub ⟨ht, hyN⟩) (hsub ⟨ht, hy'N⟩)
    ((hG0 y τ hy).trans (hG0 y' τ' hy').symm))).2

/-- Near a time, tangencies of slightly moved balls come from points near the tangencies. -/
theorem eventually_shifted_tangency_near {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (hΦ : IsDiffeoPath Φ) (V : P → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ))
    (hV : ContDiff ℝ ∞ fun q : P × (ℂ × ℝ) => V q.1 q.2)
    (hVi : ContDiff ℝ ∞ fun q : P × (ℂ × ℝ) => (V q.1).symm q.2) (hV0 : ∀ p, V 0 p = p)
    {t₀ : ℝ} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (h : ∀ x τ, IsTangency (Φ t₀ '' unitBall) x τ → x ∈ U) :
    ∀ᶠ q : ℝ × P in 𝓝 (t₀, 0), ∀ x τ,
      IsTangency ((Φ q.1).trans (V q.2) '' unitBall) x τ → (V q.2).symm x ∈ U := by
  have hV0' : ∀ p, (V 0).symm p = p := fun p =>
    (congrArg (V 0).symm (hV0 p).symm).trans ((V 0).symm_apply_apply p)
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨q, hqq, hq⟩ := exists_seq_forall_of_frequently
    (hcon.and_eventually (Metric.closedBall_mem_nhds ((t₀, 0) : ℝ × P) one_pos))
  choose hx hqball using hq
  push Not at hx
  choose x τ hxT hxU using hx
  obtain ⟨K, hK, hKmem⟩ := hΦ.exists_compact (isCompact_closedBall t₀ 1)
  have hmem : ∀ n, x n ∈ (fun p : P × (ℂ × ℝ) => V p.1 p.2) ''
      (Metric.closedBall 0 1 ×ˢ K) := fun n => by
    have hb : q n ∈ Metric.closedBall t₀ 1 ×ˢ Metric.closedBall (0 : P) 1 :=
      (closedBall_prod_same t₀ (0 : P) 1).symm ▸ hqball n
    exact ⟨((q n).2, (V (q n).2).symm (x n)),
      ⟨hb.2, hKmem _ hb.1 _ (isTangency_image_iff.1 (hxT n)).1.le⟩, (V _).apply_symm_apply _⟩
  obtain ⟨z, -, k, hk, hlim⟩ := (((isCompact_closedBall _ _).prod hK).image
    hV.continuous).tendsto_subseq hmem
  have hqk := hqq.comp hk.tendsto_atTop
  have hl : Tendsto (fun n => ((q (k n)).1, ((q (k n)).2, x (k n)))) atTop (𝓝 (t₀, (0, z))) :=
    ((continuous_fst.tendsto _).comp hqk).prodMk_nhds
      (((continuous_snd.tendsto _).comp hqk).prodMk_nhds hlim)
  set Ψ : ℝ × (P × (ℂ × ℝ)) → ℝ := fun p => ballFun (Φ p.1) ((V p.2.1).symm p.2.2)
  have hpair : ContDiff ℝ ∞ fun p : ℝ × (P × (ℂ × ℝ)) => (p.1, (V p.2.1).symm p.2.2) :=
    contDiff_fst.prodMk (hVi.comp contDiff_snd)
  have hΨ : ContDiff ℝ ∞ Ψ := (hΦ.contDiff_ballFun.comp hpair :)
  have hsl : ∀ (p : ℝ × (P × (ℂ × ℝ))) (v : ℂ × ℝ),
      fderiv ℝ Ψ p (0, (0, v)) = fderiv ℝ (ballFun ((Φ p.1).trans (V p.2.1))) p.2.2 v :=
    fun p v => by
      have h₁ : HasFDerivAt (fun w : ℂ × ℝ => (p.1, (p.2.1, w)))
          ((ContinuousLinearMap.inr ℝ ℝ (P × (ℂ × ℝ))).comp
            (ContinuousLinearMap.inr ℝ P (ℂ × ℝ))) p.2.2 :=
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 (p.2.1, p.2.2)).comp p.2.2
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.2.1 p.2.2)
      have h₂ : HasFDerivAt Ψ (fderiv ℝ Ψ p) (p.1, (p.2.1, p.2.2)) :=
        (hΨ.differentiable (by simp) p).hasFDerivAt
      have e : ballFun ((Φ p.1).trans (V p.2.1)) = Ψ ∘ fun w => (p.1, (p.2.1, w)) :=
        funext fun w => rfl
      have h : HasFDerivAt (Ψ ∘ fun w => (p.1, (p.2.1, w))) _ p.2.2 :=
        HasFDerivAt.comp p.2.2 h₂ h₁
      rw [e, h.fderiv]
      rfl
  have lim : ∀ g : ℝ × (P × (ℂ × ℝ)) → ℝ, Continuous g →
      (∀ n, g ((q n).1, ((q n).2, x n)) = 0) → g (t₀, (0, z)) = 0 := fun g hg h0 =>
    tendsto_nhds_unique ((hg.tendsto _).comp hl)
      (tendsto_const_nhds.congr fun n => (h0 (k n)).symm)
  have he : ballFun ((Φ t₀).trans (V 0)) = ballFun (Φ t₀) := funext fun p =>
    (congrArg (fun a => Canon.Alexander.sqNorm ((Φ t₀).symm a) - 1) (hV0' p) :)
  have h0 : ballFun (Φ t₀) z = 0 :=
    (congrFun he z).symm.trans (lim Ψ hΨ.continuous fun n => (isTangency_image_iff.1 (hxT n)).1)
  have hh : ∀ v : ℂ, fderiv ℝ (ballFun (Φ t₀)) z (v, 0) = 0 := fun v => by
    have h1 := lim (fun p => fderiv ℝ Ψ p (0, (0, (v, 0))))
      ((hΨ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (fun n => (hsl _ _).trans ((isTangency_image_iff.1 (hxT n)).2.1 v))
    rwa [hsl, he] at h1
  have hz : IsTangency (Φ t₀ '' unitBall) z (fderiv ℝ (ballFun (Φ t₀)) z (0, 1)) :=
    isTangency_image_iff.2 ⟨h0, hh, mul_self_pos.2 fun hv =>
      fderiv_ballFun_ne_zero _ h0 (ContinuousLinearMap.ext fun v => by
        rw [show v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) by simp, map_add, map_smul, hh, hv]
        simp)⟩
  have hlim2 : Tendsto (fun n => (V (q (k n)).2).symm (x (k n))) atTop (𝓝 z) := by
    have := (hVi.continuous.tendsto ((0 : P), z)).comp ((continuous_snd.tendsto _).comp hl)
    rwa [hV0'] at this
  exact hU.isClosed_compl.mem_of_tendsto hlim2 (.of_forall fun n => hxU (k n)) (h z _ hz)

/-- Off a neighbourhood of the tangencies of one ball there are none at nearby times. -/
theorem eventually_near_tangency (hΦ : IsDiffeoPath Φ) {t₀ : ℝ} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (h : ∀ x τ, IsTangency (Φ t₀ '' unitBall) x τ → x ∈ U) :
    ∀ᶠ t in 𝓝 t₀, ∀ x τ, IsTangency (Φ t '' unitBall) x τ → x ∈ U := by
  have hnear := eventually_shifted_tangency_near hΦ
    (fun _ : ℝ => Diffeomorph.refl (modelWithCornersSelf ℝ (ℂ × ℝ)) (ℂ × ℝ) ∞) contDiff_snd
    contDiff_snd (fun p => rfl) hU h
  filter_upwards [(Continuous.prodMk_left (0 : ℝ)).tendsto t₀ |>.eventually hnear] with t ht x τ hx
  exact ht x τ (by rw [image_trans]; simpa using hx)

/-- **Shifts at the tangencies of one ball of a path.** -/
theorem exists_shifts (hΦ : IsDiffeoPath Φ) {t₀ : ℝ}
    (hfin : {x | ∃ τ, IsTangency (Φ t₀ '' unitBall) x τ}.Finite) {N : Set (ℂ × ℝ)}
    (hN : IsOpen N) (hTN : ∀ x τ, IsTangency (Φ t₀ '' unitBall) x τ → x ∈ N) :
    ∃ (T : Finset (ℂ × ℝ)) (r σ : ℝ) (V : (T → ℝ) → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)),
      (∀ x, x ∈ T ↔ ∃ τ, IsTangency (Φ t₀ '' unitBall) x τ) ∧ 0 < r ∧ 0 < σ ∧ σ ≤ r ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * r < dist i j) ∧
      ContDiff ℝ ∞ (fun q : (T → ℝ) × (ℂ × ℝ) => V q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : (T → ℝ) × (ℂ × ℝ) => (V q.1).symm q.2) ∧
      (∀ p, V 0 p = p) ∧ (∀ s p, (V s p).1 = p.1) ∧ (∀ s, ∀ p ∉ N, V s p = p) ∧
      (∃ C, IsCompact C ∧ ∀ s, ∀ p ∉ C, V s p = p) ∧
      (∀ s : T → ℝ, ‖s‖ ≤ σ → ∀ i : T, ∀ p, dist p (i : ℂ × ℝ) < r →
        V s p = (p.1, p.2 + s i)) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ s : T → ℝ, ‖s‖ ≤ σ → ∀ x τ,
        IsTangency ((Φ t).trans (V s) '' unitBall) x τ ↔
          ∃ i : T, ∃ y, IsTangency (Φ t '' unitBall) y τ ∧ dist y (i : ℂ × ℝ) < r ∧
            x = (y.1, y.2 + s i) := by
  classical
  set T := hfin.toFinset
  have hT : ∀ x, x ∈ T ↔ ∃ τ, IsTangency (Φ t₀ '' unitBall) x τ := fun x => hfin.mem_toFinset
  obtain ⟨r₀, V, Vi, hr₀, hV, hVi, hl, hr, hV0, hfst, hout, hC, hshift⟩ :=
    exists_pointShifts T hN fun x hx => by
      obtain ⟨τ, hτ⟩ := (hT x).1 hx
      exact hTN x τ hτ
  obtain ⟨R, hR, hsep⟩ : ∃ R > 0, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * R < dist i j := by
    have h0 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * R < dist i j :=
      T.eventually_all.2 fun i _ => T.eventually_all.2 fun j _ => by
        by_cases hij : i = j
        · exact .of_forall fun _ h => absurd hij h
        · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (half_pos (dist_pos.2 hij)))]
            with R hR _
          linarith
    obtain ⟨R, hR, hR0⟩ := (h0.and self_mem_nhdsWithin).exists
    exact ⟨R, hR0, hR⟩
  let D : (T → ℝ) → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun s =>
    { toEquiv := ⟨V s, Vi s, hl s, hr s⟩
      contMDiff_toFun := (hV.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hVi.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  set r := min r₀ R
  have hrpos : 0 < r := lt_min hr₀ hR
  set U : Set (ℂ × ℝ) := ⋃ i : T, Metric.ball (i : ℂ × ℝ) r
  have hU : IsOpen U := isOpen_iUnion fun i => Metric.isOpen_ball
  have hnear := eventually_shifted_tangency_near hΦ D hV hVi hV0 hU fun x τ hx =>
    mem_iUnion.2 ⟨⟨x, (hT x).2 ⟨τ, hx⟩⟩, Metric.mem_ball_self hrpos⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  refine ⟨T, r, min (δ / 2) r, D, hT, hrpos, lt_min (half_pos hδ) hrpos, min_le_right _ _,
    fun i hi j hj hij => lt_of_le_of_lt (by linarith [min_le_right r₀ R]) (hsep i hi j hj hij),
    hV, hVi, hV0, hfst, hout, hC, fun s hs i p hp => hshift s
      (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) i p
      (hp.le.trans (min_le_left _ _)), ?_⟩
  filter_upwards [Metric.ball_mem_nhds t₀ (half_pos hδ)] with t ht s hs x τ
  have htr : ∀ (i : T) (y : ℂ × ℝ), dist y (i : ℂ × ℝ) < r →
      (IsTangency ((Φ t).trans (D s) '' unitBall) (y.1, y.2 + s i) τ ↔
        IsTangency (Φ t '' unitBall) y τ) := fun i y hy => by
    rw [image_trans, show ((y.1, y.2 + s i) : ℂ × ℝ) = y + (0, s i) by simp [Prod.ext_iff]]
    refine isTangency_image_translate ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hy)] with p hp
    show V s p = p + (0, s i)
    rw [hshift s (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) i p
      ((Metric.mem_ball.1 hp).le.trans (min_le_left _ _))]
    simp [Prod.ext_iff]
  constructor
  · intro hx
    have hU' : Vi s x ∈ U := hball (t, s) (by
      rw [← ball_prod_same]
      exact ⟨Metric.ball_subset_ball (half_le_self hδ.le) ht,
        mem_ball_zero_iff.2 (hs.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))⟩) x τ hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hU'
    have hxy : x = ((Vi s x).1, (Vi s x).2 + s i) := by
      conv_lhs => rw [← hr s x]
      exact hshift s (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) i _
        ((Metric.mem_ball.1 hi).le.trans (min_le_left _ _))
    exact ⟨i, Vi s x, (htr i _ hi).1 (by rw [← hxy]; exact hx), hi, hxy⟩
  · rintro ⟨i, y, hy, hyi, rfl⟩
    exact (htr i y hyi).2 hy

end HandleCalculus.Gamma4

end
