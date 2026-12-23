/-
Weak solutions of the equations which orient monopoles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndGrowth
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LocalRegularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.SupBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowPaths
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame

/-!
# Slow solutions

The operators which orient monopoles act on slow paths of sections.  Here a weak solution with a
slow right hand side is a slow path, if it grows at most like a small exponential early and the
limit of the operators has no imaginary eigenvalue late.

## Main results

* `FurtherProofs.MonopoleKnot.exists_norm_apply_le_exp`: late, the values of a solution decay with
  the square means and the right hand side.
* `FurtherProofs.MonopoleKnot.exists_slowSections_eq`: weak solutions are slow paths.
-/

open Asymptotics Filter Manifold Module Set UniformSpace
open FarTopology.InstantonClosed
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot
open SeibergWitten (direction)
open SpectralFlow (RegularOperator SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- **Late**, solutions decay faster than an exponential with the right hand side, if the limit of
the operators has no eigenvalue with this real part. -/
private theorem exists_isBigO_exp {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T Q' : End ℝ S} (hT : RegularOperator T) {B : ℝ → Completion S →L[ℝ] Completion S}
    {B₁ : Completion S →L[ℝ] Completion S} {δ r : ℝ} {f x : ℝ → Completion S}
    (hQ' : ∀ (x : Completion S) (v : S), ⟪B₁ x, (v : Completion S)⟫ = ⟪x, (Q' v : Completion S)⟫)
    (hgap : ∀ τ x y, IsWeakEigenvector (-T + Q') δ τ x y → x = 0 ∧ y = 0)
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f x) (hB : Continuous B) (hf : Continuous f)
    (hx : Continuous x) (hB₁ : Tendsto B atTop (𝓝 B₁))
    (hx' : x =O[atTop] fun t => Real.exp (-δ * t)) (hr : δ < r)
    (hf' : f =O[atTop] fun t => Real.exp (-r * t)) :
    ∃ r' > δ, r' ≤ r ∧ x =O[atTop] fun t => Real.exp (-r' * t) := by
  obtain ⟨γ, hγ, h⟩ := hT.exists_isBigO_atTop (B₀ := B₁ - δ • ContinuousLinearMap.id ℝ _)
    (Q' := Q' - δ • LinearMap.id) (fun x v => by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, Completion.coe_sub, Completion.coe_smul,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hQ'])
    fun τ x y h => hgap τ x y fun v => by
      have h1 := h v
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, Completion.coe_add, Completion.coe_sub, Completion.coe_smul,
        inner_add_right, inner_sub_right, real_inner_smul_right] at h1 ⊢
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  set κ := min (r - δ) γ
  have hκ : 0 < κ := lt_min (sub_pos.2 hr) hγ
  have he (c : ℝ) {g : ℝ → Completion S} {a : ℝ} (hg : g =O[atTop] fun t => Real.exp (a * t)) :
      (fun t => Real.exp (c * t) • g t) =O[atTop] fun t => Real.exp ((c + a) * t) := by
    simpa only [smul_eq_mul, ← Real.exp_add, ← add_mul] using
      (isBigO_refl (fun t => Real.exp (c * t)) atTop).smul hg
  have hle {a b : ℝ} (hab : a ≤ b) :
      (fun t => Real.exp (a * t)) =O[atTop] fun t => Real.exp (b * t) :=
    IsBigO.of_bound 1 ((eventually_ge_atTop 0).mono fun t ht => by
      simpa using mul_le_mul_of_nonneg_right hab ht)
  have hc : Continuous fun t => Real.exp (δ * t) := by fun_prop
  have h1 := he (-δ) (h (hw.expSmul (φ := fun t => δ * t) (d := fun _ => δ) fun t => by
      simpa using (hasDerivAt_id t).const_mul δ) (hB.sub continuous_const) (hc.smul hf)
    (hc.smul hx) (hB₁.sub tendsto_const_nhds) ((he δ hx').trans (hle (by linarith))) κ
    (min_le_right _ _) ((he δ hf').trans (hle (by linarith [min_le_left (r - δ) γ]))) (κ / 2)
    (half_lt_self hκ))
  refine ⟨δ + κ / 2, by linarith, by linarith [min_le_left (r - δ) γ], ?_⟩
  refine (h1.congr_right fun t => by ring_nf).congr_left fun t => ?_
  rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

variable {Y : Type*} [TopologicalSpace Y]

/-- Exponential bounds far out hold on the whole half line. -/
private theorem exists_forall_norm_le [CompactSpace Y] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {P : ℝ → Y → V} (hP : Continuous fun z : ℝ × Y => P z.1 z.2) {r C : ℝ}
    (h : ∀ᶠ t in atTop, ∀ y, ‖P t y‖ ≤ C * Real.exp (-r * t)) :
    ∃ D, ∀ t ≥ 0, ∀ y, ‖P t y‖ ≤ D * Real.exp (-r * t) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have h1 : Continuous fun z : ℝ × Y => Real.exp (r * z.1) • P z.1 z.2 := by fun_prop
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (h1.continuousOn (s := Icc 0 N ×ˢ univ))
  refine ⟨max C D, fun t ht y => ?_⟩
  rcases le_total N t with h2 | h2
  · exact (hN t h2 y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h3 := (hD (t, y) ⟨⟨ht, h2⟩, mem_univ y⟩).trans (le_max_right C D)
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp] at h3
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h3

/-- Late properties hold in unit intervals around late times. -/
private theorem eventually_atTop_near {Q : ℝ → Prop} (h : ∀ᶠ s in atTop, Q s) :
    ∀ᶠ t in atTop, ∀ s, |s - t| ≤ 1 → Q s := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (N + 1)] with t ht s hs
  exact hN s (by linarith [(abs_le.1 hs).1])

/-- Early properties hold in unit intervals around early times. -/
private theorem eventually_atBot_near {Q : ℝ → Prop} (h : ∀ᶠ s in atBot, Q s) :
    ∀ᶠ t in atBot, ∀ s, |s - t| ≤ 1 → Q s := by
  obtain ⟨N, hN⟩ := eventually_atBot.1 h
  filter_upwards [eventually_le_atBot (N - 1)] with t ht s hs
  exact hN s (by linarith [(abs_le.1 hs).2])

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

variable [T2Space Y] [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  (hT : SolvableOperator (freeOperator (he := he) hn))

include hu hu0 in
/-- The values of a solution are bounded far out by the square means and the right hand side. -/
private theorem exists_eventually_norm_apply_le {K : ℝ → End ℝ (FrameFields he SpinorPair)}
    {B : ℝ →ᵇ Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hK : IsOrderZero hT K B) : ∃ C, ∀ {l : Filter ℝ},
      (∀ {Q : ℝ → Prop}, (∀ᶠ s in l, Q s) → ∀ᶠ t in l, ∀ s, |s - t| ≤ 1 → Q s) →
      ∀ {p f : ℝ → FrameFields he SpinorPair}, IsSmoothFamily (fun t => ⇑(p t)) →
        IsSmoothFamily (fun t => ⇑(f t)) → SolvesPath (freeOperator hn) K f p → ∀ {r D : ℝ},
          (∀ᶠ s in l, ‖p s‖ ≤ D * Real.exp (-r * s) ∧ ∀ y, ‖f s y‖ ≤ D * Real.exp (-r * s)) →
          ∀ᶠ t in l, ∀ y, ‖p t y‖ ≤ C * (|D| * Real.exp |r|) * Real.exp (-r * t) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  obtain ⟨A, hA, hD⟩ := exists_coe_freeOperator (e := e) hu hu0 hn
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨M, hM⟩ : ∃ M, ∀ s v, ‖K s v‖ ≤ M * ‖v‖ ∧
      jetNorm e.toFun 1 ⇑(K s v) ≤ M * jetNorm e.toFun 1 ⇑v := by
    obtain ⟨c₀, -, h0⟩ := hK.exists_norm_embed_le 0
    obtain ⟨c₁, hc₁, h1⟩ := hK.exists_norm_embed_le 1
    obtain ⟨a, ha⟩ := hJ.exists_jetNorm_le 1
    obtain ⟨b, hb⟩ := hJ.exists_norm_embed_le 1
    refine ⟨max c₀ (|a| * (c₁ * |b|)), fun s v => ⟨?_, ?_⟩⟩
    · have h2 := h0 s v
      rw [hT.embed_zero, hT.embed_zero, Completion.norm_coe, Completion.norm_coe] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
    · have h2 : 0 ≤ jetNorm e.toFun 1 ⇑v := jetNorm_nonneg 1 _
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h2)
      calc jetNorm e.toFun 1 ⇑(K s v) ≤ a * ‖hT.embed 1 (K s v)‖ := ha _
        _ ≤ |a| * (c₁ * (|b| * jetNorm e.toFun 1 ⇑v)) := by
          refine mul_le_mul (le_abs_self a) ((h1 s v).trans ?_) (norm_nonneg _) (abs_nonneg a)
          exact mul_le_mul_of_nonneg_left ((hb v).trans
            (mul_le_mul_of_nonneg_right (le_abs_self b) h2)) hc₁.le
        _ = |a| * (c₁ * |b|) * jetNorm e.toFun 1 ⇑v := by ring
  obtain ⟨C, hC⟩ := exists_norm_le_of_solvesPath isCliffordSystem_neg_sliceSymbol hA hD hT M
  refine ⟨C, fun {l} hl {p f} hp hf hsol {r D} h => ?_⟩
  filter_upwards [hl h] with t ht y
  refine (hC K p _ t (|D| * Real.exp |r| * Real.exp (-r * t)) hM hp hf hsol (fun s hs => ?_)
    y).trans_eq (by ring)
  have h1 : D * Real.exp (-r * s) ≤ |D| * Real.exp |r| * Real.exp (-r * t) := by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_abs_self D) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg D)
    have h2 : |r * (t - s)| ≤ |r| := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_of_le_one_right (abs_nonneg r) hs
    linarith [(abs_le.1 h2).2]
  exact ⟨(ht s hs).1.trans h1, fun y => ((ht s hs).2 y).trans h1⟩

include hu hu0 in
/-- **Late**, the values of a solution decay with the square means and the right hand side. -/
theorem exists_norm_apply_le_exp {K : ℝ → End ℝ (FrameFields he SpinorPair)}
    {B : ℝ →ᵇ Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hK : IsOrderZero hT K B) {p f : ℝ → FrameFields he SpinorPair}
    (hp : IsSmoothFamily fun t => ⇑(p t)) (hf : IsSmoothFamily fun t => ⇑(f t))
    (hsol : SolvesPath (freeOperator hn) K f p) {r D : ℝ}
    (h : ∀ᶠ s in atTop, ‖p s‖ ≤ D * Real.exp (-r * s) ∧ ∀ y, ‖f s y‖ ≤ D * Real.exp (-r * s)) :
    ∃ C, ∀ t ≥ 0, ∀ y, ‖p t y‖ ≤ C * Real.exp (-r * t) := by
  obtain ⟨C, hC⟩ := exists_eventually_norm_apply_le hu hu0 hT hK
  exact exists_forall_norm_le hp.continuous (hC eventually_atTop_near hp hf hsol h)

include hu hu0 in
/-- **Weak solutions with a slow right hand side are slow paths.** -/
theorem exists_slowSections_eq
    (B₀ : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)) :
    ∃ η₀ > 0, ∀ {K : ℝ → End ℝ (FrameFields he SpinorPair)}
      {B : ℝ →ᵇ Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
      {B₁ : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
      {Q' : End ℝ (FrameFields he SpinorPair)} {δ η : ℝ},
      IsOrderZero hT K B → Tendsto B atBot (𝓝 B₀) → Tendsto B atTop (𝓝 B₁) →
      (∀ x (v : FrameFields he SpinorPair),
        ⟪B₁ x, (v : Completion (FrameFields he SpinorPair))⟫ = ⟪x, (Q' v : Completion _)⟫) →
      (∀ τ x y, IsWeakEigenvector (-freeOperator hn + Q') δ τ x y → x = 0 ∧ y = 0) →
      0 < η → η ≤ η₀ → ∀ (f : slowPaths Y δ) (x : ℝ → Completion (FrameFields he SpinorPair)),
        x ∈ weightedBounded (weightExponent η δ) →
        IsWeak toCompletion (-(toCompletion ∘ₗ freeOperator hn)) B
          (fun t => (slowSections he δ f t : Completion _)) x →
        ∃ v : slowPaths Y δ, (∀ t, (slowSections he δ v t : Completion _) = x t) ∧
          SolvesPath (freeOperator hn) K (slowSections he δ f) (slowSections he δ v) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  obtain ⟨η₀, hη₀, hbot⟩ := hT.toRegularOperator.exists_isBigO_atBot B₀
  refine ⟨η₀, hη₀, fun {K B B₁ Q' δ η} hK hB₀ hB₁ hQ' hgap hη hηη₀ f x ⟨hxc, C, hC⟩ hw => ?_⟩
  obtain ⟨hfs, ⟨r, hr, Cf, hCf⟩, hfe⟩ := (mem_range_slowSections_iff e.isFrame δ).1 ⟨f, rfl⟩
  have hfs' := (hJ.isSmoothFamily_iff hcore).1 hfs
  obtain ⟨p, hp, hsol, hpx⟩ := hK.exists_contDiff hcore hfs' hxc hw
  have hps := (hJ.isSmoothFamily_iff hcore).2 hp
  have hfc : Continuous fun t => (slowSections e.isFrame δ f t :
    Completion (FrameFields e.isFrame SpinorPair)) := (hfs' 0).continuous
  have hpn (t : ℝ) : ‖p t‖ = ‖x t‖ := by rw [← hpx, Completion.norm_coe]
  have hxn (t : ℝ) : ‖x t‖ ≤ |C| * Real.exp (-weightExponent η δ t) := by
    have h1 := (hC t).trans (le_abs_self C)
    rwa [norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_comm, ← le_div_iff₀ (Real.exp_pos _),
      div_eq_mul_inv, ← Real.exp_neg] at h1
  have hfn {l : Filter ℝ} {C r : ℝ} (h : ∀ᶠ t in l, ∀ y, ‖slowSections e.isFrame δ f t y‖ ≤
      C * Real.exp (-r * t)) : (fun t => (slowSections e.isFrame δ f t :
        Completion (FrameFields e.isFrame SpinorPair))) =O[l] fun t => Real.exp (-r * t) := by
    refine IsBigO.of_bound (√((frameVolume e.toFun).real univ) * |C|) (h.mono fun t ht => ?_)
    rw [Completion.norm_coe, Real.norm_eq_abs, Real.abs_exp, mul_assoc]
    exact norm_le_of_forall_norm_le (by positivity) fun y => (ht y).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  -- the bounds of the square means
  have hlate : ∃ r' > δ, ∃ D, ∀ᶠ s in atTop, ‖p s‖ ≤ D * Real.exp (-r' * s) ∧
      ∀ y, ‖slowSections e.isFrame δ f s y‖ ≤ D * Real.exp (-r' * s) := by
    have h1 : x =O[atTop] fun t => Real.exp (-δ * t) := by
      refine IsBigO.of_bound (|C| * Real.exp |δ|) ((eventually_ge_atTop 0).mono fun t ht => ?_)
      rw [Real.norm_eq_abs, Real.abs_exp, mul_assoc, ← Real.exp_add]
      refine (hxn t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg C))
      have h2 := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := η) (b := δ) ht)
      linarith
    obtain ⟨r', hr', hrr', h2⟩ := exists_isBigO_exp hT.toRegularOperator hQ' hgap hw B.continuous
      hfc hxc hB₁ h1 hr (hfn ((eventually_ge_atTop 0).mono hCf))
    obtain ⟨D, hD'⟩ := h2.bound
    refine ⟨r', hr', max D |Cf|, ?_⟩
    filter_upwards [hD', eventually_ge_atTop 0] with t ht ht0
    rw [Real.norm_eq_abs, Real.abs_exp, ← hpn] at ht
    refine ⟨ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun y =>
      (hCf t ht0 y).trans ?_⟩
    refine mul_le_mul ((le_abs_self Cf).trans (le_max_right _ _)) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le ((abs_nonneg Cf).trans (le_max_right _ _))
    exact mul_le_mul_of_nonneg_right (neg_le_neg hrr') ht0
  have hearly (ε : ℝ) (hε : 0 < ε) : ∃ D, ∀ᶠ s in atBot, ‖p s‖ ≤ D * Real.exp (-ε * s) ∧
      ∀ y, ‖slowSections e.isFrame δ f s y‖ ≤ D * Real.exp (-ε * s) := by
    have h1 : x =O[atBot] fun t => Real.exp (-η₀ * t) := by
      refine IsBigO.of_bound (|C| * Real.exp |η|) ((eventually_le_atBot 0).mono fun t ht => ?_)
      rw [Real.norm_eq_abs, Real.abs_exp, mul_assoc, ← Real.exp_add]
      refine (hxn t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg C))
      have h2 := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := η) (b := δ) ht)
      nlinarith
    obtain ⟨D, hD'⟩ := (hbot hw B.continuous hfc hxc hB₀ (fun ε hε => hfn (C := (hfe ε hε).choose)
      ((eventually_le_atBot 0).mono (hfe ε hε).choose_spec)) h1 ε hε).bound
    obtain ⟨D₁, hD₁⟩ := hfe ε hε
    refine ⟨max D D₁, ?_⟩
    filter_upwards [hD', eventually_le_atBot 0] with t ht ht0
    rw [Real.norm_eq_abs, Real.abs_exp, ← hpn] at ht
    exact ⟨ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun y =>
      (hD₁ t ht0 y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩
  -- the bounds of the values
  obtain ⟨C', hC'⟩ := exists_eventually_norm_apply_le hu hu0 hT hK
  have hpc : Continuous fun z : ℝ × Y => p z.1 z.2 := hps.continuous
  obtain ⟨v, rfl⟩ : p ∈ LinearMap.range (slowSections e.isFrame δ) := by
    refine (mem_range_slowSections_iff e.isFrame δ).2 ⟨hps, ?_, fun ε hε => ?_⟩
    · obtain ⟨r', hr', D, hD'⟩ := hlate
      exact ⟨r', hr', exists_norm_apply_le_exp hu hu0 hT hK hps hfs hsol hD'⟩
    · obtain ⟨D, hD'⟩ := hearly ε hε
      obtain ⟨D', h1⟩ := exists_forall_norm_le (P := fun t => ⇑(p (-t))) (r := -ε)
        (C := C' * (|D| * Real.exp |ε|)) (hpc.comp (continuous_fst.neg.prodMk continuous_snd))
        ((tendsto_neg_atTop_atBot.eventually
          (hC' eventually_atBot_near hps hfs hsol hD')).mono fun t ht y => by simpa using ht y)
      exact ⟨D', fun t ht y => by simpa using h1 (-t) (by simpa using ht) y⟩
  exact ⟨v, hpx, hsol⟩

end FurtherProofs.MonopoleKnot
