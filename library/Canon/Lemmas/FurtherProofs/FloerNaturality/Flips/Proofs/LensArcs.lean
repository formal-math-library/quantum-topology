/-
Doubles of arcs on the boundary of the complement of a lens.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.FoldRoots
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensCurves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.DyingLoops

/-!
# Doubles of arcs

A circle of the surface which crosses the hole of a lens once leaves an arc over which the lens
lies. The double of this arc is a circle on the boundary of the lens, and it bounds the part of the
lens over the arc.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_double`: doubles of arcs.
-/

noncomputable section

open CategoryTheory Set Filter Metric Canon FloerAnalysis FurtherTheory.FloerNaturality
open Function (Periodic)
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality.SideReading.Lens

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {R : SideReading S T} {V : BasedSide X} (L : R.Lens V)

/-- Vectors of the plane span it when their images under a linear map are those of multiples of such
vectors under an injective one. -/
private theorem span_pair_eq_top {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (hE : Module.finrank ℝ E = 2) {A B : E →ₗ[ℝ] F} (hB : Function.Injective B)
    {g g' u v : E} {k : ℝ} (hk : k ≠ 0) (hu : A u = B g) (hv : A v = k • B g')
    (h : Submodule.span ℝ {g, g'} = ⊤) : Submodule.span ℝ {u, v} = ⊤ := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  have hg : LinearIndependent ℝ ![g, g'] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank
      (by rw [Matrix.range_cons_cons_empty, h]) (by simp [hE])
  rw [← Matrix.range_cons_cons_empty u v ![]]
  refine LinearIndependent.span_eq_top_of_card_eq_finrank' (LinearIndependent.pair_iff.2
    fun s t hst => ?_) (by simp [hE])
  have h1 : s • g + (t * k) • g' = 0 := hB (by
    rw [map_zero, map_add, map_smul, map_smul, ← hu, mul_smul, ← hv, ← map_smul, ← map_smul,
      ← map_add, hst, map_zero])
  obtain ⟨h2, h3⟩ := LinearIndependent.pair_iff.1 hg _ _ h1
  exact ⟨h2, (mul_eq_zero.1 h3).resolve_right hk⟩

/-- The velocity of a circle after a change of the parameter. -/
private theorem differential_comp_param {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (β : SimpleClosedCurve (𝓡 2) F) {p : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (t : ℝ) :
    differential 𝓘(ℝ, ℝ) (𝓡 2) (β.toFun ∘ p) t 1 = deriv p t • β.velocity (p t) := by
  have h : differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p t 1 = deriv p t • 1 := by
    rw [differential, mfderiv_eq_fderiv, smul_eq_mul, mul_one]
    exact fderiv_apply_one_eq_deriv
  rw [differential_comp (β.contMDiff_toFun.mdifferentiable (by simp) (p t))
    (hp.contMDiff.mdifferentiable (by simp) t), ContinuousLinearMap.comp_apply, h, map_smul]
  rfl

/-- The height over the edge along a circle that crosses the hole once. -/
private theorem exists_heightFactor {β : SimpleClosedCurve (𝓡 2) (R.surface V)}
    (hβ : ∀ t, L.height (β t) = -L.fold 1 → deriv (fun s => L.height (β s)) t ≠ 0) {b : ℝ}
    (hb : b ∈ Ioo (0 : ℝ) 1)
    (hβb : ∀ t ∈ Ico (0 : ℝ) 1, (-L.fold 1 ≤ L.height (β t) ↔ t ≤ b)) :
    ∃ W : ℝ → ℝ, ContDiff ℝ ∞ W ∧
      (∀ s, L.fold 1 + L.height (β s) = s * (b - s) * W s) ∧ ∀ s ∈ Icc 0 b, 0 < W s := by
  have hh : ContDiff ℝ ∞ fun s => L.height (β s) :=
    (L.isLensHeight.isMorseFunction.1.comp β.contMDiff_toFun).contDiff
  have hβ1 : Periodic β 1 := β.periodic
  set r : ℝ → ℝ := fun s => L.fold 1 + L.height (β s) with hrdef
  have hr : ContDiff ℝ ∞ r := contDiff_const.add hh
  have hrd : ∀ s, deriv r s = deriv (fun s => L.height (β s)) s := fun s => by
    rw [hrdef, deriv_const_add]
  have hr1 : ∀ s, r (s + 1) = r s := fun s => by simp only [hrdef, hβ1 s]
  have hnonneg : ∀ s ∈ Icc 0 b, 0 ≤ r s := fun s hs => by
    linarith [(hβb s ⟨hs.1, hs.2.trans_lt hb.2⟩).2 hs.2]
  have hneg : ∀ s ∈ Ioo b 1, r s < 0 := fun s hs => by
    have := (hβb s ⟨(hb.1.trans hs.1).le, hs.2⟩).not.2 hs.1.not_ge
    simp only [hrdef]
    linarith
  have hle : Icc b 1 ⊆ {s | r s ≤ 0} := closure_Ioo hb.2.ne ▸
    closure_minimal (fun s hs => (hneg s hs).le) (isClosed_le hr.continuous continuous_const)
  have h0 : r 0 = 0 := le_antisymm (by simpa [← hr1 0] using hle ⟨hb.2.le, le_rfl⟩)
    (hnonneg 0 ⟨le_rfl, hb.1.le⟩)
  have h1 : r b = 0 := le_antisymm (hle ⟨le_rfl, hb.2.le⟩) (hnonneg b ⟨hb.1.le, le_rfl⟩)
  have hd : ∀ s, r s = 0 → deriv r s ≠ 0 := fun s hs => by
    rw [hrd]
    exact hβ s (by simp only [hrdef] at hs; linarith)
  refine exists_eq_mul_mul hr hb.1 h0 h1 (hd 0 h0) (hd b h1) fun s hs =>
    (hnonneg s (Ioo_subset_Icc_self hs)).lt_of_ne fun h => hd s h.symm (IsLocalMin.deriv_eq_zero ?_)
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  rw [← h]
  exact hnonneg t (Ioo_subset_Icc_self ht)

/-- **Doubles of arcs.** A circle of the surface which crosses the hole once gives a circle on
the double, over the rest of it, which bounds in the lens. -/
theorem exists_double {β : SimpleClosedCurve (𝓡 2) (R.surface V)}
    (hw : (R.surface V).point ∉ β.range)
    (hβ : ∀ t, L.height (β t) = -L.fold 1 → deriv (fun s => L.height (β s)) t ≠ 0)
    {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hβb : ∀ t ∈ Ico (0 : ℝ) 1,
      (-L.fold 1 ≤ L.height (β t) ↔ t ≤ b)) :
    ∃ δ : SimpleClosedCurve (𝓡 2) (R.surface L.side), (R.surface L.side).point ∉ δ.range ∧
      δ.range = {y | ∃ x ∈ β.range, ∃ t ∈ Icc (-4 : ℝ) 4,
        R.incl L.side y = L.flow t (R.incl V x)} ∧
      (T.upper (R.pair L.side)).Bounds δ ∧
      ∀ {γ : SimpleClosedCurve (𝓡 2) (R.surface V)}
        {γ' : SimpleClosedCurve (𝓡 2) (R.surface L.side)}, (∀ t, 0 < L.height (γ t)) →
        (∀ t, R.incl L.side (γ' t) = L.flow (2 + 2 * L.height (γ t)) (R.incl V (γ t))) →
          γ.IsTransverse β → γ'.IsTransverse δ := by
  obtain ⟨W, hW, hrW, hWpos⟩ := L.exists_heightFactor hβ hb hβb
  obtain ⟨w, hws, hwm, hw0, hwd, hwa, hwsurj⟩ := L.isFold.exists_root
  have hh : ContDiff ℝ ∞ fun s => L.height (β s) :=
    (L.isLensHeight.isMorseFunction.1.comp β.contMDiff_toFun).contDiff
  have hΦ := L.isCollared.isFlowOf
  -- the disc
  set σ : ℂ → ℝ := fun z => b * (1 - z.re) / 2 with hσ
  set ν : ℂ → ℝ := fun z => b / 2 * z.im * √(W (σ z)) with hν
  set τ : ℂ → ℝ := fun z => 1 + w (ν z) + L.height (β (σ z)) with hτ
  have hσI : ∀ z : ℂ, ‖z‖ ≤ 1 → σ z ∈ Icc 0 b := fun z hz => by
    have h := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
    constructor <;> simp only [hσ] <;> nlinarith [hb.1, h.1, h.2]
  have hfold : ∀ z : ℂ, ‖z‖ ≤ 1 → L.fold (τ z - L.height (β (σ z))) + L.height (β (σ z)) =
      b ^ 2 / 4 * (1 - ‖z‖ ^ 2) * W (σ z) := fun z hz => by
    have h1 : ν z ^ 2 = b ^ 2 / 4 * z.im ^ 2 * W (σ z) := by
      rw [hν, mul_pow, Real.sq_sqrt (hWpos _ (hσI z hz)).le]
      ring
    have h2 := hrW (σ z)
    have h3 : σ z * (b - σ z) = b ^ 2 / 4 * (1 - z.re ^ 2) := by simp only [hσ]; ring
    rw [h3] at h2
    rw [show τ z - L.height (β (σ z)) = 1 + w (ν z) by simp only [hτ]; ring, hwa, h1,
      Complex.sq_norm, Complex.normSq_apply]
    linear_combination h2
  -- its boundary
  set p : ℝ → ℝ := fun t => b * (1 - Real.cos (2 * Real.pi * t)) / 2 with hp
  set q : ℝ → ℝ := fun t => b / 2 * Real.sin (2 * Real.pi * t) * √(W (p t)) with hq
  set c : ℝ → ℝ := fun t => 1 + w (q t) + L.height (β (p t)) with hc
  have hσp : ∀ t : ℝ, σ (Circle.exp (2 * Real.pi * t)) = p t := fun t => by
    simp only [hσ, hp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hνq : ∀ t : ℝ, ν (Circle.exp (2 * Real.pi * t)) = q t := fun t => by
    simp only [hν, hσp]
    simp only [hq, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hτc : ∀ t : ℝ, τ (Circle.exp (2 * Real.pi * t)) = c t := fun t => by
    simp only [hτ, hσp, hνq, hc]
  have hpI : ∀ t, p t ∈ Icc 0 b := fun t => hσp t ▸ hσI _ (Circle.norm_coe _).le
  have hps : ContDiff ℝ ∞ p := by
    have : ContDiff ℝ ∞ fun t : ℝ => Real.cos (2 * Real.pi * t) := by fun_prop
    exact (contDiff_const.mul (contDiff_const.sub this)).div_const 2
  have hqs : ContDiff ℝ ∞ q := by
    have : ContDiff ℝ ∞ fun t : ℝ => Real.sin (2 * Real.pi * t) := by fun_prop
    exact (contDiff_const.mul this).mul ((hW.comp hps).sqrt fun t => (hWpos _ (hpI t)).ne')
  have hcs : ContDiff ℝ ∞ c := (contDiff_const.add (hws.comp hqs)).add (hh.comp hps)
  have hp1 : Periodic p 1 := fun t => by
    simp only [hp, mul_add, mul_one, Real.cos_add_two_pi]
  have hq1 : Periodic q 1 := fun t => by
    simp only [hq, hp1 t, mul_add, mul_one, Real.sin_add_two_pi]
  have hfc : ∀ t, L.fold (c t - L.height (β (p t))) + L.height (β (p t)) = 0 := fun t => by
    rw [← hτc, ← hσp, hfold _ (Circle.norm_coe _).le, Circle.norm_coe]
    ring
  have hm : ∀ t, 0 < √(W (p t)) := fun t => Real.sqrt_pos.2 (hWpos _ (hpI t))
  have hpd : ∀ t, HasDerivAt p (b * Real.pi * Real.sin (2 * Real.pi * t)) t := fun t =>
    (((((hasDerivAt_id' t).const_mul (2 * Real.pi)).cos.const_sub 1).const_mul b).div_const
      2).congr_deriv (by ring)
  have hcurve : ∃ δ : SimpleClosedCurve (𝓡 2) (R.surface L.side),
      ∀ t, R.incl L.side (δ t) = L.flow (c t) (R.incl V (β (p t))) := by
    refine L.exists_curve (β.contMDiff_toFun.comp hps.contMDiff) hcs hfc
      (fun t => congrArg β.toFun (hp1 t))
      (fun t => by simp only [hc, hp1 t, hq1 t]) (fun s t hx hcst => ?_) fun t ht => ?_
    · obtain ⟨n, hn⟩ := β.injective_mod _ _ hx
      have hps := hpI s
      have hpt := hpI t
      obtain rfl : n = 0 := by
        rw [← Int.abs_lt_one_iff, ← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_one, abs_lt]
        constructor <;> linarith [hps.1, hps.2, hpt.1, hpt.2, hb.2]
      rw [Int.cast_zero, add_zero] at hn
      have hqst : q s = q t := hwm.injective (by simp only [hc, hn] at hcst; linarith)
      have hsin : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := by
        have h := hm s
        simp only [hq, hn] at hqst
        exact mul_left_cancel₀ (half_pos hb.1).ne' (mul_right_cancel₀ h.ne' hqst)
      have hcos : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by
        simp only [hp] at hn
        exact mul_left_cancel₀ hb.1.ne' (by linarith)
      have hexp : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * s) :=
        Circle.ext (Complex.ext (by
          simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hcos]) (by
          simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hsin]))
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
      exact ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hm]; ring)⟩
    · have h1 : deriv p t • β.velocity (p t) = 0 := (differential_comp_param β hps t).symm.trans ht
      have hsin : Real.sin (2 * Real.pi * t) = 0 := by
        have h2 := (smul_eq_zero.1 h1).resolve_right (β.immersion (p t))
        rw [(hpd t).deriv] at h2
        exact (mul_eq_zero.1 h2).resolve_left (mul_pos hb.1 Real.pi_pos).ne'
      have hq0 : q t = 0 := by simp only [hq, hsin, mul_zero, zero_mul]
      have hp0 : HasDerivAt p 0 t := (hpd t).congr_deriv (by rw [hsin, mul_zero])
      have hqd : HasDerivAt q (b * Real.pi * Real.cos (2 * Real.pi * t) * √(W (p t))) t := by
        have h2 : DifferentiableAt ℝ (fun t => √(W (p t))) t :=
          ((hW.comp hps).sqrt fun t => (hWpos _ (hpI t)).ne').differentiable (by simp) t
        refine (((((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin.const_mul (b / 2)).mul
          h2.hasDerivAt)).congr_deriv ?_
        rw [hsin]
        ring
      have hcd := (((hws.differentiable (by simp) (q t)).hasDerivAt.comp t hqd).const_add 1).add
        ((hh.differentiable (by simp) (p t)).hasDerivAt.comp t hp0)
      have hcos : Real.cos (2 * Real.pi * t) ≠ 0 := fun h => by
        have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
        rw [hsin, h] at h2
        norm_num at h2
      have hcd' : deriv c t = _ := hcd.deriv
      rw [hcd', hq0, mul_zero, add_zero]
      exact mul_ne_zero hwd.ne' (mul_ne_zero (mul_ne_zero (mul_pos hb.1 Real.pi_pos).ne' hcos)
        (hm t).ne')
  obtain ⟨δ, hδ⟩ := hcurve
  have hIcc : Icc (-4 : ℝ) 4 ⊆ Icc (-16) 16 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hcI : ∀ t, c t ∈ Icc (-4 : ℝ) 4 := fun t =>
    Ioo_subset_Icc_self (L.mem_Ioo_of_nonneg (hfc t).ge)
  have hout : ∀ x, R.incl L.side x ∈ L.side.carrierᶜ := fun x => by
    obtain ⟨y, t, ht, h0, h⟩ := L.range_incl_side.le (mem_range_self x)
    exact L.compl_side.ge ⟨y, t, ht, h0.ge, h⟩
  refine ⟨δ, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    have h : L.flow (c t) (R.incl V (β (p t))) = L.flow 0 (R.incl V (R.surface V).point) := by
      rw [← hδ, hΦ.map_zero, R.incl_point, ← R.incl_point L.side]
      exact congrArg _ ht
    exact hw ⟨p t, ((L.flow_eq_flow_iff (hIcc (hcI t)) (by norm_num)).1 h).2⟩
  · ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨p t, rfl⟩, c t, hcI t, hδ t⟩
    · rintro ⟨_, ⟨s₀, rfl⟩, t, ht, hy⟩
      obtain ⟨s, hs, hss⟩ : ∃ s ∈ Ico (0 : ℝ) 1, β s = β s₀ :=
        ⟨Int.fract s₀, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, by
          simpa only [Int.fract, mul_one] using
            Function.Periodic.sub_int_mul_eq (x := s₀) β.periodic ⌊s₀⌋⟩
      obtain ⟨x, t', ht', h0, hx⟩ := L.range_incl_side.le (mem_range_self y)
      obtain ⟨rfl, rfl⟩ := (L.flow_eq_flow_iff (hIcc ht') (hIcc ht)).1 (hx.trans hy)
      rw [← hss] at h0 hx
      obtain ⟨v, hv⟩ := hwsurj (t' - L.height (β s) - 1)
      have hv2 : v ^ 2 = s * (b - s) * W s := by
        rw [← hrW]
        have := hwa v
        rw [hv, add_sub_cancel] at this
        linarith
      have hsb : s ≤ b := (hβb s hs).1 (by linarith [hrW s, sq_nonneg v])
      have hWs := hWpos s ⟨hs.1, hsb⟩
      have hb0 := hb.1.ne'
      set z : ℂ := ⟨1 - 2 * s / b, v / (b / 2 * √(W s))⟩ with hz
      have hz1 : ‖z‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply, hz,
          ← sq, ← sq, div_pow, mul_pow, Real.sq_sqrt hWs.le, hv2]
        field_simp
        ring
      obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (Circle.exp (2 * Real.pi * θ) : ℂ) = z := by
        refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
        exact congrArg Subtype.val (Circle.exp_arg ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩)
      have hσz : σ z = s := by
        simp only [hσ, hz]
        field_simp
        ring
      have hνz : ν z = v := by
        have := (Real.sqrt_pos.2 hWs).ne'
        simp only [hν, hσz]
        simp only [hz]
        field_simp
      refine ⟨θ, (R.isSmoothEmbedding L.side).isEmbedding.injective ?_⟩
      have hτz : τ z = t' := by
        simp only [hτ, hσz, hνz, hv]
        ring
      rw [← hx]
      refine (hδ θ).trans ?_
      rw [← hτc, ← hσp, hθ, hσz, hτz]
  · rw [R.upper_pair L.side hout]
    refine BoundsIn.bounds ⟨fun z => L.flow (τ z) (R.incl V (β (σ z))), ?_, fun z hz => ?_,
      fun t => by simp only [hτc, hσp, hδ]⟩ hout
    · have hσc : Continuous σ := by fun_prop
      have hνc : Continuous ν := ((continuous_const.mul Complex.continuous_im).mul
        (Real.continuous_sqrt.comp (hW.continuous.comp hσc)))
      have hτc : Continuous τ := (continuous_const.add (hws.continuous.comp hνc)).add
        (hh.continuous.comp hσc)
      exact (hΦ.continuous.comp (hτc.prodMk ((R.incl V).continuous.comp
        (β.contMDiff_toFun.continuous.comp hσc)))).continuousOn
    · rw [mem_closedBall_zero_iff] at hz
      have h0 : 0 ≤ L.fold (τ z - L.height (β (σ z))) + L.height (β (σ z)) := by
        rw [hfold z hz]
        have h1 := hWpos _ (hσI z hz)
        have h2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        positivity
      exact L.compl_side.ge ⟨_, τ z, Ioo_subset_Icc_self (L.mem_Ioo_of_nonneg h0), h0, rfl⟩
  · intro γ γ' hγ hγ' htr s t hst
    have hγI : ∀ r, 2 + 2 * L.height (γ r) ∈ Icc (-16 : ℝ) 16 := fun r =>
      ⟨by linarith [hγ r], by linarith [(L.isLensHeight.mem_Icc (γ r)).2]⟩
    have h1 := (L.flow_eq_flow_iff (hγI s) (hIcc (hcI t))).1
      (show _ = L.flow (c t) (R.incl V (β (p t))) by rw [← hγ', ← hδ, hst])
    have hsin : deriv p t ≠ 0 := fun h => by
      rw [(hpd t).deriv] at h
      have hsin := (mul_eq_zero.1 h).resolve_left (mul_pos hb.1 Real.pi_pos).ne'
      have hq0 : q t = 0 := by simp only [hq, hsin, mul_zero, zero_mul]
      have h2 := h1.1
      simp only [hc, hq0, hw0, ← h1.2] at h2
      linarith [hγ s]
    have hi := R.isSmoothEmbedding L.side
    have hiV := R.isSmoothEmbedding V
    have hd := (L.contMDiff_back.comp hi.contMDiff).mdifferentiable (by simp) (γ' s)
    refine span_pair_eq_top (finrank_euclideanSpace_fin)
      (A := (differential (𝓡 2) (𝓡 3) ((fun y => L.flow (-L.time y) y) ∘ R.incl L.side)
        (γ' s)).toLinearMap)
      (B := (differential (𝓡 2) (𝓡 3) (R.incl V) (γ s)).toLinearMap)
      (hiV.isImmersion.injective_mfderiv (by simp) _) hsin ?_ ?_ (htr s (p t) h1.2)
    · have h2 : ((fun y => L.flow (-L.time y) y) ∘ R.incl L.side) ∘ γ'.toFun =
          R.incl V ∘ γ.toFun := funext fun r => by
        simp only [Function.comp_apply, hγ', hΦ.neg_apply, L.time_flow (hγI r)]
      have h3 := congrArg (differential 𝓘(ℝ, ℝ) (𝓡 3) · s 1) h2
      rw [differential_comp hd (γ'.contMDiff_toFun.mdifferentiable (by simp) _), differential_comp
        (hiV.contMDiff.mdifferentiable (by simp) _)
        (γ.contMDiff_toFun.mdifferentiable (by simp) _)] at h3
      exact h3
    · have h2 : ((fun y => L.flow (-L.time y) y) ∘ R.incl L.side) ∘ δ.toFun =
          R.incl V ∘ β.toFun ∘ p := funext fun r => by
        simp only [Function.comp_apply, hδ, hΦ.neg_apply, L.time_flow (hIcc (hcI r))]
      have h3 := congrArg (differential 𝓘(ℝ, ℝ) (𝓡 3) · t 1) h2
      rw [differential_comp (hst ▸ hd) (δ.contMDiff_toFun.mdifferentiable (by simp) _),
        differential_comp (hiV.contMDiff.mdifferentiable (by simp) _)
          ((β.contMDiff_toFun.comp hps.contMDiff).mdifferentiable (by simp) _),
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        differential_comp_param β hps, map_smul] at h3
      rw [hst, h1.2]
      exact h3

end FurtherProofs.FloerNaturality.SideReading.Lens

end
