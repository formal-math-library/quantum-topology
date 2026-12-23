/-
A coordinate on the common zeros of holomorphic functions.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.HolomorphicElimination
import Mathlib.GroupTheory.CosetCover

/-!
# A coordinate on the common zeros of holomorphic functions

If a coordinate is not zero on all common zeros of some holomorphic functions near the origin, it
takes all small values on them. The other coordinates are eliminated one after the other. For this
one of the functions must not vanish identically on the hyperplane where the coordinate is zero;
so a power of the coordinate is split off first.

## Main results

* `FurtherTheory.exists_eq_pow_snd_mul`
* `FurtherTheory.eventually_exists_common_zero`
-/

open Set Filter Topology Metric StableMappingClass.Moduli

noncomputable section

namespace FurtherTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The difference quotient of a holomorphic function in its last variable is holomorphic. -/
theorem differentiableOn_dslope_snd {U : Set (E × ℂ)} (hU : IsOpen U)
    (hU0 : ∀ p ∈ U, (p.1, (0 : ℂ)) ∈ U) {q : E × ℂ → ℂ} (hq : DifferentiableOn ℂ q U) :
    DifferentiableOn ℂ (fun p : E × ℂ => dslope (fun t => q (p.1, t)) 0 p.2) U := by
  intro p hp
  refine DifferentiableAt.differentiableWithinAt ?_
  have hd : ∀ p ∈ U, DifferentiableAt ℂ q p := fun p hp => hq.differentiableAt (hU.mem_nhds hp)
  rcases eq_or_ne p.2 0 with h0 | h0
  · have hp0 : (p.1, (0 : ℂ)) ∈ U := hU0 p hp
    have hnear : ∀ᶠ t in 𝓝 (0 : ℂ), (p.1, t) ∈ U :=
      (hU.preimage (Continuous.prodMk_right p.1)).eventually_mem hp0
    obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.eventually_iff.1 hnear
    set G : Set ((E × ℂ) × ℂ) := {z | (z.1.1, z.2) ∈ U ∧ (z.1.1, (0 : ℂ)) ∈ U ∧ z.2 ≠ 0 ∧
      z.2 - z.1.2 ≠ 0}
    have hG : IsOpen G := by
      refine (hU.preimage (by fun_prop)).inter ((hU.preimage (by fun_prop)).inter
        ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
          (isOpen_ne_fun (by fun_prop) (by fun_prop))))
    set Φ : (E × ℂ) × ℂ → ℂ := fun z =>
      (z.2 - z.1.2)⁻¹ * (z.2⁻¹ * (q (z.1.1, z.2) - q (z.1.1, 0)))
    have hΦ : DifferentiableOn ℂ Φ G := by
      intro z hz
      have h1 : DifferentiableAt ℂ (fun z : (E × ℂ) × ℂ => q (z.1.1, z.2)) z :=
        (hd _ hz.1).comp z (by fun_prop)
      have h2 : DifferentiableAt ℂ (fun z : (E × ℂ) × ℂ => q (z.1.1, 0)) z :=
        (hd _ hz.2.1).comp z (f := fun z : (E × ℂ) × ℂ => (z.1.1, (0 : ℂ))) (by fun_prop)
      have h3 : DifferentiableAt ℂ (fun z : (E × ℂ) × ℂ => (z.2 - z.1.2)⁻¹) z :=
        DifferentiableAt.fun_inv (by fun_prop) hz.2.2.2
      have h4 : DifferentiableAt ℂ (fun z : (E × ℂ) × ℂ => z.2⁻¹) z :=
        DifferentiableAt.fun_inv (by fun_prop) hz.2.2.1
      exact (h3.fun_mul (h4.fun_mul (h1.fun_sub h2))).differentiableWithinAt
    have hcirc : ∀ ζ ∈ sphere (0 : ℂ) R, (p, ζ) ∈ G := fun ζ hζ => by
      have hζ0 : ζ ≠ 0 := ne_of_mem_sphere hζ hR.ne'
      exact ⟨hRU (sphere_subset_closedBall hζ), hp0, hζ0, by simpa [h0] using hζ0⟩
    obtain ⟨L, hL, -⟩ := hasFDerivAt_circleIntegral_param hG hΦ hR.le hcirc
    refine (hL.differentiableAt.const_mul (2 * Real.pi * Complex.I)⁻¹).congr_of_eventuallyEq ?_
    have hball : ∀ᶠ p' : E × ℂ in 𝓝 p, ∀ t ∈ closedBall (0 : ℂ) R, (p'.1, t) ∈ U :=
      (isCompact_closedBall 0 R).eventually_forall_of_forall_eventually fun t ht =>
        (hU.preimage (by fun_prop : Continuous fun z : (E × ℂ) × ℂ => (z.1.1, z.2))).eventually_mem
          (hRU ht)
    have hlt : ∀ᶠ p' : E × ℂ in 𝓝 p, p'.2 ∈ ball (0 : ℂ) R :=
      continuous_snd.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by simpa [h0] using hR))
    filter_upwards [hball, hlt] with p' hp' hlt'
    have hV : IsOpen ((fun t : ℂ => (p'.1, t)) ⁻¹' U) := hU.preimage (by fun_prop)
    have hdq : DifferentiableOn ℂ (fun t : ℂ => q (p'.1, t)) ((fun t : ℂ => (p'.1, t)) ⁻¹' U) :=
      hq.comp (by fun_prop) fun t ht => ht
    have hds := (Complex.differentiableOn_dslope
      (hV.mem_nhds (hp' 0 (mem_closedBall_self hR.le)))).2 hdq
    rw [← (hds.mono hp').diffContOnCl_ball subset_rfl
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hlt', smul_eq_mul]
    congr 1
    refine circleIntegral.integral_congr hR.le fun t ht => ?_
    have ht0 : t ≠ 0 := ne_of_mem_sphere ht hR.ne'
    simp only [Φ, smul_eq_mul, dslope_of_ne _ ht0, slope_def_field, sub_zero]
    rw [div_eq_inv_mul]
  · have h1 : DifferentiableAt ℂ (fun p : E × ℂ => p.2⁻¹ * (q p - q (p.1, 0))) p :=
      (DifferentiableAt.fun_inv (by fun_prop) h0).fun_mul ((hd p hp).fun_sub
        ((hd _ (hU0 p hp)).comp p (f := fun p : E × ℂ => (p.1, (0 : ℂ))) (by fun_prop)))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds h0] with p' hp'
    rw [dslope_of_ne _ hp', slope_def_field, sub_zero, div_eq_inv_mul]

/-- A holomorphic function is a power of the last variable times one which does not vanish on the
hyperplane where this variable is zero. -/
theorem exists_eq_pow_snd_mul {U : Set (E × ℂ)} (hU : IsOpen U)
    (hU0 : ∀ p ∈ U, (p.1, (0 : ℂ)) ∈ U) {x₁ : E} (hx₁ : (x₁, (0 : ℂ)) ∈ U) (n : ℕ) :
    ∀ {q : E × ℂ → ℂ}, DifferentiableOn ℂ q U → analyticOrderAt (fun s => q (x₁, s)) 0 = n →
      ∃ (k : ℕ) (q₁ : E × ℂ → ℂ), DifferentiableOn ℂ q₁ U ∧
        (∃ x, (x, (0 : ℂ)) ∈ U ∧ q₁ (x, 0) ≠ 0) ∧ ∀ p ∈ U, q p = p.2 ^ k * q₁ p := by
  induction n with
  | zero =>
    intro q hq hn
    refine ⟨0, q, hq, ⟨x₁, hx₁, ?_⟩, fun p _ => by simp⟩
    have ha : AnalyticAt ℂ (fun s => q (x₁, s)) 0 :=
      DifferentiableOn.analyticAt (s := (fun s : ℂ => (x₁, s)) ⁻¹' U)
        (hq.comp (by fun_prop) fun t ht => ht) ((hU.preimage (by fun_prop)).mem_nhds hx₁)
    exact ha.analyticOrderAt_eq_zero.1 hn
  | succ n ih =>
    intro q hq hn
    by_cases h : ∃ x, (x, (0 : ℂ)) ∈ U ∧ q (x, 0) ≠ 0
    · exact ⟨0, q, hq, h, fun p _ => by simp⟩
    push Not at h
    have hmul : ∀ p ∈ U, q p = p.2 * dslope (fun t => q (p.1, t)) 0 p.2 := fun p hp => by
      have h1 := sub_smul_dslope (fun t => q (p.1, t)) 0 p.2
      simp only [sub_zero, smul_eq_mul, h p.1 (hU0 p hp)] at h1
      exact h1.symm
    have hd := differentiableOn_dslope_snd hU hU0 hq
    have hV := (hU.preimage (by fun_prop : Continuous fun s : ℂ => (x₁, s))).mem_nhds hx₁
    have ha : AnalyticAt ℂ (dslope (fun t => q (x₁, t)) 0) 0 :=
      DifferentiableOn.analyticAt (s := (fun s : ℂ => (x₁, s)) ⁻¹' U)
        (hd.comp (f := fun s : ℂ => (x₁, s)) (by fun_prop) fun t ht => ht) hV
    have hord : analyticOrderAt (dslope (fun t => q (x₁, t)) 0) 0 = n := by
      have h1 : (fun s => q (x₁, s)) =ᶠ[𝓝 0] id * dslope (fun t => q (x₁, t)) 0 := by
        filter_upwards [hV] with s hs using hmul _ hs
      rw [analyticOrderAt_congr h1, analyticOrderAt_mul analyticAt_id ha, analyticOrderAt_id,
        add_comm, Nat.cast_succ] at hn
      exact ENat.add_left_injective_of_ne_top ENat.one_ne_top hn
    obtain ⟨k, q₁, hq₁, hx, hk⟩ := ih hd hord
    refine ⟨k + 1, q₁, hq₁, hx, fun p hp => ?_⟩
    rw [hmul p hp, hk p hp, pow_succ]
    ring

/-- Vectors of which every combination vanishes at one of finitely many places vanish together at
one of these places. -/
theorem exists_forall_eq_zero_of_prod {ι κ : Type*} [Fintype κ] {v : κ → ι → ℂ}
    (h : ∀ c : ι →₀ ℂ, ∏ k, Finsupp.linearCombination ℂ (v k) c = 0) : ∃ k, ∀ j, v k j = 0 := by
  obtain ⟨k, hk⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
    (p := fun k => LinearMap.ker (Finsupp.linearCombination ℂ (v k)))
    (eq_univ_of_forall fun c => mem_iUnion.2 (by simpa [Finset.prod_eq_zero_iff] using h c))
  exact ⟨k, fun j => by
    simpa using (hk ▸ Submodule.mem_top : Finsupp.single j (1 : ℂ) ∈ LinearMap.ker
      (Finsupp.linearCombination ℂ (v k)))⟩

/-- **The last coordinate on an analytic set.** If the common zeros of holomorphic functions
near `0` do not all lie where the last coordinate is zero, this coordinate takes all small values
on them. -/
theorem eventually_exists_common_zero (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = n → ∀ {ι : Type} {F : ι → E × ℂ → ℂ} {U : Set (E × ℂ)}, IsOpen U →
        (0 : E × ℂ) ∈ U → (∀ i, DifferentiableOn ℂ (F i) U) →
        (∃ᶠ p in 𝓝 (0 : E × ℂ), p.2 ≠ 0 ∧ ∀ i, F i p = 0) →
          ∀ᶠ s in 𝓝 (0 : ℂ), ∃ x, (x, s) ∈ U ∧ ∀ i, F i (x, s) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ hE ι F U hU h0U hF hfr
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU 0 h0U
  have hB0 : ∀ p ∈ ball (0 : E × ℂ) ρ, (p.1, (0 : ℂ)) ∈ ball (0 : E × ℂ) ρ := fun p hp => by
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero] at *
    exact max_lt ((norm_fst_le p).trans_lt hp) hρ
  by_cases hall : ∀ i, ∀ p ∈ ball (0 : E × ℂ) ρ, F i p = 0
  · filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with s hs
    have hs' : ((0 : E), s) ∈ ball (0 : E × ℂ) ρ := by
      rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero]
      exact max_lt hρ (mem_ball_zero_iff.1 hs)
    exact ⟨0, hρU hs', fun i => hall i _ hs'⟩
  push Not at hall
  obtain ⟨i₀, p₁, hp₁, hp₁0⟩ := hall
  -- a power of the last coordinate splits off
  have hslice : ∀ s ∈ ball (0 : ℂ) ρ, (p₁.1, s) ∈ ball (0 : E × ℂ) ρ := fun s hs => by
    rw [mem_ball_zero_iff, Prod.norm_mk]
    exact max_lt ((norm_fst_le p₁).trans_lt (mem_ball_zero_iff.1 hp₁)) (mem_ball_zero_iff.1 hs)
  have hp₁s : p₁.2 ∈ ball (0 : ℂ) ρ :=
    mem_ball_zero_iff.2 ((norm_snd_le p₁).trans_lt (mem_ball_zero_iff.1 hp₁))
  have hord : analyticOrderAt (fun s => F i₀ (p₁.1, s)) 0 ≠ ⊤ := fun htop => by
    have ha : AnalyticOnNhd ℂ (fun s => F i₀ (p₁.1, s)) (ball 0 ρ) :=
      (((hF i₀).mono hρU).comp (f := fun s : ℂ => (p₁.1, s)) (by fun_prop) hslice).analyticOnNhd
        isOpen_ball
    exact hp₁0 (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      (mem_ball_self hρ) (analyticOrderAt_eq_top.1 htop) hp₁s)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hord
  obtain ⟨k, q, hq, ⟨x₁, hx₁, hqx₁⟩, hqk⟩ := exists_eq_pow_snd_mul isOpen_ball hB0 (hB0 p₁ hp₁) m
    ((hF i₀).mono hρU) hm.symm
  have hqc : ContinuousAt q 0 := (hq.differentiableAt (ball_mem_nhds 0 hρ)).continuousAt
  have hx₁0 : x₁ ≠ 0 := by
    rintro rfl
    obtain ⟨p, ⟨hp2, hpF⟩, hpq, hpρ⟩ := (hfr.and_eventually ((hqc.eventually_ne hqx₁).and
      (ball_mem_nhds 0 hρ))).exists
    have h1 := hqk p hpρ
    rw [hpF i₀] at h1
    exact (mul_ne_zero (pow_ne_zero k hp2) hpq) h1.symm
  -- on the line through `x₁` the zero at the origin is isolated
  have hx₁n : 0 < ‖x₁‖ := norm_pos_iff.2 hx₁0
  have hline : ∀ w : ℂ, (w • x₁, (0 : ℂ)) ∈ ball (0 : E × ℂ) ρ ↔ w ∈ ball (0 : ℂ) (ρ / ‖x₁‖) := by
    intro w
    rw [mem_ball_zero_iff, mem_ball_zero_iff, Prod.norm_mk, norm_zero, norm_smul, lt_div_iff₀ hx₁n,
      max_eq_left (by positivity)]
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (ρ / ‖x₁‖) := (hline 1).1 (by simpa using hx₁)
  have hiso : ∀ᶠ w in 𝓝[≠] (0 : ℂ), q (w • x₁, 0) ≠ 0 := by
    by_contra hcon
    have ha : AnalyticOnNhd ℂ (fun w : ℂ => q (w • x₁, 0)) (ball 0 (ρ / ‖x₁‖)) :=
      (hq.comp (f := fun w : ℂ => (w • x₁, (0 : ℂ))) (by fun_prop)
        fun w hw => (hline w).2 hw).analyticOnNhd isOpen_ball
    have h2 := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self (by positivity))
      (by simpa only [not_eventually, not_not] using hcon) h1
    exact hqx₁ (by simpa using h2)
  obtain ⟨r, hr, hrw⟩ := nhds_basis_closedBall.eventually_iff.1
    ((eventually_nhdsWithin_iff.1 hiso).and (ball_mem_nhds (0 : ℂ) (div_pos hρ hx₁n)))
  -- split off the line and eliminate the coordinate along it
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℂ) hx₁0
  let K : Submodule ℂ E := l.ker
  have hK : Module.finrank ℂ K < n := hE ▸ Submodule.finrank_lt fun h => by
    have h2 : x₁ ∈ K := h ▸ Submodule.mem_top
    simp [K, hl] at h2
  let T : (K × ℂ) × ℂ → E × ℂ := fun p => (K.subtypeL p.1.1 + p.2 • x₁, p.1.2)
  have hT : Differentiable ℂ T := by fun_prop
  let G : Option ι → E × ℂ → ℂ := fun o => o.elim q F
  have hG : ∀ o, DifferentiableOn ℂ (G o) (ball 0 ρ) := fun o => by
    cases o
    exacts [hq, (hF _).mono hρU]
  obtain ⟨W, hW, h0W, d, b, hb, hb', -, hprod⟩ := exists_zeros_differentiableOn_prod
    (isOpen_ball.preimage hT.continuous) (q := q ∘ T)
    (hq.comp hT.differentiableOn fun p hp => hp) (y₀ := (0 : K × ℂ)) hr
    (fun w hw => by simpa [T] using (hline w).2 (hrw hw).2)
    (fun w hw => by
      simpa [T] using (hrw (sphere_subset_closedBall hw)).1 (ne_of_mem_sphere hw hr.ne'))
  have hN := ih _ hK rfl (ι := Option ι →₀ ℂ) hW h0W
    (F := fun c y => ∏ i, Finsupp.linearCombination ℂ (fun o => G o (T (y, b y i))) c)
    (fun c => hprod (fun p => Finsupp.linearCombination ℂ (fun o => G o (T p)) c) (by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      exact DifferentiableOn.fun_sum fun o _ =>
        ((hG o).comp hT.differentiableOn fun p hp => hp).const_smul (c o)))
  let S : E × ℂ →L[ℂ] K × ℂ :=
    ((((ContinuousLinearMap.id ℂ E) - l.smulRight x₁).codRestrict K fun x => by
      simp [K, hl]).comp (ContinuousLinearMap.fst ℂ E ℂ)).prod (ContinuousLinearMap.snd ℂ E ℂ)
  have hTS : ∀ p, T (S p, l p.1) = p := fun p => by simp [T, S]
  have hS : Tendsto S (𝓝 0) (𝓝 0) := by simpa using S.continuous.tendsto 0
  have hev : ∀ᶠ p : E × ℂ in 𝓝 0, p ∈ ball (0 : E × ℂ) ρ ∧ l p.1 ∈ closedBall (0 : ℂ) r ∧
      S p ∈ W := by
    refine Eventually.and (ball_mem_nhds 0 hρ) (Eventually.and ?_
      (hS.eventually_mem (hW.mem_nhds h0W)))
    exact ((l.continuous.comp continuous_fst).tendsto' (0 : E × ℂ) 0 (by simp)).eventually_mem
      (closedBall_mem_nhds 0 hr)
  refine (hN (hS.frequently ((hfr.and_eventually hev).mono ?_))).mono ?_
  · rintro p ⟨⟨hp2, hpF⟩, hpρ, hpr, hpW⟩
    have hq0 : q p = 0 := by
      have h2 := hqk p hpρ
      rw [hpF i₀] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero k hp2)
    obtain ⟨i, hi⟩ := hb' _ hpW _ hpr (by rw [Function.comp_apply, hTS, hq0])
    refine ⟨hp2, fun c => Finset.prod_eq_zero (Finset.mem_univ i) ?_⟩
    rw [hi, hTS, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun o _ => ?_
    cases o
    exacts [by simp [G, hq0], by simp [G, hpF]]
  · rintro s ⟨y, hyW, hy⟩
    obtain ⟨i, hi⟩ := exists_forall_eq_zero_of_prod hy
    exact ⟨_, hρU (hb _ hyW i).2.1, fun j => hi (some j)⟩

end FurtherTheory
