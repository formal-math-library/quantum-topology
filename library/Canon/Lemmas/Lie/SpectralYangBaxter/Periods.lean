/-
The poles of a solution of the classical Yang–Baxter equation and its quasi-periods.
-/
import Canon.Lemmas.Lie.SpectralYangBaxter.Extension
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# The poles of a solution on the plane are its quasi-periods

Let `G` solve the spectral equation on the plane and be in normal form.  At a pole `γ` the leading
coefficient `θ` satisfies `[θ η, G (γ + y) ζ] = θ [η, G y ζ]`.  Hence `θ` is bijective, the pole is
simple, and `G (γ + y) = A ∘ G y` for an automorphism `A`.  So the poles form a discrete subgroup.

## Main definitions

* `LieAlgebra.quasiPeriods`: the subgroup of quasi-periods of a map.

## Main results

* `LieAlgebra.IsSolutionOn.mem_quasiPeriods_iff`: quasi-periods are the poles.
* `LieAlgebra.IsSolutionOn.quasiPeriods_dichotomy`: two independent quasi-periods or one
  generator.
-/

noncomputable section

open Module Filter Topology Set

/-- An injective continuous linear map preserves normal forms. -/
theorem MeromorphicNFAt.continuousLinearMap_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {x : ℂ}
    (hf : MeromorphicNFAt f x) (Λ : E →L[ℂ] F) (hΛ : Function.Injective Λ) :
    MeromorphicNFAt (fun z => Λ (f z)) x := by
  rcases hf with h | ⟨n, u, hu, hux, h⟩
  · exact Or.inl (h.mono fun z hz => by simp [hz])
  · refine Or.inr ⟨n, fun z => Λ (u z), (Λ.analyticAt _).comp hu, ?_,
      h.mono fun z hz => by simp [hz]⟩
    simpa using hΛ.ne hux

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- The numbers `w` with `G (z + w) = A ∘ G z` for an automorphism `A`. -/
def quasiPeriods (G : ℂ → g →L[ℂ] g) : AddSubgroup ℂ where
  carrier := {w | ∃ A : g ≃ₗ⁅ℂ⁆ g, ∀ z η, G (z + w) η = A (G z η)}
  zero_mem' := ⟨LieEquiv.refl, fun z η => by simp⟩
  add_mem' := fun {v w} ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A.trans B, fun z η => by
    rw [← add_assoc, hB, hA]; rfl⟩
  neg_mem' := fun {w} ⟨A, hA⟩ => ⟨A.symm, fun z η => by
    conv_rhs => rw [← neg_add_cancel_right z w, hA]
    exact (A.symm_apply_apply _).symm⟩

omit [IsSimple ℂ g] in
theorem mem_quasiPeriods {G : ℂ → g →L[ℂ] g} {w : ℂ} :
    w ∈ quasiPeriods G ↔ ∃ A : g ≃ₗ⁅ℂ⁆ g, ∀ z η, G (z + w) η = A (G z η) :=
  Iff.rfl

namespace IsSolutionOn

variable {G : ℂ → g →L[ℂ] g}

/-- A solution on the plane is analytic at all points near a given one, the point excepted. -/
theorem eventually_analyticAt_univ (h : IsSolutionOn G univ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, AnalyticAt ℂ G w :=
  (h.meromorphic z (mem_univ z)).eventually_analyticAt

/-- A solution has a pole at the origin. -/
theorem not_analyticAt_zero (h : IsSolutionOn G univ) : ¬AnalyticAt ℂ G 0 := fun hG => by
  have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  obtain ⟨c, F, hc, hF, hF0, hR⟩ := h.exists_residue
  obtain ⟨v, hv⟩ := exists_ne (0 : g)
  have h0 := (eq_zero_and_deriv_eq_zero (Z := fun y => y • G y - F y) (a := 0)
    ((analyticAt_id.smul hG).sub hF) (by
      filter_upwards [hR, self_mem_nhdsWithin] with y hy hy0
      rw [hy, smul_smul, mul_inv_cancel₀ (show y ≠ 0 from hy0), one_smul, sub_self])).1
  simp only [zero_smul, zero_sub, hF0, neg_eq_zero] at h0
  have hcv : c • v = 0 := by simpa using congrArg (fun f : g →L[ℂ] g => f v) h0
  exact hv ((smul_eq_zero.1 hcv).resolve_left hc)

/-- At a pole the leading coefficient intertwines the solution and its translate. -/
theorem lie_leading_eq (h : IsSolutionOn G univ) {γ : ℂ} {k : ℕ} (hk : k ≠ 0)
    {F : ℂ → g →L[ℂ] g} (hF : AnalyticAt ℂ F γ)
    (hR : ∀ᶠ w in 𝓝[≠] γ, G w = ((w - γ) ^ k)⁻¹ • F w) {y : ℂ} (hy : AnalyticAt ℂ G y)
    (hγy : AnalyticAt ℂ G (γ + y)) (η ζ : g) :
    ⁅F γ η, G (γ + y) ζ⁆ = F γ ⁅η, G y ζ⁆ := by
  set Z : ℂ → g := fun w => adCLM (F w η) (G (w + y) ζ) + F w (adCLM (G y ζ) η) +
    (w - γ) ^ k • G (w + y) (adCLM (killingAdjoint (G y) η) ζ) with hZ
  have hs : AnalyticAt ℂ (fun w => G (w + y)) γ :=
    hγy.comp_of_eq (f := fun w => w + y) (analyticAt_id.add analyticAt_const) rfl
  have hz := (eq_zero_and_deriv_eq_zero (Z := Z) (a := γ)
    (((analyticAt_lie (analyticAt_apply hF analyticAt_const)
      (analyticAt_apply hs analyticAt_const)).add (analyticAt_apply hF analyticAt_const)).add
      (((analyticAt_id.sub analyticAt_const).pow k).smul
        (analyticAt_apply hs analyticAt_const))) (by
    filter_upwards [hR, self_mem_nhdsWithin, h.eventually_analyticAt_univ γ,
      eventually_nhdsWithin_of_eventually_nhds
        (((continuous_add_const y).tendsto γ).eventually hγy.eventually_analyticAt)]
      with w hw hwγ hwa hwy
    have hne : (w - γ) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hwγ)
    have hFw : F w = (w - γ) ^ k • G w := by rw [hw, smul_smul, mul_inv_cancel₀ hne, one_smul]
    have he := h.equation w y (mem_univ _) (mem_univ _) (mem_univ _) hwa hy hwy η ζ
    simp only [hZ, adCLM_apply, hFw, _root_.smul_apply, smul_lie]
    rw [← smul_add, ← smul_add, he, smul_zero])).1
  simp only [hZ, adCLM_apply, sub_self, zero_pow hk, zero_smul, add_zero] at hz
  rw [← lie_skew (G y ζ) η, map_neg] at hz
  exact add_neg_eq_zero.1 hz

/-- At a pole the translate is the solution followed by an automorphism. -/
theorem exists_automorphism_of_not_analyticAt (h : IsSolutionOn G univ)
    (hN : MeromorphicNFOn G univ) {γ : ℂ} (hγ : ¬AnalyticAt ℂ G γ) :
    ∃ A : g ≃ₗ⁅ℂ⁆ g, ∀ y, AnalyticAt ℂ G y → AnalyticAt ℂ G (γ + y) →
      ∀ η, G (γ + y) η = A (G y η) := by
  have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  obtain ⟨k, F, hk, hF, hF0, hR⟩ : ∃ (k : ℕ) (F : ℂ → g →L[ℂ] g), k ≠ 0 ∧ AnalyticAt ℂ F γ ∧
      F γ ≠ 0 ∧ ∀ᶠ w in 𝓝[≠] γ, G w = ((w - γ) ^ k)⁻¹ • F w := by
    have hneg : meromorphicOrderAt G γ < 0 := lt_of_not_ge fun hle =>
      hγ ((hN (mem_univ γ)).meromorphicOrderAt_nonneg_iff_analyticAt.1 hle)
    lift meromorphicOrderAt G γ to ℤ using hneg.ne_top with n hn
    obtain ⟨F, hF, hF0, hR⟩ := (meromorphicOrderAt_eq_int_iff (h.meromorphic γ (mem_univ γ))).1
      hn.symm
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by
      have : n < 0 := by exact_mod_cast hneg
      omega⟩
    refine ⟨k, F, fun hk => ?_, hF, hF0, ?_⟩
    · subst hk; simp at hneg
    · filter_upwards [hR] with w hw
      simpa [zpow_neg, zpow_natCast] using hw
  obtain ⟨c, F₀, hc, hF₀, hF₀0, hR₀⟩ := h.exists_residue
  have key := fun y hy hy' η ζ => h.lie_leading_eq hk hF hR (y := y) hy hy' η ζ
  have hshift : ∀ᶠ y in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ G (γ + y) ∧
      G (γ + y) = (y ^ k)⁻¹ • F (γ + y) := by
    have ht : Tendsto (fun y => γ + y) (𝓝[≠] (0 : ℂ)) (𝓝[≠] γ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_const_add γ).tendsto' 0 γ (add_zero γ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simpa using hy
    filter_upwards [ht.eventually ((h.eventually_analyticAt_univ γ).and hR)] with y hy
    simpa using hy
  set θ : g →L[ℂ] g := F γ with hθ
  have hθinj : Function.Injective θ := by
    obtain ⟨y, hy, ⟨-, hy'⟩, ⟨hγy, -⟩⟩ :=
      (h.nondegenerate.and (h.eventually_mem_analyticAt.and hshift)).exists
    rcases submodule_eq_bot_or_top (LinearMap.ker (θ : g →ₗ[ℂ] g)) (fun x η hη => by
      obtain ⟨ζ, rfl⟩ := hy.2 x
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hη ⊢
      rw [← lie_skew, map_neg, ← key y hy' hγy, hη, zero_lie, neg_zero]) with hbot | htop
    · exact LinearMap.ker_eq_bot.1 hbot
    · exact absurd (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.1 htop)) hF0
  have hθsurj : Function.Surjective θ :=
    (LinearMap.injective_iff_surjective (f := (θ : g →ₗ[ℂ] g))).1 hθinj
  have hlead : ∀ η ζ : g, ⁅θ η, θ ζ⁆ = ((0 : ℂ) ^ (k - 1) * c) • θ ⁅η, ζ⁆ := fun η ζ => by
    have hFs : AnalyticAt ℂ (fun y => F (γ + y)) 0 :=
      hF.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
    have hz := (eq_zero_and_deriv_eq_zero
      (Z := fun y => adCLM (θ η) (F (γ + y) ζ) - y ^ (k - 1) • θ (adCLM η (F₀ y ζ))) (a := 0)
      ((analyticAt_lie analyticAt_const (analyticAt_apply hFs analyticAt_const)).sub
        ((analyticAt_id.pow _).smul (analyticAt_apply analyticAt_const
          (analyticAt_lie analyticAt_const (analyticAt_apply hF₀ analyticAt_const))))) (by
      filter_upwards [h.eventually_mem_analyticAt, hshift, hR₀, self_mem_nhdsWithin]
        with y hy ⟨hγy, hG'⟩ hG hy0
      have hy0' : y ≠ 0 := hy0
      have e := key y hy.2 hγy η ζ
      rw [hG', hG] at e
      simp only [_root_.smul_apply, lie_smul, map_smul] at e
      have hpow : y ^ k * y⁻¹ = y ^ (k - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ hy0', mul_one, Nat.succ_sub_one]
      simp only [adCLM_apply]
      rw [sub_eq_zero, ← hpow, mul_smul, ← e, smul_smul,
        mul_inv_cancel₀ (pow_ne_zero _ hy0'), one_smul])).1
    simpa [sub_eq_zero, hθ, hF₀0, lie_smul, map_smul, smul_smul] using hz
  obtain rfl : k = 1 := by
    by_contra hk1
    obtain ⟨x, hx⟩ := exists_ne (0 : g)
    refine hx (eq_zero_of_forall_lie fun y => ?_)
    obtain ⟨η, rfl⟩ := hθsurj x
    obtain ⟨ζ, rfl⟩ := hθsurj y
    rw [hlead, zero_pow (by omega : k - 1 ≠ 0), zero_mul, zero_smul]
  simp only [Nat.sub_self, pow_zero, one_mul] at hlead
  let e : g ≃ₗ[ℂ] g := LinearEquiv.ofBijective ((c⁻¹ • θ : g →L[ℂ] g) : g →ₗ[ℂ] g)
    ⟨fun a b hab => hθinj (smul_right_injective g (inv_ne_zero hc) hab), fun a => by
      obtain ⟨b, hb⟩ := hθsurj (c • a)
      exact ⟨b, by simp [hb, smul_smul, inv_mul_cancel₀ hc]⟩⟩
  have he : ∀ a b : g, e ⁅a, b⁆ = ⁅e a, e b⁆ := fun a b => by
    show c⁻¹ • θ ⁅a, b⁆ = ⁅c⁻¹ • θ a, c⁻¹ • θ b⁆
    rw [smul_lie, lie_smul, hlead, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  let A : g ≃ₗ⁅ℂ⁆ g := { e with map_lie' := fun {a b} => he a b }
  refine ⟨A, fun y hy hγy ζ => ?_⟩
  show G (γ + y) ζ = c⁻¹ • θ (G y ζ)
  refine sub_eq_zero.1 (eq_zero_of_forall_lie fun x => ?_)
  obtain ⟨η, rfl⟩ := hθsurj x
  rw [← lie_skew, lie_sub, lie_smul, key y hy hγy η ζ, hlead, smul_smul,
    inv_mul_cancel₀ hc, one_smul, sub_self, neg_zero]

/-- **Quasi-periods are the poles.** -/
theorem mem_quasiPeriods_iff (h : IsSolutionOn G univ) (hN : MeromorphicNFOn G univ) {γ : ℂ} :
    γ ∈ quasiPeriods G ↔ ¬AnalyticAt ℂ G γ := by
  constructor
  · rintro ⟨A, hA⟩ hγ
    refine h.not_analyticAt_zero ?_
    let Λ : (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g) := ContinuousLinearMap.compL ℂ g g g
      (LinearMap.toContinuousLinearMap (A.symm : g →ₗ[ℂ] g))
    have hG : G = fun z => Λ (G (z + γ)) := funext fun z => ContinuousLinearMap.ext fun η => by
      show G z η = A.symm (G (z + γ) η)
      rw [hA]
      exact (A.symm_apply_apply _).symm
    rw [hG]
    exact (Λ.analyticAt _).comp
      (hγ.comp_of_eq (f := fun z => z + γ) (analyticAt_id.add analyticAt_const) (by simp))
  · intro hγ
    obtain ⟨A, hA⟩ := h.exists_automorphism_of_not_analyticAt hN hγ
    refine ⟨A, fun z η => ?_⟩
    let Λ : (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g) :=
      ContinuousLinearMap.compL ℂ g g g (LinearMap.toContinuousLinearMap (A : g →ₗ[ℂ] g))
    have hΛ : Function.Injective Λ := fun P Q hPQ => ContinuousLinearMap.ext fun v =>
      A.injective (congrArg (fun T : g →L[ℂ] g => T v) hPQ)
    have hev : (fun w => G (w + γ)) =ᶠ[𝓝[≠] z] fun w => Λ (G w) := by
      have ht : Tendsto (fun w => w + γ) (𝓝[≠] z) (𝓝[≠] (z + γ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_add_const γ).tendsto z).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        simpa using hw
      filter_upwards [h.eventually_analyticAt_univ z,
        ht.eventually (h.eventually_analyticAt_univ (z + γ))] with w hw hwγ
      refine ContinuousLinearMap.ext fun v => ?_
      rw [add_comm w γ] at hwγ ⊢
      exact hA w hw hwγ v
    have h₁ : MeromorphicNFAt (fun w => G (w + γ)) z :=
      meromorphicNFAt_comp_add_const_iff_meromorphicNFAt.2 (hN (mem_univ _))
    have := ((h₁.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ((hN (mem_univ z)).continuousLinearMap_apply Λ hΛ)).1 hev).eq_of_nhds
    exact congrArg (fun T : g →L[ℂ] g => T η) this

/-- Nonzero quasi-periods keep away from the origin. -/
theorem exists_ball_quasiPeriods (h : IsSolutionOn G univ) (hN : MeromorphicNFOn G univ) :
    ∃ ε > 0, ∀ w ∈ quasiPeriods G, ‖w‖ < ε → w = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h.eventually_analyticAt_univ 0)
  refine ⟨ε, hε, fun w hw hlt => by_contra fun hw0 => ?_⟩
  exact (h.mem_quasiPeriods_iff hN).1 hw (hball ⟨by simpa using hlt, hw0⟩)

/-- **Rank dichotomy**: two quasi-periods independent over the reals, or one generator. -/
theorem quasiPeriods_dichotomy (h : IsSolutionOn G univ) (hN : MeromorphicNFOn G univ) :
    (∃ ω₁ ω₂, LinearIndependent ℝ ![ω₁, ω₂] ∧ ω₁ ∈ quasiPeriods G ∧ ω₂ ∈ quasiPeriods G) ∨
      ∃ ω, quasiPeriods G = AddSubgroup.zmultiples ω := by
  by_cases hbot : quasiPeriods G = ⊥
  · exact Or.inr ⟨0, by simp [hbot]⟩
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ quasiPeriods G, w ≠ 0 := by
    by_contra! hall
    exact hbot ((AddSubgroup.eq_bot_iff_forall _).2 hall)
  by_cases hline : ∀ v ∈ quasiPeriods G, ∃ t : ℝ, (t : ℂ) * w = v
  · right
    let φ : ℝ →+ ℂ := (AddMonoidHom.mulRight w).comp Complex.ofRealHom.toAddMonoidHom
    set H : AddSubgroup ℝ := (quasiPeriods G).comap φ with hH
    obtain ⟨ε, hε, hsmall⟩ := h.exists_ball_quasiPeriods hN
    rcases H.dense_or_cyclic with hd | ⟨a, ha⟩
    · exfalso
      have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw0
      obtain ⟨t, ht, ht1, ht2⟩ : ∃ t ∈ H, 0 < t ∧ t < ε / ‖w‖ := by
        obtain ⟨t, ht, ht'⟩ := hd.exists_mem_open isOpen_Ioo
          ⟨ε / ‖w‖ / 2, half_pos (div_pos hε hw'), half_lt_self (div_pos hε hw')⟩
        exact ⟨t, ht, ht'.1, ht'.2⟩
      have h0 : (t : ℂ) * w = 0 := hsmall _ ht <| by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht1]
        exact (lt_div_iff₀ hw').1 ht2
      exact mul_ne_zero (by exact_mod_cast ht1.ne') hw0 h0
    · refine ⟨φ a, le_antisymm (fun v hv => ?_) ?_⟩
      · obtain ⟨t, rfl⟩ := hline v hv
        have ht : t ∈ H := hv
        rw [ha, AddSubgroup.mem_closure_singleton] at ht
        obtain ⟨n, rfl⟩ := ht
        exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, (map_zsmul φ n a).symm⟩
      · rw [AddSubgroup.zmultiples_le]
        exact (ha ▸ AddSubgroup.subset_closure (mem_singleton a) : a ∈ H)
  · left
    push Not at hline
    obtain ⟨v, hv, hvw⟩ := hline
    exact ⟨w, v, (LinearIndependent.pair_iff' hw0).2 fun t => by
      simpa [Complex.real_smul] using hvw t, hw, hv⟩

end IsSolutionOn

end LieAlgebra
