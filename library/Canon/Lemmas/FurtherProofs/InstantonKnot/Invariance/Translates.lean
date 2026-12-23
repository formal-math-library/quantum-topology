/-
Charts for the classes of solutions by sums with one solution.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SignedCount
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Isolated

/-!
# Translates

The solutions of an equation near a solution `z` are sums of `z` and of small vectors.  If these are
the zeros of a map then they are a chart for the classes of solutions near `z`.  This gives the
signed numbers of solutions on the levels of a function.

## Main definitions

* `FurtherProofs.InstantonKnot.IsTranslateChart G t z Ψ U`: the chart.

## Main results

* `FurtherProofs.InstantonKnot.IsTranslateChart.eventually_exists_smul_eq`: the class of a regular
  solution with a given value of a function is isolated.
* `FurtherProofs.InstantonKnot.IsTranslateChart.exists_isZeroChart`: the chart with the value of a
  function as one more unknown.
* `FurtherProofs.InstantonKnot.exists_sum_sign_level_eq`: the signed numbers on two levels agree.
-/

open Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP PropertyP.Invariance

variable {X F H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G S : Type*} [Group G]
  [MulAction G S] [PseudoEMetricSpace S]

/-- **Translates as a chart** for the classes of solutions near `z`.  The relation `t x y` says that
the solution `y` is the sum of `z` and `x`.  The zeros `x` of `Ψ` in `U` give one solution from each
class near `z`. -/
structure IsTranslateChart (G : Type*) [Group G] [MulAction G S] (t : X → S → Prop) (z : S)
    (Ψ : X → F) (U : Set X) : Prop where
  isOpen : IsOpen U
  zero_mem : 0 ∈ U
  contDiffOn : ContDiffOn ℝ 1 Ψ U
  exists_of_eq_zero : ∀ x ∈ U, Ψ x = 0 → ∃ y, t x y
  edist_le : ∃ C : ℝ≥0, ∀ x ∈ U, ∀ x' ∈ U, ∀ y y', t x y → t x' y' → edist y y' ≤ C * edist x x'
  eventually_exists : ∀ N ∈ 𝓝 (0 : X), ∀ᶠ y in 𝓝 z, ∃ x ∈ N, Ψ x = 0 ∧ ∃ g : G, t x (g • y)
  eq_of_smul : ∀ x ∈ U, ∀ x' ∈ U, Ψ x = 0 → Ψ x' = 0 → ∀ (g : G) (y : S), t x y → t x' (g • y) →
    x = x'

namespace IsTranslateChart

variable {t : X → S → Prop} {z : S} {Ψ : X → F} {U : Set X} (h : IsTranslateChart G t z Ψ U)
  (ht0 : t 0 z)
include h ht0

/-- Sums with small vectors are near `z`. -/
theorem eventually_mem {N : Set S} (hN : N ∈ 𝓝 z) : ∀ᶠ x in 𝓝 0, ∀ y, t x y → y ∈ N := by
  obtain ⟨C, hC⟩ := h.edist_le
  obtain ⟨ε, hε, hεN⟩ := EMetric.mem_nhds_iff.1 hN
  have h1 : Tendsto (fun x : X => C * edist x 0) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous fun x : X => C * edist x 0 :=
      (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp (continuous_id.edist continuous_const)
    simpa using h2.tendsto 0
  filter_upwards [h1.eventually_lt_const hε, h.isOpen.mem_nhds h.zero_mem] with x hx hxU y hy
  exact hεN ((hC x hxU 0 h.zero_mem y z hy ht0).trans_lt hx)

omit ht0 in
theorem differentiableAt : DifferentiableAt ℝ Ψ 0 :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds h.zero_mem)).differentiableAt one_ne_zero

/-- **The class of `z` is isolated** among the solutions with the same value of a function `τ`, if
the equation for this value is regular. -/
theorem eventually_exists_smul_eq (ht : ∀ x y y', t x y → t x y' → ∃ g : G, g • y = y') {τ : S → ℝ}
    (hτ : ∀ (g : G) (y : S), τ (g • y) = τ y) {κ : X → ℝ} (hκ : ContDiff ℝ 1 κ)
    (hτκ : ∀ x y, t x y → τ y - τ z = κ x)
    (hz : ((fderiv ℝ Ψ 0).prod (fderiv ℝ κ 0)).IsInvertible) :
    ∀ᶠ y in 𝓝 z, τ y = τ z → ∃ g : G, g • z = y := by
  have h1 : HasFDerivAt (fun x => (Ψ x, κ x)) ((fderiv ℝ Ψ 0).prod (fderiv ℝ κ 0)) 0 :=
    h.differentiableAt.hasFDerivAt.prodMk (hκ.differentiable one_ne_zero 0).hasFDerivAt
  obtain ⟨T, hT⟩ := hz
  have h2 : ∀ᶠ x in 𝓝 0, (Ψ x, κ x) = 0 → x = 0 := by
    filter_upwards [eventually_nhdsWithin_iff.1 (h1.eventually_ne (c := 0) ⟨_, by
      rw [← hT]
      exact T.antilipschitz⟩)] with x hx h0
    by_contra h3
    exact hx h3 h0
  filter_upwards [h.eventually_exists _ h2] with y ⟨x, hx, hx0, g, hg⟩ hy
  have h3 := hτκ x _ hg
  rw [hτ, hy, sub_self] at h3
  obtain rfl : x = 0 := hx (Prod.ext hx0 h3.symm)
  obtain ⟨g', hg'⟩ := ht _ _ _ ht0 hg
  exact ⟨g⁻¹ * g', by rw [mul_smul, hg', inv_smul_smul]⟩

/-- **The chart with the value of a function as one more unknown.**  The function `τ` on the
solutions is `τ z + κ`, and the map `j y` embeds the vectors in a Hilbert space. -/
theorem exists_isZeroChart (ht : ∀ x y y', t x y → t x y' → ∃ g : G, g • y = y') {j : S → X →L[ℝ] H}
    (hj : ∀ N ∈ 𝓝 (j z), ∀ᶠ x in 𝓝 0, Ψ x = 0 → ∀ y, t x y → j y ∈ N) {τ : S → ℝ} {δ : S → S → H}
    {κ : X → ℝ} (hκ : ContDiff ℝ 1 κ) (hτ : ∀ x y, t x y → τ y - τ z = κ x)
    (hδ : ∀ x y x' y', t x y → t x' y' → δ y y' = j y (x' - x)) :
    ∃ (W : Set (ℝ × X)) (Θ : ℝ × X → F × ℝ) (χ : ℝ × X → S),
      IsZeroChart G edist (j z) (fun y y' => (τ y' - τ y, δ y y')) z W Θ χ ∧
      fderiv ℝ Θ 0 = levelOperator (fderiv ℝ Ψ 0) (fderiv ℝ κ 0) ∧
      (∀ p, Θ p = 0 → Ψ p.2 = 0) ∧ ∀ p ∈ W, Θ p = 0 → t p.2 (χ p) := by
  classical
  have hκ0 : κ 0 = 0 := by rw [← hτ 0 z ht0, sub_self]
  have hΨd := h.differentiableAt
  have hΨ0 : Ψ 0 = 0 := by
    by_contra h0
    obtain ⟨x, hx, hx0, -⟩ :=
      (h.eventually_exists _ (hΨd.continuousAt.eventually_ne h0)).self_of_nhds
    exact hx hx0
  set χ : X → S := fun x => if x = 0 then z else if h : ∃ y, t x y then h.choose else z with hχ
  have hχ0 : χ 0 = z := if_pos rfl
  have hχ' {x} (hx : x ∈ U) (h0 : Ψ x = 0) : t x (χ x) := by
    by_cases h1 : x = 0
    · rwa [h1, hχ0]
    · have h2 := h.exists_of_eq_zero x hx h0
      simp only [hχ, if_neg h1, dif_pos h2]
      exact h2.choose_spec
  obtain ⟨C, hC⟩ := h.edist_le
  set Θ : ℝ × X → F × ℝ := fun p => (Ψ p.2, κ p.2 - p.1)
  have hΘ {p} (hp : Θ p = 0) : Ψ p.2 = 0 ∧ κ p.2 = p.1 :=
    ⟨congrArg Prod.fst hp, sub_eq_zero.1 (congrArg Prod.snd hp)⟩
  have hΘ' {p} (hp : p.2 ∈ U) (hp0 : Θ p = 0) : t p.2 (χ p.2) := hχ' hp (hΘ hp0).1
  have hdiff {p q} (hp : p.2 ∈ U) (hq : q.2 ∈ U) (hp0 : Θ p = 0) (hq0 : Θ q = 0) :
      (τ (χ q.2) - τ (χ p.2), δ (χ p.2) (χ q.2)) =
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (j (χ p.2))) (q - p) := by
    rw [hδ _ _ _ _ (hΘ' hp hp0) (hΘ' hq hq0), ← sub_sub_sub_cancel_right _ _ (τ z),
      hτ _ _ (hΘ' hp hp0), hτ _ _ (hΘ' hq hq0), (hΘ hp0).2, (hΘ hq0).2]
    rfl
  have hdist {p q} (hp : p.2 ∈ U) (hq : q.2 ∈ U) (hp0 : Θ p = 0) (hq0 : Θ q = 0) :
      edist (χ p.2) (χ q.2) ≤ C * edist p q :=
    (hC _ hp _ hq _ _ (hΘ' hp hp0) (hΘ' hq hq0)).trans (mul_le_mul' le_rfl (le_max_right _ _))
  refine ⟨{p | p.2 ∈ U}, Θ, fun p => χ p.2, {
    isOpen := h.isOpen.preimage continuous_snd
    zero_mem := h.zero_mem
    contDiffOn := (h.contDiffOn.comp contDiff_snd.contDiffOn fun _ h => h).prodMk
      ((hκ.comp contDiff_snd).sub contDiff_fst).contDiffOn
    map_zero := Prod.ext hΨ0 ((sub_zero _).trans hκ0)
    centre := hχ0
    fst_eq := fun p hp h0 => (hτ _ _ (hΘ' hp h0)).trans (hΘ h0).2
    continuousOn := LipschitzOnWith.continuousOn fun p hp q hq => hdist hp.1 hq.1 hp.2 hq.2
    dist_le := ⟨C, fun p hp q hq hp0 hq0 => hdist hp hq hp0 hq0⟩
    hasFDerivWithinAt := ⟨fun p => j (χ p.2), fun N hN => ?_, fun p hp hp0 => ?_⟩
    absorbing := fun N hN => ?_
    injective := fun p hp q hq hp0 hq0 ⟨g, hg⟩ => ?_ }, ?_, fun p hp => (hΘ hp).1,
    fun p hp h0 => hΘ' hp h0⟩
  · show ∀ᶠ p in 𝓝[{p | Θ p = 0}] 0, j (χ p.2) ∈ N
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((h.isOpen.preimage continuous_snd).mem_nhds h.zero_mem),
      mem_nhdsWithin_of_mem_nhds ((continuous_snd.tendsto (0 : ℝ × X)) (hj N hN))] with p h0 hp hpN
    exact hpN (hΘ h0).1 _ (hΘ' hp h0)
  · refine (((ContinuousLinearMap.id ℝ ℝ).prodMap (j (χ p.2))).hasFDerivWithinAt.comp p
      ((hasFDerivWithinAt_id p _).sub_const p) (mapsTo_univ _ _)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((h.isOpen.preimage continuous_snd).mem_nhds hp)] with q h0 hq using hdiff hp hq hp0 h0
    · exact hdiff hp hp hp0 hp0
  · have h1 : Tendsto (fun x => (κ x, x)) (𝓝 0) (𝓝 (0 : ℝ × X)) := by
      have := (hκ.continuous.prodMk continuous_id).tendsto 0
      rwa [hκ0] at this
    filter_upwards [h.eventually_exists _ (inter_mem (h1 hN) (h.isOpen.mem_nhds h.zero_mem))]
      with y ⟨x, hx, hx0, g, hg⟩
    obtain ⟨g', hg'⟩ := ht x _ _ (hχ' hx.2 hx0) hg
    exact ⟨(κ x, x), hx.1, Prod.ext hx0 (sub_self _), g⁻¹ * g', by
      rw [mul_smul, hg', inv_smul_smul]⟩
  · have h1 := h.eq_of_smul _ hp _ hq (hΘ hp0).1 (hΘ hq0).1 g _ (hΘ' hp hp0) (hg ▸ hΘ' hq hq0)
    exact Prod.ext (by rw [← (hΘ hp0).2, ← (hΘ hq0).2, h1]) h1
  · have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ 0) (0 : ℝ × X).2 := hΨd.hasFDerivAt
    have h2 : HasFDerivAt κ (fderiv ℝ κ 0) (0 : ℝ × X).2 :=
      (hκ.differentiable one_ne_zero 0).hasFDerivAt
    exact ((h1.comp (0 : ℝ × X) hasFDerivAt_snd).prodMk
      ((h2.comp (0 : ℝ × X) hasFDerivAt_snd).sub hasFDerivAt_fst)).fderiv

end IsTranslateChart

variable {X₁ F₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [CompleteSpace X] [CompleteSpace F] [CompleteSpace X₁] [CompleteSpace F₁]
  {i : X₁ →L[ℝ] X} {q : F₁ →L[ℝ] F} {j : S → X →L[ℝ] H} {δ : S → S → H} {τ : S → ℝ}
  {L : S → X →L[ℝ] F} {l : S → X →L[ℝ] ℝ} {s : S → (X →L[ℝ] ℝ) → ℤ} {t : S → X₁ → S → Prop}
  {Ψ : S → X₁ → F₁} {U : S → Set X₁} {κ : S → X₁ → ℝ}

/-- **The signed numbers of classes on two levels of a function agree**, if the translates are
charts and the linearised equations `L z` are onto with kernels of dimension one.  The signs are
those of the linearised equations with the derivative of the function. -/
theorem exists_sum_sign_level_eq [IsIsometricSMul G S] (hj : ∀ z, Function.Injective (j z))
    (hreg : ∀ z, IsRegular (L z)) (hs : ∀ z, IsSignRule (L z) (s z))
    (hchart : ∀ z, IsTranslateChart G (t z) z (Ψ z) (U z)) (ht0 : ∀ z, t z 0 z)
    (ht : ∀ z x y y', t z x y → t z x y' → ∃ g : G, g • y = y')
    (hΨ : ∀ z, IsPart i q (fderiv ℝ (Ψ z) 0) (L z)) (hκ : ∀ z, ContDiff ℝ 1 (κ z))
    (hκl : ∀ z, fderiv ℝ (κ z) 0 = l z ∘L i) (hτκ : ∀ z x y, t z x y → τ y - τ z = κ z x)
    (hδ : ∀ z x y x' y', t z x y → t z x' y' → δ y y' = j y (i (x' - x)))
    (hL : ∀ z, ∀ N ∈ 𝓝 (L z), ∀ᶠ x in 𝓝 0, Ψ z x = 0 → ∀ y, t z x y → L y ∈ N)
    (hl : ∀ z, ∀ N ∈ 𝓝 (l z), ∀ᶠ x in 𝓝 0, Ψ z x = 0 → ∀ y, t z x y → l y ∈ N)
    (hjc : ∀ z, ∀ N ∈ 𝓝 (j z), ∀ᶠ x in 𝓝 0, Ψ z x = 0 → ∀ y, t z x y → j y ∈ N)
    (hsl : ∀ z m, ((L z).prod m).IsInvertible → ∀ᶠ x in 𝓝 0, Ψ z x = 0 → ∀ y, t z x y →
      s y m = s z m)
    (hG : ∀ (g : G) (y : S), ∃ (A : X →L[ℝ] X) (B : F →L[ℝ] F) (R : H →ₗᵢ[ℝ] H), A.IsInvertible ∧
      (∀ w, L (g • y) (A w) = B (L y w)) ∧ (∀ w, l (g • y) (A w) = l y w) ∧
        (∀ m, ((L y).prod (m ∘L A)).IsInvertible → s (g • y) m = s y (m ∘L A)) ∧
        (∀ w, j (g • y) (A w) = R (j y w)) ∧ ∀ y', δ (g • y) (g • y') = R (δ y y'))
    (hfirst : ∀ z k, L z k = 0 → ∀ c : ℝ≥0, 0 < c → ∀ᶠ p in 𝓝 (z, z), (∃ g : G, g • p.1 = p.2) →
      ENNReal.ofReal |⟪j z k, δ z p.1 - δ z p.2⟫| ≤ c * (edist p.1 z + edist p.2 z))
    (hτc : Continuous τ) (hτ : ∀ (g : G) (y : S), τ (g • y) = τ y) {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → S, (∀ n, τ (y n) ∈ Icc a b) → ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
      StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hend : ∀ z, τ z = a ∨ τ z = b → ((L z).prod (l z)).IsInvertible) :
    ∃ Ra Rb : Finset S,
      ((∀ r ∈ Ra, τ r = a) ∧ ∀ y, τ y = a → ∃! r, r ∈ Ra ∧ ∃ g : G, g • y = r) ∧
      ((∀ r ∈ Rb, τ r = b) ∧ ∀ y, τ y = b → ∃! r, r ∈ Rb ∧ ∃ g : G, g • y = r) ∧
      ∑ r ∈ Ra, s r (l r) = ∑ r ∈ Rb, s r (l r) := by
  choose W Θ χ hχ hΘ hΘΨ hχt using fun z =>
    (hchart z).exists_isZeroChart (j := fun y => j y ∘L i) (τ := τ) (δ := δ) (ht0 z) (ht z)
      (fun N hN => hjc z _ ((continuous_id.clm_comp continuous_const).continuousAt hN)) (hκ z)
      (hτκ z) (hδ z)
  simp only [hκl] at hΘ
  have hfin (e : ℝ) (he : e = a ∨ e = b) : ∃ R : Finset S, (∀ r ∈ R, τ r = e) ∧
      ∀ y, τ y = e → ∃! r, r ∈ R ∧ ∃ g : G, g • y = r := by
    refine exists_finset_representatives hτ hτc (fun y hy => hcompact y fun n => ?_) fun z hz =>
      (hchart z).eventually_exists_smul_eq (ht0 z) (ht z) hτ (hκ z) (hτκ z)
        (hκl z ▸ (hΨ z).isInvertible (hreg z) (hend z (hz ▸ he)))
    rw [hy n]
    rcases he with rfl | rfl
    · exact left_mem_Icc.2 hab.le
    · exact right_mem_Icc.2 hab.le
  obtain ⟨Ra, hRa⟩ := hfin a (.inl rfl)
  obtain ⟨Rb, hRb⟩ := hfin b (.inr rfl)
  refine ⟨Ra, Rb, hRa, hRb, ?_⟩
  -- small zeros of the chart with one more unknown
  have hev {z : S} {p : X₁ → Prop} (h : ∀ᶠ x in 𝓝 0, p x) :
      ∀ᶠ x in 𝓝[{x | Θ z x = 0}] 0, p x.2 ∧ Ψ z x.2 = 0 ∧ t z x.2 (χ z x) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hχ z).isOpen.mem_nhds (hχ z).zero_mem),
      mem_nhdsWithin_of_mem_nhds ((continuous_snd.tendsto (0 : ℝ × X₁)) h)] with x h0 h1 h2
    exact ⟨h2, hΘΨ z x h0, hχt z x h1 h0⟩
  refine sum_sign_level_eq (σ := edist) (D := fun y y' => (τ y' - τ y, δ y y')) hj hreg hs
    edist_smul_left (fun z => ⟨W z, Θ z, χ z, _, hχ z, hΨ z, hΘ z, fun N hN => ?_, fun N hN => ?_,
      fun N hN => ?_, fun m hm => ?_⟩) (fun g y => ?_) hfirst hτc hτ (fun _ _ => rfl) hab hcompact
      hend hRa.1 hRb.1 hRa.2 hRb.2
  · exact (hev (hL z N hN)).mono fun x hx => hx.1 hx.2.1 _ hx.2.2
  · exact (hev (hl z N hN)).mono fun x hx => hx.1 hx.2.1 _ hx.2.2
  · exact (hev (hjc z N hN)).mono fun x hx => hx.1 hx.2.1 _ hx.2.2
  · exact (hev (hsl z m hm)).mono fun x hx => hx.1 hx.2.1 _ hx.2.2
  · obtain ⟨A, B, R, h1, h2, h3, h4, h5, h6⟩ := hG g y
    exact ⟨A, B, R, h1, h2, h3, h4, h5, fun y' => Prod.ext (by simp only [hτ]) (h6 y')⟩

end FurtherProofs.InstantonKnot
