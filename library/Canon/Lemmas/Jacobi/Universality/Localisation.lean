/-
The localisation of configuration space integrals at the windows of resolutions.
-/
import Canon.Lemmas.Jacobi.Universality.Setup
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Localisation at the windows

The integral on a resolution is the sum over the sets of occupied windows of pieces that depend
only on the choices at these windows.  So in an alternating sum only the patterns that occupy
every window remain, and with uniform bounds on the pieces they tend to zero below the degree of
the double points, and at that degree for the graphs with a trivalent vertex.

## Main definitions

* `Jacobi.Universality.occupied`, `Jacobi.Universality.windowPiece`, `Jacobi.Universality.IsLocal`,
  `Jacobi.Universality.UniformBounds`.

## Main results

* `Jacobi.Universality.altSum_integral_eq`, `Jacobi.Universality.tendsto_altSum_mul`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Universality

open Diagram (vertexOf)

variable {t s k : ℕ}

/-! ### Alternating sums -/

/-- The alternating sum of a sum. -/
theorem altSum_sum {A ι : Type*} [AddCommGroup A] (I : Finset ι)
    (F : ι → (Fin k → Bool) → A) : altSum (fun σ => ∑ i ∈ I, F i σ) = ∑ i ∈ I, altSum (F i) := by
  simp only [altSum, Finset.smul_sum]
  exact Finset.sum_comm

/-- What does not depend on one choice has no alternating sum. -/
theorem altSum_eq_zero_of_independent {A : Type*} [AddCommGroup A] {F : (Fin k → Bool) → A}
    (j : Fin k) (h : ∀ σ, F (Function.update σ j (!σ j)) = F σ) : altSum F = 0 := by
  refine Finset.sum_involution (fun σ _ => Function.update σ j (!σ j)) (fun σ _ => ?_)
    (fun σ _ _ e => by simpa using congrFun e j) (fun σ _ => Finset.mem_univ _)
    fun σ _ => by simp
  have hset : ∀ τ : Fin k → Bool, τ j = true →
      (Finset.univ.filter fun i => Function.update τ j false i = false) =
        insert j (Finset.univ.filter fun i => τ i = false) := fun τ hτ => by
    ext i
    rcases eq_or_ne i j with rfl | hi <;> simp [*]
  rw [h]
  rcases hb : σ j with _ | _
  · have hs := hset (Function.update σ j true) (by simp)
    simp only [Function.update_idem, ← hb, Function.update_eq_self] at hs
    rw [hb] at hs
    rw [show (!false) = true from rfl, hs, Finset.card_insert_of_notMem (by simp), pow_succ,
      mul_neg_one, neg_smul, neg_add_cancel]
  · rw [show (!true) = false from rfl, hset σ hb, Finset.card_insert_of_notMem (by simp [hb]),
      pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

/-- The size of an alternating sum. -/
theorem abs_altSum_le {F : (Fin k → Bool) → ℝ} {M : ℝ} (h : ∀ σ, |F σ| ≤ M) :
    |altSum F| ≤ 2 ^ k * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun σ _ => ?_).trans_eq
    (by simp : ∑ _σ : Fin k → Bool, M = 2 ^ k * M))
  rw [zsmul_eq_mul, abs_mul]
  simpa using h σ

/-! ### Pieces -/

/-- The windows that hold a leg. -/
def occupied (W : Fin k → Set ℝ) (u : Fin s → ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun j => ∃ l, u l ∈ W j

theorem mem_occupied {W : Fin k → Set ℝ} {u : Fin s → ℝ} {j : Fin k} :
    j ∈ occupied W u ↔ ∃ l, u l ∈ W j := by
  simp [occupied]

/-- The integral over the configurations whose legs occupy exactly the windows in `A`. -/
def windowPiece (D : Diagram (Fin t) (Fin s)) (γ : ℝ → Space) (W : Fin k → Set ℝ)
    (A : Finset (Fin k)) : ℝ :=
  ∫ c in D.knotConfigurationDomain γ ∩ {c | occupied W c.1 = A},
    D.knotConfigurationDensity D.edgeTails γ c

/-- A family of curves depends near a parameter only on the choices at the windows there. -/
def IsLocal (W : Fin k → Set ℝ) (γ : (Fin k → Bool) → ℝ → Space) : Prop :=
  ∀ σ σ' x, (∀ j, x ∈ W j → σ j = σ' j) → γ σ =ᶠ[𝓝 x] γ σ'

theorem isClosed_window (r a : ℝ) : IsClosed (window r a) :=
  isClosed_le (continuous_norm.comp (continuous_quotient_mk'.comp (continuous_id.sub
    continuous_const))) continuous_const

/-- Outside the window the bump vanishes. -/
theorem bump_eq_zero_of_notMem {r a x : ℝ} (hr : 0 < r) (h : x ∉ window r a) :
    Vassiliev.Pushoff.bump r a x = 0 := by
  refine Vassiliev.Pushoff.bump_eq_zero hr fun m => (not_le.1 h).le.trans ?_
  have h0 : ((m * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  calc circleDist x a = ‖((x - a - m * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi))‖ := by
        rw [circleDist, AddCircle.coe_sub (p := 2 * Real.pi) (x - a), h0, sub_zero]
    _ ≤ |x - a - m * (2 * Real.pi)| := QuotientAddGroup.norm_mk_le_norm

/-- The pushed curves are local. -/
theorem isLocal_pushCurve (κ : ℝ → Space) (e : Space) (a : Fin k → ℝ) (μ : ℝ) {r : ℝ}
    (hr : 0 < r) : IsLocal (fun j => window r (a j)) (pushCurve κ e a μ r) := by
  intro σ σ' x h
  have hU : ∀ᶠ y in 𝓝 x, ∀ j, σ j ≠ σ' j → y ∉ window r (a j) := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : σ j = σ' j
    · exact Eventually.of_forall fun y hne => absurd hj hne
    · exact Eventually.mono ((isClosed_window r (a j)).isOpen_compl.mem_nhds
        fun hx => hj (h j hx)) fun y hy _ => hy
  filter_upwards [hU] with y hy
  unfold pushCurve
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : σ l = σ' l
  · rw [hl]
  · rw [bump_eq_zero_of_notMem hr (hy l hl), mul_zero, mul_zero]

/-- The configurations on a continuous curve form a measurable set. -/
theorem measurableSet_domain (D : Diagram (Fin t) (Fin s)) {γ : ℝ → Space} (hγ : Continuous γ) :
    MeasurableSet (D.knotConfigurationDomain γ) := by
  have hp : ∀ v, Continuous fun c : (Fin s → ℝ) × (Fin t → Space) =>
      Diagram.knotPosition γ c v := by
    rintro (v | l)
    · exact (continuous_apply v).comp continuous_snd
    · exact hγ.comp ((continuous_apply l).comp continuous_fst)
  refine MeasurableSet.inter
    (s₁ := {c : (Fin s → ℝ) × (Fin t → Space) | ∀ l, c.1 l ∈ Ico 0 (2 * Real.pi)}) ?_
    (MeasurableSet.inter (s₁ := {c : (Fin s → ℝ) × (Fin t → Space) | ∃ r : List (Fin s),
      r.IsRotated (List.finRange s) ∧ r.Pairwise fun a b => c.1 a < c.1 b}) ?_ ?_)
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun l =>
      measurableSet_Ico.preimage ((measurable_pi_apply l).comp measurable_fst)
  · simp only [List.pairwise_iff_get, ofPred_exists, ofPred_and, ofPred_forall]
    exact MeasurableSet.iUnion fun r => (MeasurableSet.const _).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt ((measurable_pi_apply _).comp measurable_fst)
          ((measurable_pi_apply _).comp measurable_fst))
  · show MeasurableSet {c | Function.Injective (Diagram.knotPosition γ c)}
    simp only [Function.Injective, ofPred_forall]
    exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun w => by
      by_cases hvw : v = w
      · simp [hvw]
      · simp only [hvw, imp_false]
        exact (isClosed_eq (hp v) (hp w)).measurableSet.compl

/-- The configurations with given occupied windows form a measurable set. -/
theorem measurableSet_occupied {W : Fin k → Set ℝ} (hW : ∀ j, IsClosed (W j)) (A : Finset (Fin k)) :
    MeasurableSet {c : (Fin s → ℝ) × (Fin t → Space) | occupied W c.1 = A} := by
  have h : ∀ j, MeasurableSet {c : (Fin s → ℝ) × (Fin t → Space) | ∃ l, c.1 l ∈ W j} := fun j => by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun l =>
      (hW j).measurableSet.preimage ((measurable_pi_apply l).comp measurable_fst)
  simp only [Finset.ext_iff, mem_occupied, ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : j ∈ A
  · simpa [hj] using h j
  · simpa [hj, compl_def] using (h j).compl

/-- The integral is the sum of its pieces. -/
theorem integral_eq_sum_windowPiece (D : Diagram (Fin t) (Fin s)) {γ : ℝ → Space}
    {W : Fin k → Set ℝ} (hW : ∀ j, IsClosed (W j))
    (hint : IntegrableOn (D.knotConfigurationDensity D.edgeTails γ) (D.knotConfigurationDomain γ)) :
    D.knotConfigurationIntegral γ = ∑ A, windowPiece D γ W A := by
  unfold Diagram.knotConfigurationIntegral windowPiece
  simp only [← setIntegral_indicator (measurableSet_occupied hW _)]
  rw [← integral_finsetSum _ fun A _ => hint.indicator (measurableSet_occupied hW A)]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  simp [indicator_apply]

variable {W : Fin k → Set ℝ} {γ : (Fin k → Bool) → ℝ → Space}

/-- A piece depends only on the choices at the windows it occupies. -/
theorem windowPiece_congr (D : Diagram (Fin t) (Fin s)) (hloc : IsLocal W γ)
    (hW : ∀ j, IsClosed (W j)) (hc : ∀ σ, Continuous (γ σ)) {A : Finset (Fin k)}
    {σ σ' : Fin k → Bool} (h : ∀ j ∈ A, σ j = σ' j) :
    windowPiece D (γ σ) W A = windowPiece D (γ σ') W A := by
  have hev : ∀ c : (Fin s → ℝ) × (Fin t → Space), occupied W c.1 = A → ∀ l,
      γ σ =ᶠ[𝓝 (c.1 l)] γ σ' := fun c hc l =>
    hloc σ σ' _ fun j hj => h j (by rw [← hc]; exact mem_occupied.2 ⟨l, hj⟩)
  have hpos : ∀ c : (Fin s → ℝ) × (Fin t → Space), occupied W c.1 = A →
      Diagram.knotPosition (γ σ) c = Diagram.knotPosition (γ σ') c := fun c hc => by
    funext v
    cases v with
    | inl v => rfl
    | inr l => exact (hev c hc l).eq_of_nhds
  have hset : D.knotConfigurationDomain (γ σ) ∩ {c | occupied W c.1 = A} =
      D.knotConfigurationDomain (γ σ') ∩ {c | occupied W c.1 = A} := by
    ext c
    simp only [mem_inter_iff, Diagram.knotConfigurationDomain, mem_ofPred_eq]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨h1, h2, hpos c h4 ▸ h3⟩, h4⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨h1, h2, (hpos c h4).symm ▸ h3⟩, h4⟩⟩
  unfold windowPiece
  rw [hset]
  refine setIntegral_congr_fun
    ((measurableSet_domain D (hc σ')).inter (measurableSet_occupied hW A)) fun c hc => ?_
  simp only [Diagram.knotConfigurationDensity, hpos c hc.2]
  congr 1
  funext b
  rcases b with b | l
  · rfl
  · simp [Diagram.knotCoordinateVector, (hev c hc.2 l).deriv_eq]

/-- **Only the configurations that occupy all windows remain in the alternating sum.** -/
theorem altSum_integral_eq (D : Diagram (Fin t) (Fin s)) (hloc : IsLocal W γ)
    (hW : ∀ j, IsClosed (W j)) (hc : ∀ σ, Continuous (γ σ))
    (hint : ∀ σ, IntegrableOn (D.knotConfigurationDensity D.edgeTails (γ σ))
      (D.knotConfigurationDomain (γ σ))) :
    altSum (fun σ => D.knotConfigurationIntegral (γ σ)) =
      altSum fun σ => windowPiece D (γ σ) W Finset.univ := by
  simp only [fun σ => integral_eq_sum_windowPiece D hW (hint σ), altSum_sum]
  refine Finset.sum_eq_single _ (fun A _ hA => ?_) (by simp)
  obtain ⟨j, hj⟩ : ∃ j, j ∉ A := not_forall.1 fun h => hA (Finset.eq_univ_iff_forall.2 h)
  exact altSum_eq_zero_of_independent j fun σ => windowPiece_congr D hloc hW hc fun i hi =>
    Function.update_of_ne (fun e : i = j => hj (e ▸ hi)) _ _

/-! ### Confined legs -/

/-- A part with a leg of a graph without small loop has another vertex; at equality every vertex
is a leg. -/
theorem IsConfined.card_le {D : Diagram (Fin t) (Fin s)} (hD : D.IsLoopFree) {n : ℕ}
    {ℓ : Fin n → Fin s} (h : IsConfined D ℓ) :
    2 * n ≤ t + s ∧ (2 * n = t + s → t = 0) := by
  obtain ⟨f, hedge, hf⟩ := h
  set p : Fin n × Bool → Fin t ⊕ Fin s := fun x =>
    if x.2 then Sum.inr (ℓ x.1) else vertexOf (D.pair (Sum.inr (ℓ x.1))) with hp
  have hfp : ∀ x, f (p x) = some x.1 := by
    rintro ⟨j, b⟩
    cases b
    · simp only [hp, Bool.false_eq_true, if_false, hedge]
      exact hf j
    · simpa [hp] using hf j
  have hinj : Function.Injective p := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ e
    obtain rfl : i = j := by simpa [hfp] using congrArg f e
    cases b <;> cases b' <;> first | rfl | skip
    · exact absurd e (hD (Sum.inr (ℓ i)))
    · exact absurd e.symm (hD (Sum.inr (ℓ i)))
  refine ⟨by simpa [mul_comm] using Fintype.card_le_of_injective p hinj, fun heq => ?_⟩
  have hsurj : Function.Surjective p := ((Fintype.bijective_iff_injective_and_card p).2
    ⟨hinj, by simp; omega⟩).2
  by_contra ht
  obtain ⟨⟨j, b⟩, hv⟩ := hsurj (Sum.inl ⟨0, Nat.pos_of_ne_zero ht⟩)
  set v : Fin t := ⟨0, Nat.pos_of_ne_zero ht⟩
  -- each half-edge at `v` ends at the leg
  have hall : ∀ i : Fin 3, D.pair (Sum.inl (v, i)) = Sum.inr (ℓ j) := fun i => by
    obtain ⟨⟨j', b'⟩, hw⟩ := hsurj (vertexOf (D.pair (Sum.inl (v, i))))
    have hb : b = false := by
      cases b
      · rfl
      · simp [hp] at hv
    have hj : j' = j := by
      have h1 := congrArg f hw
      rw [hfp, hedge] at h1
      have h2 := congrArg f hv
      rw [hfp] at h2
      exact Option.some_inj.1 (h1.trans (by rw [h2]; rfl))
    subst hj
    cases b'
    · refine absurd ?_ (hD (Sum.inl (v, i)))
      rw [← hw]
      subst hb
      exact hv
    · simp only [hp, if_true] at hw
      rcases hx : D.pair (Sum.inl (v, i)) with ⟨w, i'⟩ | l
      · rw [hx] at hw
        cases hw
      · rw [hx] at hw
        exact congrArg Sum.inr (Sum.inr_injective hw).symm
  simpa using D.pair.injective ((hall 0).trans (hall 1).symm)

/-! ### The limit -/

/-- Bounds on the absolute integral uniform in the radius, with a gain where legs in different
parts are near different points. -/
def UniformBounds (D : Diagram (Fin t) (Fin s)) : Prop :=
  ∀ (η C : ℝ) (n m : ℕ), ∃ (C' : ℝ) (N : ℕ) (β : ℝ), 0 < β ∧
    ∀ (γ : ℝ → Space) (P : Finset ℝ) (r : ℝ), CurveBounds γ P r η C → P.card ≤ m →
      IntegrableOn (D.knotConfigurationDensity D.edgeTails γ) (D.knotConfigurationDomain γ) ∧
      ∫ c in D.knotConfigurationDomain γ, |D.knotConfigurationDensity D.edgeTails γ c| ≤
        C' * (1 + |Real.log r|) ^ N ∧
      ∀ (p : Fin n → Space) (ℓ : Fin n → Fin s), CentreBounds γ P p r η C → ¬ IsConfined D ℓ →
        ∫ c in D.knotConfigurationDomain γ ∩
            {c | ∀ j, ‖γ (c.1 (ℓ j)) - p j‖ ≤ C * r},
          |D.knotConfigurationDensity D.edgeTails γ c| ≤ C' * r ^ β * (1 + |Real.log r|) ^ N

/-- The bounds on the resolutions at small radii, for the windows of the parameters `a`. -/
structure ResolutionBounds (γ : (Fin k → Bool) → ℝ → Space) (P : Finset ℝ) (a : Fin k → ℝ)
    (p : Fin k → Space) (r η C : ℝ) : Prop where
  isLocal : IsLocal (fun j => window r (a j)) γ
  curve : ∀ σ, CurveBounds (γ σ) P r η C
  centre : ∀ σ, CentreBounds (γ σ) P p r η C
  near : ∀ σ j x, x ∈ window r (a j) → ‖γ σ x - p j‖ ≤ C * r

/-- The bounds on resolutions hold after exchanging the two choices at some windows. -/
theorem ResolutionBounds.comp_flip {γ : (Fin k → Bool) → ℝ → Space} {P : Finset ℝ}
    {a : Fin k → ℝ} {p : Fin k → Space} {r η C : ℝ} (h : ResolutionBounds γ P a p r η C)
    (up : Fin k → Bool) :
    ResolutionBounds (fun ε => γ fun j => decide (ε j = up j)) P a p r η C :=
  ⟨fun ε ε' x hx => h.isLocal _ _ x fun j hj => by rw [hx j hj], fun ε => h.curve _,
    fun ε => h.centre _, fun ε => h.near _⟩

/-- Half a power beats a power of the logarithm. -/
theorem tendsto_rpow_mul_log_pow {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    Tendsto (fun r : ℝ => r ^ β * (1 + |Real.log r|) ^ N) (𝓝[>] 0) (𝓝 0) := by
  have hc : 0 < β / (N + 1) := by positivity
  have h0 : Tendsto (fun r : ℝ => r ^ (β / (N + 1)) * (1 + |Real.log r|)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ (β / (N + 1))) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 _ (Or.inr hc.le)).tendsto
      rw [Real.zero_rpow hc.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h2 := (tendsto_log_mul_rpow_nhdsGT_zero hc).abs
    rw [abs_zero] at h2
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
    ring
  have h := h0.pow (N + 1)
  rw [zero_pow (by omega)] at h
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun r (hr : (0 : ℝ) < r) => by positivity)
    (eventually_nhdsWithin_of_forall fun r (hr : (0 : ℝ) < r) => ?_) h
  rw [mul_pow, ← Real.rpow_mul_natCast hr.le, Nat.cast_succ, div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (Nat.le_succ N)) (by positivity)

/-- The bounds on all the pieces of one graph. -/
theorem exists_windowPiece_bound {D : Diagram (Fin t) (Fin s)} (hD : UniformBounds D) (η C : ℝ)
    (k m : ℕ) : ∃ (C' : ℝ) (N : ℕ) (β : ℝ), 0 ≤ C' ∧ 0 < β ∧
      ∀ (γ : (Fin k → Bool) → ℝ → Space) (P : Finset ℝ) (a : Fin k → ℝ) (p : Fin k → Space)
        (r : ℝ), ResolutionBounds γ P a p r η C → P.card ≤ m → r ≤ 1 → ∀ σ A,
        IntegrableOn (D.knotConfigurationDensity D.edgeTails (γ σ))
          (D.knotConfigurationDomain (γ σ)) ∧
        |windowPiece D (γ σ) (fun j => window r (a j)) A| ≤ C' * (1 + |Real.log r|) ^ N ∧
        ((∀ ℓ : Fin A.card → Fin s, ¬ IsConfined D ℓ) →
          |windowPiece D (γ σ) (fun j => window r (a j)) A| ≤
            C' * r ^ β * (1 + |Real.log r|) ^ N) := by
  choose C' N β hβ h using fun n : Fin (k + 1) => hD η C n m
  refine ⟨∑ n, |C' n| * (Fintype.card (Fin n.val → Fin s) + 1), Finset.univ.sup N,
    Finset.univ.inf' Finset.univ_nonempty β, by positivity,
    (Finset.lt_inf'_iff _).2 fun n _ => hβ n, fun γ P a p r hR hP hr1 σ A => ?_⟩
  set L := 1 + |Real.log r|
  have hL : 1 ≤ L := by simp [L]
  have hr := (hR.curve σ).r_pos
  set n : Fin (k + 1) := ⟨A.card, Nat.lt_succ_of_le (by simpa using A.card_le_univ)⟩
  obtain ⟨hint, hall, hfine⟩ := h n (γ σ) P r (hR.curve σ) hP
  set f := D.knotConfigurationDensity D.edgeTails (γ σ)
  set Ω := D.knotConfigurationDomain (γ σ)
  set E := Ω ∩ {c | occupied (fun j => window r (a j)) c.1 = A}
  have habs : |windowPiece D (γ σ) (fun j => window r (a j)) A| ≤ ∫ c in E, |f c| :=
    abs_integral_le_integral_abs
  have hcoef : |C' n| * (Fintype.card (Fin n.val → Fin s) + 1) ≤
      ∑ n : Fin (k + 1), |C' n| * (Fintype.card (Fin n.val → Fin s) + 1) :=
    Finset.single_le_sum (f := fun n : Fin (k + 1) =>
      |C' n| * (Fintype.card (Fin n.val → Fin s) + 1)) (fun i _ => by positivity)
        (Finset.mem_univ n)
  have hpow : L ^ N n ≤ L ^ Finset.univ.sup N :=
    pow_le_pow_right₀ hL (Finset.le_sup (f := N) (Finset.mem_univ n))
  refine ⟨hint, habs.trans ?_, fun hconf => habs.trans ?_⟩
  · refine ((setIntegral_mono_set hint.abs (Eventually.of_forall fun c => abs_nonneg _)
      inter_subset_left.eventuallyLE).trans hall).trans ?_
    refine mul_le_mul ((le_abs_self _).trans (le_trans ?_ hcoef)) hpow (by positivity)
      (by positivity)
    exact le_mul_of_one_le_right (abs_nonneg _) (by simp)
  · set e := A.equivFin.symm
    set Fset := fun ℓ : Fin n.val → Fin s =>
      Ω ∩ {c | ∀ i, ‖γ σ (c.1 (ℓ i)) - p (e i).1‖ ≤ C * r}
    have hcentre : CentreBounds (γ σ) P (fun i : Fin n.val => p (e i).1) r η C :=
      ⟨fun i => (hR.centre σ).bounded _, fun i j hij => (hR.centre σ).apart _ _
        (fun h' => hij (e.injective (Subtype.ext h'))), fun i => (hR.centre σ).scale_le _⟩
    have hsub : E ⊆ ⋃ ℓ, Fset ℓ := fun c hc => by
      have hl : ∀ i : Fin n.val, ∃ l, c.1 l ∈ window r (a (e i).1) := fun i =>
        (mem_occupied (W := fun j => window r (a j))).1 (by
          have h2 : occupied (fun j => window r (a j)) c.1 = A := hc.2
          rw [h2]
          exact (e i).2)
      choose ℓ hℓ using hl
      exact mem_iUnion.2 ⟨ℓ, hc.1, fun i => hR.near σ _ _ (hℓ i)⟩
    have hFint : ∀ ℓ, IntegrableOn f (Fset ℓ) := fun ℓ => hint.mono_set inter_subset_left
    have hF : ∀ ℓ, MeasurableSet (Fset ℓ) := fun ℓ =>
      (measurableSet_domain D (hR.curve σ).smooth.continuous).inter (by
        simp only [ofPred_forall]
        exact MeasurableSet.iInter fun i => (isClosed_le ((((hR.curve σ).smooth.continuous.comp
          ((continuous_apply (ℓ i)).comp continuous_fst)).sub continuous_const).norm)
            continuous_const).measurableSet)
    calc ∫ c in E, |f c| ≤ ∫ c in E, ∑ ℓ, (Fset ℓ).indicator (fun c => |f c|) c := by
          refine setIntegral_mono_on (hint.mono_set inter_subset_left).abs
            (integrable_finsetSum _ fun ℓ _ =>
              (hint.mono_set inter_subset_left).abs.indicator (hF ℓ))
            ((measurableSet_domain D (hR.curve σ).smooth.continuous).inter
              (measurableSet_occupied (fun j => isClosed_window _ _) A)) fun c hc => ?_
          obtain ⟨ℓ, hℓ⟩ := mem_iUnion.1 (hsub hc)
          exact le_trans (le_of_eq (indicator_of_mem hℓ fun c => |f c|).symm)
            (Finset.single_le_sum (f := fun ℓ => (Fset ℓ).indicator (fun c => |f c|) c)
              (fun ℓ _ => indicator_nonneg (fun c _ => abs_nonneg _) _) (Finset.mem_univ ℓ))
      _ = ∑ ℓ, ∫ c in E ∩ Fset ℓ, |f c| := by
          rw [integral_finsetSum _ fun ℓ _ =>
            (hint.mono_set inter_subset_left).abs.indicator (hF ℓ)]
          simp only [setIntegral_indicator (hF _), E]
      _ ≤ ∑ _ℓ : Fin n.val → Fin s, C' n * r ^ β n * L ^ N n :=
          Finset.sum_le_sum fun ℓ _ => (setIntegral_mono_set (hFint ℓ).abs
            (Eventually.of_forall fun c => abs_nonneg _) inter_subset_right.eventuallyLE).trans
              (hfine _ ℓ hcentre (hconf ℓ))
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
          have hrp : r ^ β n ≤ r ^ Finset.univ.inf' Finset.univ_nonempty β :=
            Real.rpow_le_rpow_of_exponent_ge hr hr1 (Finset.inf'_le _ (Finset.mem_univ n))
          refine mul_le_mul (mul_le_mul (le_trans ?_ hcoef) hrp (by positivity) (by positivity))
            hpow (by positivity) (by positivity)
          rw [mul_comm (|C' n|)]
          exact mul_le_mul (by simp) (le_abs_self _) (by
            have := (integral_nonneg (μ := volume.restrict Ω) fun c => abs_nonneg (f c)).trans hall
            exact nonneg_of_mul_nonneg_left this (by positivity)) (by positivity)

/-- **The alternating sums of the terms below the degree of the double points tend to zero.** -/
theorem tendsto_altSum_mul {D : Diagram (Fin t) (Fin s)} (hD : D.IsLoopFree)
    (hDb : UniformBounds D) (hθ : UniformBounds Diagram.singleChord) {n m : ℕ} {η C r₀ : ℝ}
    (hr₀ : 0 < r₀) {γ : ℝ → (Fin k → Bool) → ℝ → Space} {P : Finset ℝ} (hP : P.card ≤ m)
    {a : Fin k → ℝ} {p : Fin k → Space}
    (hγ : ∀ r ∈ Ioo 0 r₀, ResolutionBounds (γ r) P a p r η C)
    (hdeg : 2 * n + (t + s) < 2 * k ∨ 2 * n + (t + s) = 2 * k ∧ 0 < t) :
    Tendsto (fun r => altSum fun σ =>
      Diagram.singleChord.knotConfigurationIntegral (γ r σ) ^ n *
        D.knotConfigurationIntegral (γ r σ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C₁, N₁, β₁, hC₁, hβ₁, h₁⟩ := exists_windowPiece_bound hθ η C k m
  obtain ⟨C₂, N₂, β₂, hC₂, hβ₂, h₂⟩ := exists_windowPiece_bound hDb η C k m
  set β := min β₁ β₂
  have hlim := (tendsto_rpow_mul_log_pow (lt_min hβ₁ hβ₂) (N₁ * n + N₂)).const_mul
    ((Fintype.card ((Fin n → Finset (Fin k)) × Finset (Fin k)) : ℝ) * (2 ^ k * (C₁ ^ n * C₂)))
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ one_pos)] with r hr
  have hr1 : r ≤ 1 := (hr.2.trans_le (min_le_right _ _)).le
  have hR := hγ r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  set W := fun j => window r (a j)
  set L := 1 + |Real.log r|
  have hL : 1 ≤ L := by simp [L]
  have hWc : ∀ j, IsClosed (W j) := fun j => isClosed_window _ _
  have hγc : ∀ σ, Continuous (γ r σ) := fun σ => (hR.curve σ).smooth.continuous
  set I := fun (x : (Fin n → Finset (Fin k)) × Finset (Fin k)) σ =>
    (∏ i, windowPiece Diagram.singleChord (γ r σ) W (x.1 i)) * windowPiece D (γ r σ) W x.2 with hI
  have hsplit : (fun σ => Diagram.singleChord.knotConfigurationIntegral (γ r σ) ^ n *
      D.knotConfigurationIntegral (γ r σ)) = fun σ => ∑ x, I x σ := by
    funext σ
    rw [integral_eq_sum_windowPiece _ hWc (h₁ _ P a p r hR hP hr1 σ ∅).1,
      integral_eq_sum_windowPiece _ hWc (h₂ _ P a p r hR hP hr1 σ ∅).1, Fintype.sum_pow,
      Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [Real.norm_eq_abs, hsplit, altSum_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp only [β, L]; ring :
      ∑ _x : (Fin n → Finset (Fin k)) × Finset (Fin k),
        2 ^ k * (C₁ ^ n * C₂ * (r ^ β * L ^ (N₁ * n + N₂))) = _))
  by_cases hx : ∃ j, j ∉ x.2 ∧ ∀ i, j ∉ x.1 i
  · obtain ⟨j, hj2, hj1⟩ := hx
    rw [altSum_eq_zero_of_independent j fun σ => ?_, abs_zero]
    · have := hr.1
      positivity
    have hc : ∀ A : Finset (Fin k), j ∉ A → ∀ i ∈ A, Function.update σ j (!σ j) i = σ i :=
      fun A hA i hi => Function.update_of_ne (fun e : i = j => hA (e ▸ hi)) _ _
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ =>
        windowPiece_congr Diagram.singleChord hR.isLocal hWc hγc (hc _ (hj1 i)))
      (windowPiece_congr D hR.isLocal hWc hγc (hc _ hj2))
  push Not at hx
  refine abs_altSum_le fun σ => ?_
  have hall₁ := fun A => (h₁ _ P a p r hR hP hr1 σ A).2
  have hall₂ := fun A => (h₂ _ P a p r hR hP hr1 σ A).2
  -- some piece has a gain
  have hcount : k ≤ x.2.card + ∑ i, (x.1 i).card := by
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ ≤ (x.2 ∪ Finset.univ.biUnion x.1).card := Finset.card_le_card fun j _ => by
          by_cases hj : j ∈ x.2
          · exact Finset.mem_union_left _ hj
          · obtain ⟨i, hi⟩ := hx j hj
            exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩)
      _ ≤ _ := (Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_biUnion_le)
  have hgain : (∀ ℓ : Fin x.2.card → Fin s, ¬ IsConfined D ℓ) ∨
      ∃ i, ∀ ℓ : Fin (x.1 i).card → Fin 2, ¬ IsConfined Diagram.singleChord ℓ := by
    by_contra! h
    obtain ⟨⟨ℓ, hℓ⟩, h'⟩ := h
    obtain ⟨hle, heq⟩ := IsConfined.card_le hD hℓ
    have h'' : ∀ i, (x.1 i).card ≤ 1 := fun i => by
      obtain ⟨ℓ', hℓ'⟩ := h' i
      have := (IsConfined.card_le Diagram.isLoopFree_singleChord hℓ').1
      omega
    have hsum : ∑ i, (x.1 i).card ≤ n := (Finset.sum_le_sum fun i _ => h'' i).trans (by simp)
    rcases hdeg with hlt | ⟨he, ht⟩
    · omega
    · exact ht.ne' (heq (by omega))
  have hr0 := hr.1
  have hrβ : ∀ {β' : ℝ}, β ≤ β' → r ^ β' ≤ r ^ β := fun hb =>
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hb
  simp only [hI, abs_mul, Finset.abs_prod]
  rcases hgain with h | ⟨i, h⟩
  · calc (∏ i, |windowPiece Diagram.singleChord (γ r σ) W (x.1 i)|) * |windowPiece D (γ r σ) W x.2|
        ≤ (∏ _i : Fin n, C₁ * L ^ N₁) * (C₂ * r ^ β * L ^ N₂) :=
          mul_le_mul (Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => (hall₁ _).1)
            (((hall₂ _).2 h).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hrβ (min_le_right _ _)) hC₂) (by positivity)))
            (abs_nonneg _)
            (by positivity)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
  · calc (∏ i, |windowPiece Diagram.singleChord (γ r σ) W (x.1 i)|) * |windowPiece D (γ r σ) W x.2|
        ≤ (∏ i' : Fin n, C₁ * L ^ N₁ * if i' = i then r ^ β else 1) * (C₂ * L ^ N₂) := by
          refine mul_le_mul (Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i' _ => ?_)
            (hall₂ _).1 (abs_nonneg _) (Finset.prod_nonneg fun i' _ => by positivity)
          split_ifs with hi'
          · subst hi'
            exact ((hall₁ _).2 h).trans (by
              rw [mul_right_comm]
              exact mul_le_mul_of_nonneg_left (hrβ (min_le_left _ _)) (by positivity))
          · simpa using (hall₁ _).1
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring

end Jacobi.Universality
