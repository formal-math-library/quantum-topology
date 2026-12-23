/-
Operators over a cylinder with the same limits are comparable, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FarOut
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineOperators
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Approximable

/-!
# Operators over a cylinder with the same limits over orbifolds

Two operators over a cylinder whose slice terms have the same limits differ by a term which is small
far out.  Such a term is compact on the sections of class `L²_1`, so the signs of the two operators
can be compared.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.norm_sliceTerm_le`: slice terms are small on sections
  which vanish at the times where they are large.
* `FurtherProofs.Orbifold.MetricBundle.sub_mem_approximable_of_mem_lineOperators`: operators
  with the same limits differ by a limit of operators of finite rank.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

/-- Paths with the same limits are near each other far out. -/
private theorem exists_forall_norm_sub_le {X : Type*} [NormedAddCommGroup X] {σ : ℝ}
    (hσ : σ * σ = 1) {b b' : ℝ → X} {β₀ β₁ : X} (h₀ : Tendsto (fun t => b (σ * t)) atBot (𝓝 β₀))
    (h₁ : Tendsto (fun t => b (σ * t)) atTop (𝓝 β₁))
    (h₀' : Tendsto (fun t => b' (σ * t)) atBot (𝓝 β₀))
    (h₁' : Tendsto (fun t => b' (σ * t)) atTop (𝓝 β₁)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ t, R ≤ |t| → ‖b' t - b t‖ ≤ ε := by
  have h2 := (h₀'.sub h₀).norm
  have h3 := (h₁'.sub h₁).norm
  rw [sub_self, norm_zero] at h2 h3
  obtain ⟨a, ha⟩ := eventually_atBot.1 (h2.eventually_le_const hε)
  obtain ⟨c, hc⟩ := eventually_atTop.1 (h3.eventually_le_const hε)
  refine ⟨max (-a) c, fun t ht => ?_⟩
  have h4 : |σ * t| = |t| := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    linear_combination t ^ 2 * hσ
  have h5 : σ * (σ * t) = t := by linear_combination t * hσ
  rw [← h4] at ht
  rcases le_abs'.1 ht with h | h
  · have h6 := ha _ (h.trans (neg_le.1 (le_max_left (-a) c)))
    rwa [h5] at h6
  · have h6 := hc _ ((le_max_right (-a) c).trans h)
    rwa [h5] at h6

namespace MetricBundle

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V)
  {U : Set ℝ} {f : Lp V 2 T.cylinder.volume}

/-- **Sections which vanish at some times** have slices which vanish there. -/
theorem sliceEquiv_ae_eq_zero (hU : IsOpen U)
    (hf : ∀ᵐ p ∂T.cylinder.volume, p.1 ∈ U → f p = 0) :
    ∀ᵐ t : ℝ, t ∈ U → F.sliceEquiv f t = 0 := by
  have hi : LocallyIntegrable (⇑(F.sliceEquiv f)) (volume : Measure ℝ) :=
    (Lp.memLp _).locallyIntegrable one_le_two
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.locallyIntegrableOn U)
    fun θ hθ hc hθU => ?_
  have hi' : Integrable fun t => θ t • F.sliceEquiv f t :=
    hi.integrable_smul_left_of_hasCompactSupport hθ.continuous hc
  refine (Completion.denseRange_coe (α := SmoothSection F)).eq_zero_of_inner_right ℝ fun φ => ?_
  have h : F.cylinder.IsSmooth fun p => θ p.1 • φ p.2 :=
    φ.isSmooth.comp_snd.smul (hθ.contMDiff.comp contMDiff_fst)
  have hs : HasCompactSupport fun p : ℝ × N => θ p.1 • φ p.2 :=
    .intro (hc.isCompact.prod isCompact_univ) fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport (f := θ) fun h => hp ⟨h, mem_univ _⟩, zero_smul]
  have h1 := h.memLp 2 hs
  have h2 := F.sliceEquiv.inner_map_map h1.toLp f
  rw [← integral_inner hi']
  refine Eq.trans ?_ (h2.trans ?_)
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h.coeFn_sliceEquiv h1.coeFn_toLp] with t ht
    rw [ht, real_inner_smul_right, ← real_inner_smul_left]
    exact congrArg (⟪·, _⟫) (Completion.coe_smul (θ t) φ).symm
  · rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h1.coeFn_toLp, hf] with p hp hp'
    by_cases hpU : p.1 ∈ U
    · rw [hp' hpU, inner_zero_right]
      rfl
    · rw [hp, image_eq_zero_of_notMem_tsupport fun h => hpU (hθU h), zero_smul, inner_zero_left]
      rfl

/-- **A slice term is small** on the sections which vanish at the times where it is large. -/
theorem norm_sliceTerm_le (hU : IsOpen U) (hf : ∀ᵐ p ∂T.cylinder.volume, p.1 ∈ U → f p = 0)
    {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {ε : ℝ}
    (hb : ∀ t ∉ U, ‖b t‖ ≤ ε) : ‖F.sliceTerm b f‖ ≤ ε * ‖f‖ := by
  rw [← F.sliceEquiv.norm_map, ← F.sliceEquiv.norm_map f]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_sliceEquiv_sliceTerm b f, F.sliceEquiv_ae_eq_zero hU hf] with t h1 h2
  rw [h1]
  by_cases ht : t ∈ U
  · rw [h2 ht, map_zero, norm_zero, mul_zero]
  · exact (b t).le_of_opNorm_le (hb t ht) _

end Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M (n + 1)} {Ψ : T.End J} {V V' W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : MetricBundle Ψ.frame V}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
  {b b' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

omit [I.Boundaryless] in
/-- The difference of two slice terms is small on sections which vanish at the times where it is
large. -/
theorem norm_compLpL_sliceTerm_le {U : Set ℝ} (hU : IsOpen U) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ t ∉ U, ‖b' t - b t‖ ≤ ε) {f : Lp V' 2 Ψ.frame.cylinder.volume}
    (hf : ∀ᵐ p ∂Ψ.frame.cylinder.volume, p.1 ∈ U → f p = 0) :
    ‖L'.compLpL 2 _ (F.sliceTerm (b' - b) (L.compLpL 2 _ f))‖ ≤ ‖L'‖ * ε * ‖L‖ * ‖f‖ := by
  have h1 := F.norm_sliceTerm_le hU (f := L.compLpL 2 _ f) (by
    filter_upwards [L.coeFn_compLpL (p := 2) f, hf] with p hp hp' hpU
    rw [hp, hp' hpU, map_zero]) (b := b' - b) hb
  have h2 := (L.compLpL 2 Ψ.frame.cylinder.volume).le_of_opNorm_le L.norm_compLpL_le f
  refine ((L'.compLpL 2 _).le_of_opNorm_le L'.norm_compLpL_le _).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hε)) (norm_nonneg L')

variable [FiniteDimensional ℝ V'] {F' : MetricBundle Ψ.frame.cylinder V'}

variable (b b') in
omit [I.Boundaryless] in
/-- The difference of two operators with the same symbol. -/
theorem lineOperator_sub_apply (G : F'.jets) :
    F.lineOperator F' γ L L' b' G - F.lineOperator F' γ L L' b G =
      L'.compLpL 2 _ (F.sliceTerm (b' - b) (L.compLpL 2 _ (F'.jetValue G))) := by
  have h1 (c : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
      F.lineOperator F' γ L L' c G = F'.diracOperator γ 0 G +
        L'.compLpL 2 _ (F.sliceTerm c (L.compLpL 2 _ (F'.jetValue G))) := diracOperator_eq_add G
  refine (congrArg₂ (· - ·) (h1 b') (h1 b)).trans ((add_sub_add_left_eq_sub _ _ _).trans ?_)
  exact (map_sub (L'.compLpL 2 _) _ _).symm.trans (congrArg _
    (DFunLike.congr_fun (map_sub F.sliceTerm b' b) _).symm)

variable [FiniteDimensional ℝ W]
  {β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {K K' : F'.jets →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}

omit [I.Boundaryless] in
/-- **Operators with the same limits** differ by a limit of operators of finite rank. -/
theorem sub_mem_approximable_of_mem_lineOperators (hK : K ∈ F.lineOperators F' γ L L' β₀ β₁)
    (hK' : K' ∈ F.lineOperators F' γ L L' β₀ β₁) :
    K' - K ∈ approximable F'.jets (Lp W 2 Ψ.frame.cylinder.volume) := by
  obtain ⟨b, h₀, h₁, rfl⟩ := hK
  obtain ⟨b', h₀', h₁', rfl⟩ := hK'
  let B : Lp V' 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume :=
    L'.compLpL 2 _ ∘L F.sliceTerm (b' - b) ∘L L.compLpL 2 _
  have h1 : IsCompactOperator (B ∘L F'.jetValue) := by
    have h0 : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) fun p : ℝ × Ψ.Slice => p.1 ^ 2 :=
      (contDiff_id.pow 2).contMDiff.comp contMDiff_fst
    refine F'.isCompactOperator_comp_jetValue h0 (fun R => ?_) fun ε hε => ?_
    · refine ((isCompact_Icc (a := -√R) (b := √R)).prod isCompact_univ).of_isClosed_subset
        (isClosed_le (continuous_fst.pow 2) continuous_const) fun p hp => ⟨?_, mem_univ _⟩
      exact abs_le.1 (Real.abs_le_sqrt hp)
    · obtain ⟨R, hR⟩ := exists_forall_norm_sub_le Ψ.sign_mul_self h₀ h₁ h₀' h₁'
        (ε := ε / (‖L'‖ * ‖L‖ + 1)) (by positivity)
      refine ⟨R ^ 2, fun f hf => (norm_compLpL_sliceTerm_le (U := {t | |t| < R})
        (isOpen_lt continuous_abs continuous_const) (by positivity)
          (fun t ht => hR t (not_lt.1 ht)) (hf.mono fun p hp hpR => hp ?_)).trans
            (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))⟩
      · exact sq_le_sq' (abs_lt.1 hpR).1.le (abs_lt.1 hpR).2.le
      · rw [mul_right_comm, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  have h2 : B ∘L F'.jetValue = F.lineOperator F' γ L L' b' - F.lineOperator F' γ L L' b :=
    ContinuousLinearMap.ext fun G => (lineOperator_sub_apply b b' G).symm
  exact (congrArg (· ∈ approximable F'.jets (Lp W 2 Ψ.frame.cylinder.volume)) h2).mp
    (mem_approximable_of_isCompactOperator h1)

end MetricBundle

end FurtherProofs.Orbifold
