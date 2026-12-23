/-
Morse functions whose sublevel at zero is the lower side of a node.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Morse.PrescribedValues
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.AdaptedChart
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseShift
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior

/-!
# Functions separated by a node

A node of a Morse function is the sublevel at zero of a second Morse function with the same
critical points, with Morse charts of the indices of the zeros of the field, with distinct
critical values, those of index at most one below zero and those of index at least three above a
second level, those of index two between.

## Main results

* `HandleCalculus.Cerf.eq_of_isLinearZero`: at a zero of a pseudo-gradient the index of the field
  is that of the second derivative;
* `HandleCalculus.Cerf.exists_morse_separated`: the function of a node.
-/

noncomputable section

open Set Function Filter Real Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

section Index

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f g : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)} {p : M} {i j : ℕ}

/-- Let `g` have the second derivative of `f` at a zero of a pseudo-gradient of `f` and a Morse
chart there.  Then the index of the chart is that of the zero. -/
theorem eq_of_isLinearZero (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hX : IsPseudoGradient f X) (hp : IsLinearZero X p i)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g)
    (hgH : chartHessian (𝓡 n) g p = chartHessian (𝓡 n) f p)
    {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hχ : IsMorseChart g p j χ)
    (hj : j ≤ n) : i = j := by
  obtain ⟨e, he⟩ := hp.exists_chart
  have hsymm : ∀ {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))},
      c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M → ∀ {y}, y ∈ c.target →
      IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ c.symm y := fun {c} hc {y} hy =>
    ⟨⟨c.symm.toPartialEquiv, c.open_target, c.open_source,
      contMDiffOn_symm_of_mem_maximalAtlas hc, contMDiffOn_of_mem_maximalAtlas hc⟩, hy,
      fun _ _ => rfl⟩
  have he0 : (0 : Coords n) ∈ e.target := he.map_center ▸ e.map_source he.mem_source
  have hep : e.symm 0 = p := he.map_center ▸ e.left_inv he.mem_source
  obtain ⟨hχa, hχp, hχ0, -⟩ := id hχ
  have hχt : (0 : Coords n) ∈ χ.target := hχ0 ▸ χ.map_source hχp
  have hχs : χ.symm 0 = p := hχ0 ▸ χ.left_inv hχp
  have hf2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 f p := (hf p).of_le (WithTop.coe_le_coe.2 le_top)
  have hg2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 g p := (hg p).of_le (WithTop.coe_le_coe.2 le_top)
  have hfc : IsCriticalPoint (𝓡 n) f p :=
    hX.eq_zero_iff.1 hp.field_eq_zero
  have hgc : IsCriticalPoint (𝓡 n) g p := (hχ.isNondegenerateCriticalPoint hg2).2.2.1
  set F : Coords n → ℝ := f ∘ e.symm
  set B : Coords n ≃L[ℝ] Coords n :=
    ((hsymm he.mem_atlas he0).mfderivToContinuousLinearEquiv (by simp)).trans
    ((hsymm hχa hχt).mfderivToContinuousLinearEquiv (by simp)).symm with hB
  have hself : ∀ (q : Coords n → ℝ) (u v : Coords n),
      chartHessian (𝓡 n) q 0 u v = fderiv ℝ (fderiv ℝ q) 0 u v := fun q u v => by
    simp [chartHessian, extChartAt, chartAt_self_eq]
  have hH : ∀ v, fderiv ℝ (fderiv ℝ F) 0 v v = 2 * morseForm j (B v) := fun v => by
    have h1 := chartHessian_comp_isLocalDiffeomorphAt (hsymm he.mem_atlas he0)
      BoundarylessManifold.isInteriorPoint (hep.symm ▸ hf2) (hep.symm ▸ hfc) v v
    have h2 := chartHessian_comp_isLocalDiffeomorphAt (hsymm hχa hχt)
      BoundarylessManifold.isInteriorPoint (hχs.symm ▸ hg2) (hχs.symm ▸ hgc) (B v) (B v)
    have hBv : differential (𝓡 n) (𝓡 n) χ.symm 0 (B v) = differential (𝓡 n) (𝓡 n) e.symm 0 v :=
      ((hsymm hχa hχt).mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply
        ((hsymm he.mem_atlas he0).mfderivToContinuousLinearEquiv (by simp) v)
    rw [hBv, hχs, hgH, ← hep, ← h1] at h2
    refine ((hself F v v).symm.trans (h2.symm.trans (hself _ (B v) (B v)))).trans ?_
    have hev : g ∘ χ.symm =ᶠ[𝓝 (0 : Coords n)] fun w => g p + morseForm j w := by
      simpa using hχ.eventuallyEq
    rw [hev.fderiv.fderiv_eq, morseForm, Finset.mul_sum]
    have hu : B v = ∑ l, B v l • EuclideanSpace.single l (1 : ℝ) := by
      simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (B v)).symm
    conv_lhs => arg 2; rw [hu]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    erw [fderiv_fderiv_morseForm j (g p) 0 (B v) l]
    ring
  refine index_eq_of_apply_linField_nonneg hp.1 hj hH fun u => ?_
  -- along the segment to the centre the rate of the function stays nonnegative
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hF2 : ContDiffAt ℝ 2 F ((0 : ℝ) • u) := by
    rw [zero_smul]
    exact contDiffAt_comp_symm hf he.mem_atlas he0
  have hd := hasDerivAt_fderiv_apply_segment (v := linField i u) hF2
  have h0 : fderiv ℝ F ((0 : ℝ) • u) (linField i u) = 0 := by
    have := (fderiv_comp_symm_eq_zero_iff he.mem_atlas hf he.mem_source).1 hfc
    rw [he.map_center] at this
    rw [zero_smul, this]; rfl
  rw [zero_smul] at hd
  have hslope := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  refine ge_of_tendsto hslope ?_
  have hcont : Tendsto (fun r : ℝ => r • u) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun r : ℝ => r • u := continuous_id.smul continuous_const
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hcont.eventually (e.open_target.mem_nhds he0), self_mem_nhdsWithin]
    with r hr (hr0 : 0 < r)
  set x := e.symm (r • u)
  have hx : x ∈ e.source := e.map_target hr
  have hne : x ≠ p := fun h => smul_ne_zero hr0.ne' hu (by
    rw [← e.right_inv hr, show e.symm (r • u) = p from h, he.map_center])
  have hnc : ¬IsCriticalPoint (𝓡 n) f x := fun h =>
    hne ((he.eq_zero_iff hx).1 (hX.eq_zero x h))
  have hpos := hX.pos x hnc
  have hrate : differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x) = fderiv ℝ F (r • u) (linField i (r • u)) := by
    have hev : f =ᶠ[𝓝 x] F ∘ e := eventually_of_mem (e.open_source.mem_nhds hx) fun z hz => by
      simp [F, e.left_inv hz]
    have hFd : MDifferentiableAt 𝓘(ℝ, Coords n) 𝓘(ℝ, ℝ) F (e x) :=
      ((contDiffAt_comp_symm hf he.mem_atlas (e.map_source hx)).differentiableAt
        (by simp)).mdifferentiableAt
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x (X x) = _
    rw [hev.mfderiv_eq, mfderiv_comp x hFd
      ((contMDiffAt_of_mem_maximalAtlas he.mem_atlas hx).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, e.right_inv hr]
    refine congrArg (fderiv ℝ F (r • u)) (PiLp.ext fun l => ?_)
    rw [linField_apply, ← e.right_inv hr]
    exact he.differential_apply x hx l
  have hlin : linField i (r • u) = r • linField i u := PiLp.ext fun l => by
    simp [linField_apply, mul_left_comm]
  rw [hrate, hlin, map_smul, smul_eq_mul] at hpos
  rw [slope_def_field, sub_zero, h0, sub_zero]
  exact div_nonneg (pos_of_mul_pos_right hpos hr0.le).le hr0.le

end Index

/-- Rescaled to the interval from `-δ` to `δ`, the smooth step less one half has the sign of its
argument, stays in `[-1/2, 1/2]`, is constant outside the interval, rises and has positive slope
at zero. -/
theorem exists_signStep {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ Monotone σ ∧ (∀ t, |σ t| ≤ 1 / 2) ∧ σ 0 = 0 ∧
      (∀ t, 0 < t → 0 < σ t) ∧ (∀ t, t < 0 → σ t < 0) ∧
      (∀ t, δ ≤ t → σ t = 1 / 2) ∧ (∀ t, t ≤ -δ → σ t = -(1 / 2)) ∧ 0 < deriv σ 0 := by
  set σ : ℝ → ℝ := fun t => smoothTransition ((t / δ + 1) / 2) - 1 / 2
  have hmono : Monotone σ := fun s t h =>
    sub_le_sub_right (smoothTransition.monotone (by gcongr)) _
  have he : ∀ x : ℝ, 0 < x → expNegInvGlue x = exp (-x⁻¹) := fun x hx => by
    simp [expNegInvGlue, not_le.2 hx]
  -- the sign
  have hcmp : ∀ x, 1 / 2 < x → x < 1 → 1 / 2 < smoothTransition x := fun x h1 h2 => by
    have hx : 0 < x := by linarith
    have hy : 0 < 1 - x := by linarith
    rw [smoothTransition, he x hx, he _ hy, lt_div_iff₀ (by positivity)]
    have : exp (-(1 - x)⁻¹) < exp (-x⁻¹) :=
      exp_lt_exp.2 (neg_lt_neg (inv_strictAnti₀ hy (by linarith)))
    linarith
  have hhalf : smoothTransition (1 / 2) = 1 / 2 := by
    have h := expNegInvGlue.pos_of_pos (one_half_pos (α := ℝ))
    rw [smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    norm_num
  have hrefl : ∀ u : ℝ, smoothTransition (1 - u) = 1 - smoothTransition u := fun u => by
    simp only [smoothTransition, sub_sub_cancel]
    have := smoothTransition.pos_denom u
    rw [add_comm (expNegInvGlue (1 - u))]
    field_simp
    ring
  have hsymm : ∀ t, σ (-t) = -σ t := fun t => by
    simp only [σ]
    rw [show (-t / δ + 1) / 2 = 1 - (t / δ + 1) / 2 by ring, hrefl]
    ring
  have hpos : ∀ t, 0 < t → 0 < σ t := fun t ht => by
    have h1 : 1 / 2 < (t / δ + 1) / 2 := by have := div_pos ht hδ; linarith
    simp only [σ, sub_pos]
    rcases lt_or_ge ((t / δ + 1) / 2) 1 with h | h
    · exact hcmp _ h1 h
    · rw [smoothTransition.one_of_one_le h]; norm_num
  have hhigh : ∀ t, δ ≤ t → σ t = 1 / 2 := fun t ht => by
    have : 1 ≤ t / δ := (one_le_div hδ).2 ht
    simp only [σ]
    rw [smoothTransition.one_of_one_le (by linarith)]
    norm_num
  -- the slope at zero
  have hd : HasDerivAt σ (2 * (1 / (2 * δ))) 0 := by
    set u := expNegInvGlue (1 / 2)
    have hu : 0 < u := expNegInvGlue.pos_of_pos one_half_pos
    have hg : ∀ y, HasDerivAt expNegInvGlue (y⁻¹ ^ 2 * expNegInvGlue y) y := fun y => by
      simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
    have hh : HasDerivAt (fun y => expNegInvGlue (1 - y)) (-(4 * u)) (1 / 2 : ℝ) := by
      refine ((hg _).comp (1 / 2 : ℝ) ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)).congr_deriv ?_
      norm_num [u]
    have hS : HasDerivAt smoothTransition 2 (1 / 2) := by
      refine ((hg (1 / 2)).div ((hg (1 / 2)).add hh)
        (smoothTransition.pos_denom (1 / 2)).ne').congr_deriv ?_
      simp only [Pi.add_apply]
      norm_num [u] at hu ⊢
      field_simp
      ring
    have hi : HasDerivAt (fun t => (t / δ + 1) / 2) (1 / (2 * δ)) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).div_const δ).add_const 1).div_const 2).congr_deriv ?_
      field_simp
    refine (hS.comp_of_eq (0 : ℝ) hi (by simp)).sub_const (1 / 2)
  refine ⟨σ, (smoothTransition.contDiff.comp
    (((contDiff_id.div_const δ).add contDiff_const).div_const 2)).sub contDiff_const, hmono,
    fun t => ?_, ?_, hpos, fun t ht => ?_, hhigh, fun t ht => ?_, ?_⟩
  · rw [abs_le]
    exact ⟨by simp only [σ]; linarith [smoothTransition.nonneg ((t / δ + 1) / 2)],
      by simp only [σ]; linarith [smoothTransition.le_one ((t / δ + 1) / 2)]⟩
  · simp only [σ, zero_div, zero_add, hhalf, sub_self]
  · have := hpos (-t) (neg_pos.2 ht)
    rw [hsymm] at this
    linarith
  · have := hhigh (-t) (by linarith)
    rw [hsymm] at this
    linarith
  · rw [hd.deriv]
    positivity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M}

omit [T2Space M] in
/-- Near the level of a node the field crosses the levels of the cut upwards. -/
theorem IsFieldNode.exists_band (hN : IsFieldNode X φ N) :
    ∃ δ > 0, ∀ x, |N.cut x| ≤ δ → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) N.cut x (X x) := by
  have hd := continuous_differential_apply hN.contMDiff_field hN.isFlowCut.contMDiff
  have hK : IsCompact {x | differential (𝓡 4) 𝓘(ℝ, ℝ) N.cut x (X x) ≤ 0} :=
    (isClosed_le hd continuous_const).isCompact
  rcases eq_empty_or_nonempty {x | differential (𝓡 4) 𝓘(ℝ, ℝ) N.cut x (X x) ≤ 0} with h | h
  · exact ⟨1, one_pos, fun x _ => not_le.1 fun hx => (h ▸ hx : x ∈ (∅ : Set M))⟩
  obtain ⟨x₀, hx₀, hmin⟩ :=
    hK.exists_isMinOn h hN.isFlowCut.contMDiff.continuous.abs.continuousOn
  have hne : 0 < |N.cut x₀| := abs_pos.2 fun h0 => (hN.isFlowCut.pos x₀ h0).not_ge hx₀
  refine ⟨|N.cut x₀| / 2, half_pos hne, fun x hx => not_le.1 fun hle => ?_⟩
  have : |N.cut x₀| ≤ |N.cut x| := hmin hle
  linarith

/-- A node of a Morse function is the sublevel at zero of a Morse function with the same critical
points, near the level a rising function of the cut, with distinct critical values and Morse
charts of the indices of the zeros, those of index at most one below zero and those of index at
least three above `b`. -/
theorem exists_morse_separated (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hN : IsFieldNode X φ N) :
    ∃ (g : M → ℝ) (b : ℝ), IsMorseFunction (𝓡 4) g ∧ 0 < b ∧
      InjOn g {p | IsCriticalPoint (𝓡 4) g p} ∧ (∀ x, g x < 0 ↔ N.cut x < 0) ∧
      (∀ x, g x = 0 ↔ N.cut x = 0) ∧
      (∀ x, N.cut x = 0 → ∃ a : ℝ, 0 < a ∧ differential (𝓡 4) 𝓘(ℝ, ℝ) g x =
        a • differential (𝓡 4) 𝓘(ℝ, ℝ) N.cut x) ∧
      (∀ p, IsCriticalPoint (𝓡 4) g p ↔ X p = 0) ∧
      ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ b ∧ ∃ i, HasMorseIndex 4 g p i ∧
        IsLinearZero X p i ∧ (g p < 0 ↔ i ≤ 1) ∧ (b < g p ↔ 3 ≤ i) := by
  classical
  have hφ := hN.isFlow
  set C := hf.finite_setOf_isCriticalPoint.toFinset
  have hC : ∀ p, p ∈ C ↔ IsCriticalPoint (𝓡 4) f p := fun p => Set.Finite.mem_toFinset _
  -- the values
  set high : M → Prop := fun p => ∃ i, IsLinearZero X p i ∧ 3 ≤ i
  set key : M → ℕ ×ₗ (ℝ ×ₗ ℕ) := fun p =>
    toLex (if high p then 1 else 0, toLex (f p, C.toList.idxOf p))
  set v : M → ℝ := fun p => ((C.filter fun q => key q < key p).card : ℝ)
  have hvlt : ∀ p q, p ∈ C → key p < key q → v p < v q := fun p q hp h => by
    refine Nat.cast_lt.2 (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨p, ?_, ?_⟩))
    · intro r hr
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, hr.2.trans h⟩
    · simp [hp, h]
    · simp
  have hvinj : InjOn v C := fun p hp q hq e => by
    rcases lt_trichotomy (key p) (key q) with h | h | h
    · exact absurd e (hvlt p q hp h).ne
    · simp only [key, toLex_inj, Prod.mk.injEq] at h
      exact (List.idxOf_inj (Finset.mem_toList.2 hp)).1 h.2.2
    · exact absurd e (hvlt q p hq h).ne'
  have hv : ∀ x a c, IsCriticalPoint (𝓡 4) f a → IsCriticalPoint (𝓡 4) f c → a ≠ c →
      Tendsto (fun t => φ t x) atBot (𝓝 a) → Tendsto (fun t => φ t x) atTop (𝓝 c) →
        v a < v c := by
    intro x a c ha hc hac hxa hxc
    refine hvlt a c ((hC a).2 ha) ?_
    have hψ := hX.isLyapunovFlow hf hφ
    have hnf : X x ≠ 0 := fun h0 => hac (by
      have hfix : ∀ t, φ t x = x := fun t =>
        hφ.eq_self_of_field_eq_zero hN.contMDiff_field h0 t
      simp only [hfix, tendsto_const_nhds_iff] at hxa hxc
      exact hxa.symm.trans hxc)
    have hfac : f a < f c := by
      have hs := hψ.strictMono x hnf
      exact ((hs.monotone.le_of_tendsto ((hf.1.continuous.tendsto a).comp hxa) 0).trans_lt
        (hs (zero_lt_one))).trans_le
          (hs.monotone.ge_of_tendsto ((hf.1.continuous.tendsto c).comp hxc) 1)
    by_cases h1 : high a
    · obtain ⟨i, hi, hi3⟩ := h1
      obtain ⟨j, hj⟩ := hN.isLinearZero c (hX.eq_zero c hc)
      have hpos : 0 < N.cut a :=
        (hN.isFlowCut.ne_zero_of_field_eq_zero hi.field_eq_zero).lt_or_gt.resolve_left fun h =>
          absurd ((hN.neg_iff a i hi).1 h) (by omega)
      have hj2 : high c := by
        refine ⟨j, hj, not_lt.1 fun hlt => ?_⟩
        obtain h | rfl : j ≤ 1 ∨ j = 2 := by omega
        · exact not_tendsto_of_isFlowCut hN.isFlowCut hφ hpos ((hN.neg_iff c j hj).2 h) hxa hxc
        · obtain rfl := hN.noConnection x a c i hi (by omega) hj hxa hxc
          exact hnf hj.field_eq_zero
      simp [key, Prod.Lex.toLex_lt_toLex, show high a from ⟨i, hi, hi3⟩, hj2, hfac]
    · simp only [key, Prod.Lex.toLex_lt_toLex, if_neg h1]
      split_ifs <;> simp [hfac]
  obtain ⟨f₀, hf₀, hf₀X, hf₀c, ε₀, -, hf₀v⟩ := exists_prescribed_criticalValues hf hX hφ v hv
  -- Morse charts away from the level
  obtain ⟨δ, hδ, hband⟩ := hN.exists_band
  set K : Set M := {x | |N.cut x| ≤ δ}
  have hhc := hN.isFlowCut.contMDiff.continuous
  have hKc : IsClosed K := isClosed_le hhc.abs continuous_const
  have hKz : ∀ p, X p = 0 → p ∉ K := fun p hp hpK => by
    have := hband p hpK
    rw [hp, map_zero] at this
    exact lt_irrefl _ this
  obtain ⟨F, hF, hFK, hFH, hFc, hFv, hFch⟩ :=
    exists_isMorseFunction_forall_isMorseChart_of_finite hf₀ hf₀.finite_setOf_isCriticalPoint hKc
  have hcz : ∀ p, IsCriticalPoint (𝓡 4) F p ↔ X p = 0 := fun p =>
    (hFc p).trans hf₀X.eq_zero_iff.symm
  have hFval : ∀ p, IsCriticalPoint (𝓡 4) F p → F p = v p := fun p hp =>
    (hFv p ((hFc p).1 hp)).trans (hf₀v p ((hf₀c p).1 ((hFc p).1 hp))).1
  obtain ⟨B, hB1, hB⟩ : ∃ B, 1 ≤ B ∧ ∀ x, |F x| < B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.1.continuous.continuousOn
    exact ⟨|B| + 1, le_add_of_nonneg_left (abs_nonneg B), fun x => by
      linarith [hB x (mem_univ x), le_abs_self B, Real.norm_eq_abs (F x)]⟩
  obtain ⟨σ, hσs, hσm, hσb, hσ0, hσp, hσn, hσh, hσl, hσd⟩ := exists_signStep (half_pos hδ)
  have hB0 : 0 < B := one_pos.trans_le hB1
  set ε := 1 / (2 * B)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  set g : M → ℝ := fun x => σ (N.cut x) + ε * σ (N.cut x) ^ 2 * F x
  have hεB : ∀ x, |ε * F x| < 1 / 2 := fun x => by
    rw [abs_mul, abs_of_pos hε]
    calc ε * |F x| < ε * B := mul_lt_mul_of_pos_left (hB x) hε
      _ = 1 / 2 := by simp only [ε]; field_simp
  have hbr : ∀ x, 0 < 1 + ε * σ (N.cut x) * F x ∧ 0 < 1 + 2 * (ε * σ (N.cut x) * F x) := fun x => by
    have h1 : |ε * σ (N.cut x) * F x| ≤ |ε * F x| * (1 / 2) := by
      rw [mul_right_comm, abs_mul]
      exact mul_le_mul_of_nonneg_left (hσb _) (abs_nonneg _)
    have := abs_le.1 h1
    have := hεB x
    constructor <;> linarith
  have hgval : ∀ x, g x = σ (N.cut x) * (1 + ε * σ (N.cut x) * F x) := fun x => by
    simp only [g]; ring
  have hgneg : ∀ x, g x < 0 ↔ N.cut x < 0 := fun x => by
    rw [hgval, mul_neg_iff]
    simp only [(hbr x).1, and_true, not_lt.2 (hbr x).1.le, and_false, false_or]
    refine ⟨fun h => not_le.1 fun hle => ?_, hσn _⟩
    exact h.not_ge (hσ0 ▸ hσm hle)
  have hgzero : ∀ x, g x = 0 ↔ N.cut x = 0 := fun x => by
    rw [hgval, mul_eq_zero, or_iff_left (hbr x).1.ne']
    refine ⟨fun h => ?_, fun h => h ▸ hσ0⟩
    rcases lt_trichotomy (N.cut x) 0 with hlt | he | hgt
    exacts [absurd h (hσn _ hlt).ne, he, absurd h (hσp _ hgt).ne']
  have hgs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g := by
    have hσh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun x => σ (N.cut x) :=
      hσs.contMDiff.comp hN.isFlowCut.contMDiff
    exact hσh.add ((contMDiff_const.mul (hσh.pow 2)).mul hF.1)
  -- far from the level the function is an affine image of `F`
  have hfar : ∀ p, δ / 2 < |N.cut p| → ∃ c : ℝ,
      (c = 1 / 2 ∧ 0 < N.cut p ∨ c = -(1 / 2) ∧ N.cut p < 0) ∧
        g =ᶠ[𝓝 p] fun x => c + ε / 4 * F x := fun p hp => by
    rcases lt_or_gt_of_ne (abs_pos.1 ((half_pos hδ).trans hp)) with h | h
    · refine ⟨_, .inr ⟨rfl, h⟩, ?_⟩
      rw [abs_of_neg h] at hp
      filter_upwards [hhc.continuousAt.eventually (eventually_lt_nhds (show N.cut p < -(δ / 2) by
        linarith))] with x hx
      simp only [g, hσl _ hx.le]
      ring
    · refine ⟨_, .inl ⟨rfl, h⟩, ?_⟩
      rw [abs_of_pos h] at hp
      filter_upwards [hhc.continuousAt.eventually (eventually_gt_nhds hp)] with x hx
      simp only [g, hσh _ hx.le]
      ring
  have hgcrit : ∀ p, IsCriticalPoint (𝓡 4) g p → δ / 2 < |N.cut p| ∧
      IsCriticalPoint (𝓡 4) F p := by
    intro p hp
    have hd0 : differential (𝓡 4) 𝓘(ℝ, ℝ) g p (X p) = 0 := by
      show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g p (X p) = 0
      rw [hp.2]; rfl
    have hout : δ / 2 < |N.cut p| := by
      by_contra hle
      have hpK : |N.cut p| < δ := (not_lt.1 hle).trans_lt (by linarith)
      have hFe : F =ᶠ[𝓝 p] f₀ :=
        eventually_of_mem ((isOpen_lt hhc.abs continuous_const).mem_nhds hpK) fun x hx =>
          hFK (show |N.cut x| ≤ δ from hx.le)
      have hcont : Tendsto (fun t => φ t p) (𝓝 0) (𝓝 p) := by
        simpa [hφ.map_zero] using (show Continuous fun t => φ t p from
          hφ.continuous.comp (Continuous.prodMk_left p)).tendsto 0
      have hdh := hφ.hasDerivAt_comp (hN.isFlowCut.contMDiff.mdifferentiable (by simp)) p 0
      have hdF := (hφ.hasDerivAt_comp (hf₀.1.mdifferentiable (by simp)) p 0).congr_of_eventuallyEq
        (hcont.eventually hFe)
      rw [hφ.map_zero] at hdh hdF
      set H := differential (𝓡 4) 𝓘(ℝ, ℝ) N.cut p (X p)
      set G := differential (𝓡 4) 𝓘(ℝ, ℝ) f₀ p (X p)
      have hσh := ((hσs.differentiable (by simp)) (N.cut p)).hasDerivAt.comp_of_eq (0 : ℝ) hdh
        (by simp [hφ.map_zero])
      have hd := hφ.differential_eq_of_hasDerivAt hgs (x := p)
        (hσh.add (((hσh.pow 2).const_mul ε).mul hdF))
      have hGpos : 0 < G := hf₀X.pos p fun hc =>
        hKz p (hf₀X.eq_zero p hc) hpK.le
      have hH : 0 < H := hband p hpK.le
      have heq : deriv σ (N.cut p) * H * (1 + 2 * (ε * σ (N.cut p) * F p)) +
          ε * σ (N.cut p) ^ 2 * G = 0 := by
        rw [← hd0, hd]
        simp only [Function.comp_apply, Pi.pow_apply, hφ.map_zero, Nat.cast_ofNat]
        ring
      have h1 : 0 ≤ deriv σ (N.cut p) * H * (1 + 2 * (ε * σ (N.cut p) * F p)) :=
        mul_nonneg (mul_nonneg hσm.deriv_nonneg hH.le) (hbr p).2.le
      have h2 : 0 ≤ ε * σ (N.cut p) ^ 2 * G := by positivity
      rcases eq_or_ne (N.cut p) 0 with h0 | h0
      · rw [h0, hσ0] at heq
        have := mul_pos hσd hH
        nlinarith
      · have hσne : σ (N.cut p) ≠ 0 := by
          rcases lt_or_gt_of_ne h0 with h | h
          exacts [(hσn _ h).ne, (hσp _ h).ne']
        have : 0 < ε * σ (N.cut p) ^ 2 * G := by positivity
        linarith
    obtain ⟨c, -, hc⟩ := hfar p hout
    have hFd := (hF.1 p).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
    refine ⟨hout, hFd, ?_⟩
    have h := ((isCriticalPoint_iff_of_eventuallyEq hc).1 hp).2
    have hd : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (fun x => c + ε / 4 * F x) p _ :=
      (hasMFDerivAt_const (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ)) c p).add
        (hFd.hasMFDerivAt.const_smul (ε / 4))
    rw [hd.mfderiv] at h
    exact (smul_eq_zero.1 ((zero_add _).symm.trans h)).resolve_left (by positivity)
  have hnd : ∀ p, IsCriticalPoint (𝓡 4) F p → δ / 2 < |N.cut p| ∧
      IsNondegenerateCriticalPoint (𝓡 4) g p := fun p hp => by
    have hout : δ / 2 < |N.cut p| := by
      have : δ < |N.cut p| := not_le.1 fun h => hKz p ((hcz p).1 hp) h
      linarith
    obtain ⟨c, -, hc⟩ := hfar p hout
    exact ⟨hout, isNondegenerateCriticalPoint_const_add_mul (by positivity) (hF.2 p hp) hc⟩
  have hiff : ∀ p, IsCriticalPoint (𝓡 4) g p ↔ IsCriticalPoint (𝓡 4) F p :=
    fun p => ⟨fun hp => (hgcrit p hp).2, fun hp => (hnd p hp).2.2.2.1⟩
  -- the level between
  set m : ℕ := (C.filter fun p => ¬high p).card
  have hm : ∀ p ∈ C, (v p < m ↔ ¬high p) := fun p hp => by
    simp only [v, m, Nat.cast_lt]
    constructor
    · intro hlt h
      refine hlt.not_ge (Finset.card_le_card fun q hq => ?_)
      simp only [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, by simp [key, Prod.Lex.toLex_lt_toLex, h, hq.2]⟩
    · intro h
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun q hq => ?_) |>.2 ⟨p, ?_, ?_⟩)
      · simp only [Finset.mem_filter] at hq ⊢
        refine ⟨hq.1, fun hq' => ?_⟩
        simp [key, Prod.Lex.toLex_lt_toLex, h, hq'] at hq
      · simp [hp, h]
      · simp
  set b : ℝ := 1 / 2 + ε / 4 * (m - 1 / 2) with hb
  have hb0 : 0 < b := by
    have : 0 ≤ ε / 4 * (m : ℝ) := by positivity
    rw [hb, mul_sub]
    linarith
  refine ⟨g, b, ⟨hgs, fun p hp => (hnd p ((hiff p).1 hp)).2⟩, hb0,
    fun p hp q hq e => ?_, hgneg, hgzero, fun x hx => ?_, fun p => (hiff p).trans (hcz p),
    fun p hp => ?_⟩
  · have hpF := (hiff p).1 hp
    have hqF := (hiff q).1 hq
    obtain ⟨c, hc', hc⟩ := hfar p (hnd p hpF).1
    obtain ⟨c', hd', hd⟩ := hfar q (hnd q hqF).1
    have hp0 : N.cut p < 0 ↔ N.cut q < 0 := by rw [← hgneg, ← hgneg, e]
    have hcc : c = c' := by
      rcases hc' with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases hd' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      · rfl
      · exact absurd (hp0.2 h') h.not_gt
      · exact absurd (hp0.1 h) h'.not_gt
      · rfl
    rw [hc.eq_of_nhds, hd.eq_of_nhds, hcc, add_right_inj,
      mul_right_inj' (by positivity), hFval p hpF, hFval q hqF] at e
    exact hvinj ((hC p).2 ((hf₀c p).1 ((hFc p).1 hpF))) ((hC q).2 ((hf₀c q).1 ((hFc q).1 hqF))) e
  · refine ⟨deriv σ (0 : ℝ), hσd, ?_⟩
    have hcut := ((hN.isFlowCut.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
    have hσc : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (fun y => σ (N.cut y)) x
        ((deriv σ (0 : ℝ) : ℝ) • mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut x) := by
      have h1 : HasFDerivAt σ ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv σ 0)) (N.cut x) := by
        rw [hx]
        exact ((hσs.differentiable (by simp)) 0).hasDerivAt.hasFDerivAt
      refine (h1.hasMFDerivAt.comp x hcut).congr_mfderiv (ContinuousLinearMap.ext fun w => ?_)
      exact mul_comm (G := ℝ) _ _
    have hsq : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (fun y => ε * (σ (N.cut y) * σ (N.cut y)) * F y) x 0 := by
      have h2 : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (fun y => ε * (σ (N.cut y) * σ (N.cut y))) x 0 := by
        refine ((hasMFDerivAt_const (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ)) ε x).mul
          (hσc.mul hσc)).congr_mfderiv (ContinuousLinearMap.ext fun w => ?_)
        change ε * (σ (N.cut x) * _ + σ (N.cut x) * _) + σ (N.cut x) * σ (N.cut x) * _ = (0 : ℝ)
        rw [hx, hσ0]
        ring
      refine (h2.mul ((hF.1 x).mdifferentiableAt (by simp)).hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.ext fun w => ?_)
      change ε * (σ (N.cut x) * σ (N.cut x)) * _ + F x * (0 : ℝ) = (0 : ℝ)
      rw [hx, hσ0]
      ring
    have hg : g = fun y => σ (N.cut y) + ε * (σ (N.cut y) * σ (N.cut y)) * F y := by
      funext y; simp only [g]; ring
    show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x = _
    rw [hg]
    exact (hσc.add hsq).mfderiv.trans (add_zero _)
  · have hpF := (hiff p).1 hp
    have hp0 := (hcz p).1 hpF
    obtain ⟨j, χ, hχ⟩ := hFch p ((hFc p).1 hpF) (hKz p hp0)
    obtain ⟨i, hi⟩ := hN.isLinearZero p hp0
    have hχ' : IsMorseChart F p (min j 4) χ := ⟨hχ.1, hχ.2.1, hχ.2.2.1, fun w hw => by
      simpa only [morseSign_min] using hχ.2.2.2 w hw⟩
    obtain rfl := eq_of_isLinearZero hf₀.1 hf₀X hi hF.1 (hFH p ((hFc p).1 hpF)) hχ'
      (min_le_right _ _)
    obtain ⟨c, hc', hc⟩ := hfar p (hnd p hpF).1
    have hpC := (hC p).2 ((hf₀c p).1 ((hFc p).1 hpF))
    have hval : g p = c + ε / 4 * v p := by rw [hc.eq_of_nhds, hFval p hpF]
    have hhigh : high p ↔ 3 ≤ min j 4 :=
      ⟨fun ⟨k, hk, hk3⟩ => hk.unique hi ▸ hk3, fun h => ⟨_, hi, h⟩⟩
    have hv' : v p = ((C.filter fun q => key q < key p).card : ℝ) := rfl
    have hne : g p ≠ b ∧ (b < g p ↔ high p) := by
      rcases hc' with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
      · have hcount : (high p → (m : ℝ) ≤ v p) ∧ (¬high p → v p + 1 ≤ m) := by
          refine ⟨fun h => not_lt.1 fun hlt => (hm p hpC).1 hlt h, fun h => ?_⟩
          have : (C.filter fun q => key q < key p).card + 1 ≤ m :=
            Nat.cast_lt.1 ((hm p hpC).2 h)
          rw [hv']
          exact_mod_cast this
        have hε4 : 0 < ε / 4 := by positivity
        rw [hval, hb, ne_eq, add_right_inj, add_lt_add_iff_left, mul_right_inj' hε4.ne',
          mul_lt_mul_iff_right₀ hε4]
        by_cases h : high p
        · have := hcount.1 h
          exact ⟨fun e => by linarith, iff_of_true (by linarith) h⟩
        · have := hcount.2 h
          exact ⟨fun e => by linarith, iff_of_false (by linarith) h⟩
      · have hnh : ¬high p := fun h => by
          have := (hN.neg_iff p _ hi).1 hneg
          have := hhigh.1 h
          omega
        have hlt : g p < 0 := (hgneg p).2 hneg
        exact ⟨fun e => by linarith, iff_of_false (by linarith) hnh⟩
    refine ⟨hne.1, min j 4, (HasMorseIndex.of_eventuallyEq_affine
      (⟨min_le_right _ _, χ, hχ'⟩ : HasMorseIndex 4 F p (min j 4)) (by positivity) hc), hi,
      (hgneg p).trans (hN.neg_iff p _ hi), hne.2.trans hhigh⟩

end HandleCalculus.Cerf

end
