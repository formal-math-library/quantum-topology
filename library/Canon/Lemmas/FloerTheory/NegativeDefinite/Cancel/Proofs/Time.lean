/-
A function without critical points on a part of a slab crossed by a flow.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.Cancel
import Canon.Lemmas.Manifold.NormalisedField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A height from the time of flow

If every orbit of a field in a part of a slab of a function reaches both levels, and the field
increases the function at the levels, then the time of flow gives a function without critical
points there that agrees with the old one near the levels.

## Main results

* `FloerTheory.NegativeDefinite.exists_time_notMem`: no orbit stays where the function rises.
* `FloerTheory.NegativeDefinite.exists_no_critical_of_reach`: the new function.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace FloerTheory.NegativeDefinite

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] {f : M → ℝ}
  {Y : M → EuclideanSpace ℝ (Fin n)} {ψ : ℝ → M → M}

/-- No orbit stays in a closed set on which the function rises along the field. -/
theorem exists_time_notMem (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hψ : IsFlowOf ψ Y)
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M))
    {C : Set M} (hC : IsClosed C)
    (hpos : ∀ x ∈ C, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x)) (x : M) :
    ∃ t, 0 ≤ t ∧ ψ t x ∉ C := by
  by_contra! hin
  have hne : C.Nonempty := ⟨ψ 0 x, hin 0 le_rfl⟩
  obtain ⟨x₁, hx₁, hmin⟩ := hC.isCompact.exists_isMinOn hne
    (continuous_differential_apply hY hf).continuousOn
  obtain ⟨x₂, -, hmax⟩ := hC.isCompact.exists_isMaxOn hne hf.continuous.continuousOn
  set m := differential (𝓡 n) 𝓘(ℝ, ℝ) f x₁ (Y x₁)
  have hm : 0 < m := hpos x₁ hx₁
  have hd := hψ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x
  set T := (f x₂ - f (ψ 0 x)) / m + 1
  have hT : 0 ≤ T := by
    have : f (ψ 0 x) ≤ f x₂ := hmax (hin 0 le_rfl)
    have : 0 ≤ (f x₂ - f (ψ 0 x)) / m := div_nonneg (by linarith) hm.le
    linarith
  have h := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv (f := fun t => f (ψ t x)) (C := m)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t).deriv.symm ▸ hmin (hin t (interior_subset ht).1))
    0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩ hT
  have hle : f (ψ T x) ≤ f x₂ := hmax (hin T hT)
  have e : m * (T - 0) = f x₂ - f (ψ 0 x) + m := by
    simp only [T]
    field_simp
    ring
  linarith

omit [CompactSpace M] in
/-- Where the function rises at unit rate it measures the time. -/
theorem apply_flow_eq_add (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hψ : IsFlowOf ψ Y) {U : Set ℝ}
    (hU : IsOpen U) (hone : ∀ x, f x ∈ U → differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x) = 1) {x : M}
    {r : ℝ} (hr : 0 ≤ r) (hsub : ∀ t ∈ Icc 0 r, f x + t ∈ U) : f (ψ r x) = f x + r := by
  have hd := hψ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x
  have hc : Continuous fun t => f (ψ t x) :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  refine (IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    (s := {t | f (ψ t x) = f x + t}) ((isClosed_eq hc (by fun_prop)).inter isClosed_Icc)
    (by simp [hψ.map_zero]) fun t ht => ?_) (right_mem_Icc.2 hr)
  have hmem : f (ψ t x) ∈ U := by
    rw [show f (ψ t x) = f x + t from ht.1]
    exact hsub t ⟨ht.2.1, ht.2.2.le⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((hU.preimage hc).mem_nhds hmem)
  have hv : ∀ s ∈ Metric.ball t δ, HasDerivAt (fun s => f (ψ s x) - s) 0 s := fun s hs => by
    have h := (hd s).sub (hasDerivAt_id s)
    rwa [hone _ (hball hs), sub_self] at h
  have hconst := fun s (hs : s ∈ Metric.ball t δ) =>
    (convex_ball t δ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun s => f (ψ s x) - s) (fun s hs => (hv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hs, (hv s hs).hasFDerivAt.fderiv]
      simp) hs (Metric.mem_ball_self hδ)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with s hs
  show f (ψ s x) = f x + s
  have : f (ψ s x) - s = f (ψ t x) - t := hconst s hs
  linarith [show f (ψ t x) = f x + t from ht.1]

variable [T2Space M]

/-- A field changed only where the function rises still carries the orbits to the upper level. -/
private theorem reach_upper {Z : M → EuclideanSpace ℝ (Fin n)} {θ : ℝ → M → M} {O : Set M}
    {b c η : ℝ} (hη : 0 < η) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hOo : IsOpen O) (hOc : ∀ x ∈ closure O, f x ∈ Ioo b c → x ∈ O)
    (hZ : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M))
    (hθ : IsFlowOf θ Z)
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M))
    (hψ : IsFlowOf ψ Y)
    (hlev : ∀ x, f x ∈ Icc b (b + η) ∪ Icc (c - η) c →
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x))
    (heq : ∀ x, f x ∈ Icc (b + η) (c - η) → Y x = Z x)
    (hup : ∀ x ∈ O, ∃ t, 0 ≤ t ∧ c < f (θ t x)) {x : M} (hx : x ∈ O) (hxv : f x ∈ Ioo b c) :
    ∃ t, c < f (ψ t x) := by
  by_contra! hno
  have hcut : ∀ l, l ∈ Icc b (b + η) ∪ Icc (c - η) c → IsFlowCut Y fun z => f z - l := fun l hl =>
    ⟨hf.sub contMDiff_const, fun z hz => by
      have e : f z = l := sub_eq_zero.1 hz
      have hdl : differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => f z - l) z (Y z) =
          differential (𝓡 n) 𝓘(ℝ, ℝ) f z (Y z) :=
        hψ.differential_eq_of_hasDerivAt (hf.sub contMDiff_const) (by
          have h := ((hψ.hasDerivAt_comp (hf.mdifferentiable (by simp)) z) 0).sub_const l
          simpa [hψ.map_zero] using h)
      rw [hdl]
      exact hlev z (e.symm ▸ hl)⟩
  have hcont : Continuous fun t => ψ t x :=
    hψ.continuous.comp (continuous_id.prodMk continuous_const)
  have hlo : ∀ t, 0 ≤ t → b < f (ψ t x) := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hψ.map_zero]; exact hxv.1
    · exact sub_pos.1 ((hcut b (Or.inl ⟨le_rfl, by linarith⟩)).pos_of_lt hψ (s := 0)
        (by rw [hψ.map_zero]; linarith [hxv.1]) ht)
  obtain ⟨t₀, ht₀, hout⟩ := exists_time_notMem hf hψ hY
    (C := f ⁻¹' Icc b (b + η)) (isClosed_Icc.preimage hf.continuous)
    (fun z hz => hlev z (Or.inl hz)) x
  have ht₀f : b + η < f (ψ t₀ x) := by
    by_contra! h
    exact hout ⟨(hlo t₀ ht₀).le, h⟩
  obtain ⟨t₁, ht₁, hout₁⟩ := exists_time_notMem hf hψ hY
    (C := f ⁻¹' Icc (c - η) c) (isClosed_Icc.preimage hf.continuous)
    (fun z hz => hlev z (Or.inr hz)) (ψ t₀ x)
  -- the upper strip is never reached
  have hstrip : ∀ t, t₀ ≤ t → f (ψ t x) < c - η := by
    intro t ht
    by_contra! h
    obtain ⟨s, hs, hs'⟩ := exists_time_notMem hf hψ hY (C := f ⁻¹' Icc (c - η) c)
      (isClosed_Icc.preimage hf.continuous) (fun z hz => hlev z (Or.inr hz)) (ψ t x)
    rw [← hψ.map_add] at hs'
    refine hs' ⟨?_, hno _⟩
    rcases hs.eq_or_lt with rfl | hs
    · rwa [zero_add]
    · exact (sub_pos.1 ((hcut (c - η) (Or.inr ⟨le_rfl, by linarith⟩)).pos_of_lt hψ
        (sub_nonneg.2 h) (by linarith : t < s + t))).le
  have hmid : ∀ t, t₀ ≤ t → f (ψ t x) ∈ Icc (b + η) (c - η) := fun t ht => by
    refine ⟨?_, (hstrip t ht).le⟩
    rcases ht.eq_or_lt with rfl | ht
    · exact ht₀f.le
    · exact (sub_pos.1 ((hcut (b + η) (Or.inl ⟨by linarith, le_rfl⟩)).pos_of_lt hψ
        (sub_nonneg.2 ht₀f.le) ht)).le
  have hltc : ∀ t, f (ψ t x) < c := fun t => by
    refine (hno t).lt_of_ne fun e => ?_
    have := (hcut c (Or.inr ⟨by linarith, le_rfl⟩)).pos_of_lt hψ (s := t) (t := t + 1)
      (x := x) (sub_nonneg.2 e.ge) (lt_add_one t)
    linarith [hno (t + 1)]
  have hyO : ψ (t₀ + 1) x ∈ O := by
    suffices hsub : (fun t => ψ t x) '' Icc 0 (t₀ + 1) ⊆ O from
      hsub ⟨t₀ + 1, ⟨by linarith, le_rfl⟩, rfl⟩
    refine ((isPreconnected_Icc (a := (0 : ℝ)) (b := t₀ + 1)).image _
      hcont.continuousOn).subset_left_of_subset_union hOo isClosed_closure.isOpen_compl
      (disjoint_left.2 fun z hz hz' => hz' (subset_closure hz)) ?_
      ⟨x, ⟨0, ⟨le_rfl, by linarith⟩, hψ.map_zero x⟩, hx⟩
    rintro _ ⟨t, ht, rfl⟩
    by_cases hcl : ψ t x ∈ closure O
    · exact Or.inl (hOc _ hcl ⟨hlo t ht.1, hltc t⟩)
    · exact Or.inr hcl
  obtain ⟨s, hs, hcs⟩ := hup _ hyO
  have he := hψ.eqOn_of_forall_eq hθ hZ (x := ψ (t₀ + 1) x) (a := -1) (b := s + 1)
    ⟨by linarith, by linarith⟩ fun t ht => by
      rw [← hψ.map_add]
      exact (heq _ (hmid _ (by linarith [ht.1]))).symm
  have e : θ s (ψ (t₀ + 1) x) = ψ s (ψ (t₀ + 1) x) := he ⟨by linarith, by linarith⟩
  rw [e, ← hψ.map_add] at hcs
  linarith [hno (s + (t₀ + 1))]

/-- **A height from the time of flow.**  If the orbits of a field in a part of a slab all reach
both levels and the function rises along it at the levels, then some function agrees with it off
a compact subset of the part and has no critical point there. -/
theorem exists_no_critical_of_reach (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M))
    (hψ : IsFlowOf ψ Y) {O : Set M} {b c : ℝ} (hbc : b < c) (hO : IsOpen O)
    (hOI : ∀ x ∈ O, f x ∈ Ioo b c) (hOc : ∀ x ∈ closure O, f x ∈ Ioo b c → x ∈ O)
    (hlev : ∀ x, f x = b ∨ f x = c → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x))
    (hup : ∀ x ∈ O, ∃ t, 0 ≤ t ∧ c < f (ψ t x))
    (hdown : ∀ x ∈ O, ∃ t, t ≤ 0 ∧ f (ψ t x) < b) :
    ∃ (g : M → ℝ) (K : Set M), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g ∧ IsCompact K ∧ K ⊆ O ∧
      (∀ z ∉ K, g =ᶠ[𝓝 z] f) ∧ ∀ z ∈ O, ¬ Canon.IsCriticalPoint (𝓡 n) g z := by
  classical
  -- strips about the levels in which the function rises
  have hpo : IsOpen {x | 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x)} :=
    isOpen_lt continuous_const (continuous_differential_apply hY hf)
  have hbad : IsClosed (f '' {x | 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x)}ᶜ) :=
    (hpo.isClosed_compl.isCompact.image hf.continuous).isClosed
  have hnot : ∀ l, l = b ∨ l = c →
      l ∉ f '' {x | 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x)}ᶜ := by
    rintro l hl ⟨x, hx, rfl⟩
    exact hx (hlev x hl)
  obtain ⟨η, ⟨⟨hηb, hηc⟩, hη3⟩, hη⟩ : ∃ η : ℝ, ((Icc (b - η) (b + η) ⊆
      (f '' {x | 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x)}ᶜ)ᶜ ∧ Icc (c - η) (c + η) ⊆
      (f '' {x | 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x)}ᶜ)ᶜ) ∧ 3 * η < c - b) ∧ 0 < η := by
    have h : ∀ l, l = b ∨ l = c → ∀ᶠ η in 𝓝[>] (0 : ℝ), Icc (l - η) (l + η) ⊆
        (f '' {x | 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x)}ᶜ)ᶜ := fun l hl => by
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (hbad.isOpen_compl.mem_nhds (hnot l hl))
      filter_upwards [Ioo_mem_nhdsGT hδ] with η hη y hy
      refine hsub ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hη.2, hy.1, hy.2]
    exact (((h b (.inl rfl)).and (h c (.inr rfl))).and (eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp) |>.eventually
        (eventually_lt_nhds (sub_pos.2 hbc)))) |>.and self_mem_nhdsWithin).exists
  have hrise : ∀ x, f x ∈ Icc (b - η) (b + η) ∪ Icc (c - η) (c + η) →
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x) := fun x hx => by
    by_contra h
    rcases hx with hx | hx
    exacts [hηb hx ⟨x, h, rfl⟩, hηc hx ⟨x, h, rfl⟩]
  -- unit rate at the levels
  set χ : ℝ → ℝ := fun t =>
    1 - (1 - Real.smoothTransition ((η ^ 2 - (t - b) ^ 2) / (η ^ 2 / 2))) *
      (1 - Real.smoothTransition ((η ^ 2 - (t - c) ^ 2) / (η ^ 2 / 2))) with hχdef
  have hs01 : ∀ s, 0 ≤ Real.smoothTransition s ∧ Real.smoothTransition s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hs0 : ∀ {l t : ℝ}, η ≤ |t - l| →
      Real.smoothTransition ((η ^ 2 - (t - l) ^ 2) / (η ^ 2 / 2)) = 0 := fun {l t} h => by
    refine Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    nlinarith [sq_abs (t - l), abs_nonneg (t - l)]
  have hs1 : ∀ {l t : ℝ}, |t - l| ≤ η / 2 →
      Real.smoothTransition ((η ^ 2 - (t - l) ^ 2) / (η ^ 2 / 2)) = 1 := fun {l t} h => by
    refine Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 ?_)
    nlinarith [sq_abs (t - l), abs_nonneg (t - l)]
  have hχ0 : ∀ t ∈ Icc (b + η) (c - η), χ t = 0 := fun t ht => by
    simp only [χ]
    rw [hs0 (le_abs.2 (.inl (by linarith [ht.1]))), hs0 (le_abs.2 (.inr (by linarith [ht.2])))]
    ring
  have hχ1 : ∀ t, |t - b| ≤ η / 2 ∨ |t - c| ≤ η / 2 → χ t = 1 := fun t ht => by
    simp only [χ]
    rcases ht with h | h <;> rw [hs1 h] <;> ring
  have hχs : ContDiff ℝ ∞ χ := by
    rw [hχdef]
    exact contDiff_const.sub ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (by fun_prop))).mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))))
  set rate : M → ℝ := fun x =>
    χ (f x) * differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x) + (1 - χ (f x)) with hrate
  have hrate0 : ∀ x, 0 < rate x := fun x => by
    have h1 : 0 ≤ χ (f x) ∧ χ (f x) ≤ 1 := by
      simp only [χ]
      constructor
      · have := mul_le_one₀ (sub_le_self 1 (hs01 ((η ^ 2 - (f x - b) ^ 2) / (η ^ 2 / 2))).1)
          (sub_nonneg.2 (hs01 ((η ^ 2 - (f x - c) ^ 2) / (η ^ 2 / 2))).2)
          (sub_le_self 1 (hs01 _).1)
        linarith
      · linarith [mul_nonneg (sub_nonneg.2 (hs01 ((η ^ 2 - (f x - b) ^ 2) / (η ^ 2 / 2))).2)
          (sub_nonneg.2 (hs01 ((η ^ 2 - (f x - c) ^ 2) / (η ^ 2 / 2))).2)]
    by_cases hx : f x ∈ Icc (b - η) (b + η) ∪ Icc (c - η) (c + η)
    · simp only [rate]
      rcases h1.1.eq_or_lt with h0 | h0
      · simp [← h0]
      · exact add_pos_of_pos_of_nonneg (mul_pos h0 (hrise x hx)) (sub_nonneg.2 h1.2)
    · simp only [mem_union, mem_Icc, not_or, not_and_or, not_le] at hx
      have hb : η ≤ |f x - b| := le_abs.2 (hx.1.elim (fun h => .inr (by linarith))
        fun h => .inl (by linarith))
      have hc : η ≤ |f x - c| := le_abs.2 (hx.2.elim (fun h => .inr (by linarith))
        fun h => .inl (by linarith))
      simp [rate, χ, hs0 hb, hs0 hc]
  have hrates : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ rate := by
    have hd : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x) :=
      contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hf hY.contMDiffOn)
    exact ((hχs.comp_contMDiff hf).mul hd).add (contMDiff_const.sub (hχs.comp_contMDiff hf))
  set Z : M → EuclideanSpace ℝ (Fin n) := fun x => (rate x)⁻¹ • Y x
  have hZ : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M) :=
    (hrates.inv₀ fun x => (hrate0 x).ne').smul_section hY
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hZ
  have hZf : ∀ x, differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Z x) =
      (rate x)⁻¹ * differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x) := fun x => by
    simp [Z]
  have hZpos : ∀ x, f x ∈ Icc (b - η) (b + η) ∪ Icc (c - η) (c + η) →
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Z x) := fun x hx => by
    rw [hZf]
    exact mul_pos (inv_pos.2 (hrate0 x)) (hrise x hx)
  have hZone : ∀ x, |f x - b| ≤ η / 2 ∨ |f x - c| ≤ η / 2 →
      differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Z x) = 1 := fun x hx => by
    have hpos : 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (Y x) := hrise x (by
      rcases hx with h | h <;> rw [abs_le] at h
      exacts [.inl ⟨by linarith, by linarith⟩, .inr ⟨by linarith, by linarith⟩])
    rw [hZf]
    simp only [rate, hχ1 _ hx, sub_self, add_zero, one_mul]
    exact inv_mul_cancel₀ hpos.ne'
  have hsame : ∀ x, f x ∈ Icc (b + η) (c - η) → Z x = Y x := fun x hx => by
    simp [Z, rate, hχ0 _ hx]
  -- both levels are reached
  have hcut : ∀ l, l = b ∨ l = c → IsFlowCut Z fun z => f z - l := fun l hl =>
    ⟨hf.sub contMDiff_const, fun z hz => by
      have e : f z = l := sub_eq_zero.1 hz
      have hdl : differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => f z - l) z (Z z) =
          differential (𝓡 n) 𝓘(ℝ, ℝ) f z (Z z) :=
        hφ.differential_eq_of_hasDerivAt (hf.sub contMDiff_const) (by
          have h := ((hφ.hasDerivAt_comp (hf.mdifferentiable (by simp)) z) 0).sub_const l
          simpa [hφ.map_zero] using h)
      rw [hdl]
      refine hZpos z ?_
      rcases hl with rfl | rfl
      exacts [.inl ⟨by linarith, by linarith⟩, .inr ⟨by linarith, by linarith⟩]⟩
  have hreach : ∀ x ∈ O, (∃ t, c < f (φ t x)) ∧ ∃ t, f (φ t x) < b := by
    intro x hx
    refine ⟨reach_upper hη hf hO hOc hY hψ hZ hφ (fun z hz => hZpos z ?_) hsame hup
      hx (hOI x hx), ?_⟩
    · rcases hz with hz | hz
      exacts [.inl ⟨by linarith [hz.1], hz.2⟩, .inr ⟨hz.1, by linarith [hz.2]⟩]
    have hneg : ∀ (V : M → EuclideanSpace ℝ (Fin n)) z,
        differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -f z) z (-V z) =
          differential (𝓡 n) 𝓘(ℝ, ℝ) f z (V z) := fun V z => by
      have e : differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -f z) z =
          -differential (𝓡 n) 𝓘(ℝ, ℝ) f z := mfderiv_neg
      simp [e]
    obtain ⟨t, ht⟩ := reach_upper (f := fun z => -f z) (b := -c) (c := -b) (O := O)
      (Y := fun z => -Z z) (Z := fun z => -Y z) hη
      hf.neg hO (fun z hz hzv => hOc z hz ⟨by linarith [hzv.2], by linarith [hzv.1]⟩)
      hY.neg_section hψ.reverse hZ.neg_section hφ.reverse (fun z hz => by
        rw [hneg]
        refine hZpos z ?_
        rcases hz with hz | hz
        exacts [.inr ⟨by linarith [hz.2], by linarith [hz.1]⟩,
          .inl ⟨by linarith [hz.2], by linarith [hz.1]⟩])
      (fun z hz => by rw [hsame z ⟨by linarith [hz.2], by linarith [hz.1]⟩])
      (fun z hz => by
        obtain ⟨t, ht, hlt⟩ := hdown z hz
        exact ⟨-t, by linarith, by rw [neg_neg]; linarith⟩)
      hx ⟨by linarith [(hOI x hx).2], by linarith [(hOI x hx).1]⟩
    exact ⟨-t, by linarith⟩
  have hO' : ∀ x ∈ O, ∀ l, l = b ∨ l = c → x ∈ IsFlowCut.crossed φ fun z => f z - l := by
    intro x hx l hl
    obtain ⟨⟨t₁, ht₁⟩, t₂, ht₂⟩ := hreach x hx
    have hlm : l ∈ Icc b c := by rcases hl with rfl | rfl <;> simp [hbc.le]
    obtain ⟨t, ht⟩ := intermediate_value_univ t₂ t₁ (hf.continuous.comp
      (hφ.continuous.comp (continuous_id.prodMk continuous_const)))
      (show l ∈ Icc (f (φ t₂ x)) (f (φ t₁ x)) from ⟨by linarith [hlm.1], by linarith [hlm.2]⟩)
    exact ⟨t, sub_eq_zero.2 ht⟩
  -- the two times
  set a : M → ℝ := IsFlowCut.crossTime φ fun z => f z - b with hadef
  set a' : M → ℝ := IsFlowCut.crossTime φ fun z => f z - c with ha'def
  have hflow : ∀ x ∈ O, ∀ s, a (φ s x) = a x + s ∧ a' (φ s x) = a' x + s := fun x hx s =>
    ⟨((hcut b (.inl rfl)).crossTime_flow hφ (hO' x hx b (.inl rfl)) s).2,
      ((hcut c (.inr rfl)).crossTime_flow hφ (hO' x hx c (.inr rfl)) s).2⟩
  set θ := η / 12 with hθη
  have hθ : 0 < θ := by positivity
  -- the length of an orbit piece
  have hlong : ∀ x ∈ O, 3 * θ < a x - a' x := by
    intro x hx
    set z := φ (-a x) x
    have hz : f z = b := sub_eq_zero.1 (IsFlowCut.apply_crossTime (hO' x hx b (.inl rfl)))
    have hc' : f (φ (a x - a' x) z) = c := by
      rw [← hφ.map_add, show a x - a' x + -a x = -a' x by ring]
      exact sub_eq_zero.1 (IsFlowCut.apply_crossTime (hO' x hx c (.inr rfl)))
    by_contra! hle
    rcases le_or_gt (a x - a' x) 0 with h0 | h0
    · rcases h0.eq_or_lt with h0 | h0
      · rw [h0, hφ.map_zero, hz] at hc'; linarith
      · have := (hcut b (.inl rfl)).pos_of_lt hφ (s := a x - a' x) (t := 0) (x := z)
          (by linarith) h0
        rw [hφ.map_zero] at this
        linarith
    · have hu := apply_flow_eq_add hf hφ (isOpen_Ioo (a := b - η / 2) (b := b + η / 2))
        (fun w hw => hZone w (.inl (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩))) h0.le
        (x := z) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith
  -- near the levels the times are the heights
  have hlow : ∀ x ∈ O, f x < b + θ → a x = f x - b := fun x hx hv => by
    refine (hcut b (.inl rfl)).crossTime_eq hφ (sub_eq_zero.2 ?_)
    have hu := apply_flow_eq_add (f := fun z => -f z) hf.neg hφ.reverse
      (isOpen_Ioo (a := -b - η / 2) (b := -b + η / 2)) (fun w hw => by
        have e : differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -f z) w =
            -differential (𝓡 n) 𝓘(ℝ, ℝ) f w := mfderiv_neg
        rw [e]
        simpa using hZone w (.inl (abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩)))
      (x := x) (sub_nonneg.2 (hOI x hx).1.le)
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, (hOI x hx).1]⟩
    linarith
  have hhigh : ∀ x ∈ O, c - θ < f x → a' x = f x - c := fun x hx hv => by
    refine (hcut c (.inr rfl)).crossTime_eq hφ (sub_eq_zero.2 ?_)
    have hu := apply_flow_eq_add hf hφ (isOpen_Ioo (a := c - η / 2) (b := c + η / 2))
      (fun w hw => hZone w (.inr (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)))
      (x := x) (sub_nonneg.2 (hOI x hx).2.le)
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, (hOI x hx).2]⟩
    rw [show -(f x - c) = c - f x by ring, hu]
    ring
  -- a primitive of the slope, constant below and affine above the interval of transition
  set F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, Real.smoothTransition (t / θ) with hFdef
  have hsc : Continuous fun t : ℝ => Real.smoothTransition (t / θ) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const θ)
  have hFd : ∀ x, HasDerivAt F (Real.smoothTransition (x / θ)) x := fun x =>
    (hsc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hF0 : ∀ x ≤ 0, F x = 0 := fun x hx =>
    (intervalIntegral.integral_congr fun t ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (uIcc_of_ge hx ▸ ht).2 hθ.le)).trans
        intervalIntegral.integral_zero
  have hF1 : ∀ x y, θ ≤ x → θ ≤ y → F x - F y = x - y := fun x y hx hy => by
    rw [hFdef]
    simp only
    rw [intervalIntegral.integral_interval_sub_left (hsc.intervalIntegrable 0 x)
      (hsc.intervalIntegrable 0 y), intervalIntegral.integral_congr fun t ht =>
      Real.smoothTransition.one_of_one_le ((one_le_div hθ).2 ((le_min hy hx).trans ht.1))]
    simp
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.2 ⟨fun x => (hFd x).differentiableAt, by
      rw [funext fun x => (hFd x).deriv]
      exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const θ)⟩
  -- the new function
  set G : ℝ → ℝ → ℝ := fun s l =>
    b + s + (c - b - l) / (l - 3 * θ) * (F (s - θ) - F (s - l + 2 * θ)) with hGdef
  set g : M → ℝ := fun x => if x ∈ O then G (a x) (a x - a' x) else f x with hgdef
  set K := closure O ∩ f ⁻¹' Icc (b + θ) (c - θ)
  have hKc : IsCompact K := (isClosed_closure.inter (isClosed_Icc.preimage hf.continuous)).isCompact
  have hKO : K ⊆ O := fun z hz =>
    hOc z hz.1 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hgK : ∀ z ∉ K, g z = f z := by
    intro z hz
    by_cases hzO : z ∈ O
    swap
    · simp [g, hzO]
    simp only [g, if_pos hzO]
    have hl := hlong z hzO
    rcases not_and_or.1 (fun h => hz ⟨subset_closure hzO, h⟩ :
      ¬(b + θ ≤ f z ∧ f z ≤ c - θ)) with h | h <;> rw [not_le] at h
    · have e := hlow z hzO h
      simp only [G]
      rw [hF0 _ (by linarith), hF0 _ (by linarith), e]
      ring
    · have e := hhigh z hzO h
      simp only [G]
      rw [hF1 _ _ (by linarith) (by linarith)]
      have hne : a z - a' z - 3 * θ ≠ 0 := (sub_pos.2 hl).ne'
      rw [show a z - θ - (a z - (a z - a' z) + 2 * θ) = a z - a' z - 3 * θ by ring,
        div_mul_cancel₀ _ hne]
      linarith
  have hgev : ∀ z ∉ K, g =ᶠ[𝓝 z] f := fun z hz =>
    eventuallyEq_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hz) fun w hw => hgK w hw
  have hgs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g := by
    intro z
    by_cases hz : z ∈ K
    swap
    · exact hf.contMDiffAt.congr_of_eventuallyEq (hgev z hz)
    have hzO := hKO hz
    refine ContMDiffAt.congr_of_eventuallyEq ?_
      (eventuallyEq_of_mem (hO.mem_nhds hzO) fun w hw => show g w = _ from if_pos hw)
    have h1 := ((hcut b (.inl rfl)).contMDiffAt_crossTime hφ (hO' z hzO b (.inl rfl))).2
    have h2 := ((hcut c (.inr rfl)).contMDiffAt_crossTime hφ (hO' z hzO c (.inr rfl))).2
    have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => G q.1 q.2) (a z, a z - a' z) := by
      refine (contDiffAt_const.add contDiffAt_fst).add (((contDiffAt_const.sub contDiffAt_snd).div
        (contDiffAt_snd.sub contDiffAt_const) (sub_pos.2 (hlong z hzO)).ne').mul ?_)
      exact (hFs.comp (by fun_prop)).contDiffAt.sub (hFs.comp (by fun_prop)).contDiffAt
    exact ContDiffAt.comp_contMDiffAt (f := fun w => (a w, a w - a' w)) h3
      (h1.prodMk_space (h1.sub h2))
  refine ⟨g, K, hgs, hKc, hKO, hgev, fun z hz hcr => ?_⟩
  -- it rises along the field
  set l := a z - a' z with hl
  set k := (c - b - l) / (l - 3 * θ)
  have hk : -1 < k := by
    rw [lt_div_iff₀ (sub_pos.2 (hlong z hz))]
    linarith
  set D := Real.smoothTransition ((a z - θ) / θ) -
    Real.smoothTransition ((a z - l + 2 * θ) / θ) with hDdef
  have hD : D ∈ Icc (0 : ℝ) 1 := by
    refine ⟨sub_nonneg.2 (Real.smoothTransition.monotone ?_), ?_⟩
    · exact div_le_div_of_nonneg_right (by linarith [hlong z hz]) hθ.le
    · linarith [(hs01 ((a z - θ) / θ)).2, (hs01 ((a z - l + 2 * θ) / θ)).1]
  have hd : HasDerivAt (fun t => g (φ t z)) (1 + k * D) 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), φ t z ∈ O :=
      ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 z
        (hφ.map_zero z)).eventually (hO.mem_nhds hz)
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hev.mono fun t ht =>
      show g (φ t z) = G (a z + t) l by
        simp only [g, if_pos ht, (hflow z hz t).1, (hflow z hz t).2, hl]
        congr 1
        ring)
    have h0 : HasDerivAt (fun t : ℝ => a z + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    have hc1 : HasDerivAt (fun t => F (a z + t - θ))
        (Real.smoothTransition ((a z - θ) / θ) * 1) 0 :=
      (hFd (a z - θ)).comp_of_eq (0 : ℝ) (h0.sub_const θ) (by simp)
    have hc2 : HasDerivAt (fun t => F (a z + t - l + 2 * θ))
        (Real.smoothTransition ((a z - l + 2 * θ) / θ) * 1) 0 :=
      (hFd (a z - l + 2 * θ)).comp_of_eq (0 : ℝ)
        ((h0.sub_const l).add_const (2 * θ)) (by simp)
    refine ((h0.const_add b).add ((hc1.sub hc2).const_mul k)).congr_deriv ?_
    simp [D]
  have h0 : differential (𝓡 n) 𝓘(ℝ, ℝ) g z (Z z) = 1 + k * D :=
    hφ.differential_eq_of_hasDerivAt hgs hd
  have h1 : differential (𝓡 n) 𝓘(ℝ, ℝ) g z = 0 := hcr.2
  rw [h1] at h0
  simp only [zero_apply] at h0
  rcases le_or_gt 0 k with hk0 | hk0
  · linarith [mul_nonneg hk0 hD.1]
  · linarith [mul_le_mul_of_nonpos_left hD.2 hk0.le]

end FloerTheory.NegativeDefinite
