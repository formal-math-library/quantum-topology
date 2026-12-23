/-
The limit cocycle and connection of convergent local gauges, with conjugations over an exhaustion.
-/
import Canon.Lemmas.Gauge.Patching.LocalGauges
import Canon.Lemmas.Gauge.Patching.Exhaustion
import Canon.Lemmas.Gauge.Patching.GaugeLimit

/-!
# The global limit away from the bubble points

Let connections `A n` on a bundle have, on countably many chart domains `U a`, local gauges in
which their forms converge with all derivatives.  Along a subsequence the transition functions of
the gauges converge to a cocycle that intertwines the limit forms; and over an exhaustion by
compact sets the gauges can be corrected, by functions tending to one, to local gauges with
exactly that cocycle and the same limit forms.  This is the step of Uhlenbeck's compactness
theorem that gives the limit bundle, the limit connection and the bundle isomorphisms over the
complement of the bubble points.

## Main results

* `Gauge.MatrixBundle.Connection.gaugedForm_mul`: a gauge changed by a function.
* `Gauge.MatrixBundle.Connection.tendstoNear_gaugedForm`: convergence in another chart.
* `Gauge.MatrixBundle.Connection.exists_global_limit`: the global limit.
-/

open Set Filter
open scoped Manifold ContDiff Topology Ring

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.MatrixBundle.Connection

open SmoothConvergence GaugePatching

universe w

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} {P : MatrixBundle.{w} I M G} {U : Set M} {σ : P.ι → M → 𝔸} {x : M} {z : E}

/-- The form in a local gauge multiplied by a function `h` is `h α h⁻¹ - dh h⁻¹`. -/
theorem gaugedForm_mul (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) (A : P.Connection) (hU : IsOpen U)
    (hσ : P.IsLocalGauge U σ) {h : M → 𝔸} (hh : ∀ y ∈ U, h y ∈ G)
    (hhs : ∀ y ∈ U, ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ h y)
    (hρ : P.IsLocalGauge U fun i y => h y * σ i y)
    (hz : z ∈ (extChartAt I x).target) (hy : (extChartAt I x).symm z ∈ U) :
    A.gaugedForm (fun i y => h y * σ i y) x z =
      (ContinuousLinearMap.mul ℝ 𝔸 (h ((extChartAt I x).symm z))).comp
          (((ContinuousLinearMap.mul ℝ 𝔸).flip (h ((extChartAt I x).symm z))⁻¹ʳ).comp
            (A.gaugedForm σ x z)) -
        ((ContinuousLinearMap.mul ℝ 𝔸).flip (h ((extChartAt I x).symm z))⁻¹ʳ).comp
          (_root_.fderiv ℝ (h ∘ (extChartAt I x).symm) z) := by
  obtain ⟨i, hi⟩ := P.exists_mem ((extChartAt I x).symm z)
  set y := (extChartAt I x).symm z
  have hbi := P.isOpen_baseSet i
  have hs := (differentiableAt_comp_symm (hU.inter hbi) (hσ.contMDiffOn i) hz
    ⟨hy, hi⟩).differentiableAt (by simp)
  have hd := (differentiableAt_comp_symm hU (fun w hw => (hhs w hw).contMDiffWithinAt) hz
    hy).differentiableAt (by simp)
  have hfd : _root_.fderiv ℝ ((fun y => h y * σ i y) ∘ (extChartAt I x).symm) z =
      h y • _root_.fderiv ℝ (σ i ∘ (extChartAt I x).symm) z +
        MulOpposite.op (σ i y) • _root_.fderiv ℝ (h ∘ (extChartAt I x).symm) z :=
    (hd.hasFDerivAt.mul' hs.hasFDerivAt).fderiv
  rw [A.gaugedForm_eq hG hU hρ hz hy hi, A.gaugedForm_eq hG hU hσ hz hy hi]
  have hhu := (hG _ (hh y hy)).1
  have hσu := (hG _ (hσ.mem i y ⟨hy, hi⟩)).1
  have hinv : (h y * σ i y)⁻¹ʳ = (σ i y)⁻¹ʳ * (h y)⁻¹ʳ := by
    refine (hhu.mul hσu).mul_left_cancel ?_
    rw [Ring.mul_inverse_cancel _ (hhu.mul hσu), ← mul_assoc,
      Ring.mul_inverse_cancel_right _ _ hσu, Ring.mul_inverse_cancel _ hhu]
  ext v
  rw [gaugedFormAt_apply, hfd, hinv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, gaugedFormAt_apply]
  rw [add_mul, mul_assoc (fderiv ℝ (h ∘ (extChartAt I x).symm) z v) (σ i y),
    ← mul_assoc (σ i y) (σ i y)⁻¹ʳ, Ring.mul_inverse_cancel _ hσu, one_mul]
  simp only [mul_sub, sub_mul, ← mul_assoc]
  abel

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ 𝔸]

/-- Convergence of the forms in one chart gives convergence in every chart. -/
theorem tendstoNear_gaugedForm (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) {ι : Type*} {l : Filter ι}
    {A : ι → P.Connection} {σ : ι → P.ι → M → 𝔸} (hU : IsOpen U)
    (hσ : ∀ᶠ n in l, P.IsLocalGauge U (σ n)) {c : M} (hUc : U ⊆ (extChartAt I c).source)
    {α : E → E →L[ℝ] 𝔸}
    (hα : ∀ y ∈ U, TendstoNear l (fun n => (A n).gaugedForm (σ n) c) α (extChartAt I c y))
    (hz : z ∈ (extChartAt I x).target) (hy : (extChartAt I x).symm z ∈ U) :
    TendstoNear l (fun n => (A n).gaugedForm (σ n) x)
      (fun w => (α (extChartAt I c ((extChartAt I x).symm w))).comp
        (_root_.fderiv ℝ (extChartAt I c ∘ (extChartAt I x).symm) w)) z := by
  set O : Set E := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U
  have hO : IsOpen O := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hU
  have hψ : ContDiffOn ℝ ∞ (extChartAt I c ∘ (extChartAt I x).symm) O := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := c)).comp
      ((contMDiffOn_extChartAt_symm x).mono inter_subset_left) fun w hw => ?_)
    rw [← extChartAt_source I]
    exact hUc hw.2
  have h1 := (hα _ hy).comp_right (φ := extChartAt I c ∘ (extChartAt I x).symm) hO ⟨hz, hy⟩ hψ
  have h2 : TendstoNear l (fun _ => _root_.fderiv ℝ (extChartAt I c ∘ (extChartAt I x).symm))
      (_root_.fderiv ℝ (extChartAt I c ∘ (extChartAt I x).symm)) z :=
    tendstoNear_const hO ⟨hz, hy⟩ (hψ.fderiv_of_isOpen hO (by simp))
  have h3 := (h1.prodMk h2).comp isOpen_univ
    (Φ := fun p : (E →L[ℝ] 𝔸) × (E →L[ℝ] E) => p.1.comp p.2)
    (contDiff_fst.clm_comp contDiff_snd).contDiffOn (mem_univ _)
  refine h3.congr (hO.mem_nhds ⟨hz, hy⟩) ?_ fun w _ => rfl
  filter_upwards [hσ] with n hn w hw
  exact gaugedForm_change_chart hG (A n) hU hn hw.1 hw.2 (hUc hw.2)

/-- **The global limit.**  Local gauges with convergent forms on countably many chart domains give
a subsequence, a limit cocycle intertwining the limit forms and, over an exhaustion by compact
sets, corrected gauges with exactly this cocycle and the same limit forms. -/
theorem exists_global_limit [T2Space M] [SecondCountableTopology M] {κ : Type*} [Countable κ]
    {N : Set 𝔸} {r : 𝔸 → 𝔸} (hS : IsRetractGroup (G : Set 𝔸) N r)
    (hGc : IsCompact (G : Set 𝔸)) {U : κ → Set M} (hU : ∀ a, IsOpen (U a)) {c : κ → M}
    (hUc : ∀ a, U a ⊆ (extChartAt I (c a)).source) {A : ℕ → P.Connection}
    {σ : ℕ → κ → P.ι → M → 𝔸} (hσ : ∀ a, ∀ᶠ n in atTop, P.IsLocalGauge (U a) (σ n a))
    {αl : κ → E → E →L[ℝ] 𝔸}
    (hα : ∀ a, ∀ y ∈ U a, TendstoNear atTop (fun n => (A n).gaugedForm (σ n a) (c a)) (αl a)
      (extChartAt I (c a) y))
    {K : ℕ → Set M} (hK : ∀ m, IsCompact (K m)) (hKmono : Monotone K)
    (hKU : ∀ m, K m ⊆ ⋃ a, U a) :
    ∃ (φ : ℕ → ℕ) (g : κ → κ → M → 𝔸) (h : ℕ → κ → M → 𝔸), StrictMono φ ∧
      (∀ a b, ∀ y ∈ U a ∩ U b, g a b y ∈ G ∧ ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (g a b) y ∧
        _root_.fderiv ℝ (g a b ∘ (extChartAt I (c a)).symm) (extChartAt I (c a) y) =
          transitionRhs (g a b y, αl a (extChartAt I (c a) y),
            (αl b (extChartAt I (c b) y)).comp (_root_.fderiv ℝ
              (extChartAt I (c b) ∘ (extChartAt I (c a)).symm) (extChartAt I (c a) y)))) ∧
      (∀ a b d, ∀ y ∈ U a ∩ U b ∩ U d, g a b y * g b d y = g a d y) ∧
      (∀ a, ∀ y ∈ U a, g a a y = 1) ∧
      (∀ a m, ∀ y ∈ interior (K m) ∩ U a,
        TendstoNearM I atTop (fun n => h n a) (fun _ => 1) y) ∧
      (∀ a m, ∀ᶠ n in atTop,
        P.IsLocalGauge (interior (K m) ∩ U a) fun i y => h n a y * σ (φ n) a i y) ∧
      (∀ a b m, ∀ᶠ n in atTop, ∀ y ∈ interior (K m) ∩ (U a ∩ U b),
        P.gaugeTransition (fun i y => h n a y * σ (φ n) a i y)
          (fun i y => h n b y * σ (φ n) b i y) y = g a b y) ∧
      ∀ a m, ∀ y ∈ interior (K m) ∩ U a, TendstoNear atTop
        (fun n => (A (φ n)).gaugedForm (fun i y => h n a y * σ (φ n) a i y) (c a)) (αl a)
        (extChartAt I (c a) y) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G := fun a ha => ⟨hS.isUnit a ha, hS.inverse_mem a ha⟩
  set gn : ℕ → κ → κ → M → 𝔸 := fun n a b => P.gaugeTransition (σ n a) (σ n b) with hgn
  obtain ⟨φ, g, hφ, hg, hgcoc⟩ := exists_limit_cocycle (I := I) (U := U) hGc (gn := gn)
    (α := fun a x n z => (A n).gaugedForm (σ n a) x z)
    (αl := fun a x w => (αl a (extChartAt I (c a) ((extChartAt I x).symm w))).comp
      (_root_.fderiv ℝ (extChartAt I (c a) ∘ (extChartAt I x).symm) w))
    (fun a b x hx => by
      refine ⟨(extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (U a ∩ U b),
        (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
          ((hU a).inter (hU b)),
        ⟨mem_extChartAt_target x, by rw [mem_preimage, extChartAt_to_inv x]; exact hx⟩,
        fun w hw => ⟨tendstoNear_gaugedForm hG (hU a) (hσ a) (hUc a) (hα a) hw.1 hw.2.1,
          tendstoNear_gaugedForm hG (hU b) (hσ b) (hUc b) (hα b) hw.1 hw.2.2⟩, ?_⟩
      filter_upwards [hσ a, hσ b] with n ha hb
      refine ⟨fun w hw => ?_, fun w hw => ⟨gaugeTransition_mem hG ha hb hw.2,
        fderiv_gaugeTransition hG (A n) (hU a) (hU b) ha hb hw.1 hw.2⟩⟩
      exact (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_gaugeTransition hG (hU a) (hU b) ha hb
        hw.2).comp w ((contMDiffOn_extChartAt_symm x).contMDiffAt
          ((isOpen_extChartAt_target x).mem_nhds hw.1)))).contDiffWithinAt)
    (fun a b d x hx => by
      filter_upwards [hσ a, hσ b, hσ d] with n ha hb hd
      exact gaugeTransition_mul hG ha hb hd hx)
  have hgone : ∀ a, ∀ y ∈ U a, g a a y = 1 := fun a y hy => by
    refine (hG _ (hg a a y ⟨hy, hy⟩).2.1).1.mul_left_cancel ?_
    rw [mul_one]
    exact hgcoc a a a y ⟨⟨hy, hy⟩, hy⟩
  have hσφ : ∀ a, ∀ᶠ n in atTop, P.IsLocalGauge (U a) (σ (φ n) a) := fun a =>
    hφ.tendsto_atTop.eventually (hσ a)
  obtain ⟨h, hh1, hh2⟩ := exists_conjugation_exhaustion (I := I) hS hU
    (gn := fun n => gn (φ n)) (g := g) (fun a b x hx => (hg a b x hx).1)
    (fun a b => by
      filter_upwards [hσφ a, hσφ b] with n ha hb x hx
      exact ⟨gaugeTransition_mem hG ha hb hx,
        contMDiffAt_gaugeTransition hG (hU a) (hU b) ha hb hx⟩)
    (fun a b x hx => (hg a b x hx).2.1)
    (fun a b d => by
      filter_upwards [hσφ a, hσφ b, hσφ d] with n ha hb hd x hx
      exact gaugeTransition_mul hG ha hb hd hx)
    hgcoc hK hKmono hKU
  have hρ : ∀ a m, ∀ᶠ n in atTop,
      P.IsLocalGauge (interior (K m) ∩ U a) fun i y => h n a y * σ (φ n) a i y := by
    intro a m
    filter_upwards [hσφ a, hh2 a a m] with n ha hn
    refine ⟨fun i y hy => ?_, fun i y hy => G.mul_mem (hn y ⟨hy.1.1, hy.1.2, hy.1.2⟩).1
      (ha.mem i y ⟨hy.1.2, hy.2⟩), fun i j y hy => ?_⟩
    · exact ((contDiff_mul (𝕜 := ℝ) (𝔸 := 𝔸)).contDiffAt.comp_contMDiffAt
        ((hn y ⟨hy.1.1, hy.1.2, hy.1.2⟩).2.1.prodMk_space ((ha.contMDiffOn i).contMDiffAt
          (((hU a).inter (P.isOpen_baseSet i)).mem_nhds ⟨hy.1.2, hy.2⟩)))).contMDiffWithinAt
    · rw [mul_assoc, ha.mul_eq i j y ⟨hy.1.2, hy.2⟩]
  refine ⟨φ, g, h, hφ, fun a b y hy => ⟨(hg a b y hy).2.1, ?_, ?_⟩, hgcoc, hgone, hh1, hρ,
    fun a b m => ?_, fun a m y hy => ?_⟩
  · obtain ⟨O, hO, hyO, -, hgO⟩ := (hg a b y hy).1.exists_contMDiffOn
    exact hgO.contMDiffAt (hO.mem_nhds hyO)
  · -- the limit equation in the chart of `a`
    have hz : extChartAt I (c a) y ∈ (extChartAt I (c a)).target :=
      (extChartAt I (c a)).map_source (hUc a hy.1)
    have hsy : (extChartAt I (c a)).symm (extChartAt I (c a) y) = y :=
      (extChartAt I (c a)).left_inv (hUc a hy.1)
    have h0 : TendstoNearM I atTop (fun n => gn (φ n) a b) (g a b)
        ((extChartAt I (c a)).symm (extChartAt I (c a) y)) := by
      rw [hsy]; exact (hg a b y hy).1
    have h1 := (SmoothConvergence.TendstoNear.fderiv (TendstoNearM.chart hz h0)).tendsto_apply
    have hb' := tendstoNear_gaugedForm hG (x := c a) (hU b) (hσ b) (hUc b) (hα b) hz
      (hsy.symm ▸ hy.2)
    have h2 : Tendsto (fun n => transitionRhs (gn (φ n) a b y,
        (A (φ n)).gaugedForm (σ (φ n) a) (c a) (extChartAt I (c a) y),
        (A (φ n)).gaugedForm (σ (φ n) b) (c a) (extChartAt I (c a) y))) atTop
        (𝓝 (transitionRhs (g a b y, αl a (extChartAt I (c a) y),
          (αl b (extChartAt I (c b) y)).comp (_root_.fderiv ℝ
            (extChartAt I (c b) ∘ (extChartAt I (c a)).symm) (extChartAt I (c a) y))))) := by
      refine (contDiff_transitionRhs.continuous.tendsto _).comp
        ((hg a b y hy).1.tendsto_apply.prodMk_nhds
          (((hα a y hy.1).tendsto_apply.comp hφ.tendsto_atTop).prodMk_nhds ?_))
      have := hb'.tendsto_apply.comp hφ.tendsto_atTop
      rw [hsy] at this
      exact this
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [hσφ a, hσφ b] with n ha hb
    have := fderiv_gaugeTransition hG (A (φ n)) (hU a) (hU b) ha hb hz (hsy.symm ▸ hy)
    rw [hsy] at this
    exact this
  · filter_upwards [hρ a m, hρ b m, hh2 a b m, hσφ a, hσφ b] with n hra hrb hn ha hb y hy
    obtain ⟨i, hi⟩ := P.exists_mem y
    rw [gaugeTransition_eq hG hra hrb ⟨⟨hy.1, hy.2.1⟩, hy.1, hy.2.2⟩ hi]
    have hconj := (hn y hy).2.2
    simp only [hgn, gaugeTransition_eq hG ha hb hy.2 hi] at hconj
    have hbu := (hG _ (hb.mem i y ⟨hy.2.2, hi⟩)).1
    refine (hG _ (hrb.mem i y ⟨⟨hy.1, hy.2.2⟩, hi⟩)).1.mul_right_cancel ?_
    rw [Ring.inverse_mul_cancel_right _ _ (hG _ (hrb.mem i y ⟨⟨hy.1, hy.2.2⟩, hi⟩)).1,
      ← mul_assoc (g a b y), ← hconj, mul_assoc, Ring.inverse_mul_cancel_right _ _ hbu]
  · set z := extChartAt I (c a) y
    have hz : z ∈ (extChartAt I (c a)).target := (extChartAt I (c a)).map_source (hUc a hy.2)
    have hsy : (extChartAt I (c a)).symm z = y := (extChartAt I (c a)).left_inv (hUc a hy.2)
    set W : Set E := (extChartAt I (c a)).target ∩
      (extChartAt I (c a)).symm ⁻¹' (interior (K m) ∩ U a)
    have hW : IsOpen W := (continuousOn_extChartAt_symm (c a)).isOpen_inter_preimage
      (isOpen_extChartAt_target (c a)) (isOpen_interior.inter (hU a))
    have hzW : z ∈ W := ⟨hz, by rw [mem_preimage, hsy]; exact hy⟩
    have hhz : TendstoNear atTop (fun n => h n a ∘ (extChartAt I (c a)).symm) (fun _ => 1) z := by
      refine TendstoNearM.chart (g := fun _ : M => (1 : 𝔸)) hz ?_
      rw [hsy]
      exact hh1 a m y hy
    obtain ⟨V, hV, hzV, hpV, hqV, hd⟩ := hα a y hy.2
    have hαφ : TendstoNear atTop (fun n => (A (φ n)).gaugedForm (σ (φ n) a) (c a)) (αl a) z :=
      ⟨V, hV, hzV, hφ.tendsto_atTop.eventually hpV, hqV,
        fun k j hj ε hε => hφ.tendsto_atTop.eventually (hd k j hj ε hε)⟩
    refine (tendstoNear_gaugeTransform hhz hαφ).congr (hW.mem_nhds hzW) ?_ fun w _ => rfl
    filter_upwards [hρ a m, hh2 a a m, hσφ a] with n hra hn ha w hw
    exact gaugedForm_mul hG (A (φ n)) (isOpen_interior.inter (hU a))
      ⟨fun i => (ha.contMDiffOn i).mono fun v hv => ⟨hv.1.2, hv.2⟩,
        fun i v hv => ha.mem i v ⟨hv.1.2, hv.2⟩,
        fun i j v hv => ha.mul_eq i j v ⟨hv.1.2, hv.2⟩⟩
      (fun v hv => (hn v ⟨hv.1, hv.2, hv.2⟩).1) (fun v hv => (hn v ⟨hv.1, hv.2, hv.2⟩).2.1)
      hra hw.1 hw.2

end Gauge.MatrixBundle.Connection
