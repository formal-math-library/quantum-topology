/-
Limits of forms carried to one bundle by intertwiners of the frames of patches.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.BundleStep
import Canon.Lemmas.GaugeAnalysis.CritFinite.CriticalLimitChart
import Canon.Lemmas.GaugeAnalysis.CritFinite.IntertwinerForm

/-!
# Limits of carried forms

When changes of frames and gauged forms of connections converge with all derivatives, so do the
intertwiners to a fixed bundle and the forms the intertwiners carry to it, on the patches and then
in every chart.

## Main results

* `GaugeAnalysis.Patch.exists_tendstoNear_intertwiner`: limits of intertwiners to a fixed bundle.
* `GaugeAnalysis.Patch.exists_tendstoNear_pullForm`: limits of carried forms on a patch.
* `GaugeAnalysis.exists_tendstoNear_component`: limits in every chart.
* `GaugeAnalysis.Patch.tendstoUniformlyOn_pullForm`: uniform limits on the patches.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb SmoothConvergence

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

section Normed

variable {ι : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {x : E}

variable {f g : ι → E → End3} {f₀ g₀ : E → End3}

/-- Products converge with all derivatives. -/
theorem tendstoNear_mul (hf : TendstoNear l f f₀ x) (hg : TendstoNear l g g₀ x) :
    TendstoNear l (fun n y => f n y * g n y) (fun y => f₀ y * g₀ y) x :=
  (hf.prodMk hg).comp isOpen_univ (Φ := fun p : End3 × End3 => p.1 * p.2)
    (contDiff_fst.mul contDiff_snd).contDiffOn (mem_univ _)

/-- Adjoints converge with all derivatives. -/
theorem tendstoNear_star (hf : TendstoNear l f f₀ x) :
    TendstoNear l (fun n y => star (f n y)) (fun y => star (f₀ y)) x :=
  hf.comp isOpen_univ (Φ := fun p : End3 => star p)
    ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff).contDiffOn (mem_univ _)

/-- Sums converge with all derivatives. -/
theorem tendstoNear_add (hf : TendstoNear l f f₀ x) (hg : TendstoNear l g g₀ x) :
    TendstoNear l (fun n y => f n y + g n y) (fun y => f₀ y + g₀ y) x :=
  (hf.prodMk hg).comp isOpen_univ (Φ := fun p : End3 × End3 => p.1 + p.2)
    contDiff_add.contDiffOn (mem_univ _)

/-- Differences converge with all derivatives. -/
theorem tendstoNear_sub (hf : TendstoNear l f f₀ x) (hg : TendstoNear l g g₀ x) :
    TendstoNear l (fun n y => f n y - g n y) (fun y => f₀ y - g₀ y) x :=
  (hf.prodMk hg).comp isOpen_univ (Φ := fun p : End3 × End3 => p.1 - p.2)
    (contDiff_fst.sub contDiff_snd).contDiffOn (mem_univ _)

/-- Multiples by a fixed smooth function converge with all derivatives. -/
theorem tendstoNear_smul {V : Set E} (hV : IsOpen V) (hx : x ∈ V) {c : E → ℝ}
    (hc : ContDiffOn ℝ ∞ c V) (hf : TendstoNear l f f₀ x) :
    TendstoNear l (fun n y => c y • f n y) (fun y => c y • f₀ y) x :=
  ((tendstoNear_const (l := l) hV hx hc).prodMk hf).comp isOpen_univ
    (Φ := fun p : ℝ × End3 => p.1 • p.2) (contDiff_fst.smul contDiff_snd).contDiffOn (mem_univ _)

/-- Finite sums converge with all derivatives. -/
theorem tendstoNear_sum {σ : Type*} (t : Finset σ) {F : σ → ι → E → End3} {G : σ → E → End3}
    (h : ∀ e ∈ t, TendstoNear l (F e) (G e) x) :
    TendstoNear l (fun n y => ∑ e ∈ t, F e n y) (fun y => ∑ e ∈ t, G e y) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using tendstoNear_const (l := l) isOpen_univ (mem_univ x)
      (contDiffOn_const (c := (0 : End3)))
  | insert c t hc ih =>
    exact (tendstoNear_add (h c (Finset.mem_insert_self c t))
      (ih fun e he => h e (Finset.mem_insert_of_mem he))).congr univ_mem
        (Eventually.of_forall fun n y _ => Finset.sum_insert hc) fun y _ => Finset.sum_insert hc

end Normed

/-- Forms converging with all derivatives in the charts converge uniformly on each patch. -/
theorem Patch.tendstoUniformlyOn_pullForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S} (a : Patch A) {ι : Type*}
    {l : Filter ι} {B : ι → FrameOneForm A} {B₀ : FrameOneForm A}
    (h : ∀ μ, ∀ y ∈ A.domain a.index,
      TendstoNear l (fun n z => B n a.index z μ) (fun z => B₀ a.index z μ) y) (μ : Fin 3) :
    TendstoUniformlyOn (fun n => a.pullForm (B n) μ) (a.pullForm B₀ μ) l (cube 3 1) := by
  refine (tendstoUniformlyOn_of_tendstoNear (Patch.isCompact_closure_cube 1) fun x hx => ?_).mono
    subset_closure
  have hxs := a.closure_subset hx
  have hsum := tendstoNear_sum (Finset.univ : Finset (Fin 3)) fun ν _ =>
    tendstoNear_smul a.isOpen_source hxs
      (c := fun y => fderiv ℝ a.toFun y (EuclideanSpace.single μ 1) ν)
      ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn
        ((a.contDiffOn_toFun.fderiv_of_isOpen a.isOpen_source le_rfl).clm_apply contDiffOn_const))
      ((h ν _ (a.mapsTo hxs).1).comp_right a.isOpen_source hxs a.contDiffOn_toFun)
  exact hsum.congr univ_mem (Eventually.of_forall fun n y _ => formPotential_apply _ _ _ _)
    fun y _ => formPotential_apply _ _ _ _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {A : BifoldAtlas 3 I M (∅ : Set M)} {s : Finset (Patch A)}
  {ρ : SmoothPartitionOfUnity s I M univ}

namespace Patch

/-- **Limits of intertwiners to a fixed bundle.** -/
theorem exists_tendstoNear_intertwiner
    (hρ : ρ.IsSubordinate fun b : s => b.1.point '' cube 3 (3 / 4)) (a : Patch A) (ha : a ∈ s)
    {P : ℕ → BifoldBundle A} {u : ℕ → Patch A → Coord 3 → End3} {Q : BifoldBundle A}
    {w : Patch A → Coord 3 → End3} (hw : IsFrameField s w) {η : ℝ} (hη : η < retractionRadius)
    (hclose : ∀ n, ∀ b ∈ s, ∀ y ∈ (a.overlap b (7 / 8) (by norm_num)).set,
      ‖a.frameChange b (P n) (u n) y - a.frameChange b Q w y‖ ≤ η)
    {g : Patch A → Coord 3 → End3}
    (hlim : ∀ b ∈ s, ∀ y ∈ (a.overlap b (7 / 8) (by norm_num)).set,
      TendstoNear atTop (fun n => a.frameChange b (P n) (u n)) (g b) y) :
    ∃ v : Coord 3 → End3, ∀ x ∈ cube 3 (3 / 4),
      TendstoNear atTop (fun n => a.intertwiner ρ (P n) Q (u n) w) v x := by
  refine ⟨fun y => nearestRotation
    (∑ b : s, ρ b (a.point y) • (star (a.frameChange b Q w y) * g b y)), fun x hx => ?_⟩
  have hterm : ∀ b : s, TendstoNear atTop
      (fun n y => ρ b (a.point y) • (star (a.frameChange b Q w y) * a.frameChange b (P n) (u n) y))
      (fun y => ρ b (a.point y) • (star (a.frameChange b Q w y) * g b y)) x := by
    intro b
    by_cases hm : x ∈ (a.overlap b.1 (7 / 8) (by norm_num)).set
    · have hQ : TendstoNear atTop (fun (_ : ℕ) => a.frameChange b Q w) (a.frameChange b Q w) x :=
        tendstoNear_const (a.overlap b.1 1 le_rfl).isOpen_set
          (a.overlap_mono b.1 (by norm_num) le_rfl hm)
          ((a.overlap b.1 1 le_rfl).contDiffOn_change (P := Q) (hw a ha).1 (hw b b.2).1)
      have hρs : ContDiffOn ℝ ∞ (fun y => ρ b (a.point y)) a.source := fun y hy =>
        (contMDiffAt_iff_contDiffAt.1 ((ρ b).contMDiff.contMDiffAt.comp y
          (a.contMDiffAt_point hy))).contDiffWithinAt
      exact tendstoNear_smul a.isOpen_source (a.cube_subset (by norm_num) hx) hρs
        (tendstoNear_mul (tendstoNear_star hQ) (hlim b b.2 x hm))
    · have hzero : ∀ F : Coord 3 → End3, ∀ᶠ y in 𝓝 x, ρ b (a.point y) • F y = 0 := fun F =>
        a.weighted_eventuallyEq_zero hρ b F hx hm
      refine (tendstoNear_const (l := atTop) isOpen_univ (mem_univ x)
        (contDiffOn_const (c := (0 : End3)))).congr (hzero fun _ => 1)
        (Eventually.of_forall fun n y hy => ?_) fun y hy => ?_ <;>
      · rcases smul_eq_zero.1 (hy : ρ b (a.point y) • (1 : End3) = 0) with h | h
        · simp [h]
        · exact absurd h one_ne_zero
  have havg := tendstoNear_sum Finset.univ fun b _ => hterm b
  have hpt : Tendsto (fun n => a.average ρ (P n) Q (u n) w x) atTop
      (𝓝 (∑ b : s, ρ b (a.point x) • (star (a.frameChange b Q w x) * g b x))) := by
    obtain ⟨V, -, hxV, -, -, hd⟩ := havg
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [(hd 0).eventually_norm_sub_lt hε] with n hn
    rw [dist_eq_norm]
    exact hn x hxV
  have hball : ∑ b : s, ρ b (a.point x) • (star (a.frameChange b Q w x) * g b x) ∈
      ball (1 : End3) retractionRadius :=
    mem_ball_iff_norm.2 ((le_of_tendsto (hpt.sub_const 1).norm (Eventually.of_forall fun n =>
      a.norm_average_sub_one_le hρ ha hw (hclose n) hx)).trans_lt hη)
  exact havg.comp isOpen_ball contDiffOn_nearestRotation hball

variable (a : Patch A)

omit [IsManifold I ∞ M] in
/-- **Limits of carried forms on a patch.** -/
theorem exists_tendstoNear_pullForm {P : ℕ → BifoldBundle A} {Q : BifoldBundle A}
    {τ : ℕ → FrameZeroForm A} (hτ : ∀ n, (P n).IsBundleIso Q (τ n))
    {B B' : ℕ → FrameOneForm A} (hc : ∀ n, Carries (τ n) (B n) (B' n))
    {u : ℕ → Coord 3 → End3} {w : Coord 3 → End3} (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (cube 3 1))
    (huR : ∀ n, ∀ y ∈ cube 3 1, IsRotation (u n y)) (hw : ContDiffOn ℝ ∞ w (cube 3 1))
    (hwR : ∀ y ∈ cube 3 1, IsRotation (w y)) {v : ℕ → Coord 3 → End3}
    (hv : ∀ n, ∀ y ∈ cube 3 (3 / 4), star (w y) * τ n a.index (a.toFun y) * u n y = v n y)
    {v₀ : Coord 3 → End3} {α : Fin 3 → Coord 3 → End3}
    (hv₀ : ∀ x ∈ cube 3 (3 / 4), TendstoNear atTop v v₀ x)
    (hα : ∀ μ, ∀ x ∈ cube 3 (3 / 4),
      TendstoNear atTop (fun n => a.gaugedForm (B n) (u n) μ) (α μ) x) :
    ∃ G : Fin 3 → Coord 3 → End3, ∀ μ, ∀ x ∈ cube 3 (3 / 4),
      TendstoNear atTop (fun n => a.pullForm (B' n) μ) (G μ) x := by
  refine ⟨fun μ y => w y * (v₀ y * α μ y * star (v₀ y) +
      v₀ y * fderiv ℝ (fun z => star (v₀ z)) y (EuclideanSpace.single μ 1)) * star (w y) -
    fderiv ℝ w y (EuclideanSpace.single μ 1) * star (w y), fun μ x hx => ?_⟩
  have hsub : cube 3 (3 / 4) ⊆ cube 3 1 := cube_mono (by norm_num)
  have hcw : TendstoNear atTop (fun (_ : ℕ) => w) w x :=
    tendstoNear_const (isOpen_cube 1) (hsub hx) hw
  have hdw : TendstoNear atTop
      (fun (_ : ℕ) y => fderiv ℝ w y (EuclideanSpace.single μ 1))
      (fun y => fderiv ℝ w y (EuclideanSpace.single μ 1)) x :=
    tendstoNear_fderiv_apply hcw _
  have hvs := hv₀ x hx
  have hinner := tendstoNear_add
    (tendstoNear_mul (tendstoNear_mul hvs (hα μ x hx)) (tendstoNear_star hvs))
    (tendstoNear_mul hvs (tendstoNear_fderiv_apply (tendstoNear_star hvs)
      (EuclideanSpace.single μ (1 : ℝ))))
  refine (tendstoNear_sub (tendstoNear_mul (tendstoNear_mul hcw hinner) (tendstoNear_star hcw))
    (tendstoNear_mul hdw (tendstoNear_star hcw))).congr ((isOpen_cube _).mem_nhds hx)
      (Eventually.of_forall fun n y hy => ?_) fun y _ => rfl
  rw [a.pullForm_eq_gaugedForm (B' n) (hwR y (hsub hy)) μ,
    a.gaugedForm_of_carries_of_eqOn (hτ n) (hc n) (hu n) (huR n) hw (isOpen_cube _) hsub (hv n) μ
      hy]
  simp only [Gauge.RadialGauge.transformed, star_star]

end Patch

/-- **Limits in every chart.**  If forms of connections of one bundle pulled back to the patches
converge near each point of the cubes of half-width `3 / 4`, whose halves cover, their components
converge near each point of each chart. -/
theorem exists_tendstoNear_component
    (hcov : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))
    {Q : BifoldBundle A} {B : ℕ → FrameOneForm A} (hB : ∀ n, Q.IsConnection (B n))
    (h : ∀ a ∈ s, ∃ G : Fin 3 → Coord 3 → End3, ∀ μ, ∀ x ∈ cube 3 (3 / 4),
      TendstoNear atTop (fun n => a.pullForm (B n) μ) (G μ) x)
    (i : A.Index) (μ : Fin 3) {x : Coord 3} (hx : x ∈ A.domain i) :
    ∃ G, TendstoNear atTop (fun n y => B n i y μ) G x := by
  obtain ⟨a, ha, hp⟩ := hcov (A.chart i x)
  obtain ⟨G, hG⟩ := h a ha
  set e : Coord 3 := EuclideanSpace.single μ 1
  have hsrc : cube 3 (1 / 2) ⊆ a.source := a.cube_subset (by norm_num)
  have hp' : A.chart i x ∈ a.point '' a.source := image_mono hsrc hp
  have hz : a.chartInv i x ∈ cube 3 (3 / 4) :=
    cube_mono (by norm_num) (a.pointInv_mem (by norm_num) hp)
  -- a neighbourhood on which the formula holds and is smooth
  have hO : {y | y ∈ A.domain i ∧ A.chart i y ∈ a.point '' a.source} ∈ 𝓝 x :=
    inter_mem ((A.isOpen_domain i).mem_nhds hx)
      (((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)).preimage_mem_nhds
        ((a.isOpen_image a.isOpen_source subset_rfl).mem_nhds hp'))
  obtain ⟨O, hOs, hOo, hxO⟩ := _root_.mem_nhds_iff.1 hO
  have hzs : ContDiffOn ℝ ∞ (a.chartInv i) O := fun y hy =>
    (a.contDiffAt_chartInv (hOs hy).1 (hOs hy).2).contDiffWithinAt
  have hTs : ContDiffOn ℝ ∞ (a.chartChange i Q) O := fun y hy =>
    (a.contDiffAt_chartChange (hOs hy).1 (hOs hy).2).contDiffWithinAt
  have hT : TendstoNear atTop (fun (_ : ℕ) => a.chartChange i Q) (a.chartChange i Q) x :=
    tendstoNear_const hOo hxO hTs
  have hterm : ∀ ν ∈ (Finset.univ : Finset (Fin 3)), TendstoNear atTop
      (fun n y => fderiv ℝ (a.chartInv i) y e ν • a.pullForm (B n) ν (a.chartInv i y))
      (fun y => fderiv ℝ (a.chartInv i) y e ν • G ν (a.chartInv i y)) x := fun ν _ =>
    tendstoNear_smul hOo hxO ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn
      ((hzs.fderiv_of_isOpen hOo le_rfl).clm_apply contDiffOn_const))
      ((hG ν _ hz).comp_right hOo hxO hzs)
  exact ⟨_, (tendstoNear_add (tendstoNear_mul (tendstoNear_star hT) (tendstoNear_fderiv_apply hT e))
    (tendstoNear_mul (tendstoNear_mul (tendstoNear_star hT) (tendstoNear_sum Finset.univ hterm))
      hT)).congr (hOo.mem_nhds hxO)
        (Eventually.of_forall fun n y hy =>
          a.apply_eq_pullForm (hB n) (hOs hy).1 (hOs hy).2 μ) fun y _ => rfl⟩

end GaugeAnalysis
