import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.RCLike.Basic

/-!
# Logarithmic derivatives in the chart at the identity

Calculus on a Lie group `G` with model space `E`, carried out in the preferred chart at `1`, for
maps from a normed space to `G`.

## Main results

* `LieGroup.ChartCalculus.logDeriv`: the derivative at `p` of `q ↦ (x p)⁻¹ * x q`, read in `E`.
* `LieGroup.ChartCalculus.fderiv_logDeriv_sub`: the Maurer-Cartan equation.
* `LieGroup.ChartCalculus.fderiv_chartAd_inv`: the derivative of the adjoint action along a map.
* `LieGroup.ChartCalculus.chartAd_structureForm`: the adjoint action respects the structure form.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup.ChartCalculus

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]

/-- The chart at the identity. -/
abbrev chart : G → E := extChartAt I (1 : G)

/-- The coordinates of the identity. -/
abbrev origin : E := extChartAt I (1 : G) 1

/-- The inverse of the chart at the identity. -/
abbrev param : E → G := (extChartAt I (1 : G)).symm

variable {G}

/-- The left logarithmic derivative of a map to `G`, in the chart at the identity. -/
def logDeriv (x : P → G) (p : P) : P →L[𝕜] E :=
  fderiv 𝕜 (fun q => chart I G ((x p)⁻¹ * x q)) p

/-- The adjoint action, in the chart at the identity. -/
def chartAd (g : G) : E →L[𝕜] E :=
  fderiv 𝕜 (fun a => chart I G (g * param I G a * g⁻¹)) (origin I G)

variable (G)

/-- The logarithmic derivative of the inverse chart. -/
def chartLogDeriv (a : E) : E →L[𝕜] E := logDeriv I (param I G) a

/-- The skew part of the derivative at the identity of `chartLogDeriv`; it is minus the bracket. -/
def structureForm : E →L[𝕜] E →L[𝕜] E :=
  fderiv 𝕜 (chartLogDeriv I G) (origin I G) -
    (fderiv 𝕜 (chartLogDeriv I G) (origin I G)).flip

/-- The structure form is alternating. -/
theorem structureForm_swap (a b : E) : structureForm I G a b = -structureForm I G b a := by
  simp [structureForm]

variable {G}

@[simp] theorem param_origin : param I G (origin I G) = 1 :=
  (extChartAt I (1 : G)).left_inv (mem_extChartAt_source 1)

/-- A logarithmic derivative is unchanged by a constant left translation. -/
theorem logDeriv_const_mul (g : G) (x : P → G) :
    logDeriv I (fun q => g * x q) = logDeriv I x := by
  funext p
  simp only [logDeriv, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- A constant map has logarithmic derivative zero. -/
@[simp] theorem logDeriv_const (g : G) (p : P) : logDeriv I (fun _ : P => g) p = 0 := by
  simp [logDeriv]

variable [LieGroup I ∞ G]

/-- Reading a smooth map in the chart at the identity gives a smooth map. -/
theorem contDiffAt_chart_comp {f : P → G} {p : P} (hf : ContMDiffAt 𝓘(𝕜, P) I ∞ f p)
    (hp : f p ∈ (chartAt H (1 : G)).source) : ContDiffAt 𝕜 ∞ (fun q => chart I G (f q)) p :=
  ((contMDiffAt_extChartAt' hp).comp p hf).contDiffAt

/-- The same for a map taking the value `1` at the point. -/
theorem contDiffAt_chart_comp_of_eq_one {f : P → G} {p : P}
    (hf : ContMDiffAt 𝓘(𝕜, P) I ∞ f p) (hp : f p = 1) :
    ContDiffAt 𝕜 ∞ (fun q => chart I G (f q)) p :=
  contDiffAt_chart_comp I hf (by rw [hp]; exact mem_chart_source H (1 : G))

omit [NormedSpace 𝕜 P] [LieGroup I ∞ G] in
/-- Near a point with value `1` a smooth map takes values in the chart at the identity. -/
theorem eventually_mem_chart {f : P → G} {p : P} (hf : ContinuousAt f p) (hp : f p = 1) :
    ∀ᶠ q in 𝓝 p, f q ∈ (extChartAt I (1 : G)).source :=
  hf.preimage_mem_nhds (by rw [hp]; exact extChartAt_source_mem_nhds (1 : G))

variable [I.Boundaryless]

/-- The inverse chart is smooth near the coordinates of the identity. -/
theorem contMDiffAt_param {a : E} (ha : a ∈ (extChartAt I (1 : G)).target) :
    ContMDiffAt 𝓘(𝕜, E) I ∞ (param I G) a :=
  (contMDiffOn_extChartAt_symm 1).contMDiffAt ((isOpen_extChartAt_target 1).mem_nhds ha)

omit [LieGroup I ∞ G] in
/-- The chart inverts the inverse chart near the origin. -/
theorem chart_param_eventuallyEq : (fun a => chart I G (param I G a)) =ᶠ[𝓝 (origin I G)] id := by
  filter_upwards [(isOpen_extChartAt_target (1 : G)).mem_nhds
    (mem_extChartAt_target 1)] with a ha
  exact (extChartAt I (1 : G)).right_inv ha

omit [I.Boundaryless] in
/-- A pair of smooth maps to `G` gives a smooth product. -/
theorem contMDiffAt_mul_uncurry {x y : P → G} {p q : P} (hx : ContMDiffAt 𝓘(𝕜, P) I ∞ x p)
    (hy : ContMDiffAt 𝓘(𝕜, P) I ∞ y q) :
    ContMDiffAt 𝓘(𝕜, P × P) I ∞ (fun z : P × P => x z.1 * y z.2) (p, q) :=
  (hx.comp (p, q) contDiff_fst.contDiffAt.contMDiffAt).mul
    (hy.comp (p, q) contDiff_snd.contDiffAt.contMDiffAt)

omit [I.Boundaryless] in
/-- The logarithmic derivative of a smooth map is smooth. -/
theorem contDiffAt_logDeriv {x : P → G} {p : P} (hx : ContMDiffAt 𝓘(𝕜, P) I ∞ x p) :
    ContDiffAt 𝕜 ∞ (logDeriv I x) p :=
  ContDiffAt.fderiv (f := fun q r => chart I G ((x q)⁻¹ * x r)) (g := id)
    (contDiffAt_chart_comp_of_eq_one I (contMDiffAt_mul_uncurry I hx.inv hx) (inv_mul_cancel _))
    contDiffAt_id le_rfl

/-- The adjoint action along a smooth map is smooth. -/
theorem contDiffAt_chartAd {y : P → G} {p : P} (hy : ContMDiffAt 𝓘(𝕜, P) I ∞ y p) :
    ContDiffAt 𝕜 ∞ (fun q => chartAd I (y q)) p := by
  refine ContDiffAt.fderiv (f := fun q a => chart I G (y q * param I G a * (y q)⁻¹))
    (g := fun _ => origin I G) ?_ contDiffAt_const le_rfl
  have h1 := hy.comp (p, origin I G) (contDiff_fst (E := P) (F := E)).contDiffAt.contMDiffAt
  have h2 := (contMDiffAt_param I (mem_extChartAt_target (1 : G))).comp (p, origin I G)
    (contDiff_snd (E := P) (F := E)).contDiffAt.contMDiffAt
  exact contDiffAt_chart_comp_of_eq_one I ((h1.mul h2).mul h1.inv) (by simp)

omit [LieGroup I ∞ G] in
/-- The adjoint action of the identity is the identity. -/
@[simp] theorem chartAd_one : chartAd I (1 : G) = ContinuousLinearMap.id 𝕜 E := by
  simp only [chartAd, one_mul, inv_one, mul_one]
  rw [(chart_param_eventuallyEq I).fderiv_eq, fderiv_id]

/-- The adjoint action is a representation. -/
theorem chartAd_mul (g h : G) : chartAd I (g * h) = chartAd I g ∘L chartAd I h := by
  let F : G → E → E := fun k a => chart I G (k * param I G a * k⁻¹)
  have hd : ∀ k : G, ContMDiffAt 𝓘(𝕜, E) I ∞ (fun a => k * param I G a * k⁻¹) (origin I G) :=
    fun k => (contMDiffAt_const.mul (contMDiffAt_param I (mem_extChartAt_target (1 : G)))).mul
      contMDiffAt_const
  have hF : ∀ k, DifferentiableAt 𝕜 (F k) (origin I G) := fun k =>
    (contDiffAt_chart_comp_of_eq_one I (hd k) (by simp)).differentiableAt (by simp)
  have h0 : F h (origin I G) = origin I G := by simp [F]
  have heq : (F (g * h)) =ᶠ[𝓝 (origin I G)] F g ∘ F h := by
    filter_upwards [eventually_mem_chart I (hd h).continuousAt (by simp)] with a ha
    simp only [F, comp_apply]
    rw [show param I G (chart I G (h * param I G a * h⁻¹)) = h * param I G a * h⁻¹ from
      (extChartAt I (1 : G)).left_inv ha]
    simp only [mul_inv_rev, mul_assoc]
  show fderiv 𝕜 (F (g * h)) _ = fderiv 𝕜 (F g) _ ∘L fderiv 𝕜 (F h) _
  rw [heq.fderiv_eq, fderiv_comp _ (h0.symm ▸ hF g) (hF h), h0]

/-- The adjoint action of `g` inverts that of `g⁻¹`. -/
theorem chartAd_apply_inv (g : G) (a : E) : chartAd I g (chartAd I g⁻¹ a) = a := by
  simpa using (DFunLike.congr_fun (chartAd_mul I g g⁻¹) a).symm

/-- A logarithmic derivative read through the chart at the identity. -/
theorem logDeriv_eq_chartLogDeriv_comp {x : P → G} {p : P}
    (hx : ContMDiffAt 𝓘(𝕜, P) I ∞ x p) (hp : x p ∈ (extChartAt I (1 : G)).source) :
    logDeriv I x p =
      chartLogDeriv I G (chart I G (x p)) ∘L fderiv 𝕜 (fun q => chart I G (x q)) p := by
  have ha : chart I G (x p) ∈ (extChartAt I (1 : G)).target := (extChartAt I (1 : G)).map_source hp
  have hl : param I G (chart I G (x p)) = x p := (extChartAt I (1 : G)).left_inv hp
  have hN : DifferentiableAt 𝕜
      (fun b => chart I G ((param I G (chart I G (x p)))⁻¹ * param I G b)) (chart I G (x p)) :=
    (contDiffAt_chart_comp_of_eq_one I (contMDiffAt_const.mul (contMDiffAt_param I ha))
      (inv_mul_cancel _)).differentiableAt (by simp)
  have heq : (fun q => chart I G ((x p)⁻¹ * x q)) =ᶠ[𝓝 p]
      (fun b => chart I G ((param I G (chart I G (x p)))⁻¹ * param I G b)) ∘
        fun q => chart I G (x q) := by
    filter_upwards [hx.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (1 : G)).mem_nhds hp)] with q hq
    simp only [comp_apply, hl]
    rw [show param I G (chart I G (x q)) = x q from (extChartAt I (1 : G)).left_inv hq]
  simp only [logDeriv, chartLogDeriv]
  rw [heq.fderiv_eq, fderiv_comp p hN
    ((contDiffAt_chart_comp I hx (by simpa using hp)).differentiableAt (by simp))]

omit [LieGroup I ∞ G] in
variable (G) in
/-- The logarithmic derivative of the inverse chart is the identity at the origin. -/
theorem chartLogDeriv_origin : chartLogDeriv I G (origin I G) = ContinuousLinearMap.id 𝕜 E := by
  simp only [chartLogDeriv, logDeriv, param_origin, inv_one, one_mul]
  rw [(chart_param_eventuallyEq I).fderiv_eq, fderiv_id]

omit [LieGroup I ∞ G] [I.Boundaryless] in
/-- The logarithmic derivative at a point with value `1`. -/
theorem logDeriv_of_eq_one {x : P → G} {p : P}
    (hp : x p = 1) : logDeriv I x p = fderiv 𝕜 (fun q => chart I G (x q)) p := by
  simp [logDeriv, hp]

/-- **The Maurer-Cartan equation.** -/
theorem fderiv_logDeriv_sub {x : P → G} {p : P}
    (hx : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(𝕜, P) I ∞ x q) (u v : P) :
    fderiv 𝕜 (logDeriv I x) p u v - fderiv 𝕜 (logDeriv I x) p v u =
      structureForm I G (logDeriv I x p u) (logDeriv I x p v) := by
  wlog hp : x p = 1 generalizing x
  · simpa only [logDeriv_const_mul] using this (x := fun q => (x p)⁻¹ * x q)
      (hx.mono fun q hq => contMDiffAt_const.mul hq) (inv_mul_cancel _)
  have hxp : ContMDiffAt 𝓘(𝕜, P) I ∞ x p := hx.self_of_nhds
  have hf : ContDiffAt 𝕜 ∞ (fun q => chart I G (x q)) p :=
    contDiffAt_chart_comp_of_eq_one I hxp hp
  have heq : logDeriv I x =ᶠ[𝓝 p] fun q =>
      chartLogDeriv I G (chart I G (x q)) ∘L fderiv 𝕜 (fun r => chart I G (x r)) q := by
    filter_upwards [hx, eventually_mem_chart I hxp.continuousAt hp] with q hq hs
    exact logDeriv_eq_chartLogDeriv_comp I hq hs
  have he : chart I G (x p) = origin I G := by rw [hp]
  have hK : DifferentiableAt 𝕜 (chartLogDeriv I G) (chart I G (x p)) := by
    rw [he]
    exact (contDiffAt_logDeriv I
      (contMDiffAt_param I (mem_extChartAt_target (1 : G)))).differentiableAt (by simp)
  have h1 := ((hK.hasFDerivAt.comp p (hf.differentiableAt (by simp)).hasFDerivAt).clm_comp
    ((hf.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hsymm := (hf.isSymmSndFDerivAt (by
    simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq u v
  simp only [comp_def] at h1
  rw [heq.fderiv_eq, h1]
  simp [structureForm, he, chartLogDeriv_origin, logDeriv_of_eq_one I hp, hsymm]

/-- The logarithmic derivative of a product. -/
theorem logDeriv_mul {x y : P → G} {p : P} (hx : ContMDiffAt 𝓘(𝕜, P) I ∞ x p)
    (hy : ContMDiffAt 𝓘(𝕜, P) I ∞ y p) :
    logDeriv I (fun q => x q * y q) p =
      chartAd I (y p)⁻¹ ∘L logDeriv I x p + logDeriv I y p := by
  let F : E × E → E := fun z =>
    chart I G ((y p)⁻¹ * param I G z.1 * y p * param I G z.2)
  let f : P → E := fun q => chart I G ((x p)⁻¹ * x q)
  let g : P → E := fun q => chart I G ((y p)⁻¹ * y q)
  have hs := contMDiffAt_param I (mem_extChartAt_target (I := I) (1 : G))
  have hm : ContMDiffAt 𝓘(𝕜, E × E) I ∞
      (fun z : E × E => (y p)⁻¹ * param I G z.1 * y p * param I G z.2)
      (origin I G, origin I G) :=
    contMDiffAt_mul_uncurry I ((contMDiffAt_const.mul hs).mul contMDiffAt_const) hs
  have hF : DifferentiableAt 𝕜 F (origin I G, origin I G) :=
    (contDiffAt_chart_comp_of_eq_one I hm (by simp)).differentiableAt (by simp)
  have hf : DifferentiableAt 𝕜 f p := (contDiffAt_chart_comp_of_eq_one I
    (contMDiffAt_const.mul hx) (inv_mul_cancel _)).differentiableAt (by simp)
  have hg : DifferentiableAt 𝕜 g p := (contDiffAt_chart_comp_of_eq_one I
    (contMDiffAt_const.mul hy) (inv_mul_cancel _)).differentiableAt (by simp)
  have hfg : (f p, g p) = (origin I G, origin I G) := by simp [f, g]
  have heq : (fun q => chart I G ((x p * y p)⁻¹ * (x q * y q))) =ᶠ[𝓝 p]
      F ∘ fun q => (f q, g q) := by
    filter_upwards [eventually_mem_chart I ((contMDiffAt_const.mul hx).continuousAt)
      (inv_mul_cancel (x p)), eventually_mem_chart I ((contMDiffAt_const.mul hy).continuousAt)
      (inv_mul_cancel (y p))] with q hq hq'
    simp only [F, f, g, comp_apply]
    rw [show param I G (chart I G ((x p)⁻¹ * x q)) = (x p)⁻¹ * x q from
      (extChartAt I (1 : G)).left_inv hq, show param I G (chart I G ((y p)⁻¹ * y q)) =
      (y p)⁻¹ * y q from (extChartAt I (1 : G)).left_inv hq']
    group
  have hl : ∀ a, fderiv 𝕜 F (origin I G, origin I G) (a, 0) = chartAd I (y p)⁻¹ a := fun a => by
    have h := (hF.hasFDerivAt.comp (f := fun b => (b, origin I G)) (origin I G)
      ((hasFDerivAt_id (origin I G)).prodMk (hasFDerivAt_const (origin I G) (origin I G)))).fderiv
    have h' : chartAd I (y p)⁻¹ = fderiv 𝕜 F (origin I G, origin I G) ∘L
        (ContinuousLinearMap.id 𝕜 E).prod 0 := by
      rw [← h, chartAd]
      congr 1
      funext b
      simp [F]
    simp [h']
  have hr : ∀ b, fderiv 𝕜 F (origin I G, origin I G) (0, b) = b := fun b => by
    have h := (hF.hasFDerivAt.comp (f := fun b => (origin I G, b)) (origin I G)
      ((hasFDerivAt_const (origin I G) (origin I G)).prodMk (hasFDerivAt_id (origin I G)))).fderiv
    have h' : (F ∘ fun b => (origin I G, b)) = fun b => chart I G (param I G b) := by
      funext b
      simp [F]
    rw [h', (chart_param_eventuallyEq I).fderiv_eq, fderiv_id] at h
    simpa using (DFunLike.congr_fun h b).symm
  have hF' : DifferentiableAt 𝕜 F (f p, g p) := hfg ▸ hF
  ext v
  simp only [logDeriv, heq.fderiv_eq, fderiv_comp p hF' (hf.prodMk hg),
    hf.fderiv_prodMk hg, hfg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    add_apply]
  rw [show (fderiv 𝕜 f p v, fderiv 𝕜 g p v) = (fderiv 𝕜 f p v, 0) + (0, fderiv 𝕜 g p v) by simp,
    map_add, hl, hr]

/-- The logarithmic derivative of the inverse. -/
theorem logDeriv_inv {y : P → G} {p : P} (hy : ContMDiffAt 𝓘(𝕜, P) I ∞ y p) :
    logDeriv I (fun q => (y q)⁻¹) p = -(chartAd I (y p) ∘L logDeriv I y p) := by
  have h := logDeriv_mul I hy hy.inv
  simp only [mul_inv_cancel, inv_inv, logDeriv_const] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The adjoint action respects the structure form. -/
theorem chartAd_structureForm (g : G) (a b : E) :
    chartAd I g (structureForm I G a b) =
      structureForm I G (chartAd I g a) (chartAd I g b) := by
  have hs := mem_extChartAt_target (I := I) (1 : G)
  have hx : ∀ᶠ q in 𝓝 (origin I G), ContMDiffAt 𝓘(𝕜, E) I ∞ (param I G) q :=
    Eventually.mono ((isOpen_extChartAt_target (1 : G)).mem_nhds hs) fun q hq =>
      contMDiffAt_param I hq
  have heq : logDeriv I (fun q => param I G q * g⁻¹) =ᶠ[𝓝 (origin I G)]
      fun q => chartAd I g ∘L logDeriv I (param I G) q := by
    filter_upwards [hx] with q hq
    rw [logDeriv_mul I hq contMDiffAt_const]
    simp
  have h1 := fderiv_logDeriv_sub I (x := fun q => param I G q * g⁻¹)
    (hx.mono fun q hq => hq.mul (contMDiffAt_const (c := g⁻¹))) a b
  have hd := ((contDiffAt_logDeriv I (hx.self_of_nhds)).differentiableAt (by simp)).hasFDerivAt
  rw [heq.fderiv_eq, heq.eq_of_nhds,
    ((hasFDerivAt_const (chartAd I g) (origin I G)).clm_comp hd).fderiv] at h1
  simp only [ContinuousLinearMap.comp_zero, add_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, ← map_sub] at h1
  rw [fderiv_logDeriv_sub I hx, show logDeriv I (param I G) (origin I G) = _ from
    chartLogDeriv_origin I G] at h1
  simpa using h1

/-- The derivative of the adjoint action of the inverse along a map. -/
theorem fderiv_chartAd_inv {y : P → G} {p : P}
    (hy : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(𝕜, P) I ∞ y q) (u : P) (a : E) :
    fderiv 𝕜 (fun q => chartAd I (y q)⁻¹) p u a =
      structureForm I G (logDeriv I y p u) (chartAd I (y p)⁻¹ a) := by
  let X : P × E → G := fun z => param I G z.2
  let Y : P × E → G := fun z => y z.1
  let z₀ : P × E := (p, origin I G)
  have hX : ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(𝕜, P × E) I ∞ X z := by
    filter_upwards [(continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target (I := I) (1 : G)).mem_nhds (mem_extChartAt_target 1)) :
        Prod.snd ⁻¹' _ ∈ 𝓝 z₀)] with z hz
    exact (contMDiffAt_param I hz).comp z contDiff_snd.contDiffAt.contMDiffAt
  have hY : ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(𝕜, P × E) I ∞ Y z := by
    filter_upwards [(continuous_fst.continuousAt.tendsto.eventually hy :
      ∀ᶠ z : P × E in 𝓝 z₀, ContMDiffAt 𝓘(𝕜, P) I ∞ y z.1)] with z hz
    exact hz.comp z contDiff_fst.contDiffAt.contMDiffAt
  have hXY : ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(𝕜, P × E) I ∞ (fun z => X z * Y z) z :=
    (hX.and hY).mono fun z h => h.1.mul h.2
  have hA := ((contDiffAt_chartAd I hY.self_of_nhds.inv).differentiableAt (by simp)).hasFDerivAt
  have hdX := ((contDiffAt_logDeriv I hX.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
  have hdY := ((contDiffAt_logDeriv I hY.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
  have heq : logDeriv I (fun z => X z * Y z) =ᶠ[𝓝 z₀]
      fun z => chartAd I (Y z)⁻¹ ∘L logDeriv I X z + logDeriv I Y z :=
    (hX.and hY).mono fun z h => logDeriv_mul I h.1 h.2
  have h := fderiv_logDeriv_sub I hXY (u, (0 : E)) (0, a)
  rw [heq.fderiv_eq, heq.eq_of_nhds, ((hA.clm_comp hdX).fun_add hdY).fderiv] at h
  have hX' := fderiv_logDeriv_sub I hX (u, (0 : E)) (0, a)
  have hY' := fderiv_logDeriv_sub I hY (u, (0 : E)) (0, a)
  have eX : logDeriv I X z₀ = ContinuousLinearMap.snd 𝕜 P E := by
    rw [logDeriv_of_eq_one I (by simp [X, z₀])]
    have : (fun z : P × E => chart I G (X z)) =ᶠ[𝓝 z₀] Prod.snd :=
      (chart_param_eventuallyEq I).comp_tendsto continuous_snd.continuousAt
    rw [this.fderiv_eq, fderiv_snd]
  have hy0 := hy.self_of_nhds
  have eY : logDeriv I Y z₀ = logDeriv I y p ∘L ContinuousLinearMap.fst 𝕜 P E := by
    have hd : DifferentiableAt 𝕜 (fun q => chart I G ((y p)⁻¹ * y q)) p :=
      (contDiffAt_chart_comp_of_eq_one I (contMDiffAt_const.mul hy0)
        (inv_mul_cancel _)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp z₀ (hasFDerivAt_fst (𝕜 := 𝕜) (E := P) (F := E))).fderiv
  have eA : fderiv 𝕜 (fun z => chartAd I (Y z)⁻¹) z₀ =
      fderiv 𝕜 (fun q => chartAd I (y q)⁻¹) p ∘L ContinuousLinearMap.fst 𝕜 P E :=
    (HasFDerivAt.comp (g := fun q => chartAd I (y q)⁻¹) (f := Prod.fst) z₀
      ((contDiffAt_chartAd I hy0.inv).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_fst (𝕜 := 𝕜) (E := P) (F := E))).fderiv
  simp only [eX, eY, eA] at h hX' hY'
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_zero, zero_add, add_zero, zero_apply] at h hX' hY'
  rw [sub_eq_zero] at hX' hY'
  rw [hX', hY'] at h
  show _ = structureForm I G _ (chartAd I (Y z₀)⁻¹ a)
  rw [← h]
  abel

end LieGroup.ChartCalculus
