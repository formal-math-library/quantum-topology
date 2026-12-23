/-
The smooth structure in which a foliation with a flow atlas is the kernel of a Lipschitz form.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Structure.HeightChart
import Canon.Lemmas.FurtherProofs.TautFoliation.Structure.ShearAtlas

/-!
# The Lipschitz structure of a foliation

The leaf coordinates of a flow atlas and heights above the leaves are the charts of a smooth
structure.  The differentials of the heights above the leaves, each taken on its leaf, are a
Lipschitz form, and the foliation is its kernel.

## Main results

* `FurtherProofs.TautFoliation.IsHeight.exists_isLipschitzFoliation`: the smooth structure and
  the form.
-/

open Set Filter Topology.Pseudogroup
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] {F : CodimensionFoliation 3 1 M}
  {S : Set (OpenPartialHomeomorph M (Plane × Line))}

/-- The changes of the charts of a flow atlas, at points of the space. -/
theorem IsFlowAtlas.exists_eventually_eq (hS : IsFlowAtlas F S)
    {φ φ' : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S) (hφ' : φ' ∈ S) {x : M}
    (hx : x ∈ φ.source) (hx' : x ∈ φ'.source) : ∃ (τ : Plane → Plane) (g : Line → Line),
    ContDiffAt ℝ ∞ τ (φ x).1 ∧ 0 < (fderiv ℝ τ (φ x).1).det ∧
    (∃ U ∈ 𝓝 (φ x).2, ∀ s ∈ U, ∀ t ∈ U, s 0 < t 0 → g s 0 < g t 0) ∧
    ∀ᶠ z in 𝓝 x, φ' z = (τ (φ z).1, g (φ z).2) := by
  obtain ⟨τ, g, hτ, hd, hg, he⟩ := hS.eventually_eq φ hφ φ' hφ' (φ x)
    ⟨φ.map_source hx, by simpa [φ.left_inv hx]⟩
  refine ⟨τ, g, hτ, hd, hg, ?_⟩
  filter_upwards [(φ.continuousAt hx).eventually he, φ.open_source.mem_nhds hx] with z hz hzs
  rwa [OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv hzs] at hz

/-- The charts `ψ x` consist of the leaf coordinates of the charts `φ x` and the heights. -/
structure IsHeightAtlas (S : Set (OpenPartialHomeomorph M (Plane × Line))) (f : M → M → ℝ)
    (φ : M → OpenPartialHomeomorph M (Plane × Line))
    (ψ : M → OpenPartialHomeomorph M (Plane × ℝ)) : Prop where
  /-- The leaf coordinates are those of the flow atlas. -/
  mem : ∀ x, φ x ∈ S
  /-- The chart `ψ x` is around `x`. -/
  mem_source : ∀ x, x ∈ (ψ x).source
  /-- The domains of the leaf coordinates are larger. -/
  source_subset : ∀ x, (ψ x).source ⊆ (φ x).source
  /-- The coordinates. -/
  apply_eq : ∀ x y, ψ x y = ((φ x y).1, f x y)
  /-- The heights differ by smooth functions of the leaf coordinates. -/
  exists_eq_add : ∀ x, ∃ (c : M → Plane → ℝ) (K : ℝ),
    (∀ y ∈ (ψ x).source, ContDiffAt ℝ ∞ (c y) (ψ x y).1 ∧
      ∀ᶠ z in 𝓝 y, (ψ x z).2 = c y (ψ x z).1 + (ψ y z).2) ∧
    ∀ y ∈ (ψ x).source, ∀ y' ∈ (ψ x).source,
      ‖fderiv ℝ (c y) (ψ x y).1 - fderiv ℝ (c y') (ψ x y').1‖ ≤ K * ‖ψ x y - ψ x y'‖

variable {f : M → M → ℝ} {φ : M → OpenPartialHomeomorph M (Plane × Line)}
  {ψ : M → OpenPartialHomeomorph M (Plane × ℝ)}

/-- Heights and leaf coordinates are charts. -/
theorem IsHeight.exists_isHeightAtlas (hf : IsHeight S f) (hS : IsFlowAtlas F S) :
    ∃ φ ψ, IsHeightAtlas S f φ ψ := by
  have h : ∀ x, ∃ φ ∈ S, ∃ ψ : OpenPartialHomeomorph M (Plane × ℝ), x ∈ ψ.source ∧
      ψ.source ⊆ φ.source ∧ (∀ y, ψ y = ((φ y).1, f x y)) ∧ ∃ (c : M → Plane → ℝ) (K : ℝ),
      (∀ y ∈ ψ.source, ContDiffAt ℝ ∞ (c y) (φ y).1 ∧
        ∀ᶠ z in 𝓝 y, f x z = c y (φ z).1 + f y z) ∧
      ∀ y ∈ ψ.source, ∀ y' ∈ ψ.source, ‖fderiv ℝ (c y) (φ y).1 - fderiv ℝ (c y') (φ y').1‖ ≤
        K * (‖(φ y).1 - (φ y').1‖ + |f x y - f x y'|) := fun x => by
    obtain ⟨φ, hφ, hx⟩ := hS.exists_mem_source x
    obtain ⟨U, hU, hlt⟩ := hf.lt φ hφ x hx
    obtain ⟨c, K, V, hV, hc, hK⟩ := hf.exists_eq_add φ hφ x hx
    obtain ⟨ψ, hxψ, hψ, he⟩ := exists_chart hx (hf.continuousAt x) (inter_mem hU hV)
      fun y hy z hz => hlt y hy.1 z hz.1
    exact ⟨φ, hφ, ψ, hxψ, fun y hy => (hψ hy).2, he, c, K, fun y hy => hc y (hψ hy).1.2,
      fun y hy y' hy' => hK y (hψ hy).1.2 y' (hψ hy').1.2⟩
  choose φ hφ ψ hx hs he c K hc hK using h
  refine ⟨φ, ψ, hφ, hx, hs, he, fun x => ⟨c x, 2 * |K x|, fun y hy => ?_, fun y hy y' hy' => ?_⟩⟩
  · simpa only [he] using hc x y hy
  · have h1 := norm_fst_le (ψ x y - ψ x y')
    have h2 := norm_snd_le (ψ x y - ψ x y')
    have h3 := hK x y hy y' hy'
    simp only [he, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at h1 h2 ⊢
    refine h3.trans ((mul_le_mul (le_abs_self _) (add_le_add h1 h2) (by positivity)
      (abs_nonneg _)).trans_eq (by ring))

/-- The leaf coordinates of a flow atlas are smooth functions of each other. -/
theorem IsHeightAtlas.exists_eq (h : IsHeightAtlas S f φ ψ) (hS : IsFlowAtlas F S)
    {φ' : OpenPartialHomeomorph M (Plane × Line)} (hφ' : φ' ∈ S) {x y : M} (hy : y ∈ (ψ x).source)
    (hy' : y ∈ φ'.source) : ∃ τ : Plane → Plane, ContDiffAt ℝ ∞ τ (ψ x y).1 ∧
      0 < (fderiv ℝ τ (ψ x y).1).det ∧ ∀ᶠ z in 𝓝 y, (φ' z).1 = τ (ψ x z).1 := by
  obtain ⟨τ, g, hτ, hd, -, he⟩ :=
    hS.exists_eventually_eq (h.mem x) hφ' (h.source_subset x hy) hy'
  simp only [h.apply_eq]
  exact ⟨τ, hτ, hd, he.mono fun z hz => congrArg Prod.fst hz⟩

/-- The changes of these charts are shears. -/
theorem IsHeightAtlas.isShearAtlas (h : IsHeightAtlas S f φ ψ) (hS : IsFlowAtlas F S) :
    IsShearAtlas ψ := by
  refine ⟨h.mem_source, fun x x' y hy hy' => ?_⟩
  obtain ⟨τ, hτ, hd, he⟩ := h.exists_eq hS (h.mem x') hy (h.source_subset x' hy')
  obtain ⟨c, -, hc, -⟩ := h.exists_eq_add x
  obtain ⟨c', -, hc', -⟩ := h.exists_eq_add x'
  obtain ⟨hc, hce⟩ := hc y hy
  obtain ⟨hc', hce'⟩ := hc' y hy'
  have hfst : ∀ z, (φ x' z).1 = (ψ x' z).1 := fun z => by rw [h.apply_eq]
  simp only [hfst] at he
  rw [he.self_of_nhds] at hc'
  refine ⟨τ, fun q => c' y (τ q) - c y q, hτ, hd, (hc'.comp _ hτ).sub hc, ?_⟩
  filter_upwards [he, hce, hce'] with z h1 h2 h3
  exact Prod.ext h1 (by rw [h3, h2, h1]; ring)

/-- The leaf coordinates depend on the leaf coordinates of the charts alone. -/
theorem IsHeightAtlas.exists_eventuallyEq (h : IsHeightAtlas S f φ ψ) (hS : IsFlowAtlas F S)
    {φ' : OpenPartialHomeomorph M (Plane × Line)} (hφ' : φ' ∈ S) {x : M} (hx : x ∈ φ'.source) :
    ∃ τ : Plane → Plane, ContDiffAt ℝ ∞ τ (ψ x x).1 ∧
      (fun z => (φ' z).1) =ᶠ[𝓝 x] (fun q => τ q.1) ∘ ψ x :=
  let ⟨τ, hτ, _, he⟩ := h.exists_eq hS hφ' (h.mem_source x) hx
  ⟨τ, hτ, he⟩

/-- The plaques are continuous. -/
theorem continuousAt_plaque {φ' : OpenPartialHomeomorph M (Plane × Line)}
    {p : Plane × Line} (hp : p ∈ φ'.target) : ContinuousAt (fun u => φ'.symm (u, p.2)) p.1 :=
  (φ'.continuousAt_symm hp).comp (f := fun u => (u, p.2)) (by fun_prop)

/-- The plaques are level in the charts. -/
theorem IsHeightAtlas.exists_plaque_eq (h : IsHeightAtlas S f φ ψ) (hS : IsFlowAtlas F S)
    (hf : IsHeight S f) {φ' : OpenPartialHomeomorph M (Plane × Line)} (hφ' : φ' ∈ S)
    {p : Plane × Line} (hp : p ∈ φ'.target) : ∃ τ : Plane → Plane, ContDiffAt ℝ ∞ τ p.1 ∧
      ∀ᶠ u in 𝓝 p.1, ψ (φ'.symm p) (φ'.symm (u, p.2)) = (τ u, 0) := by
  have hx := φ'.map_target hp
  obtain ⟨τ, g, hτ, -, -, he⟩ := hS.exists_eventually_eq hφ' (h.mem (φ'.symm p)) hx
    (h.source_subset _ (h.mem_source _))
  have h0 := hf.eq_zero φ' hφ' _ hx
  rw [φ'.right_inv hp] at hτ h0
  have hc : Tendsto (fun u => φ'.symm (u, p.2)) (𝓝 p.1) (𝓝 (φ'.symm p)) := continuousAt_plaque hp
  have ht : ∀ᶠ u in 𝓝 p.1, (u, p.2) ∈ φ'.target :=
    ((Continuous.prodMk_left p.2).tendsto' p.1 p rfl).eventually_mem (φ'.open_target.mem_nhds hp)
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hc.eventually he, hc.eventually h0, ht] with u h1 h2 h3
  rw [φ'.right_inv h3] at h1 h2
  rw [h.apply_eq, h1, h2 rfl]

/-- The plane part of a vector of space. -/
def planePart : Space3 →L[ℝ] Plane :=
  .fst ℝ Plane ℝ ∘L (spaceEquiv.symm : Space3 →L[ℝ] Plane × ℝ)

/-- The transverse part of a vector of space. -/
def transversePart : Space3 →L[ℝ] ℝ :=
  .snd ℝ Plane ℝ ∘L (spaceEquiv.symm : Space3 →L[ℝ] Plane × ℝ)

theorem transversePart_comp_shearDeriv (A : Plane →L[ℝ] Plane) (b : Plane →L[ℝ] ℝ) :
    transversePart ∘L shearDeriv A b = transversePart + b ∘L planePart := by
  ext v
  simp [transversePart, planePart, shearDeriv]

variable [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]

/-- The differential of the height above the leaf of each point, at this point. -/
def heightForm (x : M) : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space3) (F := ℝ) (0 : Fin 1)
    transversePart

/-- The form of the heights in the charts. -/
theorem IsHeightAtlas.formInChart_eq (h : IsHeightAtlas S f φ ψ) (hS : IsFlowAtlas F S)
    (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x)) {x y : M} (hy : y ∈ (ψ x).source)
    {c : Plane → ℝ} (hc : ContDiffAt ℝ ∞ c (ψ x y).1)
    (he : ∀ᶠ z in 𝓝 y, (ψ x z).2 = c (ψ x z).1 + (ψ y z).2) :
    Manifold.formInChartB (𝓡 3) x (heightForm (M := M)) (spaceChart (ψ x) y) =
      ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space3) (F := ℝ) (0 : Fin 1)
        (transversePart - fderiv ℝ c (ψ x y).1 ∘L planePart) := by
  obtain ⟨τ, hτ, -, hτe⟩ := h.exists_eq hS (h.mem y) hy (h.source_subset y (h.mem_source y))
  have hfst : ∀ z, (φ y z).1 = (ψ y z).1 := fun z => by rw [h.apply_eq]
  have h1 := tangentCoordChange_eq hψ hy (x' := y) hτ hc.neg (by
    filter_upwards [hτe, he] with z h1 h2
    exact Prod.ext ((hfst z).symm.trans h1) (by rw [h2]; simp))
  have h2 : (extChartAt (𝓡 3) x).symm (spaceChart (ψ x) y) = y := by
    rw [extChartAt_eq hψ]
    exact (spaceChart (ψ x)).left_inv hy
  have h3 := transversePart_comp_shearDeriv (fderiv ℝ τ (ψ x y).1)
    (fderiv ℝ (fun q => -c q) (ψ x y).1)
  rw [← h1, fderiv_fun_neg, ContinuousLinearMap.neg_comp, ← sub_eq_add_neg] at h3
  rw [← h3, Manifold.formInChartB, h2]
  rfl

/-- The form of the heights is Lipschitz. -/
theorem IsHeightAtlas.isLipschitzAt (h : IsHeightAtlas S f φ ψ) (hS : IsFlowAtlas F S)
    (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x)) (x : M) :
    IsLipschitzAt (heightForm (M := M)) x := by
  obtain ⟨c, K, hc, hK⟩ := h.exists_eq_add x
  have hx : x ∈ (spaceChart (ψ x)).source := h.mem_source x
  refine ⟨(|K| * ‖(spaceEquiv.symm : Space3 →L[ℝ] Plane × ℝ)‖ * ‖planePart‖).toNNReal,
    (spaceChart (ψ x)).target, ?_, ?_⟩
  · rw [extChartAt_eq hψ]
    exact (spaceChart (ψ x)).open_target.mem_nhds ((spaceChart (ψ x)).map_source hx)
  · refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
    obtain ⟨y, hy, rfl⟩ := (spaceChart (ψ x)).image_source_eq_target ▸ hz
    obtain ⟨y', hy', rfl⟩ := (spaceChart (ψ x)).image_source_eq_target ▸ hz'
    rw [h.formInChart_eq hS hψ hy (hc y hy).1 (hc y hy).2,
      h.formInChart_eq hS hψ hy' (hc y' hy').1 (hc y' hy').2, LinearIsometryEquiv.dist_map,
      Real.coe_toNNReal _ (by positivity), dist_eq_norm, sub_sub_sub_cancel_left,
      ← ContinuousLinearMap.sub_comp, dist_comm, dist_eq_norm]
    have h1 : ‖ψ x y' - ψ x y‖ ≤ ‖(spaceEquiv.symm : Space3 →L[ℝ] Plane × ℝ)‖ *
        ‖spaceChart (ψ x) y' - spaceChart (ψ x) y‖ := by
      have h2 : ∀ y, ψ x y = spaceEquiv.symm (spaceChart (ψ x) y) := fun y =>
        (spaceEquiv.symm_apply_apply _).symm
      rw [h2, h2, ← map_sub]
      exact (spaceEquiv.symm : Space3 →L[ℝ] Plane × ℝ).le_opNorm _
    calc _ ≤ ‖fderiv ℝ (c y') (ψ x y').1 - fderiv ℝ (c y) (ψ x y).1‖ * ‖planePart‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ |K| * (‖(spaceEquiv.symm : Space3 →L[ℝ] Plane × ℝ)‖ *
          ‖spaceChart (ψ x) y' - spaceChart (ψ x) y‖) * ‖planePart‖ := by
          gcongr
          exact (hK y' hy' y hy).trans (mul_le_mul (le_abs_self K) h1 (norm_nonneg _)
            (abs_nonneg K))
      _ = _ := by ring

/-- The curves along the transverse direction rise. -/
theorem IsHeightAtlas.exists_strictMonoOn (h : IsHeightAtlas S f φ ψ) (hS : IsFlowAtlas F S)
    (hf : IsHeight S f) (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x))
    {φ' : OpenPartialHomeomorph M (Plane × Line)} (hφ' : φ' ∈ S) {c : ℝ → M} {t : ℝ}
    (hc : IsMIntegralCurveAt c (fun x => (show TangentSpace (𝓡 3) x from transverse)) t)
    (ht : c t ∈ φ'.source) :
    ∃ δ > 0, StrictMonoOn (fun s => (φ' (c s)).2 0) (Ioo (t - δ) (t + δ)) := by
  obtain ⟨U, hU, hlt⟩ := hf.lt φ' hφ' _ ht
  obtain ⟨τ, hτ, he⟩ := h.exists_eventuallyEq hS hφ' ht
  have hct := hc.continuousAt
  have hev : ∀ᶠ s in 𝓝 t, HasDerivAt (fun s => ψ (c t) (c s)) (0, 1) s := by
    filter_upwards [hc.eventually_hasDerivAt,
      hct.eventually_mem ((ψ (c t)).open_source.mem_nhds (h.mem_source _))] with s h1 h2
    have h3 := (h.isShearAtlas hS).tangentCoordChange_transverse hψ (h.mem_source (c s)) h2
    rw [extChartAt_eq hψ] at h1
    have h4 := spaceEquiv.symm.hasFDerivAt.comp_hasDerivAt s (h3 ▸ h1)
    have h5 : (spaceEquiv.symm : Space3 →L[ℝ] Plane × ℝ) transverse = (0, 1) :=
      spaceEquiv.symm_apply_apply _
    rw [h5] at h4
    exact h4.congr_of_eventuallyEq
      (.of_forall fun s => (spaceEquiv.symm_apply_apply (ψ (c t) (c s))).symm)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and ((hct.eventually_mem hU).and
    ((hct.eventually he).and (hct.eventually_mem (φ'.open_source.mem_nhds ht)))))
  rw [Real.ball_eq_Ioo] at hb
  have hd : ∀ s ∈ Ioo (t - δ) (t + δ),
      HasDerivAt (fun s => ψ (c t) (c s) - (0, s)) ((0, 1) - (0, 1)) s := fun s hs =>
    (hb s hs).1.sub ((hasDerivAt_const s (0 : Plane)).prodMk (hasDerivAt_id s))
  refine ⟨δ, hδ, fun s hs s' hs' hlt' => ?_⟩
  have h1 : ψ (c t) (c s') - (0, s') = ψ (c t) (c s) - (0, s) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv.trans (sub_self _)) hs' hs
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
  obtain ⟨-, hsU, hse, hss⟩ := hb s hs
  obtain ⟨-, hsU', hse', hss'⟩ := hb s' hs'
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at h2 h3
  have h4 : (φ' (c s')).1 = (φ' (c s)).1 := (hse'.trans (congrArg τ h2)).trans hse.symm
  have h5 : f (c t) (c s) < f (c t) (c s') := by
    have h6 : ∀ y, (ψ (c t) y).2 = f (c t) y := fun y => by rw [h.apply_eq]
    rw [h6, h6] at h3
    linarith
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with hn | hn
  · exact h5.ne' (congrArg _ (φ'.injOn hss' hss (Prod.ext h4 (lineEquiv.injective hn))))
  · exact (hlt _ hsU' _ hsU h4 hn).not_gt h5

/-- In the charts of leaf coordinates and heights the foliation is Lipschitz. -/
theorem IsHeightAtlas.isLipschitzFoliation (h : IsHeightAtlas S f φ ψ) (hS : IsFlowAtlas F S)
    (hf : IsHeight S f) (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x)) :
    IsLipschitzFoliation S (fun x => (show TangentSpace (𝓡 3) x from transverse)) heightForm where
  isLipschitzAt := h.isLipschitzAt hS hψ
  contMDiff := (h.isShearAtlas hS).contMDiff_transverse hψ
  apply_eq_one x := by
    change (spaceEquiv.symm (spaceEquiv (0, 1))).2 = 1
    rw [spaceEquiv.symm_apply_apply]
  contMDiffOn_fst φ' hφ' x hx := by
    obtain ⟨τ, hτ, he⟩ := h.exists_eventuallyEq hS hφ' hx
    exact (contMDiffAt_of_eventuallyEq hψ (h.mem_source x) (hτ.comp (ψ x x) contDiffAt_fst)
      he).contMDiffWithinAt
  mfderiv_fst φ' hφ' x hx := by
    obtain ⟨τ, hτ, he⟩ := h.exists_eventuallyEq hS hφ' hx
    rw [(hasMFDerivAt_of_eventuallyEq hψ (h.mem_source x)
      ((hτ.differentiableAt (by simp)).hasFDerivAt.comp (ψ x x) hasFDerivAt_fst) he).mfderiv]
    change fderiv ℝ τ _ (spaceEquiv.symm (spaceEquiv (0, 1))).1 = 0
    rw [spaceEquiv.symm_apply_apply, map_zero]
  strictMonoOn_snd φ' hφ' c t hc ht := h.exists_strictMonoOn hS hf hψ hφ' hc ht
  contMDiffAt_plaque φ' hφ' p hp := by
    obtain ⟨τ, hτ, he⟩ := h.exists_plaque_eq hS hf hφ' hp
    exact contMDiffAt_into hψ (continuousAt_plaque hp) (hτ.prodMk contDiffAt_const) he
  apply_plaque φ' hφ' p hp v := by
    obtain ⟨τ, hτ, he⟩ := h.exists_plaque_eq hS hf hφ' hp
    rw [(hasMFDerivAt_into hψ (continuousAt_plaque hp)
      ((hτ.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const 0 p.1)) he).mfderiv]
    change (spaceEquiv.symm (spaceEquiv (fderiv ℝ τ p.1 v, 0))).2 = 0
    rw [spaceEquiv.symm_apply_apply]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Where the heights above the leaves differ by constants, the form is a differential. -/
theorem IsHeightAtlas.eventually_eq_mfderiv (h : IsHeightAtlas S f φ ψ)
    (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x)) {p : M}
    (hp : ∀ᶠ y in 𝓝 p, ∀ᶠ x in 𝓝 y, f p x = f p y + f y x) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f p) p ∧ ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace (𝓡 3) x,
      heightForm x (fun _ => v) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (f p) x v := by
  have h1 : ∀ x y, f x y = (ψ x y).2 := fun x y => by rw [h.apply_eq]
  refine ⟨contMDiffAt_of_eventuallyEq hψ (h.mem_source p) contDiffAt_snd (.of_forall (h1 p)), ?_⟩
  filter_upwards [hp] with x hx v
  rw [(hasMFDerivAt_of_eventuallyEq hψ (h.mem_source x) (hasFDerivAt_snd.const_add (f p x))
    (hx.mono fun z hz => hz.trans (by rw [h1 x]; rfl))).mfderiv]
  rfl

omit [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] in
/-- Heights along the lines of a flow atlas give a smooth structure in which the foliation is the
kernel of a Lipschitz form.  Where the heights above the leaves differ by constants, this form is
the differential of a smooth function. -/
theorem IsHeight.exists_isLipschitzFoliation (hf : IsHeight S f) (hS : IsFlowAtlas F S) :
    ∃ (_ : ChartedSpace Space3 M) (_ : IsManifold (𝓡 3) ∞ M) (_ : Manifold.Orientation (𝓡 3) M)
      (Z : (x : M) → TangentSpace (𝓡 3) x)
      (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ), IsLipschitzFoliation S Z α ∧
      ∀ p, (∀ᶠ y in 𝓝 p, ∀ᶠ x in 𝓝 y, f p x = f p y + f y x) →
        ∃ g : M → ℝ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ g p ∧
        ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace (𝓡 3) x,
          α x (fun _ => v) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v := by
  obtain ⟨φ, ψ, h⟩ := hf.exists_isHeightAtlas hS
  obtain ⟨_, _, hψ⟩ := (h.isShearAtlas hS).exists_chartedSpace
  exact ⟨_, ‹_›, (h.isShearAtlas hS).orientation hψ, _, _, h.isLipschitzFoliation hS hf hψ,
    fun p hp => ⟨f p, h.eventually_eq_mfderiv hψ hp⟩⟩

end FurtherProofs.TautFoliation
