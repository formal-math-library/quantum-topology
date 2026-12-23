import Canon.Lemmas.FurtherTheory.Faithful.Operator.Germ
import Canon.Lemmas.Disproofs.HitchinConnection.Slice

/-!
# Charts of a circle bundle over charts of its base

Over a chart `c` of the base, with values in any normed space `V`, the total space of a submersion
`π : P → M` has near every point a chart whose second component is `c ∘ π`.

## Main results

* `FurtherTheory.Faithful.exists_isChartOver`
-/

open Filter Module Set QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherTheory.Faithful

/-- The chart `e` of the total space of `π` lies over the chart `c` of the base: its second
component is `π` read in `c`, and both charts are smooth in both directions. -/
structure IsChartOver {F V W H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {P M : Type*}
    [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace M] [ChartedSpace E M] (π : P → M)
    (e : OpenPartialHomeomorph P (W × V)) (c : OpenPartialHomeomorph M V) : Prop where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, W × V) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, W × V) I ∞ e.symm e.target
  contMDiffOn_base : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ c c.source
  contMDiffOn_base_symm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ c.symm c.target
  mem_source : ∀ q ∈ e.source, π q ∈ c.source
  snd_eq : ∀ q ∈ e.source, (e q).2 = c (π q)

section Exists

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Over every chart of the base a submersion has a chart near every point. -/
theorem exists_isChartOver {π : P → M} (hπ : ContMDiff I 𝓘(ℝ, E) ∞ π) {p : P}
    (hp : Function.Surjective (mfderiv I 𝓘(ℝ, E) π p)) {c : OpenPartialHomeomorph M V}
    (hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ c.symm c.target) (hpc : π p ∈ c.source) :
    ∃ e : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin (finrank ℝ F - finrank ℝ V)) × V),
      p ∈ e.source ∧ IsChartOver I E π e c := by
  obtain ⟨ζ, hζs, hζe⟩ := exists_contMDiff_eventuallyEq_of_eventually (f := c) (x := π p)
    (by filter_upwards [c.open_source.mem_nhds hpc] with m hm
        exact hc.contMDiffAt (c.open_source.mem_nhds hm))
  have hd : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, V) :=
    ⟨hc.mdifferentiableOn (by simp), hci.mdifferentiableOn (by simp)⟩
  have h1 : Function.Surjective (mfderiv I 𝓘(ℝ, V) (ζ ∘ π) p) := by
    rw [mfderiv_comp p (hζs.mdifferentiableAt (by simp)) (hπ.mdifferentiableAt (by simp)),
      hζe.mfderiv_eq]
    exact (hd.mfderiv hpc).surjective.comp hp
  obtain ⟨A, e, hpe, -, hes, hev, he, hei⟩ := Manifold.exists_submersionChart (hζs.comp hπ) h1
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hζe.and (c.open_source.mem_nhds hpc))
  have hUP : IsOpen (π ⁻¹' U) := hUo.preimage hπ.continuous
  refine ⟨e.restrOpen _ hUP, ⟨hpe, hpU⟩, he.mono fun q hq => hq.1, hei.mono fun q hq => hq.1, hc,
    hci, fun q hq => (hU _ hq.2).2, fun q hq => ?_⟩
  show (e q).2 = c (π q)
  rw [hev q hq.1]
  exact (hU _ hq.2).1

end Exists

section Covariant

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]

/-- The value of a one-form at a point, as a linear form on the model space. -/
def rawForm (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (q : P) : F →L[ℝ] ℝ :=
  θ q

/-- The covariant derivative of a section, as a linear map. -/
def covDerivL (I : ModelWithCorners ℝ F H) (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (k : ℕ)
    (f : P → ℂ) (q : P) : F →L[ℝ] ℂ :=
  rawDeriv I 𝓘(ℝ, ℂ) f q + (k * Complex.I * f q) • Complex.ofRealCLM.comp (rawForm θ q)

/-- The covariant derivative of a section is a linear map. -/
theorem covDerivL_apply (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (k : ℕ) (f : P → ℂ) (q : P)
    (v : F) : covDerivL I θ k f q v = covDeriv I θ k f q v := by
  have h : covDerivL I θ k f q v = (id (mfderiv I 𝓘(ℝ, ℂ) f q v) : ℂ) +
      k * Complex.I * f q * (θ q v : ℂ) := rfl
  rw [h, covDeriv]
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- The covariant derivative of a section along a vector of the base. -/
def baseCov (I : ModelWithCorners ℝ F H) (π : P → M) (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (k : ℕ)
    (f : P → ℂ) (q : P) (v : E) : ℂ :=
  covDeriv I θ k f q (Function.invFun (rawDeriv I 𝓘(ℝ, E) π q) v)

/-- For a function with the covariant derivative zero along the fibres the covariant derivative is
that along the projection of the vector. -/
theorem baseCov_rawDeriv {π : P → M} {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ} {k : ℕ} {f : P → ℂ}
    {q : P} (hf : ∀ v, rawDeriv I 𝓘(ℝ, E) π q v = 0 → covDeriv I θ k f q v = 0) (v : F) :
    baseCov I π θ k f q (rawDeriv I 𝓘(ℝ, E) π q v) = covDeriv I θ k f q v := by
  have h0 : rawDeriv I 𝓘(ℝ, E) π q (Function.invFun (rawDeriv I 𝓘(ℝ, E) π q)
    (rawDeriv I 𝓘(ℝ, E) π q v)) = rawDeriv I 𝓘(ℝ, E) π q v := Function.invFun_eq ⟨v, rfl⟩
  have h := hf (Function.invFun (rawDeriv I 𝓘(ℝ, E) π q) (rawDeriv I 𝓘(ℝ, E) π q v) - v)
    (by rw [map_sub, h0, sub_self])
  rw [← covDerivL_apply, map_sub, sub_eq_zero, covDerivL_apply, covDerivL_apply] at h
  exact h

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {π : P → M} {e : OpenPartialHomeomorph P (W × V)}
  {c : OpenPartialHomeomorph M V}

namespace IsChartOver

variable (h : IsChartOver I E π e c) {y : W × V} (hy : y ∈ e.target)
include h hy

/-- The second component of a point of the target lies in that of the chart of the base. -/
theorem snd_mem_target : y.2 ∈ c.target := by
  have h1 := h.snd_eq _ (e.map_target hy)
  rw [e.right_inv hy] at h1
  exact h1 ▸ c.map_source (h.mem_source _ (e.map_target hy))

/-- In the charts the projection is the second component. -/
theorem proj_symm : π (e.symm y) = c.symm y.2 := by
  have h1 := h.snd_eq _ (e.map_target hy)
  rw [e.right_inv hy] at h1
  rw [h1, c.left_inv (h.mem_source _ (e.map_target hy))]

/-- In the charts the differential of the projection is the second component. -/
theorem rawDeriv_proj (hπ : ContMDiff I 𝓘(ℝ, E) ∞ π) (v : W × V) :
    rawDeriv I 𝓘(ℝ, E) π (e.symm y) (rawDeriv 𝓘(ℝ, W × V) I e.symm y v) =
      rawDeriv 𝓘(ℝ, V) 𝓘(ℝ, E) c.symm y.2 v.2 := by
  have h1 : π ∘ e.symm =ᶠ[𝓝 y] c.symm ∘ Prod.snd := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact h.proj_symm hz
  have h2 := ((hπ.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    ((h.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt
      (by simp)).hasMFDerivAt)
  have h3 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) c.symm y.2 :=
    (h.contMDiffOn_base_symm.contMDiffAt
      (c.open_target.mem_nhds (h.snd_mem_target hy))).mdifferentiableAt (by simp)
  have h4 := h3.hasMFDerivAt.comp (I := 𝓘(ℝ, W × V)) y
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).hasMFDerivAt
  have h5 := h2.mfderiv.symm.trans (h1.mfderiv_eq.trans h4.mfderiv)
  exact congrArg (fun L : W × V →L[ℝ] E => L v) h5

/-- The covariant derivative along a vector of the base, read in the charts. -/
theorem baseCov_symm (hπ : ContMDiff I 𝓘(ℝ, E) ∞ π) {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ} {k : ℕ}
    {f : P → ℂ} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f (e.symm y))
    (hv : ∀ v, rawDeriv I 𝓘(ℝ, E) π (e.symm y) v = 0 → covDeriv I θ k f (e.symm y) v = 0) (v : V) :
    baseCov I π θ k f (e.symm y) (rawDeriv 𝓘(ℝ, V) 𝓘(ℝ, E) c.symm y.2 v) =
      frameCov (pullForm θ e.symm) k (f ∘ e.symm) y (0, v) := by
  rw [← covDeriv_mfderiv θ ((h.contMDiffOn_symm.contMDiffAt
    (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)) hf k (0, v)]
  have h1 := h.rawDeriv_proj hy hπ (0, v)
  rw [← h1]
  exact baseCov_rawDeriv hv _

end IsChartOver

end Covariant

section Charts

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {c : OpenPartialHomeomorph M V} (hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ c c.source)
  (hci : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ c.symm c.target)

include hc in
/-- The differential of a function, read in a chart. -/
theorem rawDeriv_eq_fderiv_chart {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : M → G}
    {x : M} (hx : x ∈ c.source) (hf : DifferentiableAt ℝ (fun y => f (c.symm y)) (c x)) (v : E) :
    rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, G) f x v =
      fderiv ℝ (fun y => f (c.symm y)) (c x) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, V) c x v) := by
  have h1 : (fun y => f (c.symm y)) ∘ c =ᶠ[𝓝 x] f := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    rw [Function.comp_apply, c.left_inv hy]
  have h2 := hf.hasFDerivAt.hasMFDerivAt.comp x
    ((hc.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun L : E →L[ℝ] G => L v) (h1.mfderiv_eq.symm.trans h2.mfderiv)

include hc hci

/-- The differentials of a chart and of its inverse are inverse to one another. -/
theorem rawDeriv_chart_symm {x : V} (hx : x ∈ c.target) (v : V) :
    rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, V) c (c.symm x) (rawDeriv 𝓘(ℝ, V) 𝓘(ℝ, E) c.symm x v) = v := by
  have hd : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, V) :=
    ⟨hc.mdifferentiableOn (by simp), hci.mdifferentiableOn (by simp)⟩
  exact congrArg (fun L : V →L[ℝ] V => L v) (hd.comp_symm_deriv hx)

/-- The differentials of the inverse of a chart and of the chart are inverse to one another. -/
theorem rawDeriv_symm_chart {m : M} (hm : m ∈ c.source) (v : E) :
    rawDeriv 𝓘(ℝ, V) 𝓘(ℝ, E) c.symm (c m) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, V) c m v) = v := by
  have hd : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, V) :=
    ⟨hc.mdifferentiableOn (by simp), hci.mdifferentiableOn (by simp)⟩
  exact congrArg (fun L : E →L[ℝ] E => L v) (hd.symm_comp_deriv hm)

end Charts

section CovariantChart

variable {F E V W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {P M : Type*} [TopologicalSpace P] [ChartedSpace F P] [TopologicalSpace M]
  [ChartedSpace E M] {π : P → M} {e : OpenPartialHomeomorph P (W × V)}
  {c : OpenPartialHomeomorph M V}

/-- The covariant derivative of a function without derivative along the fibres, read in charts. -/
theorem IsChartOver.covDeriv_eq (h : IsChartOver 𝓘(ℝ, F) E π e c)
    (hπ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ π)
    {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ} {k : ℕ} {f : P → ℂ} {q : P} (hq : q ∈ e.source)
    (hf : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) f q)
    (hv : ∀ v, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π q v = 0 → covDeriv 𝓘(ℝ, F) θ k f q v = 0) (w : F) :
    covDeriv 𝓘(ℝ, F) θ k f q w = frameCov (pullForm θ e.symm) k (f ∘ e.symm) (e q)
      (0, rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, V) c (π q) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π q w)) := by
  have h1 := e.left_inv hq
  rw [← h.baseCov_symm (e.map_source hq) hπ (by rwa [h1]) (by rwa [h1]), h1, h.snd_eq q hq,
    rawDeriv_symm_chart h.contMDiffOn_base h.contMDiffOn_base_symm (h.mem_source q hq),
    baseCov_rawDeriv hv]

end CovariantChart

end FurtherTheory.Faithful
