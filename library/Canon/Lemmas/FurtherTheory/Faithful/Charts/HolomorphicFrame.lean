import Canon.Lemmas.FurtherTheory.Faithful.Charts.Potential
import Canon.Lemmas.Supplements.PrequantumIntegrality.CircleConnection
import Canon.Lemmas.Disproofs.HitchinConnection.Variation

/-!
# Holomorphic frames of the line bundle of a circle bundle

A circle bundle `P` over `M` with a connection is the unit circle bundle of a Hermitian line bundle.
When complex structures on `M` leave its curvature invariant and have holomorphic coordinates near
a point, the line bundle has near every point above it a holomorphic frame: a function on `P` of
weight one whose covariant derivative is complex linear.  The complex structures may depend on a
parameter; the frame is then smooth in the point and the parameter together.

## Main definition

* `FurtherTheory.Faithful.rotation`: the rotations of the bundle over the irreducible locus.

## Main results

* `FurtherTheory.Faithful.IsCircleConnection.exists_frame`: the frames, with a parameter.
* `FurtherTheory.Faithful.hasHolomorphicFrameAt`: the frames of the line bundle over the moduli
  space of irreducible representations.
-/

open Set Filter Module QuantumRep.SUn Disproofs
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

section Inverse

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {P : Type*} [TopologicalSpace P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P]

/-- A smooth parametrisation of a manifold with bijective differential at a point has a smooth
inverse near it. -/
theorem exists_smoothInverse_mfderiv {f : V → P} {y₀ : V}
    (hf : ∀ᶠ y in 𝓝 y₀, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ f y)
    (h : Function.Bijective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) f y₀)) :
    ∃ G : P → V, G (f y₀) = y₀ ∧ (∀ᶠ y in 𝓝 y₀, G (f y) = y) ∧
      ∀ᶠ p in 𝓝 (f y₀), f (G p) = p ∧ ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ G p := by
  set φ := chartAt F (f y₀)
  have hφ : φ.MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) :=
    ⟨(contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp),
      (contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp)⟩
  have hsrc : f y₀ ∈ φ.source := mem_chart_source F (f y₀)
  have hfs : ∀ᶠ y in 𝓝 y₀, f y ∈ φ.source :=
    hf.self_of_nhds.continuousAt.eventually (φ.open_source.mem_nhds hsrc)
  have h1 : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ (fun y => φ (f y)) y := by
    filter_upwards [hf, hfs] with y hy hys
    exact ((contMDiffOn_chart.contMDiffAt (φ.open_source.mem_nhds hys)).comp y hy).contDiffAt
  have h2 : Function.Bijective (fderiv ℝ (fun y => φ (f y)) y₀) := by
    have h3 := ((hφ.mdifferentiableAt hsrc).hasMFDerivAt.comp y₀
      (hf.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h4 : ∀ v, fderiv ℝ (fun y => φ (f y)) y₀ v =
        hφ.mfderiv hsrc (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) f y₀ v) := fun v =>
      (congrArg (fun L : V →L[ℝ] F => L v) (mfderiv_eq_fderiv.symm.trans h3))
    rw [funext h4]
    exact (hφ.mfderiv hsrc).bijective.comp h
  obtain ⟨g, hg0, hgl, hgr⟩ := exists_smoothInverse h1 h2
  have hφc : Tendsto φ (𝓝 (f y₀)) (𝓝 (φ (f y₀))) := (φ.continuousAt hsrc).tendsto
  have hgc : Tendsto g (𝓝 (φ (f y₀))) (𝓝 y₀) := by
    simpa only [hg0] using hgr.self_of_nhds.2.continuousAt.tendsto
  refine ⟨fun p => g (φ p), hg0, hgl, ?_⟩
  filter_upwards [hφc.eventually hgr, (hgc.comp hφc).eventually hfs, φ.open_source.mem_nhds hsrc]
    with p hp hp' hps
  exact ⟨φ.injOn hp' hps hp.1, hp.2.contMDiffAt.comp p
    (contMDiffOn_chart.contMDiffAt (φ.open_source.mem_nhds hps))⟩

end Inverse

section Potential

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {P M : Type*} [TopologicalSpace P] [ChartedSpace F P]
  [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace M] [ChartedSpace E M]
  {r : ℝ → P → P} {π : P → M} {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The differential of a function on `M` with a parameter, read in a chart. -/
theorem fderiv_comp_chart {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : OpenPartialHomeomorph M E} (hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target)
    {ζ : T → M → G} {x : T × E} (hx : x.2 ∈ c.target)
    (hζ : ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E)) 𝓘(ℝ, G) ∞ (fun y : T × M => ζ y.1 y.2)
      (x.1, c.symm x.2)) :
    ContDiffAt ℝ ∞ (fun y : T × E => ζ y.1 (c.symm y.2)) x ∧ ∀ v,
      fderiv ℝ (fun y : T × E => ζ y.1 (c.symm y.2)) x (0, v) =
        rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, G) (ζ x.1) (c.symm x.2) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm x.2 v) := by
  have hcx := hc.contMDiffAt (c.open_target.mem_nhds hx)
  have h1 : ContMDiffAt 𝓘(ℝ, T × E) (𝓘(ℝ, T).prod 𝓘(ℝ, E)) ∞
      (fun y : T × E => (y.1, c.symm y.2)) x :=
    contDiffAt_fst.contMDiffAt.prodMk (hcx.comp x contDiffAt_snd.contMDiffAt)
  have h2 : ContDiffAt ℝ ∞ (fun y : T × E => ζ y.1 (c.symm y.2)) x :=
    (ContMDiffAt.comp (g := fun y : T × M => ζ y.1 y.2) x hζ h1).contDiffAt
  refine ⟨h2, fun v => ?_⟩
  rw [← fderiv_comp_prodMk (h2.differentiableAt (by simp))]
  have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) (ζ x.1) (c.symm x.2) :=
    (ContMDiffAt.comp (g := fun y : T × M => ζ y.1 y.2) (c.symm x.2) hζ
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have h4 := (h3.hasMFDerivAt.comp x.2 (hcx.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  exact congrArg (fun L : E →L[ℝ] G => L v) (mfderiv_eq_fderiv.symm.trans h4)

variable [CompleteSpace T] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [T2Space P]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : OpenPartialHomeomorph P (W × E)} {c : OpenPartialHomeomorph M E}

/-- On a slice of an adapted chart the connection form has a potential. -/
theorem exists_potential_slice (h : IsAdaptedChart 𝓘(ℝ, F) π e c)
    (hπ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ π)
    (hθ : ∀ X : Π p : P, TangentSpace 𝓘(ℝ, F) p,
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle 𝓘(ℝ, F) P)) →
        ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ fun p => θ p (X p))
    {Ω : M → E →L[ℝ] E →L[ℝ] ℝ} (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
      Ω (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
    {N : ℕ} {J : T → M → E → E} {ζ : T → M → Fin N → ℂ} {s₀ : W} {x₀ : T × E}
    (hx₀ : (s₀, x₀.2) ∈ e.target)
    (hζ : ∀ᶠ x in 𝓝 (x₀.1, c.symm x₀.2), ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin N → ℂ) ∞
      (fun x : T × M => ζ x.1 x.2) x)
    (hbij : Function.Bijective
      (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℂ) (ζ x₀.1) (c.symm x₀.2)))
    (hJ : ∀ᶠ x in 𝓝 (x₀.1, c.symm x₀.2), ∀ v,
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℂ) (ζ x.1) x.2 (J x.1 x.2 v) =
        Complex.I • rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℂ) (ζ x.1) x.2 v)
    (hJΩ : ∀ᶠ x in 𝓝 (x₀.1, c.symm x₀.2), ∀ v w,
      Ω x.2 (J x.1 x.2 v) (J x.1 x.2 w) = Ω x.2 v w) :
    ∃ ψ : T × E → ℂ, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ ψ x ∧ ∀ v,
      fderiv ℝ ψ x (0, chartEnd c (J x.1) x.2 v) -
          Complex.I * sliceForm θ e s₀ x.2 (chartEnd c (J x.1) x.2 v) =
        Complex.I * (fderiv ℝ ψ x (0, v) - Complex.I * sliceForm θ e s₀ x.2 v) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hc := h.contMDiffOn_base
  have hci := h.contMDiffOn_base_symm
  have hxc : x₀.2 ∈ c.target := h.snd_mem_target hx₀
  have hct : ∀ᶠ x : T × E in 𝓝 x₀, x.2 ∈ c.target :=
    continuous_snd.continuousAt.eventually (c.open_target.mem_nhds hxc)
  have het : ∀ᶠ x : T × E in 𝓝 x₀, (s₀, x.2) ∈ e.target :=
    (continuous_const.prodMk continuous_snd).continuousAt.eventually (e.open_target.mem_nhds hx₀)
  have hcc : Tendsto (fun x : T × E => (x.1, c.symm x.2)) (𝓝 x₀) (𝓝 (x₀.1, c.symm x₀.2)) :=
    (continuousAt_fst.prodMk ((c.continuousAt_symm hxc).comp continuousAt_snd)).tendsto
  have hA : ∀ x : T × E, (s₀, x.2) ∈ e.target →
      ContDiffAt ℝ ∞ (fun x : T × E => sliceForm θ e s₀ x.2) x ∧ ∀ v w,
        fderiv ℝ (fun x : T × E => sliceForm θ e s₀ x.2) x (0, v) w =
          fderiv ℝ (sliceForm θ e s₀) x.2 v w := fun x hx => by
    have h1 := h.contDiffAt_sliceForm hx hθ
    have h2 := (h1.differentiableAt (by simp)).hasFDerivAt.comp x hasFDerivAt_snd
    refine ⟨h1.comp x contDiffAt_snd, fun v w => ?_⟩
    exact congrArg (fun L : T × E →L[ℝ] E →L[ℝ] ℝ => L (0, v) w) h2.fderiv
  refine exists_potential (A := fun x => sliceForm θ e s₀ x.2)
    (ζ := fun x => ζ x.1 (c.symm x.2)) (J := fun x => chartEnd c (J x.1) x.2)
    (het.mono fun x hx => (hA x hx).1) ?_ ?_ ?_ ?_
  · filter_upwards [hcc.eventually hζ, hct] with x hx hx'
    exact (fderiv_comp_chart hci hx' hx).1
  · obtain ⟨D, hD⟩ := exists_equiv_eq_rawDeriv hc hci hxc
    rw [funext (fderiv_comp_chart hci hxc hζ.self_of_nhds).2, ← hD]
    exact hbij.comp D.bijective
  · filter_upwards [hcc.eventually hζ, hct, hcc.eventually hJ] with x hx hx' hxJ v
    rw [(fderiv_comp_chart hci hx' hx).2, (fderiv_comp_chart hci hx' hx).2,
      rawDeriv_chartEnd hc hci hx', hxJ]
  · filter_upwards [het, hct, hcc.eventually hJΩ] with x hx hx' hxJ v w
    simp only [(hA x hx).2]
    rw [h.fderiv_sliceForm_sub hx hθ hπ hΩ, h.fderiv_sliceForm_sub hx hθ hπ hΩ,
      rawDeriv_chartEnd hc hci hx', rawDeriv_chartEnd hc hci hx', hxJ]

end Potential

section Frame

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {P M : Type*} [TopologicalSpace P] [ChartedSpace F P]
  [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace M] [ChartedSpace E M]

variable {r : ℝ → P → P} {π : P → M} {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}

/-- The connection form on the rotations of a local section. -/
theorem IsCircleConnection.pullForm_rotation (h : IsCircleConnection (E := E) r π θ) {s : E → P}
    {y : ℝ × E} (hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) s y.2) (v : ℝ × E) :
    pullForm θ (fun y : ℝ × E => r y.1 (s y.2)) y v = v.1 + pullForm θ s y.2 v.2 := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) (fun y : ℝ × E => y.1) y (.fst ℝ ℝ E) :=
    hasFDerivAt_fst.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) (fun y : ℝ × E => y.2) y (.snd ℝ ℝ E) :=
    hasFDerivAt_snd.hasMFDerivAt
  have h3 := h1.prodMk (hs.hasMFDerivAt.comp y h2)
  have hR := h.contMDiff_rotation.mdifferentiableAt (by simp) (x := (y.1, s y.2))
  have h4 := (hR.hasMFDerivAt.comp y h3).mfderiv
  have h5 : pullForm θ (fun y : ℝ × E => r y.1 (s y.2)) y v = θ (r y.1 (s y.2))
      (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) (fun q : ℝ × P => r q.1 q.2) (y.1, s y.2)
        (v.1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) s y.2 v.2)) :=
    congrArg (fun L : ℝ × E →L[ℝ] F => θ (r y.1 (s y.2)) (L v)) h4
  rw [h5]
  refine (congrArg (θ (r y.1 (s y.2))) (mfderiv_prod_eq_add_apply hR)).trans ?_
  refine ((θ (r y.1 (s y.2))).map_add _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · have h6 := h.form_rotation y.1 (s y.2)
    refine Eq.trans (congrArg (θ (r y.1 (s y.2))) ?_) (Eq.trans
      ((θ (r y.1 (s y.2))).map_smul v.1 _) (Eq.trans (congrArg (v.1 • ·) h6) (mul_one v.1)))
    exact Eq.trans (congrArg _ (mul_one v.1).symm)
      ((mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun τ => r τ (s y.2)) y.1).map_smul v.1 (1 : ℝ))
  · exact h.form_invariant y.1 (s y.2) _

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : OpenPartialHomeomorph P (W × E)} {c : OpenPartialHomeomorph M E}

/-- A slice of an adapted chart and its rotations depend smoothly on the point and the angle. -/
theorem IsCircleConnection.contMDiffAt_slice (h : IsCircleConnection (E := E) r π θ)
    (hec : IsAdaptedChart 𝓘(ℝ, F) π e c) {s₀ : W} {y : ℝ × E} (hy : (s₀, y.2) ∈ e.target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun x => e.symm (s₀, x)) y.2 ∧
      ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) ∞ (fun y : ℝ × E => r y.1 (e.symm (s₀, y.2))) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun x => e.symm (s₀, x)) y.2 :=
    (hec.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hy)).comp y.2
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  exact ⟨h1, ContMDiffAt.comp (g := fun q : ℝ × P => r q.1 q.2) y h.contMDiff_rotation.contMDiffAt
    (contDiffAt_fst.contMDiffAt.prodMk (h1.comp y contDiffAt_snd.contMDiffAt))⟩

/-- On the rotations of a slice the projection is the inverse of the chart of the base. -/
theorem IsCircleConnection.proj_slice (h : IsCircleConnection (E := E) r π θ)
    (hec : IsAdaptedChart 𝓘(ℝ, F) π e c) {s₀ : W} {y : ℝ × E} (hy : (s₀, y.2) ∈ e.target) :
    π (r y.1 (e.symm (s₀, y.2))) = c.symm y.2 ∧ ∀ v,
      rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π (r y.1 (e.symm (s₀, y.2)))
        (rawDeriv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) (fun y : ℝ × E => r y.1 (e.symm (s₀, y.2))) y v) =
          rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y.2 v.2 := by
  have h1 : ∀ y : ℝ × E, (s₀, y.2) ∈ e.target → π (r y.1 (e.symm (s₀, y.2))) = c.symm y.2 :=
    fun y hy => ((h.proj_eq_iff _ _).2 ⟨y.1, rfl⟩).symm.trans (hec.proj_symm hy)
  refine ⟨h1 y hy, fun v => ?_⟩
  have h2 : π ∘ (fun y : ℝ × E => r y.1 (e.symm (s₀, y.2))) =ᶠ[𝓝 y] c.symm ∘ Prod.snd := by
    filter_upwards [(continuous_const.prodMk continuous_snd).continuousAt.eventually
      (e.open_target.mem_nhds hy)] with z hz using h1 z hz
  have h3 := (h.contMDiff_proj.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    ((h.contMDiffAt_slice hec hy).2.mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y.2 :=
    (hec.contMDiffOn_base_symm.contMDiffAt
      (c.open_target.mem_nhds (hec.snd_mem_target hy))).mdifferentiableAt (by simp)
  have h5 := h4.hasMFDerivAt.comp (I := 𝓘(ℝ, ℝ × E)) y
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).hasMFDerivAt
  exact congrArg (fun L : ℝ × E →L[ℝ] E => L v)
    (h3.mfderiv.symm.trans (h2.mfderiv_eq.trans h5.mfderiv))

/-- The rotations of a slice are a parametrisation of the total space with bijective
differential. -/
theorem IsCircleConnection.bijective_slice [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    (h : IsCircleConnection (E := E) r π θ) (hec : IsAdaptedChart 𝓘(ℝ, F) π e c)
    (hdim : finrank ℝ F = finrank ℝ E + 1) {s₀ : W} {y : ℝ × E} (hy : (s₀, y.2) ∈ e.target) :
    Function.Bijective
      (rawDeriv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) (fun y : ℝ × E => r y.1 (e.symm (s₀, y.2))) y) := by
  have hinj : Function.Injective
      (rawDeriv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) (fun y : ℝ × E => r y.1 (e.symm (s₀, y.2))) y) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨D, hD⟩ := exists_equiv_eq_rawDeriv hec.contMDiffOn_base hec.contMDiffOn_base_symm
      (hec.snd_mem_target hy)
    have h1 := (h.proj_slice hec hy).2 v
    rw [hv, map_zero, ← hD] at h1
    have h2 : v.2 = 0 := D.map_eq_zero_iff.1 h1.symm
    have h3 := h.pullForm_rotation ((h.contMDiffAt_slice hec hy).1.mdifferentiableAt (by simp)) v
    have h4 : pullForm θ (fun y : ℝ × E => r y.1 (e.symm (s₀, y.2))) y v = 0 :=
      (congrArg (θ (r y.1 (e.symm (s₀, y.2)))) hv).trans (map_zero _)
    rw [h4, h2, map_zero, add_zero] at h3
    exact Prod.ext h3.symm h2
  have hfin : finrank ℝ (ℝ × E) = finrank ℝ F := by
    rw [hdim, finrank_prod, finrank_self, add_comm]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (rawDeriv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F)
      (fun y : ℝ × E => r y.1 (e.symm (s₀, y.2))) y : ℝ × E →ₗ[ℝ] F))).1 hinj⟩

/-- **Holomorphic frames.**  Let `J` be complex structures on `M`, depending on a parameter, with
holomorphic coordinates `ζ` near a point, that leave the curvature form invariant.  Then the line
bundle of the circle bundle `P` has near every point above it a frame whose covariant derivative is
complex linear over `J`, and which is smooth in the point and in the parameter together. -/
theorem IsCircleConnection.exists_frame [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [T2Space P]
    [IsManifold 𝓘(ℝ, E) ∞ M] (h : IsCircleConnection (E := E) r π θ)
    (hdim : finrank ℝ F = finrank ℝ E + 1) {Ω : M → E →L[ℝ] E →L[ℝ] ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
      Ω (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] {t₀ : T} {p₀ : P} {N : ℕ}
    {J : T → M → E → E} {ζ : T → M → Fin N → ℂ}
    (hζ : ∀ᶠ x in 𝓝 (t₀, π p₀), ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin N → ℂ) ∞
      (fun x : T × M => ζ x.1 x.2) x)
    (hbij : Function.Bijective (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℂ) (ζ t₀) (π p₀)))
    (hJ : ∀ᶠ x in 𝓝 (t₀, π p₀), ∀ v,
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℂ) (ζ x.1) x.2 (J x.1 x.2 v) =
        Complex.I • rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℂ) (ζ x.1) x.2 v)
    (hJΩ : ∀ᶠ x in 𝓝 (t₀, π p₀), ∀ v w, Ω x.2 (J x.1 x.2 v) (J x.1 x.2 w) = Ω x.2 v w) :
    ∃ (V : Set T) (U : Set P) (f : T → P → ℂ), IsOpen V ∧ t₀ ∈ V ∧ IsOpen U ∧ p₀ ∈ U ∧
      ContMDiffOn (𝓘(ℝ, T).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℂ) ∞ (fun x : T × P => f x.1 x.2) (V ×ˢ U) ∧
      (∀ τ, ∀ q ∈ U, r τ q ∈ U ∧ ∀ t, f t (r τ q) * Complex.exp (τ * Complex.I) = f t q) ∧
      ∀ t ∈ V, ∀ q ∈ U, f t q ≠ 0 ∧
        IsComplexLinearOver (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π q) (J t (π q))
          (covDeriv 𝓘(ℝ, F) θ 1 (f t) q) := by
  obtain ⟨e, hpe, hec⟩ := exists_isAdaptedChart h.contMDiff_proj (h.surjective_proj p₀)
  set c := chartAt E (π p₀)
  set s₀ := (e p₀).1 with hs₀
  have hp₀ : (s₀, c (π p₀)) = e p₀ := Prod.ext rfl (hec.snd_eq p₀ hpe).symm
  have hx₀ : (s₀, c (π p₀)) ∈ e.target := hp₀ ▸ e.map_source hpe
  have hcs : c.symm (c (π p₀)) = π p₀ := c.left_inv (hec.mem_source p₀ hpe)
  obtain ⟨ψ, hψ⟩ := exists_potential_slice (x₀ := (t₀, c (π p₀))) hec h.contMDiff_proj
    h.contMDiff_form hΩ (J := J) (ζ := ζ) hx₀ (by rwa [hcs]) (by rwa [hcs]) (by rwa [hcs])
    (by rwa [hcs])
  -- the parameters and the points of the chart where everything is defined
  obtain ⟨V, O, hV, htV, hO, hxO, hVO⟩ : ∃ (V : Set T) (O : Set E), IsOpen V ∧ t₀ ∈ V ∧ IsOpen O ∧
      c (π p₀) ∈ O ∧ ∀ t ∈ V, ∀ x ∈ O, (s₀, x) ∈ e.target ∧ ContDiffAt ℝ ∞ ψ (t, x) ∧ ∀ v,
        fderiv ℝ ψ (t, x) (0, chartEnd c (J t) x v) -
            Complex.I * sliceForm θ e s₀ x (chartEnd c (J t) x v) =
          Complex.I * (fderiv ℝ ψ (t, x) (0, v) - Complex.I * sliceForm θ e s₀ x v) := by
    have het : ∀ᶠ x : T × E in 𝓝 (t₀, c (π p₀)), (s₀, x.2) ∈ e.target :=
      (continuous_const.prodMk continuous_snd).continuousAt.eventually (e.open_target.mem_nhds hx₀)
    obtain ⟨V, O, hV, htV, hO, hxO, hVO⟩ := mem_nhds_prod_iff'.1 (het.and hψ)
    exact ⟨V, O, hV, htV, hO, hxO, fun t ht x hx => hVO (mk_mem_prod ht hx)⟩
  have hOe : ∀ x ∈ O, (s₀, x) ∈ e.target := fun x hx => (hVO t₀ htV x hx).1
  have hπc : ∀ τ, ∀ x ∈ O, π (r τ (e.symm (s₀, x))) = c.symm x ∧ c (c.symm x) = x := fun τ x hx =>
    ⟨(h.proj_slice hec (y := (τ, x)) (hOe x hx)).1, c.right_inv (hec.snd_mem_target (hOe x hx))⟩
  -- the angle from the slice
  obtain ⟨a, ha⟩ : ∃ a : P → ℂ, ∀ τ : ℝ, ∀ x ∈ O,
      a (r τ (e.symm (s₀, x))) = Complex.exp (-(τ * Complex.I)) := by
    classical
    refine ⟨fun q => if hq : ∃ τ, r τ (e.symm (s₀, c (π q))) = q then
      Complex.exp (-(hq.choose * Complex.I)) else 0, fun τ x hx => ?_⟩
    have hq : ∃ τ', r τ' (e.symm (s₀, c (π (r τ (e.symm (s₀, x)))))) = r τ (e.symm (s₀, x)) :=
      ⟨τ, by rw [(hπc τ x hx).1, (hπc τ x hx).2]⟩
    have h1 := hq.choose_spec
    simp only [dif_pos hq]
    generalize hq.choose = τ' at h1 ⊢
    rw [(hπc τ x hx).1, (hπc τ x hx).2] at h1
    have h2 := congr_arg (fun z : Circle => (z : ℂ)) (h.exp_eq_of_rotation_eq _ _ _ h1)
    simp only [Circle.coe_exp] at h2
    rw [Complex.exp_neg, Complex.exp_neg, h2]
  set U : Set P := π ⁻¹' (c.source ∩ c ⁻¹' O) with hUdef
  have hUr : ∀ q ∈ U, ∃ y : ℝ × E, y.2 ∈ O ∧ r y.1 (e.symm (s₀, y.2)) = q := fun q hq => by
    obtain ⟨τ, hτ⟩ := (h.proj_eq_iff (e.symm (s₀, c (π q))) q).1
      ((hec.proj_symm (hOe _ hq.2)).trans (c.left_inv hq.1))
    exact ⟨(τ, c (π q)), hq.2, hτ⟩
  have hrU : ∀ y : ℝ × E, y.2 ∈ O → r y.1 (e.symm (s₀, y.2)) ∈ U := fun y hy => by
    have h1 := hπc y.1 y.2 hy
    refine ⟨?_, ?_⟩
    · rw [h1.1]
      exact c.map_target (hec.snd_mem_target (hOe _ hy))
    · rw [mem_preimage, h1.1, h1.2]
      exact hy
  set f : T → P → ℂ := fun t q => a q * Complex.exp (-ψ (t, c (π q))) with hfdef
  have hf : ∀ t, ∀ y : ℝ × E, y.2 ∈ O → f t (r y.1 (e.symm (s₀, y.2))) =
      Complex.exp (-(y.1 * Complex.I)) * Complex.exp (-ψ (t, y.2)) := fun t y hy => by
    simp only [hfdef]
    rw [ha _ _ hy, (hπc _ _ hy).1, (hπc y.1 _ hy).2]
  have hfs : ∀ t ∈ V, ∀ q ∈ U, ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℂ) ∞
      (fun x : T × P => f x.1 x.2) (t, q) := fun t ht q hq => by
    obtain ⟨y, hy, rfl⟩ := hUr q hq
    have : CompleteSpace F := FiniteDimensional.complete ℝ F
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    obtain ⟨G, hG0, -, hG⟩ := exists_smoothInverse_mfderiv
      (f := fun y : ℝ × E => r y.1 (e.symm (s₀, y.2))) (y₀ := y) (by
        filter_upwards [(continuous_const.prodMk continuous_snd).continuousAt.eventually
          (e.open_target.mem_nhds (hOe _ hy))] with z hz using (h.contMDiffAt_slice hec hz).2)
      (h.bijective_slice hec hdim (hOe _ hy))
    have hψy := (hVO t ht y.2 hy).2.1
    have h1 : ContDiffAt ℝ ∞ (fun z : T × (ℝ × E) =>
        Complex.exp (-(z.2.1 * Complex.I)) * Complex.exp (-ψ (z.1, z.2.2))) (t, y) := by
      have h2 : ContDiffAt ℝ ∞ (fun z : T × (ℝ × E) => (z.2.1 : ℂ)) (t, y) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)
      have h3 : ContDiffAt ℝ ∞ (fun z : T × (ℝ × E) => ψ (z.1, z.2.2)) (t, y) :=
        ContDiffAt.comp (g := ψ) (t, y) hψy
          (contDiffAt_fst.prodMk (contDiffAt_snd.comp _ contDiffAt_snd))
      exact (h2.mul contDiffAt_const).neg.cexp.mul h3.neg.cexp
    have hGq := hG.self_of_nhds.2
    have h2 : ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, F)) 𝓘(ℝ, T × (ℝ × E)) ∞
        (fun x : T × P => (x.1, G x.2)) (t, r y.1 (e.symm (s₀, y.2))) :=
      contMDiffAt_fst.prodMk_space (hGq.comp (t, r y.1 (e.symm (s₀, y.2))) contMDiffAt_snd)
    have h3 : ∀ᶠ x : T × P in 𝓝 (t, r y.1 (e.symm (s₀, y.2))),
        r (G x.2).1 (e.symm (s₀, (G x.2).2)) = x.2 ∧ (G x.2).2 ∈ O := by
      have h4 : Tendsto (fun x : T × P => x.2) (𝓝 (t, r y.1 (e.symm (s₀, y.2))))
          (𝓝 (r y.1 (e.symm (s₀, y.2)))) := continuousAt_snd
      have h5 : ∀ᶠ q in 𝓝 (r y.1 (e.symm (s₀, y.2))), (G q).2 ∈ O :=
        hGq.continuousAt.snd.eventually (hO.mem_nhds (by simpa only [hG0] using hy))
      exact (h4.eventually (hG.mono fun q hq => hq.1)).and (h4.eventually h5)
    refine (ContMDiffAt.comp (t, r y.1 (e.symm (s₀, y.2))) (by rw [hG0]; exact h1.contMDiffAt)
      h2).congr_of_eventuallyEq ?_
    filter_upwards [h3] with x hx
    conv_lhs => rw [← hx.1]
    exact hf x.1 (G x.2) hx.2
  refine ⟨V, U, f, hV, htV, (c.isOpen_inter_preimage hO).preimage h.contMDiff_proj.continuous,
    ⟨hec.mem_source p₀ hpe, hxO⟩, fun x hx => (hfs x.1 hx.1 x.2 hx.2).contMDiffWithinAt, ?_, ?_⟩
  · intro τ q hq
    obtain ⟨y, hy, rfl⟩ := hUr q hq
    have h1 : r τ (r y.1 (e.symm (s₀, y.2))) = r (τ + y.1) (e.symm (s₀, y.2)) :=
      (h.rotation_add _ _ _).symm
    refine ⟨h1 ▸ hrU (τ + y.1, y.2) hy, fun t => ?_⟩
    rw [h1, hf t (τ + y.1, y.2) hy, hf t y hy, mul_right_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · intro t ht q hq
    obtain ⟨y, hy, rfl⟩ := hUr q hq
    refine ⟨by
      rw [hf t y hy]
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), ?_⟩
    have hft : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) (f t) (r y.1 (e.symm (s₀, y.2))) :=
      (ContMDiffAt.comp (g := fun x : T × P => f x.1 x.2) _ (hfs t ht _ hq)
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have hψy := hVO t ht y.2 hy
    have hd : ∀ v : ℝ × E, covDeriv 𝓘(ℝ, F) θ 1 (f t) (r y.1 (e.symm (s₀, y.2)))
        (rawDeriv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) (fun y : ℝ × E => r y.1 (e.symm (s₀, y.2))) y v) =
          -f t (r y.1 (e.symm (s₀, y.2))) *
            (fderiv ℝ ψ (t, y.2) (0, v.2) - Complex.I * sliceForm θ e s₀ y.2 v.2) := fun v => by
      refine (covDeriv_mfderiv θ
        ((h.contMDiffAt_slice hec (hOe _ hy)).2.mdifferentiableAt (by simp)) hft 1 v).trans ?_
      have h1 : f t ∘ (fun y : ℝ × E => r y.1 (e.symm (s₀, y.2))) =ᶠ[𝓝 y] fun y =>
          Complex.exp (-(y.1 * Complex.I) + -ψ (t, y.2)) := by
        filter_upwards [continuousAt_snd.eventually (hO.mem_nhds hy)] with z hz
        rw [Function.comp_apply, hf t z hz, Complex.exp_add]
      have h2 : HasFDerivAt (fun y : ℝ × E => ψ (t, y.2))
          ((fderiv ℝ ψ (t, y.2)).comp ((ContinuousLinearMap.inr ℝ T E).comp (.snd ℝ ℝ E))) y :=
        (hψy.2.1.differentiableAt (by simp)).hasFDerivAt.comp y
          ((hasFDerivAt_prodMk_right t y.2).comp y hasFDerivAt_snd)
      have h3 : HasFDerivAt (fun y : ℝ × E => (y.1 : ℂ)) (Complex.ofRealCLM.comp (.fst ℝ ℝ E)) y :=
        Complex.ofRealCLM.hasFDerivAt.comp y hasFDerivAt_fst
      have h4 : HasFDerivAt (fun y : ℝ × E => Complex.exp (-(y.1 * Complex.I) + -ψ (t, y.2))) _ y :=
        ((h3.mul_const Complex.I).neg.add h2.neg).cexp
      have h5 := h.pullForm_rotation
        ((h.contMDiffAt_slice hec (hOe _ hy)).1.mdifferentiableAt (by simp)) v
      have h6 : pullForm θ (fun x => e.symm (s₀, x)) y.2 v.2 = sliceForm θ e s₀ y.2 v.2 := by
        have h7 := ((hec.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds
          (hOe _ hy))).mdifferentiableAt (by simp)).hasMFDerivAt.comp (I := 𝓘(ℝ, E)) y.2
            (hasFDerivAt_prodMk_right (𝕜 := ℝ) s₀ y.2).hasMFDerivAt
        exact congrArg (fun L : E →L[ℝ] F => θ (e.symm (s₀, y.2)) (L v.2)) h7.mfderiv
      have h8 : (f t ∘ fun y : ℝ × E => r y.1 (e.symm (s₀, y.2))) y =
          Complex.exp (-(y.1 * Complex.I) + -ψ (t, y.2)) := h1.self_of_nhds
      rw [frameCov, add_apply, h1.fderiv_eq, h4.fderiv, hf t y hy, ← Complex.exp_add]
      simp only [h8, smul_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply, h5, h6,
        smul_eq_mul, Pi.add_apply, Pi.neg_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply]
      push_cast
      ring
    have hb := h.bijective_slice hec hdim (hOe _ hy)
    intro v w hvw
    obtain ⟨v, rfl⟩ := hb.2 v
    obtain ⟨w, rfl⟩ := hb.2 w
    have hw : w.2 = chartEnd c (J t) y.2 v.2 := by
      have hyc := hec.snd_mem_target (hOe _ hy)
      obtain ⟨D, hD⟩ := exists_equiv_eq_rawDeriv hec.contMDiffOn_base hec.contMDiffOn_base_symm hyc
      refine D.injective ?_
      have h1 := rawDeriv_chartEnd hec.contMDiffOn_base hec.contMDiffOn_base_symm hyc (J t) v.2
      rw [(h.proj_slice hec (hOe _ hy)).2, (h.proj_slice hec (hOe _ hy)).2,
        (h.proj_slice hec (hOe _ hy)).1] at hvw
      rw [← hD] at h1 hvw
      exact hvw.trans h1.symm
    rw [hd, hd, hw, hψy.2.2]
    ring

end Frame

section Moduli

open FlatConnection

variable {g n : ℕ} {d : ZMod n} (Q : PrequantumModuli g n d)

/-- The rotation of the circle bundle over the irreducible locus by the angle `t`. -/
def rotation (t : ℝ) (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} :=
  ⟨Circle.exp t • p.1, ((Q.proj_eq_iff _ _).2 ⟨_, rfl⟩) ▸ p.2⟩

/-- The circle bundle of a prequantised moduli space over the irreducible locus. -/
theorem isCircleConnection : letI := Q.charted
    IsCircleConnection (F := EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
      (E := EuclideanSpace ℝ (Fin (moduliDim g n))) (rotation Q)
      (fun p => (⟨Q.proj p.1, p.2⟩ : irreducibleModuli g n d)) Q.θ :=
  Q.toModuliLineBundle.isCircleConnection

/-- **Holomorphic frames of the line bundle.**  Let `J` be complex structures on the irreducible
locus that leave the symplectic form invariant, with holomorphic coordinates `ζ` near a point.  Then
the line bundle has near every point above it a frame that is holomorphic for `J`. -/
theorem hasHolomorphicFrameAt {N : ℕ} {J : irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n))}
    {ζ : irreducibleModuli g n d → Fin N → ℂ}
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (hζ : letI := Q.charted; ∀ᶠ m in 𝓝 (⟨Q.proj p.1, p.2⟩ : irreducibleModuli g n d),
      ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) ∞ ζ m)
    (hbij : letI := Q.charted; Function.Bijective
      (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) ζ ⟨Q.proj p.1, p.2⟩))
    (hJ : letI := Q.charted; ∀ᶠ m in 𝓝 (⟨Q.proj p.1, p.2⟩ : irreducibleModuli g n d), ∀ v,
      rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) ζ m (J m v) =
        Complex.I • rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) ζ m v)
    (hJω : ∀ᶠ m in 𝓝 (⟨Q.proj p.1, p.2⟩ : irreducibleModuli g n d), ∀ v w,
      Q.symplecticForm m (J m v) (J m w) = Q.symplecticForm m v w) :
    HasHolomorphicFrameAt (𝓡 (moduliDim g n + 1))
      (fun q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} => q.1) Q.θ
      (fun q v => letI := Q.charted; rawDeriv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n))
        (fun q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} =>
          (⟨Q.proj q.1, q.2⟩ : irreducibleModuli g n d)) q v)
      (fun q => J ⟨Q.proj q.1, q.2⟩) p := by
  let := Q.charted
  have := Q.isManifold
  have hsnd : Tendsto (fun x : ℝ × irreducibleModuli g n d => x.2)
      (𝓝 (0, (⟨Q.proj p.1, p.2⟩ : irreducibleModuli g n d))) (𝓝 ⟨Q.proj p.1, p.2⟩) :=
    continuousAt_snd
  obtain ⟨V, U, f, -, hV, hU, hpU, hf, hfr, hfJ⟩ := (isCircleConnection Q).exists_frame
    (by simp) (Ω := Q.symplecticForm) Q.curvature (t₀ := (0 : ℝ)) (p₀ := p) (J := fun _ => J)
    (ζ := fun _ => ζ) ((hsnd.eventually hζ).mono fun x hx => hx.comp x contMDiffAt_snd) hbij
    (hsnd.eventually hJ) (hsnd.eventually hJω)
  refine ⟨U, f 0, hU, hpU, ?_, fun c q q' hq hqq' => ?_, hfJ 0 hV⟩
  · exact ContMDiffOn.comp (g := fun x : ℝ × {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} =>
      f x.1 x.2) hf (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun q hq => ⟨hV, hq⟩
  · obtain ⟨τ, rfl⟩ := Circle.exp_surjective c
    obtain rfl : rotation Q τ q = q' := Subtype.ext hqq'
    exact ⟨(hfr τ q hq).1, by simpa only [Circle.coe_exp] using (hfr τ q hq).2 0⟩

end Moduli
end FurtherTheory.Faithful
