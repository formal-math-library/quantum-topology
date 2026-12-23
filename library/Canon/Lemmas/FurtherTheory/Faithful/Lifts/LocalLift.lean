/-
Local lifts of a map that preserves the curvature to circle bundles with connection.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Connection

/-!
# Local lifts

Let `P` and `P'` be circle bundles with connection over one base and `φ` a smooth map of the base
that takes the curvature of `P'` back to that of `P`.  A local lift of `φ` to a map from `P` to `P'`
is given by a local section `σ` of `P` and the map `τ` over `φ` to which the lift takes it: the lift
preserves the connections when `σ` and `τ` pull the connection forms back to the same form.

## Main definition

* `FurtherTheory.Faithful.IsLiftPair`: these pairs.

## Main results

* `FurtherTheory.Faithful.exists_isLiftPair`: existence near every point.
-/

open Set Filter Module QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {E F P P' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P]
  [TopologicalSpace P'] [ChartedSpace F P'] [IsManifold 𝓘(ℝ, F) ∞ P']
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle P] [MulAction Circle P']
  {π : P → M} {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}
  {π' : P' → M} {θ' : Π p : P', TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ} {φ : M → M}

variable (E π θ π' θ' φ) in
/-- Smooth at `x`, the map `σ` is near `x` a section and `τ` a map over `φ`, and both pull the
connection forms back to the same form there. -/
structure IsLiftPair (σ : M → P) (τ : M → P') (x : M) : Prop where
  contMDiffAt_section : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ σ x
  contMDiffAt_lift : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ τ x
  proj_section : ∀ᶠ y in 𝓝 x, π (σ y) = y
  proj_lift : ∀ᶠ y in 𝓝 x, π' (τ y) = φ y
  form_eq : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace 𝓘(ℝ, E) y,
    θ (σ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) σ y v) = θ' (τ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) τ y v)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [IsManifold 𝓘(ℝ, F) ∞ P] [MulAction Circle P] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] in
/-- The pullback of a one-form read in a chart of the base. -/
theorem pullForm_comp_chart_symm {m x : M} (hx : x ∈ (chartAt E m).source) {g : M → P}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) g x) (v : TangentSpace 𝓘(ℝ, E) x) :
    pullForm θ (g ∘ (chartAt E m).symm) (chartAt E m x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E m) x v) =
      θ (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g x v) := by
  set c := chartAt E m
  have h1 : g =ᶠ[𝓝 x] (g ∘ c.symm) ∘ c := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply, c.left_inv hy]
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (g ∘ c.symm) (c x) := by
    refine MDifferentiableAt.comp (c x) ?_ (((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hx))).mdifferentiableAt (by simp))
    rwa [c.left_inv hx]
  have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c x :=
    ((contMDiffOn_chart (n := ∞)).contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)
  rw [form_mfderiv_congr (J := 𝓘(ℝ, E)) h1, (h2.hasMFDerivAt.comp x h3.hasMFDerivAt).mfderiv]
  rfl

omit [IsManifold 𝓘(ℝ, F) ∞ P] [MulAction Circle P] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The pullback to a vector space of bilinear forms of the base. -/
theorem pullTwoForm_proj {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Π m : M, TangentSpace 𝓘(ℝ, E) m → TangentSpace 𝓘(ℝ, E) m → ℝ} {s : V → P} {y : V}
    (hπ : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) π (s y)) (hs : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, F) s y) :
    pullTwoForm (fun p v w => Ω (π p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w)) s y = pullTwoForm Ω (π ∘ s) y := by
  funext v w
  rw [pullTwoForm, pullTwoForm, (hπ.hasMFDerivAt.comp y hs.hasMFDerivAt).mfderiv]
  rfl

/-- **Local lifts.**  A map that preserves the curvature has a local lift near every point. -/
theorem exists_isLiftPair [T2Space P] [T2Space P']
    (h : IsCircleConnection (E := E) (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ)
    (h' : IsCircleConnection (E := E) (fun (t : ℝ) (p : P') => Circle.exp t • p) π' θ')
    (hπ : Function.Surjective π) (hπ' : Function.Surjective π')
    {Ω : Π m : M, TangentSpace 𝓘(ℝ, E) m → TangentSpace 𝓘(ℝ, E) m → ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
      Ω (π p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
    (hΩ' : HasCurvatureForm 𝓘(ℝ, F) θ' fun p v w =>
      Ω (π' p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π' p v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π' p w))
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ)
    (hφΩ : ∀ m v w, Ω (φ m) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ m v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ m w) =
      Ω m v w) (m : M) :
    ∃ (σ : M → P) (τ : M → P'), ∀ᶠ x in 𝓝 m, IsLiftPair E π θ π' θ' φ σ τ x := by
  obtain ⟨p, rfl⟩ := hπ m
  obtain ⟨p', hp'⟩ := hπ' (φ (π p))
  obtain ⟨σ, -, hσ, hπσ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    h.contMDiff_proj (h.surjective_proj p)
  obtain ⟨σ', -, hσ', hπσ'⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    h'.contMDiff_proj (h'.surjective_proj p')
  rw [hp'] at hσ' hπσ'
  have hφt : Tendsto φ (𝓝 (π p)) (𝓝 (φ (π p))) := hφ.continuous.tendsto _
  set c := chartAt E (π p)
  have hcx : π p ∈ c.source := mem_chart_source E (π p)
  have hct : Tendsto c.symm (𝓝 (c (π p))) (𝓝 (π p)) := by
    have := c.continuousAt_symm (c.map_source hcx)
    rwa [ContinuousAt, c.left_inv hcx] at this
  have hcs : ∀ᶠ z in 𝓝 (c (π p)), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm z := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hcx)] with z hz
    exact contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)
  have hτ : ∀ᶠ x in 𝓝 (π p), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (σ' ∘ φ) x := by
    filter_upwards [hφt.eventually hσ'] with x hx
    exact hx.comp x hφ.contMDiffAt
  have h1 : ∀ᶠ z in 𝓝 (c (π p)), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (σ ∘ c.symm) z := by
    filter_upwards [hct.eventually hσ, hcs] with z hz hz'
    exact hz.comp z hz'
  have h2 : ∀ᶠ z in 𝓝 (c (π p)), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ((σ' ∘ φ) ∘ c.symm) z := by
    filter_upwards [hct.eventually hτ, hcs] with z hz hz'
    exact hz.comp z hz'
  -- both maps pull the curvature back to the same form
  have h3 : ∀ᶠ z in 𝓝 (c (π p)), pullTwoForm (fun p v w => Ω (π p)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w)) (σ ∘ c.symm) z =
        pullTwoForm (fun p v w => Ω (π' p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π' p v)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π' p w)) ((σ' ∘ φ) ∘ c.symm) z := by
    filter_upwards [h1, h2, hcs, (hct.eventually hπσ).eventually_nhds,
      (hct.eventually (hφt.eventually hπσ')).eventually_nhds] with z hz1 hz2 hz3 hz4 hz5
    have hd := hz3.mdifferentiableAt (by simp)
    have h4 : π ∘ σ ∘ c.symm =ᶠ[𝓝 z] c.symm := hz4
    have h5 : π' ∘ (σ' ∘ φ) ∘ c.symm =ᶠ[𝓝 z] φ ∘ c.symm := hz5
    rw [pullTwoForm_proj (h.contMDiff_proj.mdifferentiableAt (by simp))
        (hz1.mdifferentiableAt (by simp)),
      pullTwoForm_proj (h'.contMDiff_proj.mdifferentiableAt (by simp))
        (hz2.mdifferentiableAt (by simp)), pullTwoForm_congr h4, pullTwoForm_congr h5]
    funext v w
    rw [pullTwoForm, pullTwoForm, ((hφ.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      hd.hasMFDerivAt).mfderiv]
    exact (hφΩ _ _ _).symm
  obtain ⟨f, hf⟩ := exists_hasFDerivAt_pullForm_sub h.contMDiff_form h'.contMDiff_form hΩ hΩ' h1 h2
    h3
  have hcc : Tendsto c (𝓝 (π p)) (𝓝 (c (π p))) := c.continuousAt hcx
  let τ : M → P' := fun x => Circle.exp (f (c x)) • σ' (φ x)
  have key : ∀ᶠ x in 𝓝 (π p), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ τ x ∧ ∀ v : TangentSpace 𝓘(ℝ, E) x,
      θ (σ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) σ x v) = θ' (τ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) τ x v) := by
    filter_upwards [hσ, hτ, hcc.eventually hf, c.open_source.mem_nhds hcx] with x hx1 hx3 hx5 hx6
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c x :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx6)
    have hfc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => f (c x)) x := hx5.1.contMDiffAt.comp x hc
    refine ⟨h'.contMDiff_rotation.contMDiffAt.comp x (hfc.prodMk hx3), fun v => ?_⟩
    have h6 := h'.form_smul (hfc.mdifferentiableAt (by simp)) (hx3.mdifferentiableAt (by simp)) v
    have h7 := (hx5.2.hasMFDerivAt.comp x (hc.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h8 : (id (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ c) x v) : ℝ) = _ :=
      (DFunLike.congr_fun h7 v).trans (congrArg₂ (· - ·)
      (pullForm_comp_chart_symm (θ := θ) hx6 (hx1.mdifferentiableAt (by simp)) v)
      (pullForm_comp_chart_symm (θ := θ') hx6 (hx3.mdifferentiableAt (by simp)) v))
    exact (sub_add_cancel _ _).symm.trans ((congrArg (· + _) h8.symm).trans h6.symm)
  refine ⟨σ, τ, ?_⟩
  filter_upwards [hσ, hπσ.eventually_nhds, (hφt.eventually hπσ').eventually_nhds,
    key.eventually_nhds] with x hx1 hx2 hx3 hx4
  exact ⟨hx1, hx4.self_of_nhds.1, hx2, hx3.mono fun y hy => (h'.proj_smul _ _).trans hy,
    hx4.mono fun y hy => hy.2⟩

end FurtherTheory.Faithful
