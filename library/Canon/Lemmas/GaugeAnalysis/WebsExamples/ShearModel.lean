/-
Space in two charts that differ by a shear, with one-forms on it.
-/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# Two charts that differ by a shear

Space has the charts `id` and `x ↦ (x₀ + x₁, x₁, x₂)`.  Their change of charts has a Jacobian that
is not symmetric, so a law of change of charts which takes the transposed Jacobian fails for the
one-form `dx₀`, whose components in the two charts are `(1, 0, 0)` and `(1, 1, 0)`.

* `GaugeAnalysis.WebsExamples.shearAtlas`: the atlas; `isLift_shear` is its change of charts.
* `GaugeAnalysis.WebsExamples.isOneForm_shearForm`, `GaugeAnalysis.WebsExamples.isConnection_shearForm`: the form
  `dx₀` with a value in `so(3)` is a one-form and a connection of the trivial bundle.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel

namespace GaugeAnalysis.WebsExamples

/-- The shear `x ↦ (x₀ + s x₁, x₁, x₂)`. -/
def shear (s : ℝ) : Coord 3 ≃L[ℝ] Coord 3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => pt (x 0 + s * x 1) (x 1) (x 2)
      invFun := fun x => pt (x 0 - s * x 1) (x 1) (x 2)
      map_add' := fun x y => coord_ext fun k => by
        fin_cases k <;> simp
        ring
      map_smul' := fun c x => coord_ext fun k => by
        fin_cases k <;> simp
        ring
      left_inv := fun x => coord_ext fun k => by fin_cases k <;> simp
      right_inv := fun x => coord_ext fun k => by fin_cases k <;> simp }

theorem shear_apply (s : ℝ) (x : Coord 3) :
    shear s x = pt (x 0 + s * x 1) (x 1) (x 2) := rfl

/-- The amount of shear of a chart. -/
def amount (i : Bool) : ℝ := if i then 1 else 0

/-- Space in the two charts. -/
def shearAtlas : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) ∅ where
  Index := Bool
  axes _ := ∅
  card_axes _ := by simp
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart i := shear (amount i)
  continuousOn_chart i := (shear (amount i)).continuous.continuousOn
  isOpen_image i U hU _ := (shear (amount i)).toHomeomorph.isOpenMap U hU
  chart_eq_iff i x _ y _ := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by
        rw [signAct_one]
        exact ((shear (amount i)).injective h).symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨false, p, mem_univ _, coord_ext fun k => by
    fin_cases k <;> simp [amount, shear_apply]⟩
  contMDiffAt_chart i _ _ _ := (shear (amount i)).toContinuousLinearMap.contMDiff.contMDiffAt
  bijective_mfderiv i x _ _ := by
    rw [mfderiv_eq_fderiv, (shear (amount i)).fderiv]
    exact (shear (amount i)).bijective
  exists_lift i j x _ y _ h := ⟨univ, fun r => (shear (amount j)).symm (shear (amount i) r),
    isOpen_univ, mem_univ _, subset_rfl, by simp [h], fun _ _ => mem_univ _,
    (((shear (amount j)).symm.contDiff).comp (shear (amount i)).contDiff).contDiffOn,
    fun r _ => (shear (amount j)).apply_symm_apply _⟩

/-- The shear is the change from the sheared chart to the other one. -/
theorem isLift_shear : shearAtlas.IsLift true false univ (shear 1) :=
  ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _, (shear 1).contDiff.contDiffOn,
    fun r _ => coord_ext fun k => by fin_cases k <;> simp [shearAtlas, amount, shear_apply]⟩

/-- The trivial bundle in the two charts. -/
def shearBundle : BifoldBundle shearAtlas where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ _ _ hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- The components of `dx₀`, with the value `generator`, in the two charts. -/
def shearForm : FrameOneForm shearAtlas := fun i _ μ => ![1, amount i, 0] μ • generator

theorem shearForm_chain {i j : Bool} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (h : shearAtlas.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) (μ : Fin 3) :
    ∑ ν, jacobian ψ r ν μ * ![1, amount j, 0] ν = ![1, amount i, 0] μ := by
  have hd : DifferentiableAt ℝ ψ r :=
    (h.2.2.2.1.contDiffAt (h.1.mem_nhds hr)).differentiableAt (by simp)
  have hev : (fun t => EuclideanSpace.proj (0 : Fin 3) (shear (amount j) (ψ t))) =ᶠ[𝓝 r]
      fun t => EuclideanSpace.proj (0 : Fin 3) (shear (amount i) t) := by
    filter_upwards [h.1.mem_nhds hr] with t ht
    exact congrArg _ (h.2.2.2.2 t ht)
  let L : Bool → Coord 3 →L[ℝ] ℝ := fun b =>
    (EuclideanSpace.proj (0 : Fin 3) : Coord 3 →L[ℝ] ℝ).comp
      (shear (amount b) : Coord 3 →L[ℝ] Coord 3)
  have key : (L j).comp (fderiv ℝ ψ r) = L i := by
    have h1 : HasFDerivAt (fun t => L j (ψ t)) ((L j).comp (fderiv ℝ ψ r)) r :=
      (L j).hasFDerivAt.comp r hd.hasFDerivAt
    exact (h1.congr_of_eventuallyEq hev.symm).unique (L i).hasFDerivAt
  have := congrArg (fun T : Coord 3 →L[ℝ] ℝ => T (EuclideanSpace.single μ 1)) key
  simp [L, shear_apply, Fin.sum_univ_three, jacobian] at this ⊢
  fin_cases μ <;> simp at this ⊢ <;> linarith

/-- The form `dx₀` changes by the Jacobian, not by its transpose. -/
theorem isOneForm_shearForm : shearBundle.IsOneForm shearForm := by
  refine ⟨fun i μ => contDiffOn_const, fun i x hx => absurd (mem_univ x) hx, fun i x μ => ?_,
    fun i j U ψ h r hr _ μ => ?_⟩
  · simp [shearForm, star_smul, star_generator, smul_neg]
  · simp only [shearBundle, shearForm, mul_one, one_mul, smul_smul, ← Finset.sum_smul]
    rw [shearForm_chain h hr μ]

/-- The same components are a connection of the trivial bundle. -/
theorem isConnection_shearForm : shearBundle.IsConnection shearForm := by
  obtain ⟨h1, h2, h3, h4⟩ := isOneForm_shearForm
  refine ⟨h1, h2, h3, fun i j U ψ h r hr hf μ => ?_⟩
  rw [h4 i j U ψ h r hr hf μ]
  simp [shearBundle, pderiv]

end GaugeAnalysis.WebsExamples
