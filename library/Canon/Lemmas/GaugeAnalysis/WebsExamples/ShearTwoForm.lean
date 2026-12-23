/-
Sections and two-forms of the trivial bundle in two charts that differ by a shear.
-/
import Canon.Lemmas.GaugeAnalysis.WebsExamples.ShearModel

/-!
# Sections and two-forms in sheared charts

In the charts `id` and `x ↦ (x₀ + x₁, x₁, x₂)` a section of the trivial bundle has one value at a
point, and the two-form `dx₀ ∧ dx₂` has the components `(1, 0)` and `(1, 1)` at `(0, 2)` and
`(1, 2)`: it changes by the Jacobian in both indices, and a form that vanishes in one chart alone is
none.

## Main results

* `GaugeAnalysis.WebsExamples.isZeroForm_sameValue`,
  `GaugeAnalysis.WebsExamples.not_isZeroForm_oneChart`.
* `GaugeAnalysis.WebsExamples.isTwoForm_shearTwoForm`,
  `GaugeAnalysis.WebsExamples.not_isTwoForm_oneChart`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel

namespace GaugeAnalysis.WebsExamples

/-- The coordinate `x₂` is the same in both charts. -/
theorem shear_last_chain {i j : Bool} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (h : shearAtlas.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) (μ : Fin 3) :
    ∑ ν, jacobian ψ r ν μ * ![0, 0, 1] ν = ![0, 0, 1] μ := by
  have hd : DifferentiableAt ℝ ψ r :=
    (h.2.2.2.1.contDiffAt (h.1.mem_nhds hr)).differentiableAt (by simp)
  let L : Coord 3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hev : (fun t => L (ψ t)) =ᶠ[𝓝 r] L := by
    filter_upwards [h.1.mem_nhds hr] with t ht
    simpa [L, shearAtlas, shear_apply] using congrArg L (h.2.2.2.2 t ht)
  have key : L.comp (fderiv ℝ ψ r) = L :=
    ((L.hasFDerivAt.comp r hd.hasFDerivAt).congr_of_eventuallyEq hev.symm).unique L.hasFDerivAt
  have := congrArg (fun T : Coord 3 →L[ℝ] ℝ => T (EuclideanSpace.single μ 1)) key
  simp [L, Fin.sum_univ_three, jacobian] at this ⊢
  fin_cases μ <;> simp at this ⊢ <;> linarith

/-- The components of `dx₀ ∧ dx₂`, with the value `generator`, in the two charts. -/
def shearTwoForm : FrameTwoForm shearAtlas := fun i _ μ ν =>
  (![1, amount i, 0] μ * ![0, 0, 1] ν - ![0, 0, 1] μ * ![1, amount i, 0] ν) • generator

/-- A two-form changes by the Jacobian in both indices. -/
theorem isTwoForm_shearTwoForm : shearBundle.IsTwoForm shearTwoForm := by
  refine ⟨fun i μ ν => contDiffOn_const, fun i x hx => absurd (mem_univ x) hx,
    fun i x μ ν => ?_, fun i x μ ν => ?_, fun i j U ψ h r hr _ μ ν => ?_⟩
  · simp [shearTwoForm, star_smul, star_generator, smul_neg]
  · have key : ∀ a b c d : ℝ, (a * b - c * d) • generator = -((d * c - b * a) • generator) :=
      fun a b c d => ContinuousLinearMap.ext fun v => coord_ext fun l => by
        simp
        ring
    exact key _ _ _ _
  · simp only [shearBundle, shearTwoForm, mul_one, one_mul, smul_smul, ← Finset.sum_smul]
    refine congrArg (fun c : ℝ => c • generator) ?_
    have hu := shearForm_chain h hr
    have hv := shear_last_chain h hr
    rw [← hu μ, ← hu ν, ← hv μ, ← hv ν]
    simp only [Fin.sum_univ_three]
    ring

/-- A two-form is read through the changes of charts: its components in the sheared chart alone
are none. -/
theorem not_isTwoForm_oneChart :
    ¬ shearBundle.IsTwoForm fun i x μ ν => amount i • shearTwoForm i x μ ν := fun h => by
  have e := h.2.2.2.2 true false univ _ isLift_shear 0 (mem_univ _) (isFree_empty _) 0 2
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
  simp [shearBundle, shearTwoForm, amount, Fin.sum_univ_three, generator, ofMatrix_apply] at this

/-- A section has one value at a point in both charts. -/
theorem isZeroForm_sameValue : shearBundle.IsZeroForm fun _ _ => generator :=
  ⟨fun _ => contDiffOn_const, fun _ x hx => absurd (mem_univ x) hx, fun _ _ => star_generator,
    fun _ _ _ _ _ _ _ _ => by simp [shearBundle]⟩

/-- A value in one chart alone is no section. -/
theorem not_isZeroForm_oneChart : ¬ shearBundle.IsZeroForm fun i _ => amount i • generator :=
  fun h => by
  have e := h.2.2.2 true false univ _ isLift_shear 0 (mem_univ _) (isFree_empty _)
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
  simp [shearBundle, amount, generator, ofMatrix_apply] at this

end GaugeAnalysis.WebsExamples

end
