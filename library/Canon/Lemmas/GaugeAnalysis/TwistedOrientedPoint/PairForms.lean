/-
The complex structure of a unit vector field of a bifold keeps the pairs of forms.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldCone
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Restriction
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FormPairs

/-!
# The complex structure of a unit vector field on pairs of forms

A unit vector field of a bifold is carried into itself by the changes of charts, and so is its dual
one-form.  So the complex structure of the field maps the pairs of a section and a one-form with
values in the adjoint bundle to such pairs.

## Main results

* `GaugeAnalysis.TwistedOrientation.flat_lift`: the dual one-form.
* `GaugeAnalysis.TwistedOrientation.pairI_mem_pairForms`: pairs of forms.
-/

open scoped Manifold ContDiff
open Set InstantonWeb FarTopology.Excision

noncomputable section

namespace GaugeAnalysis.TwistedOrientation

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K}
  {g : BifoldMetric A} (ξ : OrbifoldField g)

/-- The dual one-form of the field is smooth. -/
theorem contDiffOn_flat (i : A.Index) (μ : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => ξ.flat i x μ) (A.domain i) :=
  ContDiffOn.sum fun ν _ =>
    (g.contDiffOn_gram i μ ν).mul (contDiffOn_euclidean.1 (ξ.contDiffOn_toFun i) ν)

section Lift

variable {i j : A.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3} (hl : A.IsLift i j U ψ)
  {r : Coord 3} (hr : r ∈ U)

include hl hr

/-- The components of the field in a second chart. -/
theorem toFun_lift (ν : Fin 3) : ξ.toFun j (ψ r) ν = ∑ μ, jacobian ψ r ν μ * ξ.toFun i r μ := by
  rw [← ξ.fderiv_lift i j U ψ hl r hr, ← BifoldCone.jacobian_mulVec]
  rfl

/-- **The dual one-form** in a second chart. -/
theorem flat_lift (μ : Fin 3) : ξ.flat i r μ = ∑ ν, jacobian ψ r ν μ * ξ.flat j (ψ r) ν := by
  simp only [OrbifoldField.flat, ← g.gram_lift i j U ψ hl r hr, toFun_lift ξ hl hr,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

end Lift

variable {P : BifoldBundle A} {u : FramePair A}

/-- The product of the dual one-form and a one-form is a two-form. -/
private theorem isTwoForm_wedge {b : FrameOneForm A} (hb : P.IsOneForm b) :
    P.IsTwoForm fun i x μ ν => ξ.flat i x μ • b i x ν - ξ.flat i x ν • b i x μ := by
  refine ⟨fun i μ ν => ((contDiffOn_flat ξ i μ).smul (hb.1 i ν)).sub
    ((contDiffOn_flat ξ i ν).smul (hb.1 i μ)), fun i x hx => ?_, fun i x μ ν => ?_,
      fun i x μ ν => (neg_sub _ _).symm, fun i j U ψ hl r hr hf μ ν => ?_⟩
  · simp only [hb.2.1 i x hx, Pi.zero_apply, smul_zero_end, sub_zero]
    rfl
  · simp only [star_sub_end3, star_smul_end3, hb.2.2.1]
    module
  · simp only [mul_sub, mul_smul_end3, ← hb.2.2.2 i j U ψ hl r hr hf, flat_lift ξ hl hr,
      Fin.sum_univ_three, add_mul, sub_mul, smul_mul_end3]
    module

/-- The product of the dual one-form and a section is a one-form. -/
private theorem isOneForm_smul_flat {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) :
    P.IsOneForm fun i x μ => ξ.flat i x μ • γ i x := by
  refine ⟨fun i μ => (contDiffOn_flat ξ i μ).smul (hγ.1 i), fun i x hx => ?_, fun i x μ => ?_,
    fun i j U ψ hl r hr hf μ => ?_⟩
  · simp only [hγ.2.1 i x hx, smul_zero_end]
    rfl
  · rw [star_smul_end3, hγ.2.2.1, smul_neg]
  · simp only [mul_smul_end3, ← hγ.2.2.2 i j U ψ hl r hr hf, flat_lift ξ hl hr, Fin.sum_univ_three,
      add_mul, smul_mul_end3]
    module

/-- The Hodge star of a two-form, which vanishes off the domains. -/
private theorem isOneForm_star (ho : A.IsOriented) {β : FrameTwoForm A} (hβ : P.IsTwoForm β) :
    P.IsOneForm (starTwo g β) := by
  convert isOneForm_starTwo g ho hβ using 1
  funext i x μ
  by_cases hx : x ∈ A.domain i
  · rw [indicator_of_mem hx]
  · simp [indicator_of_notMem hx, starTwo, hβ.2.1 i x hx, smul_zero_end]

/-- **The complex structure keeps the pairs of forms.** -/
theorem pairI_mem_pairForms (ho : A.IsOriented) (hu : u ∈ pairForms P) :
    ξ.pairI u ∈ pairForms P := by
  obtain ⟨hγ, hb⟩ := hu
  have hs := isSmoothPair_pairI ξ fun i => ⟨hγ.1 i, hb.1 i⟩
  refine ⟨⟨fun i => (hs i).1, fun i x hx => ?_, fun i x => ?_, fun i j U ψ hl r hr hf => ?_⟩, ?_⟩
  · simp [OrbifoldField.pairI, hb.2.1 i x hx, smul_zero_end]
  · simp [OrbifoldField.pairI, star_neg_end3, star_sum_end3, hb.2.2.1]
  · have h := hb.2.2.2 i j U ψ hl r hr hf
    simp only [OrbifoldField.pairI, toFun_lift ξ hl hr, Fin.sum_univ_three, neg_mul_end3,
      mul_neg_end3, add_mul, mul_add, smul_mul_end3, mul_smul_end3] at h ⊢
    rw [← h 0, ← h 1, ← h 2]
    module
  · exact isOneForm_add (isOneForm_smul_flat ξ hγ) (isOneForm_star ho (isTwoForm_wedge ξ hb))

end GaugeAnalysis.TwistedOrientation
