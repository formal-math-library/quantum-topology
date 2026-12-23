/-
The equation of anti-self-duality at a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Identification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces

/-!
# The equation at a point

The equation of anti-self-duality with the term that fixes the gauge, at the sum of a connection and
a one-form, is made of the deformation operator and a quadratic term.  If parts of two
four-manifolds with bundles and with metrics are identified, the equations agree for connections
which agree.

## Main definition

* `FurtherProofs.InstantonKnot.scalarPart`: the component of the values which fixes the gauge.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.equation_add_fixing`: the equation with the term
  that fixes the gauge.
* `FurtherProofs.InstantonKnot.QuaternionBundle.deformation_smul`: the product rule for the
  deformation operator.
* `FurtherProofs.InstantonKnot.QuaternionBundle.equation_comp`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.fixing_comp`: identified parts.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The component of the values which fixes the gauge. -/
def scalarPart : FormSpace →L[ℝ] FormSpace :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.toContinuousLinearMap ∘L
    .single ℝ (fun _ : Fin 4 => ℍ[ℝ]) 0 ∘L PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0

theorem scalarPart_apply (v : FormSpace) : scalarPart v = WithLp.toLp 2 (Fin.cons (v 0) 0) := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Pi.single_eq_same (M := fun _ : Fin 4 => ℍ[ℝ]) 0 (v 0)
  · exact Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℍ[ℝ]) (Fin.succ_ne_zero i) (v 0)

theorem norm_scalarPart_le (v : FormSpace) : ‖scalarPart v‖ ≤ ‖v‖ := by
  have h : ‖scalarPart v‖ = ‖v 0‖ := by
    rw [scalarPart_apply, PiLp.norm_eq_of_L2, Fin.sum_univ_succ]
    simp
  exact h.trans_le (PiLp.norm_apply_le v 0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {G : T.Stretch}
  {F : QuaternionBundle T} {A a b : M → FormSpace}

omit [FiniteDimensional ℝ E] in
/-- The components of the product of a function and a one-form. -/
theorem MetricFrame.Stretch.components_smul_fun (χ : M → ℝ) (a : M → FormSpace) :
    G.components (fun y => χ y • a y) = fun y => χ y • G.components a y := by
  funext y
  ext i : 1
  simp only [G.components_apply, PiLp.smul_apply, Finset.smul_sum, smul_comm (χ y)]

namespace QuaternionBundle

section

variable {x : M}

/-- The deformation operator is linear. -/
theorem deformation_add (A : M → FormSpace) (ha : F.forms.IsDiffAt a x)
    (hb : F.forms.IsDiffAt b x) : F.deformation A (a + b) x =
      F.deformation A a x + F.deformation A b x := by
  have h1 (i : Fin 4) : F.forms.deriv i (a + b) x = F.forms.deriv i a x + F.forms.deriv i b x :=
    MetricBundle.deriv_add ha hb
  simp only [deformation_eq, h1, Pi.add_apply, map_add, Finset.sum_add_distrib]
  abel

/-- The deformation operator is local. -/
theorem deformation_eq_zero (A : M → FormSpace) (ha : a =ᶠ[𝓝 x] 0) : F.deformation A a x = 0 := by
  have h1 : F.forms.IsDiffAt 0 x := F.forms.isSmooth_zero.isDiffAt x
  have h2 := deformation_add A h1 h1
  rw [add_zero, left_eq_add] at h2
  rw [← h2, deformation_eq, deformation_eq, ha.self_of_nhds]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ =>
    congrArg _ (MetricBundle.deriv_congr_of_eventuallyEq ha i))

/-- **The product rule for the deformation operator.** -/
theorem deformation_smul (A : M → FormSpace) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (ha : F.forms.IsDiffAt a x) : F.deformation A (fun y => χ y • a y) x =
      χ x • F.deformation A a x + ∑ k, frameDeriv T.frame k χ x • valueSymbol ℍ[ℝ] k (a x) := by
  have h1 (k : Fin 4) := MetricBundle.deriv_smul (i := k)
    (hχ.mdifferentiableAt (x := x) (by simp)) ha
  simp only [deformation_eq, h1, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum,
    smul_add]
  abel

theorem deformation_const_smul (A : M → FormSpace) (c : ℝ) (ha : F.forms.IsDiffAt a x) :
    F.deformation A (c • a) x = c • F.deformation A a x := by
  have h1 (i : Fin 4) : F.forms.deriv i (c • a) x = c • F.forms.deriv i a x :=
    MetricBundle.deriv_const_smul ha c
  simp only [deformation_eq, h1, Pi.smul_apply, map_smul, Finset.smul_sum, smul_add]

/-- The deformation operator where the metric does not change. -/
theorem deformation_stretch {U : Set M} (hU : IsOpen U) (h : ∀ x ∈ U, G.toFun x = 1) (hx : x ∈ U)
    (A : M → FormSpace) (ha : F.forms.IsSmoothAt a x) :
    (F.stretch G).deformation (G.components A) (G.components a) x = F.deformation A a x := by
  have h2 (i : Fin 4) : (F.stretch G).forms.deriv i (G.components a) x = F.forms.deriv i a x :=
    congrArg (fun v : PiLp 2 fun _ : Fin 4 => FormSpace => v i) (F.gradient_components hU h ha hx)
  rw [deformation_eq, deformation_eq, G.components_of_eq_one A (h x hx),
    G.components_of_eq_one a (h x hx)]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => congrArg _ (h2 i))

/-- The term which fixes the gauge is a part of the deformation operator. -/
theorem fixing_eq (G : T.Stretch) (A a : M → FormSpace) (x : M) : F.theory.fixing G A a x =
    scalarPart ((F.stretch G).deformation (G.components A) (G.components a) x) := by
  rw [scalarPart_apply, deformation_apply_zero]
  rfl

/-- The term which fixes the gauge is linear. -/
theorem fixing_add (G : T.Stretch) (A : M → FormSpace) (ha : F.forms.IsSmoothAt a x)
    (hb : F.forms.IsSmoothAt b x) : F.theory.fixing G A (a + b) x =
      F.theory.fixing G A a x + F.theory.fixing G A b x := by
  have ha' : (F.stretch G).forms.IsDiffAt (G.components a) x :=
    ((F.isSmoothAt_components G).2 ha).eventually_isDiffAt.self_of_nhds
  have hb' : (F.stretch G).forms.IsDiffAt (G.components b) x :=
    ((F.isSmoothAt_components G).2 hb).eventually_isDiffAt.self_of_nhds
  rw [fixing_eq, fixing_eq, fixing_eq, G.components_add, deformation_add _ ha' hb', map_add]

/-- **The equation with gauge fixing** at the sum of a connection and a one-form. -/
theorem equation_add_fixing [BoundarylessManifold I M] (G : T.Stretch) (hA : F.forms.IsSmoothAt A x)
    (ha : F.forms.IsSmoothAt a x) : F.theory.equation G (A + a) x + F.theory.fixing G A a x =
      F.theory.equation G A x + (F.stretch G).deformation (G.components A) (G.components a) x +
        (1 / 2 : ℝ) • formBracket (G.components a x) (G.components a x) := by
  have h2 : (F.stretch G).forms.IsDiffAt (G.components A) x :=
    ((F.isSmoothAt_components G).2 hA).eventually_isDiffAt.self_of_nhds
  have h3 : (F.stretch G).forms.IsDiffAt (G.components a) x :=
    ((F.isSmoothAt_components G).2 ha).eventually_isDiffAt.self_of_nhds
  have h4 (b : FormSpace) : formBracket b b 0 = 0 := (PropertyP.formBracket_apply_zero b b).trans
    (Finset.sum_eq_zero fun i _ => (Ring.lie_def _ _).trans (sub_self _))
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · change (0 : ℍ[ℝ]) + (F.stretch G).deformation (G.components A) (G.components a) x 0 =
      0 + (F.stretch G).deformation (G.components A) (G.components a) x 0 +
        (1 / 2 : ℝ) • formBracket (G.components a x) (G.components a x) 0
    rw [h4, smul_zero, add_zero]
  · change (F.stretch G).selfDualCurvature (G.components (A + a)) i x + 0 =
      (F.stretch G).selfDualCurvature (G.components A) i x +
        (F.stretch G).deformation (G.components A) (G.components a) x i.succ +
          (1 / 2 : ℝ) • formBracket (G.components a x) (G.components a x) i.succ
    rw [G.components_add, add_zero]
    exact selfDualCurvature_add h2 h3 i

end

variable [BoundarylessManifold I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [BoundarylessManifold I' N] {T' : MetricFrame I' N 4} {j : OpenPartialHomeomorph N M}
  {G' : T'.Stretch} {F' : QuaternionBundle T'} {A' a' : N → FormSpace} {x : N}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [FiniteDimensional ℝ E']
  [BoundarylessManifold I' N] in
private theorem components_eventuallyEq (hG : ∀ x ∈ j.source, G.toFun (j x) = G'.toFun x)
    (hx : x ∈ j.source) (h : A ∘ j =ᶠ[𝓝 x] A') :
    G'.components A' =ᶠ[𝓝 x] G.components A ∘ j := by
  filter_upwards [h, j.open_source.mem_nhds hx] with y hy hyj
  ext i : 1
  rw [G'.components_apply, Function.comp_apply, G.components_apply, hG y hyj, ← hy]
  rfl

variable (h : F'.toMetricBundle.IsIdentification F.toMetricBundle j)
  (hG : ∀ x ∈ j.source, G.toFun (j x) = G'.toFun x) (hx : x ∈ j.source)
include h hG hx

/-- **The equation on identified parts.** -/
theorem equation_comp (hA : F.forms.IsSmoothAt A (j x)) (hAA' : A ∘ j =ᶠ[𝓝 x] A') :
    F'.theory.equation G' A' x = F.theory.equation G A (j x) := by
  ext i : 1
  refine Fin.cases rfl (fun i => ?_) i
  have h1 : (F'.stretch G').toMetricBundle.IsIdentification (F.stretch G).toMetricBundle j :=
    h.stretch hG
  refine Eq.trans ?_ (selfDualCurvature_comp h1 hx
    ((F.isSmoothAt_components G).2 hA).eventually_isDiffAt.self_of_nhds i)
  exact congrArg (fun f => PropertyP.selfDual f i) (funext₂ fun m l =>
    curvature_congr (components_eventuallyEq hG hx hAA') m l)

omit [BoundarylessManifold I M] [BoundarylessManifold I' N] in
/-- **The term which fixes the gauge on identified parts.** -/
theorem fixing_comp (ha : F.forms.IsSmoothAt a (j x)) (haa' : a ∘ j =ᶠ[𝓝 x] a') :
    F'.theory.fixing G' A' a' x = F.theory.fixing G A a (j x) + scalarPart
      (formBracket (G'.components A' x - G.components A (j x)) (G.components a (j x))) := by
  have h1 : (F'.stretch G').toMetricBundle.IsIdentification (F.stretch G).toMetricBundle j :=
    h.stretch hG
  have h2 := components_eventuallyEq hG hx haa'
  have h3 : (F'.stretch G').divergence (G'.components a') x =
      (F.stretch G).divergence (G.components a) (j x) := by
    refine Eq.trans ?_ (h1.divergence_comp hx
      ((F.isSmoothAt_components G).2 ha).eventually_isDiffAt.self_of_nhds)
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun v => v i) (MetricBundle.deriv_congr_of_eventuallyEq h2 i)
  have h4 : G'.components a' x = G.components a (j x) := h2.self_of_nhds
  rw [scalarPart_apply, map_sub, sub_apply]
  ext i : 1
  refine Fin.cases ?_ (fun i => (add_zero _).symm) i
  change (F'.stretch G').divergence (G'.components a') x +
    ∑ k, ⁅G'.components A' x k, G'.components a' x k⁆ = (F.stretch G).divergence (G.components a)
      (j x) + ∑ k, ⁅G.components A (j x) k, G.components a (j x) k⁆ +
        (∑ k, ⁅G'.components A' x k, G.components a (j x) k⁆ -
          ∑ k, ⁅G.components A (j x) k, G.components a (j x) k⁆)
  rw [h3, h4]
  abel

end QuaternionBundle

end FurtherProofs.InstantonKnot
