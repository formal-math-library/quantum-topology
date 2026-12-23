/-
The cohomology of the tangent bundle of a toric threefold, pulled back to nodal curves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FormMap
import Canon.Lemmas.GromovWitten.ToricSpace.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The cohomology of the pulled back tangent bundle

A nodal curve `C` is given by its normalisation `Y` and the pairs of points of `Y` that are glued to
nodes, and a map `f` of `C` to the toric threefold `X` of a triangulation by a map of `Y`.  The
tangent bundle `TX` has a frame on the chart of every triangle, the fields `∂/∂x₀`, `∂/∂x₁` and
`∂/∂x₂` of its coordinates.  So a section of `f^*TX` is a family of functions, the coefficients in
these frames.

By Serre duality `H¹(C, f^*TX)` is the dual of the space of the regular differentials of `C` with
values in the dual bundle `f^*T^*X`.

## Main definitions

* `GromovWitten.ToricTriangulation.changeOfFrame`: the change of the coefficients.
* `GromovWitten.ToricTriangulation.tangentSections`: the space `H⁰(C, f^*TX)`.
* `GromovWitten.ToricTriangulation.tangentPoleForms`: differentials with values in `f^*T^*X` and
  simple poles.
* `GromovWitten.ToricTriangulation.tangentForms`: the regular differentials with values in
  `f^*T^*X`.
-/

open Set
open scoped Manifold Topology

noncomputable section

namespace RiemannSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {θ η : atlas ℂ Y → ℂ → ℂ} {x : Y}
  {r s : ℂ}

theorem HasSimpleResidue.zero (x : Y) : HasSimpleResidue 0 x 0 := by
  simp only [HasSimpleResidue, Pi.zero_apply, mul_zero, tendsto_const_nhds_iff]

theorem HasSimpleResidue.add (hθ : HasSimpleResidue θ x r) (hη : HasSimpleResidue η x s) :
    HasSimpleResidue (θ + η) x (r + s) :=
  (Filter.Tendsto.add hθ hη).congr fun z => by simp only [Pi.add_apply, mul_add]

theorem HasSimpleResidue.smul (hθ : HasSimpleResidue θ x r) (c : ℂ) :
    HasSimpleResidue (c • θ) x (c * r) :=
  (Filter.Tendsto.const_mul c hθ).congr fun z => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]

end RiemannSurface

open RiemannSurface

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The **change of frames** of the tangent bundle at a point `x`, from the chart of a triangle `σ`
to that of `τ`: the derivative of the change of charts. -/
def changeOfFrame (σ τ : Fin X.numTriangles) (x : X.ComplexPoints) :
    (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  fderiv ℂ (chart τ ∘ X.chartMap σ) (chart σ x)

/-- The **sections `H⁰(C, f^*TX)`** over a nodal curve `C` with a map `f` to the toric threefold
`X`: a section has three coefficients `v σ i` in the frame of the chart of every triangle `σ`.  They
are functions on the normalisation, holomorphic where the frame is defined, and set to `0`
elsewhere; the derivatives of the changes of charts carry those in one frame to those in another;
and they have equal values at the two branches of a node. -/
def tangentSections (node : κ → Y × Y) (f : Y → X.ComplexPoints) :
    Submodule ℂ (Fin X.numTriangles → Fin 3 → Y → ℂ) where
  carrier := {v | (∀ σ i y, (f y ∈ (chart σ).source → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (v σ i) y) ∧
      (f y ∉ (chart σ).source → v σ i y = 0)) ∧
    (∀ σ τ y, f y ∈ (chart σ).source → f y ∈ (chart τ).source →
      (v τ · y) = changeOfFrame σ τ (f y) (v σ · y)) ∧
    ∀ σ i k, v σ i (node k).1 = v σ i (node k).2}
  zero_mem' := ⟨fun _ _ _ => ⟨fun _ => mdifferentiableAt_const, fun _ => rfl⟩,
    fun _ _ _ _ _ => (map_zero _).symm, fun _ _ _ => rfl⟩
  add_mem' {v w} hv hw := ⟨fun σ i y => ⟨fun h => ((hv.1 σ i y).1 h).add ((hw.1 σ i y).1 h),
      fun h => by rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, (hv.1 σ i y).2 h,
        (hw.1 σ i y).2 h, add_zero]⟩,
    fun σ τ y h h' => (congrArg₂ (· + ·) (hv.2.1 σ τ y h h') (hw.2.1 σ τ y h h')).trans
      (map_add _ _ _).symm,
    fun σ i k => congrArg₂ (· + ·) (hv.2.2 σ i k) (hw.2.2 σ i k)⟩
  smul_mem' c v hv := ⟨fun σ i y => ⟨fun h => ((hv.1 σ i y).1 h).const_smul c,
      fun h => by rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, (hv.1 σ i y).2 h, smul_zero]⟩,
    fun σ τ y h h' => (congrArg (c • ·) (hv.2.1 σ τ y h h')).trans (map_smul _ _ _).symm,
    fun σ i k => congrArg (c • ·) (hv.2.2 σ i k)⟩

/-- The **differentials with values in `f^*T^*X`** that are holomorphic off the set `S` and have at
most simple poles at the points of `S`: a differential has three coefficients `θ σ i` in the frame
`dx₀`, `dx₁`, `dx₂` of the chart of every triangle `σ`, which are differentials where the frame is
defined, and set to `0` elsewhere.  The pairing with a tangent vector does not depend on the
frame. -/
def tangentPoleForms (S : Set Y) (f : Y → X.ComplexPoints) :
    Submodule ℂ (Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ) where
  carrier := {θ | (∀ σ i, θ σ i ∈ formsOn (f ⁻¹' (chart σ).source \ S)) ∧
    (∀ σ τ (e : atlas ℂ Y), ∀ z ∈ e.1.target, f (e.1.symm z) ∈ (chart σ).source →
      f (e.1.symm z) ∈ (chart τ).source → ∀ w : Fin 3 → ℂ,
        ∑ i, θ σ i e z * w i = ∑ i, θ τ i e z * changeOfFrame σ τ (f (e.1.symm z)) w i) ∧
    ∀ σ i, ∀ x ∈ S, f x ∈ (chart σ).source → ∃ r, HasSimpleResidue (θ σ i) x r}
  zero_mem' := by
    refine ⟨fun σ i => zero_mem _, fun σ τ e z _ _ _ w => ?_, fun σ i x _ _ => ⟨0, .zero x⟩⟩
    simp only [Pi.zero_apply, zero_mul]
  add_mem' {θ η} hθ hη := by
    refine ⟨fun σ i => add_mem (hθ.1 σ i) (hη.1 σ i), fun σ τ e z hz h h' w => ?_,
      fun σ i x hx h => ?_⟩
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hθ.2.1 σ τ e z hz h h' w,
        hη.2.1 σ τ e z hz h h' w]
    · obtain ⟨⟨r, hr⟩, s, hs⟩ := And.intro (hθ.2.2 σ i x hx h) (hη.2.2 σ i x hx h)
      exact ⟨r + s, hr.add hs⟩
  smul_mem' a θ hθ := by
    refine ⟨fun σ i => Submodule.smul_mem _ a (hθ.1 σ i), fun σ τ e z hz h h' w => ?_,
      fun σ i x hx h => (hθ.2.2 σ i x hx h).elim fun r hr => ⟨a * r, hr.smul a⟩⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hθ.2.1 σ τ e z hz h h' w]

/-- The **regular differentials of a nodal curve `C` with values in `f^*T^*X`**: they have at most
simple poles at the branches of the nodes, with opposite residues at the two branches of a node.

By Serre duality (`GromovWitten.ToricTriangulation.tangentDuality`) the dual of this space is
`H¹(C, f^*TX)`. -/
def tangentForms (node : κ → Y × Y) (f : Y → X.ComplexPoints) :
    Submodule ℂ (Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ) where
  carrier := {θ | θ ∈ tangentPoleForms (branches node) f ∧
    ∀ σ i k, f (node k).1 ∈ (chart σ).source → ∃ r,
      HasSimpleResidue (θ σ i) (node k).1 r ∧ HasSimpleResidue (θ σ i) (node k).2 (-r)}
  zero_mem' := ⟨zero_mem _, fun σ i k _ => ⟨0, .zero _, by rw [neg_zero]; exact .zero _⟩⟩
  add_mem' {θ η} hθ hη := ⟨add_mem hθ.1 hη.1, fun σ i k h => by
    obtain ⟨⟨r, h₁, h₂⟩, ⟨s, h₃, h₄⟩⟩ := And.intro (hθ.2 σ i k h) (hη.2 σ i k h)
    exact ⟨r + s, h₁.add h₃, neg_add r s ▸ h₂.add h₄⟩⟩
  smul_mem' a θ hθ := ⟨Submodule.smul_mem _ a hθ.1, fun σ i k h => by
    obtain ⟨r, h₁, h₂⟩ := hθ.2 σ i k h
    exact ⟨a * r, h₁.smul a, mul_neg a r ▸ h₂.smul a⟩⟩

end GromovWitten.ToricTriangulation
