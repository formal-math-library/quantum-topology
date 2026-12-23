/-
Vector fields and quadratic differentials of a curve with special points.
-/
import Canon.Geometry.Manifold.RiemannSurface.RegularForms
import Canon.Lemmas.GromovWitten.FixedMaps.VectorField

/-!
# Infinitesimal automorphisms and deformations of a curve

A curve with nodes and marked points is given by its normalisation `X` and the set `S` of the marked
points and of the branches of the nodes.  Its infinitesimal automorphisms are the vector fields of
`X` that vanish on `S`.  The infinitesimal deformations of `X` with the points of `S` are dual to
the quadratic differentials with simple poles at most in `S`.

## Main definitions

* `RiemannSurface.vectorFieldsVanishing S`: the vector fields that vanish on `S`.
* `RiemannSurface.quadraticDifferentials S`: the quadratic differentials with poles in `S`.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The **holomorphic vector fields that vanish on `S`**: the infinitesimal automorphisms of `X`
with the points of `S`. -/
def vectorFieldsVanishing (S : Set X) : Submodule ℂ (atlas ℂ X → ℂ → ℂ) where
  carrier := {v ∈ vectorFields X | ∀ x ∈ S,
    v ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  add_mem' {v w} hv hw := ⟨add_mem hv.1 hw.1, fun x hx => by
    rw [Pi.add_apply, Pi.add_apply, hv.2 x hx, hw.2 x hx, add_zero]⟩
  smul_mem' c v hv := ⟨Submodule.smul_mem _ c hv.1, fun x hx => by
    rw [Pi.smul_apply, Pi.smul_apply, hv.2 x hx, smul_zero]⟩

/-- The **quadratic differentials** of `X` that are holomorphic off `S` and have simple poles at
most at the points of `S`.  A quadratic differential is given by its coefficients in the charts,
which are multiplied by the square of the derivative of a change of charts; they are set to `0` off
the chart and at the points of `S`.

If `X` is compact and `S` is finite then the dual of this space is that of the infinitesimal
deformations of `X` with the points of `S`. -/
def quadraticDifferentials (S : Set X) : Submodule ℂ (atlas ℂ X → ℂ → ℂ) where
  carrier := {q | (∀ e e' : atlas ℂ X,
      DifferentiableOn ℂ (q e) (e.1.target ∩ e.1.symm ⁻¹' Sᶜ) ∧
      EqOn (q e) 0 (e.1.target ∩ e.1.symm ⁻¹' Sᶜ)ᶜ ∧
      ∀ z ∈ (e'.1.symm.trans e.1).source,
        q e' z = q e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z ^ 2) ∧
    ∀ x ∈ S, ∃ r, HasSimpleResidue q x r}
  zero_mem' := ⟨fun e e' => ⟨differentiableOn_const 0, fun _ _ => rfl, fun z _ => by
      simp only [Pi.zero_apply, zero_mul]⟩, fun x _ => ⟨0, by
        simp only [HasSimpleResidue, Pi.zero_apply, mul_zero, tendsto_const_nhds_iff]⟩⟩
  add_mem' {p q} hp hq := by
    refine ⟨fun e e' => ⟨(hp.1 e e').1.add (hq.1 e e').1, fun z hz => ?_, fun z hz => ?_⟩,
      fun x hx => ?_⟩
    · simp only [Pi.add_apply, (hp.1 e e').2.1 hz, (hq.1 e e').2.1 hz, Pi.zero_apply, add_zero]
    · simp only [Pi.add_apply, (hp.1 e e').2.2 z hz, (hq.1 e e').2.2 z hz, add_mul]
    · obtain ⟨⟨r, hr⟩, s, hs⟩ := And.intro (hp.2 x hx) (hq.2 x hx)
      exact ⟨r + s, (hr.add hs).congr fun z => by simp only [Pi.add_apply, mul_add]⟩
  smul_mem' c q hq := by
    refine ⟨fun e e' => ⟨(hq.1 e e').1.const_smul c, fun z hz => ?_, fun z hz => ?_⟩,
      fun x hx => ?_⟩
    · simp only [Pi.smul_apply, (hq.1 e e').2.1 hz, Pi.zero_apply, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, (hq.1 e e').2.2 z hz, mul_assoc]
    · obtain ⟨r, hr⟩ := hq.2 x hx
      exact ⟨c * r, (hr.const_mul c).congr fun z => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩

end RiemannSurface
