/-
The action of the torus on the toric threefold of a triangulation.
-/
import Canon.Lemmas.GromovWitten.ToricSpace.Manifold
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The action of the torus on the toric threefold of a triangulation

The torus of the homogeneous coordinates acts on the toric threefold by biholomorphic maps. It
multiplies the coordinates of the chart of a triangle by characters. The elements whose coordinates
have the product one preserve the volume form `du₀ ∧ du₁ ∧ du₂` of the charts.

## Main definitions

* `GromovWitten.ToricTriangulation.chartCharacter`: the characters of the torus on a chart.
* `GromovWitten.ToricTriangulation.volumeTorus`: the torus that fixes the volume form.

## Main results

* `GromovWitten.ToricTriangulation.smul_chartMap`: the action in a chart.
* `GromovWitten.ToricTriangulation.mdifferentiable_smul`: the action is holomorphic.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- The torus of the homogeneous coordinates acts on the points with such coordinates. -/
def coxSmul (s : X.Vertex → Circle) (z : X.coxSet) : X.coxSet :=
  ⟨fun p => (s p : ℂ) * z.1 p, by
    obtain ⟨σ, hσ⟩ := z.2
    exact ⟨σ, fun p hp => hσ p ((mul_eq_zero.1 hp).resolve_left (s p).coe_ne_zero)⟩⟩

/-- The torus of the homogeneous coordinates acts on the toric threefold. -/
instance : MulAction (X.Vertex → Circle) X.ComplexPoints where
  smul s := Quotient.map (coxSmul s) fun _ _ ⟨t, ht, h⟩ => ⟨t, ht, fun p =>
    (congrArg ((s p : ℂ) * ·) (h p)).trans (mul_left_comm _ _ _)⟩
  one_smul := Quotient.ind fun z => congrArg point (Subtype.ext (funext fun p => one_mul (z.1 p)))
  mul_smul s t := Quotient.ind fun z => congrArg point (Subtype.ext (funext fun p =>
    mul_assoc (s p : ℂ) (t p) (z.1 p)))

theorem smul_point (s : X.Vertex → Circle) (z : X.coxSet) : s • point z = point (coxSmul s z) :=
  rfl

/-- The character by which the torus acts on a coordinate of the chart of a triangle. -/
def chartCharacter (σ : Fin X.numTriangles) (i : Fin 3) : (X.Vertex → Circle) →* Circle :=
  .mk' (fun s => ∏ p, s p ^ X.bary σ i p.1) fun s t => by
    simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

/-- The torus acts on the chart of a triangle by its characters. -/
theorem smul_chartMap (s : X.Vertex → Circle) (σ : Fin X.numTriangles) (u : Fin 3 → ℂ) :
    s • X.chartMap σ u = X.chartMap σ fun i => chartCharacter σ i s * u i := by
  have h (p : X.Vertex) (hp : p.1 ∉ range (X.vertex σ)) :
      (coxSmul s (X.chartPoint σ u)).1 p ≠ 0 :=
    mul_ne_zero (s p).coe_ne_zero
      (ne_of_eq_of_ne (Function.extend_apply' u (1 : ℤ × ℤ → ℂ) _ hp) one_ne_zero)
  rw [chartMap, smul_point, ← chartMap_coordinate σ _ h]
  refine congrArg _ (funext fun i => ?_)
  rw [← congrFun (coordinate_chartPoint σ u) i]
  have h1 : (chartCharacter σ i s : ℂ) = ∏ p, (s p : ℂ) ^ X.bary σ i p.1 := by
    refine (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun p _ => ?_)
    exact Circle.coe_zpow _ _
  simp only [coordinate, coxSmul, mul_zpow, Finset.prod_mul_distrib, h1]

variable (X) in
/-- The **torus that fixes the volume form** of the toric threefold: the elements of the torus of
the homogeneous coordinates with the product one. -/
def volumeTorus : Subgroup (X.Vertex → Circle) :=
  (MonoidHom.mk' (fun s : X.Vertex → Circle => ∏ p, s p) fun _ _ => Finset.prod_mul_distrib).ker

theorem mem_volumeTorus {s : X.Vertex → Circle} : s ∈ X.volumeTorus ↔ ∏ p, s p = 1 :=
  Iff.rfl

/-- On a chart, an element multiplies the volume form by the product of its coordinates. -/
theorem prod_chartCharacter (s : X.Vertex → Circle) (σ : Fin X.numTriangles) :
    ∏ i, chartCharacter σ i s = ∏ p, s p := by
  simp only [chartCharacter, MonoidHom.mk'_apply]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun p _ => ?_
  have h := sum_bary σ p.1 0 0 1
  simp only [zero_mul, zero_add, mul_one] at h
  rw [Fin.prod_univ_three, ← zpow_add, ← zpow_add, ← Fin.sum_univ_three (X.bary σ · p.1), h,
    zpow_one]

/-- The torus acts by holomorphic maps. -/
theorem mdifferentiable_smul (s : X.Vertex → Circle) :
    MDifferentiable 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) fun x : X.ComplexPoints => s • x := by
  intro x
  obtain ⟨σ, hσ⟩ := exists_mem_piece x
  have h1 : MDifferentiable 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ)
      fun (u : Fin 3 → ℂ) i => (chartCharacter σ i s : ℂ) * u i :=
    Differentiable.mdifferentiable (by fun_prop)
  refine (((mdifferentiable_chartMap σ).comp h1).mdifferentiableAt.comp x
    (mdifferentiableAt_chart hσ)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_piece _).mem_nhds hσ] with y hy
  exact (congrArg (s • ·) (chartMap_chart hy).symm).trans (smul_chartMap s σ _)

end GromovWitten.ToricTriangulation
