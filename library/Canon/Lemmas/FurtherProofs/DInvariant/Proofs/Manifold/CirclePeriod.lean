import Canon.Lemmas.CWComplex.CircleReal
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Winding of circle-valued functions on the unit circle

* `FurtherProofs.DInvariant.Manifold.circleLoop`: the loop `t ↦ exp (2 π i t)`, `0 ≤ t ≤ 1`, as a
  singular one-simplex of the unit circle.
* `FurtherProofs.DInvariant.Manifold.exists_windingHom_circle_coe`: there is a homomorphism from
  the first singular homology group of the unit circle to `ℤ` whose value on the class of a loop is
  the increment of an angle function of the loop; on
  `FurtherProofs.DInvariant.Manifold.circleLoop` it is `1`. -/

open scoped Manifold ContDiff Real

open CategoryTheory AlgebraicTopology MeasureTheory

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

/-- The loop `t ↦ exp (2 π i t)`, `0 ≤ t ≤ 1`, which runs once counterclockwise around the unit
circle, as a singular one-simplex: a point of the standard simplex is sent to `exp (2 π i t)`
for `t` its coordinate at the vertex `1`. -/
def circleLoop : C(stdSimplex ℝ (Fin 2), Circle) :=
  ⟨fun s => Circle.exp (2 * π * (s : Fin 2 → ℝ) 1),
    Circle.exp.continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩

theorem circleLoop_apply (s : stdSimplex ℝ (Fin 2)) :
    circleLoop s = Circle.exp (2 * π * (s : Fin 2 → ℝ) 1) := rfl

/-- The loop `FurtherProofs.DInvariant.Manifold.circleLoop` starts and ends at the same point. -/
theorem circleLoop_vertex :
    circleLoop (stdSimplex.vertex 0) = circleLoop (stdSimplex.vertex 1) := by
  rw [circleLoop_apply, circleLoop_apply]
  have h6 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      1 := by
    simp [stdSimplex.vertex]
  have h7 : ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      0 := by
    simp [stdSimplex.vertex]
  rw [h6, h7, mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]

/-- The winding number on the unit circle: there is a homomorphism from the first singular
homology group of the unit circle to `ℤ` whose value on the class of a loop `σ` is the increment
`θ 1 - θ 0` of any continuous angle function `θ` of the loop, `σ = exp (2 π i θ)`.  Its value on
the class of `FurtherProofs.DInvariant.Manifold.circleLoop` is `1`. -/
theorem exists_windingHom_circle_coe :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) →+ ℤ,
      (∀ (σ : C(stdSimplex ℝ (Fin 2), Circle)) (θ : C(stdSimplex ℝ (Fin 2), ℝ)),
        σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) →
        (∀ s, (σ s : ℂ) = Complex.exp (2 * π * θ s * Complex.I)) →
        (α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ)) : ℝ) =
            θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0)) ∧
        α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
          (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) = 1 := by
  let e : Circle ≃ₜ UnitAddCircle := (AddCircle.homeomorphCircle one_ne_zero).symm
  let h : C(Circle, UnitAddCircle) := ⟨e, e.continuous⟩
  let α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) →+ ℤ :=
    ((UnitAddCircle.homologyOneEquivOfRing ℤ).toLinearMap.toAddMonoidHom).comp
      (HomologicalComplex.homologyMap (singularChainMap ℤ h) 1).hom.toAddMonoidHom
  have key : ∀ (σ : C(stdSimplex ℝ (Fin 2), Circle)) (θ : C(stdSimplex ℝ (Fin 2), ℝ)),
      σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) →
      (∀ s, (σ s : ℂ) = Complex.exp (2 * π * θ s * Complex.I)) →
      (α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
        (singularChainComplexB.ofSimplex ℤ 1 σ)) : ℝ) =
          θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) := by
    intro σ θ hσ hθ
    have h1 : h.comp σ = UnitAddCircle.coeMap.comp θ := by
      ext s
      show e (σ s) = ((θ s : ℝ) : UnitAddCircle)
      rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply,
        AddCircle.toCircle_apply_mk]
      apply Circle.ext
      rw [hθ s, Circle.coe_exp]
      congr 1
      push_cast
      ring
    have h2 : ((θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      have h3 := congrArg (fun τ : C(stdSimplex ℝ (Fin 2), UnitAddCircle) =>
        τ (stdSimplex.vertex 1)) h1
      have h4 := congrArg (fun τ : C(stdSimplex ℝ (Fin 2), UnitAddCircle) =>
        τ (stdSimplex.vertex 0)) h1
      simp only [ContinuousMap.comp_apply] at h3 h4
      rw [hσ] at h4
      exact h3.symm.trans h4
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 h2
    have h3 : θ (stdSimplex.vertex 1) = θ (stdSimplex.vertex 0) + k := by
      rw [zsmul_eq_mul, mul_one] at hk
      linarith
    have hc := isCycle_ofSimplex_one ℤ σ hσ.symm
    show ((UnitAddCircle.homologyOneEquivOfRing ℤ
      ((HomologicalComplex.homologyMap (singularChainMap ℤ h) 1).hom
        (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ))) : ℤ) : ℝ) = _
    rw [homologyMap_cycleClass ℤ _ 1 _ hc, singularChainComplexB.map_ofSimplex, h1,
      UnitAddCircle.homologyOneEquivOfRing_cycleClass ℤ θ k h3, h3]
    simp
  refine ⟨α, key, ?_⟩
  have h6 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      1 := by
    simp [stdSimplex.vertex]
  have h7 : ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      0 := by
    simp [stdSimplex.vertex]
  have h8 := key circleLoop (⟨fun s : stdSimplex ℝ (Fin 2) => (s : Fin 2 → ℝ) 1,
      (continuous_apply 1).comp continuous_subtype_val⟩ : C(stdSimplex ℝ (Fin 2), ℝ))
    circleLoop_vertex (fun s => by
      rw [circleLoop_apply, Circle.coe_exp]
      show Complex.exp (((2 * π * (s : Fin 2 → ℝ) 1 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * π * (((s : Fin 2 → ℝ) 1 : ℝ) : ℂ) * Complex.I)
      congr 1
      push_cast
      ring)
  have h9 : (α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
      (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) : ℝ) =
      ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 -
        ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 := h8
  rw [h6, h7, sub_zero] at h9
  exact_mod_cast h9

end FurtherProofs.DInvariant.Manifold
