/-
The coordinates of the flat three-torus, as maps to the circle.
-/
import Canon.Lemmas.InstantonFloer.TorusAxis
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Manifold.TorusFrame

/-!
# The coordinates of the flat three-torus

A coordinate of the flat three-torus is a map to the circle without critical point, and a coordinate
circle through the origin is a section of it.

## Main definition

* `InstantonFloer.TorusAxis.phase`: a coordinate, as a map to the circle.

## Main results

* `InstantonFloer.TorusAxis.isEmbedding_of_section`: sections are embedded circles.
* `InstantonFloer.TorusAxis.phase_circle`: coordinate circles are sections.
* `InstantonFloer.TorusAxis.mfderiv_phase_ne_zero`: the coordinate has no critical point.
-/

open scoped Manifold ContDiff
open Set Topology
open Manifold (FlatTorus)
open Manifold.FlatTorus

namespace InstantonFloer.TorusAxis

section Sections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map to the circle is not constant to first order at a point from which it runs once around the
circle along a curve. -/
theorem mfderiv_ne_zero_of_comp_eq {θ : M → Circle} {γ : ℝ → M}
    (hθ : MDifferentiableAt I (𝓡 1) θ (γ 0)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0) {z : Circle}
    (h : ∀ t, θ (γ t) = z * Circle.exp t) : mfderiv I (𝓡 1) θ (γ 0) ≠ 0 := fun h0 => by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hd : HasDerivAt (fun t => ((θ ∘ γ) t : ℂ))
      (z * (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I))) 0 := by
    have e : (fun t => ((θ ∘ γ) t : ℂ)) = fun t : ℝ => z * Complex.exp (t * Complex.I) :=
      funext fun t => (congrArg (fun z : Circle => (z : ℂ)) (h t)).trans (by simp)
    rw [e]
    exact (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul _
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (θ ∘ γ) 0 = 0 := by
    rw [mfderiv_comp 0 hθ hγ, h0]
    exact ContinuousLinearMap.zero_comp _
  exact Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero (m := 1) (f := θ ∘ γ) (hθ.comp 0 hγ)
    (hd.deriv ▸ by simp) h1

omit [TopologicalSpace M] in
/-- A map to the circle that is the identity along a closed curve is not constant to first order
along it. -/
theorem mfderiv_comp_ne_zero {θ : M → Circle} {c : Circle → M} (h : ∀ z, θ (c z) = z) (z : Circle) :
    mfderiv (𝓡 1) (𝓡 1) (θ ∘ c) z ≠ 0 := fun h0 => by
  rw [show θ ∘ c = id from funext h, mfderiv_id] at h0
  have h1 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = 0 :=
    congrArg (fun L => L (EuclideanSpace.single 0 1)) h0
  simpa using congrArg (fun v => v 0) h1

/-- A section of a map to the circle is an embedded circle. -/
theorem isEmbedding_of_section (θ : C^∞⟮I, M; 𝓡 1, Circle⟯) (c : C^∞⟮𝓡 1, Circle; I, M⟯)
    (h : ∀ z, θ (c z) = z) : IsEmbedding c ∧ ∀ z, mfderiv (𝓡 1) I c z ≠ 0 :=
  ⟨Function.LeftInverse.isEmbedding h θ.contMDiff.continuous c.contMDiff.continuous, fun z hz =>
    mfderiv_comp_ne_zero h z <| by
      rw [mfderiv_comp z (θ.contMDiff.mdifferentiableAt (by simp))
        (c.contMDiff.mdifferentiableAt (by simp)), hz]
      exact ContinuousLinearMap.comp_zero _⟩

end Sections

/-- The coordinate `j` of the flat three-torus, as a map to the circle. -/
noncomputable def phase (j : Fin 3) : C^∞⟮𝓡 3, FlatTorus 3; 𝓡 1, Circle⟯ :=
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  ⟨fun x => ⟨torusPhase (Pi.single j 1) x, mem_sphere_zero_iff_norm.2 (norm_torusPhase _ x)⟩,
    ((contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)).codRestrict_sphere _⟩

/-- Along the coordinate circles the coordinate runs once around the circle. -/
theorem phase_curve (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    phase j (curve j a t) = Circle.exp (2 * Real.pi * a j) * Circle.exp t := by
  refine Circle.ext ((torusPhase_proj _ _).trans ?_)
  have := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Circle.coe_mul, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
  congr 1
  simp only [Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, line_apply_self]
  push_cast
  field_simp

/-- Along the other coordinate circles it is constant. -/
theorem phase_curve_of_ne {i j : Fin 3} (h : i ≠ j) (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    phase i (curve j a t) = Circle.exp (2 * Real.pi * a i) := by
  refine Circle.ext ((torusPhase_proj _ _).trans ?_)
  rw [Circle.coe_exp]
  congr 1
  simp only [Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, line_apply_of_ne j a t h]
  push_cast
  ring

/-- On the coordinate circle through the origin the coordinate is the parameter. -/
theorem phase_circle (j : Fin 3) (z : Circle) : phase j (circle j 0 z) = z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [show circle j 0 (Circle.exp t) = curve j 0 t from
    Manifold.circleDescent_exp (periodic_curve j 0) t, phase_curve]
  simp

/-- All values of the coordinate are regular. -/
theorem mfderiv_phase_ne_zero (j : Fin 3) (x : FlatTorus 3) :
    mfderiv (𝓡 3) (𝓡 1) (phase j) x ≠ 0 := by
  obtain ⟨a, rfl⟩ := proj_surjective x
  rw [← curve_zero j a]
  exact mfderiv_ne_zero_of_comp_eq ((phase j).contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_curve j a).mdifferentiableAt (by simp)) (phase_curve j a)

end InstantonFloer.TorusAxis
