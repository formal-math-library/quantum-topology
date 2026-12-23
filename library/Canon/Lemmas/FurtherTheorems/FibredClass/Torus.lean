/-
One-forms without zeros on the three-torus.
-/
import Canon.Lemmas.CircleFibration.SmoothTorus
import Canon.Lemmas.FurtherTheorems.FibredClass.Circle

/-!
# One-forms without zeros on the three-torus

## Main definitions

* `FurtherTheorems.FibredClass.torusFirst`, `FurtherTheorems.FibredClass.torusSecond`: coordinates `a`, `b`
  of the three-torus with coordinates `a`, `b`, `c` of period one.
* `FurtherTheorems.FibredClass.torusForm`: the form `da + s db`.

## Main result

* `FurtherTheorems.FibredClass.speed_torusForm`: its value on the velocity of a linear curve.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.FibredClass

attribute [local instance] finrank_real_complex_fact'

/-- The three-torus, as a closed manifold over the half-space. -/
abbrev Torus : Type := Manifold.ThreeTorusOverHalfSpace

/-- The first coordinate of the three-torus. -/
def torusFirst : C(Torus, Circle) := Manifold.ThreeTorusOverHalfSpace.proj

/-- The second coordinate of the three-torus. -/
def torusSecond : C(Torus, Circle) :=
  ⟨fun x => (Manifold.TorusOverHalfSpace.ofProd.symm
    (Manifold.ThreeTorusOverHalfSpace.ofProd.symm x).2).1, by fun_prop⟩

/-- The first coordinate of the three-torus is smooth. -/
theorem contMDiff_torusFirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (torusFirst y : ℂ) :=
  (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp
    (contMDiff_fst.comp Manifold.ThreeTorusOverHalfSpace.ofProd.symm.contMDiff)

/-- The second coordinate of the three-torus is smooth. -/
theorem contMDiff_torusSecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (torusSecond y : ℂ) :=
  (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp
    (contMDiff_fst.comp (Manifold.TorusOverHalfSpace.ofProd.symm.contMDiff.comp
      (contMDiff_snd.comp Manifold.ThreeTorusOverHalfSpace.ofProd.symm.contMDiff)))

/-- The form `da + s db` on the three-torus with coordinates `a`, `b`, `c` of period one. -/
def torusForm (s : ℝ) : (x : Torus) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.angularForm (𝓡∂ 3) (fun y => (torusFirst y : ℂ)) +
    s • Manifold.angularForm (𝓡∂ 3) (fun y => (torusSecond y : ℂ))

/-- The curve in the three-torus that turns at speed `m` and `n` in the first two coordinates. -/
def torusCurve (x : Circle × Circle × Circle) (m n t : ℝ) : Torus :=
  Manifold.ThreeTorusOverHalfSpace.ofProd (x.1 * Circle.exp (m * t),
    Manifold.TorusOverHalfSpace.ofProd (x.2.1 * Circle.exp (n * t), x.2.2))

/-- Every point of the three-torus lies on such a curve. -/
theorem exists_torusCurve_eq (m n : ℝ) (x : Torus) : ∃ z, torusCurve z m n 0 = x := by
  obtain ⟨⟨a, y⟩, rfl⟩ := Manifold.ThreeTorusOverHalfSpace.ofProd.surjective x
  obtain ⟨⟨b, c⟩, rfl⟩ := Manifold.TorusOverHalfSpace.ofProd.surjective y
  exact ⟨(a, b, c), by simp [torusCurve]⟩

/-- This curve is smooth. -/
theorem contMDiff_torusCurve (x : Circle × Circle × Circle) (m n : ℝ) :
    ContMDiff 𝓘(ℝ) (𝓡∂ 3) ∞ (torusCurve x m n) := by
  have h : ∀ (z : Circle) (m : ℝ), ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t => z * Circle.exp (m * t) :=
    fun z m => (contMDiff_mul_left (I := 𝓡 1) (a := z)).comp
      (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)
  exact Manifold.ThreeTorusOverHalfSpace.ofProd.contMDiff.comp ((h _ m).prodMk
    (Manifold.TorusOverHalfSpace.ofProd.contMDiff.comp ((h _ n).prodMk contMDiff_const)))

/-- The value of the form on the velocity of this curve. -/
theorem speed_torusForm (x : Circle × Circle × Circle) (m n s t : ℝ) :
    speed (torusForm s) (torusCurve x m n) t = (2 * Real.pi)⁻¹ * (m + s * n) := by
  have h1 := speed_angularForm_of_turning contMDiff_torusFirst (contMDiff_torusCurve x m n)
    (z := x.1) (a := m) (fun t => by
      simp [torusFirst, torusCurve, Manifold.ThreeTorusOverHalfSpace.proj]) t
  have h2 := speed_angularForm_of_turning contMDiff_torusSecond (contMDiff_torusCurve x m n)
    (z := x.2.1) (a := n) (fun t => by simp [torusSecond, torusCurve]) t
  refine (congrArg₂ (· + s * ·) h1 h2).trans ?_
  simp only [Circle.norm_coe]
  ring

/-- The form `da + s db` has no zeros. -/
theorem torusForm_ne_zero (s : ℝ) (x : Torus) : torusForm s x ≠ 0 := by
  obtain ⟨z, rfl⟩ := exists_torusCurve_eq 1 0 x
  intro h
  have h1 := speed_torusForm z 1 0 s 0
  rw [speed, h] at h1
  simp [Real.pi_ne_zero] at h1

end FurtherTheorems.FibredClass
