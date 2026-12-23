/-
The area form of the flat torus.
-/
import Canon.Lemmas.Gauge.ChernSimons.Euclidean
import Canon.Lemmas.Manifold.TorusDeRham
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise

/-!
# The area of the flat torus

The wedge product of two forms of degree one, and the integral of `dx ∧ dy` over the flat torus.
-/

noncomputable section

open Manifold MeasureTheory
open scoped ContDiff

namespace FurtherTheorems.StolzTeichner

/-- The value of `a ∧ b` on two vectors, for forms of degree one. -/
theorem wedgeAt_one_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin (1 + 1) → E) :
    wedgeAt a b v = a ![v 0] * b ![v 1] - a ![v 1] * b ![v 0] := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin (1 + 1)))) = {1, Equiv.swap 0 1} := by decide
  have h1 : (1 : Equiv.Perm (Fin (1 + 1))) ≠ Equiv.swap 0 1 := by decide
  have e (σ : Equiv.Perm (Fin (1 + 1))) : (v ∘ ⇑σ) ∘ Fin.castAdd 1 = ![v (σ 0)] ∧
      (v ∘ ⇑σ) ∘ Fin.natAdd 1 = ![v (σ 1)] :=
    ⟨funext fun i => by rw [Subsingleton.elim i 0]; rfl,
      funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩
  rw [WedgeAlgebra.wedgeAt_apply, WedgeAlgebra.altSum, h, Finset.sum_pair h1]
  simp only [e]
  simp [sub_eq_add_neg]

/-- The values of `dx ∧ dx`, `dx ∧ dy`, `dy ∧ dx` and `dy ∧ dy` on the standard frame. -/
theorem wedgeForms_constForm_frame (i j : Fin 2) :
    wedgeForms (FlatTorus.constForm (Pi.single i (1 : ℝ)))
      (FlatTorus.constForm (Pi.single j (1 : ℝ))) (0 : FlatTorus 2)
      (fun k => EuclideanSpace.single k (1 : ℝ)) =
      (if i = 0 then 1 else 0) * (if j = 1 then 1 else 0) -
        (if i = 1 then 1 else 0) * if j = 0 then 1 else 0 := by
  have hc (i j : Fin 2) : FlatTorus.constForm (Pi.single i (1 : ℝ)) 0
      ![EuclideanSpace.single j (1 : ℝ)] = if i = j then 1 else 0 := by
    refine (FlatTorus.constForm_apply _ 0 _).trans ?_
    simp [Pi.single_apply]
  refine (wedgeAt_one_one (E := EuclideanSpace ℝ (Fin 2)) _ _ _).trans ?_
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (hc i 0) (hc j 1))
    (congrArg₂ (· * ·) (hc i 1) (hc j 0))

/-- On the flat torus the form `r dx ∧ dy` has integral `r`. -/
theorem integral_smul_dx_wedge_dy (r : ℝ) :
    integral (𝓡 2) (FlatTorus.orientation 2)
      (r • wedgeForms (FlatTorus.constForm (Pi.single 0 (1 : ℝ)))
        (FlatTorus.constForm (Pi.single 1 (1 : ℝ)))) = r := by
  let c := wedgeForms (FlatTorus.constForm (Pi.single 0 (1 : ℝ)))
    (FlatTorus.constForm (Pi.single 1 (1 : ℝ))) (0 : FlatTorus 2)
  have h : c (fun i => EuclideanSpace.single i (1 : ℝ)) = 1 :=
    (wedgeForms_constForm_frame 0 1).trans (by simp)
  refine (integral_flatTorus_of_continuous 2 (α := fun _ : FlatTorus 2 => r • c)
    continuous_const).trans ?_
  change ∫ _ in _, r * c (fun i => EuclideanSpace.single i (1 : ℝ)) = _
  rw [setIntegral_const, measureReal_def, Manifold.volume_unitCube, ENNReal.toReal_one, one_smul, h,
    mul_one]

end FurtherTheorems.StolzTeichner
