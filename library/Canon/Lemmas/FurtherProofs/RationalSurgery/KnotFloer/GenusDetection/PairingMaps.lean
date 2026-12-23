/-
The pairing of the circles of a diagram by the degrees of their dual maps.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Spanned

/-!
# The pairing of a diagram

Let maps `u a` and `v b`, one for each circle of a diagram, have degree zero along their own family
and opposite invertible matrices of degrees along the other one, as dual maps of the circles do.
When the circles span, a map to the circle is known on a loop from its degrees along the circles
and the degrees of `u` and `v` along the loop.

## Main results

* `FloerAnalysis.GenusDetection.degree_comp_eq_of_isSpanned`: degrees from the pairing.
-/

open Set Function HeegaardFloer Matrix
open scoped Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.GenusDetection

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {u v : Fin D.d → C(D.Surface, Circle)}
  {M : Matrix (Fin D.d) (Fin D.d) ℚ}

/-- **Degrees from the pairing.**  When the circles span and the matrix `M` of the pairing is
invertible, the degree of a map `w` along a loop `c` is given by the degrees of `w` along the
circles and those of the dual maps along `c`. -/
theorem degree_comp_eq_of_isSpanned (hD : D.IsSpanned) (hM : IsUnit M.det)
    (hu0 : ∀ a a', Circle.degree
      ((u a).comp ⟨D.lower a', D.isCurveFamily_lower.continuous a'⟩) = 0)
    (hv0 : ∀ b b', Circle.degree
      ((v b).comp ⟨D.upper b', D.isCurveFamily_upper.continuous b'⟩) = 0)
    (hu : ∀ a b, (Circle.degree
      ((u a).comp ⟨D.upper b, D.isCurveFamily_upper.continuous b⟩) : ℚ) = M a b)
    (hv : ∀ a b, (Circle.degree
      ((v b).comp ⟨D.lower a, D.isCurveFamily_lower.continuous a⟩) : ℚ) = -M a b)
    (w : C(D.Surface, Circle)) (c : C(Circle, D.Surface)) :
    (Circle.degree (w.comp c) : ℚ) =
      (fun b => (Circle.degree
          (w.comp ⟨D.upper b, D.isCurveFamily_upper.continuous b⟩) : ℚ)) ⬝ᵥ
          M⁻¹ *ᵥ (fun a => (Circle.degree ((u a).comp c) : ℚ)) +
        (fun b => -(Circle.degree ((v b).comp c) : ℚ)) ⬝ᵥ M⁻¹ *ᵥ
          (fun a => (Circle.degree
            (w.comp ⟨D.lower a, D.isCurveFamily_lower.continuous a⟩) : ℚ)) := by
  obtain ⟨n, m, hnm⟩ := hD.exists_degree_eq_sum c
  have hcol : (fun a => (Circle.degree ((u a).comp c) : ℚ)) = M *ᵥ fun b => (m b : ℚ) := by
    funext a
    rw [hnm]
    simp [hu0, hu, mulVec, dotProduct, mul_comm]
  have hrow : (fun b => -(Circle.degree ((v b).comp c) : ℚ)) = (fun a => (n a : ℚ)) ᵥ* M := by
    funext b
    rw [hnm]
    simp [hv0, hv, vecMul, dotProduct]
  rw [hcol, hrow, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec, hnm]
  simp [dotProduct, mul_comm, add_comm]

end FurtherProofs.RationalSurgery.FloerAnalysis.GenusDetection

end
