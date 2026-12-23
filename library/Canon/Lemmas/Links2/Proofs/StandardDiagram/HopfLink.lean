/-
The Hopf link in space: official version and closed braid.
-/
import Canon.Aarhus.Proofs.RationalSurgery.HopfClosure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.StandardSymmetries

/-!
# The Hopf link in space

`Aarhus.hopfLink` is the closed braid of `σ₁²`, whose components have linking number `1`, and the
official `Knot.hopfLink` consists of two round circles with linking number `-1`. The first is
isotopic to the mirror image of the second.

## Main results

* `Published2.Links.HopfLink.hopfLink_isotopicB_mirror`: the comparison.
* `Published2.Links.HopfLink.hopfLink_isotopicB_reindex`: the two circles can be exchanged.
-/

open scoped Manifold

noncomputable section

namespace Published2.Links.HopfLink

open Knot Real

/-- The two circles of the Hopf link are exchanged by a half turn. -/
theorem hopfLink_isotopicB_reindex : hopfLink.IsotopicB (hopfLink.reindex (Equiv.swap 0 1)) := by
  set a : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0] with ha'
  set b : EuclideanSpace ℝ (Fin 3) := !₂[0, (√2)⁻¹, (√2)⁻¹] with hb'
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, mul_self_sqrt two_pos.le]
  have ha : ‖a‖ = 1 := by simp [ha', EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hb : ‖b‖ = 1 := by
    rw [EuclideanSpace.norm_eq, sqrt_eq_one, Fin.sum_univ_three]
    simp [hb', sq_sqrt]
    norm_num
  have hab : inner ℝ a b = 0 := by simp [ha', hb', PiLp.inner_apply, Fin.sum_univ_three]
  have hrot : ∀ p : EuclideanSpace ℝ (Fin 3),
      InnerProductGeometry.planeRotation a b π p + a = !₂[1 - p 0, -p 2, -p 1] := fun p => by
    ext j
    fin_cases j <;>
      simp [InnerProductGeometry.planeRotation, ha', hb', PiLp.inner_apply, Fin.sum_univ_three]
    · ring
    · linear_combination (-2 * p 1 - 2 * p 2) * h2
    · linear_combination (-2 * p 1 - 2 * p 2) * h2
  let M := hopfLink.mapAffine _
    (InnerProductGeometry.planeRotationEquiv a b ha hb hab π).injective a
  have h₁ : hopfLink.IsotopicB M :=
    Link.isotopic_of_planeRotation_add ha hb hab π a fun _ _ => rfl
  have h₂ : (hopfLink.reindex (Equiv.swap 0 1)).IsotopicB M :=
    Link.isotopic_shift (fun _ => π) fun i t => by
      refine (hrot (hopfCurve i t)).trans ?_
      fin_cases i
      · show !₂[1 - hopfCurve 0 t 0, -hopfCurve 0 t 2, -hopfCurve 0 t 1] = hopfCurve 1 (t + π)
        ext j
        fin_cases j <;> simp [hopfCurve_zero, hopfCurve_one, unknotCurve, xzCircle, sub_eq_add_neg]
      · show !₂[1 - hopfCurve 1 t 0, -hopfCurve 1 t 2, -hopfCurve 1 t 1] = hopfCurve 0 (t + π)
        ext j
        fin_cases j <;> simp [hopfCurve_zero, hopfCurve_one, unknotCurve, xzCircle]
  exact h₁.trans h₂.symm

/-- **The two Hopf links.** The closed braid of `σ₁²`, with linking number `1`, is isotopic to the
mirror image of the official Hopf link, which has linking number `-1`. -/
theorem hopfLink_isotopicB_mirror : Aarhus.hopfLink.IsotopicB hopfLink.mirror := by
  have h₁ := Braid.IsClosedBraid.isDiagramOf ⟨_, Aarhus.isClosedBraidFrom_hopfLink⟩
  have h₂ : (Braid.closureDiagram Aarhus.hopfWord).IsDiagramOf
      (Braid.closureOrientation Aarhus.hopfWord) hopfLink.mirror :=
    Diagram.PD.isDiagramOf_hopfCode_hopfLink.mirror.of_isoCarrying (by decide)
  obtain ⟨σ, hσ⟩ := h₁.equivalent h₂
  have hcases : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
  obtain rfl | rfl := hcases σ
  · exact hσ
  · have h := hσ.reindex (Equiv.swap 0 1)
    rw [Link.reindex_reindex, Equiv.swap_mul_self, Link.reindex_one] at h
    exact h.trans hopfLink_isotopicB_reindex.mirror.symm

end Published2.Links.HopfLink

end
