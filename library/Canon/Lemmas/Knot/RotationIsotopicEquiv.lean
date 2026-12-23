/-
Equivariant isotopy for the rotation about the vertical axis is an equivalence relation.
-/
import Canon.Knot.RotationSymmetry
import Canon.Lemmas.Knot.Isotopy

/-!
# Equivariant isotopy is an equivalence relation

Constant families, reversed families and two families run one after the other, slowed down near
their ends, stay inside the links that are invariant under the rotation.

## Main results

* `Knot.Link.RotationIsotopic.refl_iff`: a link is equivariantly isotopic to itself exactly when it
  is invariant.
* `Knot.Link.RotationIsotopic.symm`, `Knot.Link.RotationIsotopic.trans`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Link.RotationIsotopic

variable {n p : ℕ} {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A link is equivariantly isotopic to itself exactly when it is invariant. -/
theorem refl_iff : L.RotationIsotopic p L ↔ L.IsRotationInvariant p :=
  ⟨fun ⟨_, _, h0, _, hi⟩ => h0 ▸ hi 0,
    fun h => ⟨fun _ => L, isSmoothFamily_const L, rfl, rfl, fun _ => h⟩⟩

/-- Equivariant isotopy is symmetric. -/
theorem symm (h : L.RotationIsotopic p L') : L'.RotationIsotopic p L := by
  obtain ⟨F, hF, h0, h1, hi⟩ := h
  refine ⟨fun u => F (1 - u),
    IsSmoothFamily.comp hF (φ := fun u => 1 - u) (contDiff_const.sub contDiff_id), ?_, ?_,
    fun u => hi _⟩
  · simpa using h1
  · simpa using h0

/-- Equivariant isotopy is transitive. -/
theorem trans (h : L.RotationIsotopic p L') (h' : L'.RotationIsotopic p L'') :
    L.RotationIsotopic p L'' := by
  obtain ⟨F, hF, hF0, hF1, hFi⟩ := h
  obtain ⟨G, hG, hG0, hG1, hGi⟩ := h'
  have hF' : IsSmoothFamily fun u => F (Real.smoothTransition (3 * u)) :=
    IsSmoothFamily.comp hF (φ := fun u => Real.smoothTransition (3 * u))
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have hG' : IsSmoothFamily fun u => G (Real.smoothTransition (3 * u - 2)) :=
    IsSmoothFamily.comp hG (φ := fun u => Real.smoothTransition (3 * u - 2))
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  refine ⟨fun u => if u < 1 / 2 then F (Real.smoothTransition (3 * u))
      else G (Real.smoothTransition (3 * u - 2)),
    IsSmoothFamily.glue hF' hG' (a := 1 / 3) (b := 1 / 2) (c := 2 / 3) (by norm_num) (by norm_num)
      ?_, ?_, ?_, ?_⟩
  · intro u hu hu'
    have h1 : Real.smoothTransition (3 * u) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : Real.smoothTransition (3 * u - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [h1, h2, hF1, hG0]
  · simp [hF0]
  · have h1 : ¬ ((1 : ℝ) < 1 / 2) := by norm_num
    have h2 : Real.smoothTransition (3 * 1 - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [h1, if_false, h2, hG1]
  · intro u
    show (if u < 1 / 2 then _ else _ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n).IsRotationInvariant p
    split_ifs
    exacts [hFi _, hGi _]

end Knot.Link.RotationIsotopic

end
