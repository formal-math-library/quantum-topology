/-
Part of the Canon library: the Kontsevich integrals of the trefoil in degree two.
-/
import Canon.Lemmas.Kontsevich.FinalDegreeTwo
import Canon.Lemmas.Kontsevich.MirrorImage
import Canon.Lemmas.Kontsevich.Universal

/-!
# The Kontsevich integral of the trefoil in degree two

Let `X` be the chord diagram of two crossing chords on a circle. The term of degree two of the
normalised Kontsevich integral of a knot is that of its final integral plus that of the Kontsevich
integral of the hump. From the final integral of the left trefoil
(`Kontsevich.finalIntegral_leftTrefoil_apply_two`) this gives:

* `Kontsevich.normalizedIntegral_leftTrefoil_apply_two`: the normalised integral, which is one
  on the trivial knot, has the term `X`.

The right trefoil, the mirror image, has the same terms of degree two. In particular the
normalised integral is not one on the trefoils
(`Kontsevich.normalizedIntegral_leftTrefoil_ne_one`).
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram Knot Vassiliev

/-! ### Mirror images -/

/-- The height has as many critical points on a component of the mirror image of a link as on
the component of the link. -/
theorem numCritical_mirror {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    numCritical L.mirror i = numCritical L i := by
  unfold numCritical
  simp only [integral.deriv_height_mirror, neg_eq_zero]

/-- The right trefoil is a Morse knot. -/
theorem isMorse_rightTrefoil : rightTrefoil.IsMorse :=
  (Link.isMorse_mirror leftTrefoil).2 isMorse_leftTrefoil

/-- The height has six critical points on the right trefoil. -/
theorem numCritical_rightTrefoil : numCritical rightTrefoil 0 = 6 :=
  (numCritical_mirror leftTrefoil 0).trans numCritical_leftTrefoil

/-- The final integrals of a Morse knot and of its mirror image have the same term of degree
two. -/
theorem finalIntegral_mirror_apply_two
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsMorse) :
    (finalIntegral K.mirror 2 : ReducedSpace ℂ 1) = (finalIntegral K 2 : ReducedSpace ℂ 1) := by
  rw [finalIntegral_knot_apply_two _ ((Link.isMorse_mirror K).2 hK),
    finalIntegral_knot_apply_two _ hK, numCritical_mirror, integral_mirror_apply]
  norm_num

/-! ### The trefoils -/

/-- The term of degree two of the normalised integral of a Morse knot is that of its final
integral plus that of the Kontsevich integral of the hump. -/
theorem normalizedIntegral_knot_apply_two
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    (normalizedIntegral K 2 : ReducedSpace ℂ 1) =
      (integral hump 2 : ReducedSpace ℂ 1) + (finalIntegral K 2 : ReducedSpace ℂ 1) := by
  rw [normalizedIntegral_eq_mul_finalIntegral hK, Invariance.mul_apply_of_low
    (integral_knot_apply_zero hump) (finalIntegral_knot_apply_zero K hK)
    (integral_knot_apply_of_low hump) two_pos le_rfl]

/-- The normalised Kontsevich integral of the left trefoil, the integral that is one on the
trivial knot, has the diagram of two crossing chords as its term of degree two. -/
theorem normalizedIntegral_leftTrefoil_apply_two :
    (normalizedIntegral leftTrefoil 2 : ReducedSpace ℂ 1) =
      ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [normalizedIntegral_knot_apply_two isMorse_leftTrefoil, finalIntegral_leftTrefoil_apply_two,
    integral_hump_apply_two, ← add_smul]
  norm_num

/-- The term of degree two of the final integral of the right trefoil is `23/24` times the
diagram of two crossing chords, as for the left trefoil. -/
theorem finalIntegral_rightTrefoil_apply_two :
    (finalIntegral rightTrefoil 2 : ReducedSpace ℂ 1) =
      (23 / 24 : ℂ) • ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) :=
  (finalIntegral_mirror_apply_two leftTrefoil isMorse_leftTrefoil).trans
    finalIntegral_leftTrefoil_apply_two

/-- The normalised Kontsevich integral of the right trefoil has the diagram of two crossing
chords as its term of degree two, as for the left trefoil. -/
theorem normalizedIntegral_rightTrefoil_apply_two :
    (normalizedIntegral rightTrefoil 2 : ReducedSpace ℂ 1) =
      ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [normalizedIntegral_knot_apply_two isMorse_rightTrefoil,
    finalIntegral_rightTrefoil_apply_two, integral_hump_apply_two, ← add_smul]
  norm_num

/-- The normalised Kontsevich integral of the left trefoil is not one, its value on the trivial
knot. -/
theorem normalizedIntegral_leftTrefoil_ne_one : normalizedIntegral leftTrefoil ≠ 1 := by
  intro h
  have h2 := normalizedIntegral_leftTrefoil_apply_two
  rw [h, Completed.one_apply, if_neg (by norm_num)] at h2
  exact ReducedSpace.of_cross_ne_zero ℂ (by decide) h2.symm

/-- The normalised Kontsevich integral of the right trefoil is not one, its value on the trivial
knot. -/
theorem normalizedIntegral_rightTrefoil_ne_one : normalizedIntegral rightTrefoil ≠ 1 := by
  intro h
  have h2 := normalizedIntegral_rightTrefoil_apply_two
  rw [h, Completed.one_apply, if_neg (by norm_num)] at h2
  exact ReducedSpace.of_cross_ne_zero ℂ (by decide) h2.symm

/-- The final Kontsevich integral separates the left trefoil from the hump, a trivial knot. -/
theorem finalIntegral_leftTrefoil_ne_hump : finalIntegral leftTrefoil ≠ finalIntegral hump := by
  intro h
  have h2 := finalIntegral_leftTrefoil_apply_two_eq_add
  rw [h] at h2
  exact ReducedSpace.of_cross_ne_zero ℂ (by decide) (left_eq_add.1 h2)

end Kontsevich

end
