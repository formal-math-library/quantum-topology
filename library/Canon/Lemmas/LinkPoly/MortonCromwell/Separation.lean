import Canon.Homfly.Polynomial
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Homfly.InvariantSpecialization
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.LinkPoly.MortonCromwell.StateSum

/-!
# The HOMFLY-PT polynomial separates the two cables

At `s = 2`, `v = s ^ (-4)` modulo `101` the value of the HOMFLY-PT polynomial on the closure of a
cabled word is a fixed nonzero multiple of its state sum, so links with the closures of the cables
of `conwayWord` and `kinoshitaTerasakaWord` as diagrams have different polynomials.

## Main results

* `LinkPoly.MortonCromwell.threeCable_closures_ne`
* `LinkPoly.MortonCromwell.threeCable_polynomial_ne`
-/

open scoped Manifold

namespace LinkPoly.MortonCromwell

attribute [local instance] prime_oneHundredOne

/-- The value of `v` at `s = 2`: the unit `2 ^ (-4)` modulo `101`. -/
noncomputable def specialV : (ZMod 101)ˣ :=
  Units.mk0 ((2 : ZMod 101) ^ 4)⁻¹ (inv_ne_zero (pow_ne_zero 4 two_ne_zero_mod))

/-- Both cabled words have exponent sum `3`. -/
theorem exponentSum_threeCable {w : List (Fin (4 - 1) × Bool)}
    (hw : w = conwayWord ∨ w = kinoshitaTerasakaWord) :
    Multiplicative.toAdd (Braid.BraidGroup.exponentSum 12
      (Braid.BraidGroup.mk 12 (FreeGroup.mk (threeCable w)))) = 3 := by
  rw [Braid.BraidGroup.toAdd_exponentSum_mk]
  rcases hw with rfl | rfl <;> decide +kernel

/-- The value of a function with the HOMFLY-PT relations at `s = 2`, `v = s ^ (-4)` on the closure
of a cabled word is a multiple of the state sum. -/
theorem apply_closure_threeCable {F : (Σ D : Diagram.PD, D.Orientation) → ZMod 101}
    (hF : IsHomflyPT specialV⁻¹ ((2 : ZMod 101) - 2⁻¹) F) {w : List (Fin (4 - 1) × Bool)}
    (hw : w = conwayWord ∨ w = kinoshitaTerasakaWord) :
    F ⟨Braid.closureDiagram (threeCable w), Braid.closureOrientation (threeCable w)⟩ =
      (specialV : ZMod 101) ^ ((3 : ℤ) - 11) * ((16 / ∑ i, letterWeightMod i) ^ 11)⁻¹ *
        ((∑ i, letterWeightMod i) ^ 12)⁻¹ * cableSum w := by
  let _ : Invertible (1 : ZMod 101) := invertibleOne
  have h := apply_closureDiagram_stateSum (N := 4) (2 : ZMod 101) two_ne_zero_mod specialV hF
    (by decide +kernel) letterWeightMod 16 (by decide +kernel) letterWeightMod_markov
    (by simp only [specialV, Units.val_mk0]; decide +kernel) 11 (threeCable w)
  rw [h, exponentSum_threeCable hw]
  rfl

/-- **The closures of the two cables have different values.** -/
theorem threeCable_closures_ne {F : (Σ D : Diagram.PD, D.Orientation) → ZMod 101}
    (hF : IsHomflyPT specialV⁻¹ ((2 : ZMod 101) - 2⁻¹) F) :
    F ⟨Braid.closureDiagram (threeCable conwayWord),
        Braid.closureOrientation (threeCable conwayWord)⟩ ≠
      F ⟨Braid.closureDiagram (threeCable kinoshitaTerasakaWord),
        Braid.closureOrientation (threeCable kinoshitaTerasakaWord)⟩ := by
  rw [apply_closure_threeCable hF (Or.inl rfl), apply_closure_threeCable hF (Or.inr rfl)]
  intro h
  have hD : (∑ i, letterWeightMod i) ≠ 0 := by decide +kernel
  refine cableSum_ne (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) h).symm
  · exact zpow_ne_zero _ (Units.ne_zero _)
  · exact inv_ne_zero (pow_ne_zero _ (div_ne_zero (by decide +kernel) hD))
  · exact inv_ne_zero (pow_ne_zero _ hD)

/-- **Links with the closures of the two cables as diagrams have different HOMFLY-PT
polynomials.** -/
theorem threeCable_polynomial_ne
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (hL : (Braid.closureDiagram (threeCable conwayWord)).IsDiagramOfSphere
      (Braid.closureOrientation (threeCable conwayWord)) L)
    (hL' : (Braid.closureDiagram (threeCable kinoshitaTerasakaWord)).IsDiagramOfSphere
      (Braid.closureOrientation (threeCable kinoshitaTerasakaWord)) L') :
    Homfly.polynomial L ≠ Homfly.polynomial L' := by
  have hz : ((2 : ZMod 101) - 2⁻¹) ≠ 0 := by decide +kernel
  let z : (ZMod 101)ˣ := Units.mk0 _ hz
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT specialV⁻¹ ((2 : ZMod 101) - 2⁻¹)
    (((2 : ZMod 101) - 2⁻¹)⁻¹ * (((specialV⁻¹ : (ZMod 101)ˣ) : ZMod 101) -
      ((specialV⁻¹⁻¹ : (ZMod 101)ˣ) : ZMod 101)))
    (by rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul])
  obtain ⟨Q, hQ, hQF⟩ := Homfly.exists_isHomflyPolynomial_of_isHomflyPT
    (isUnit_iff_ne_zero.2 hz).isRegular.left hF
  have hP := (Classical.choose_spec Homfly.exists_isHomflyPolynomial_laurent).map
    (Homfly.laurentHom specialV z)
    ((LaurentPolynomial.isUnit_T 1).map (Homfly.laurentHom specialV z)).isRegular.left
  have ea : Units.map (Homfly.laurentHom specialV z :
      LaurentPolynomial (LaurentPolynomial ℤ) →* ZMod 101) Homfly.laurentV⁻¹ = specialV⁻¹ := by
    rw [map_inv]
    refine congrArg _ (Units.ext ?_)
    show Homfly.laurentHom specialV z (LaurentPolynomial.C (LaurentPolynomial.T 1)) = _
    rw [Homfly.laurentHom_C_T, zpow_one]
  rw [ea, Homfly.laurentHom_T, zpow_one] at hP
  intro h
  have h1 := hQF 2 L ⟨Braid.closureDiagram (threeCable conwayWord),
    Braid.closureOrientation (threeCable conwayWord)⟩ hL
  have h2 := hQF 2 L' ⟨Braid.closureDiagram (threeCable kinoshitaTerasakaWord),
    Braid.closureOrientation (threeCable kinoshitaTerasakaWord)⟩ hL'
  have h3 : Q 2 L = Q 2 L' := by
    rw [hQ.ext hP]
    exact congrArg (Homfly.laurentHom specialV z) h
  exact threeCable_closures_ne hF (h1.symm.trans (h3.trans h2))

end LinkPoly.MortonCromwell
