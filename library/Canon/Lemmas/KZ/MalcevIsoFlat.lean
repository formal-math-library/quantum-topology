/-
The Knizhnik–Zamolodchikov form with values in the Drinfeld–Kohno Lie algebra is flat.
-/
import Canon.Lemmas.KZ.PureHolonomy
import Canon.Lemmas.KZ.HolonomyFormula.Series
import Canon.Topology.Knot.Kontsevich.KZOneForm

/-!
# Flatness in the Drinfeld–Kohno Lie algebra

At each configuration any two values of `(2πi)⁻¹ ∑ d log (z i - z j) t_ij` commute, each
`d log (z i - z j)` has near each configuration a logarithm as a primitive, and every part of the
Drinfeld–Kohno Lie algebra is finite-dimensional.

## Main results

* `KZ.lie_form_eq_zero`, `KZ.exists_log_primitive`.
* `ChordDiagram.DrinfeldKohnoLieAlgebra.finiteDimensional_gradedPart`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra
open scoped Topology

noncomputable section

namespace ChordDiagram.DrinfeldKohnoLieAlgebra

/-- Every part of the Drinfeld–Kohno Lie algebra is finite-dimensional. -/
theorem finiteDimensional_gradedPart (F : Type*) [Field F] [CharZero F] (n d : ℕ) :
    FiniteDimensional F (gradedPart F n d) := by
  have : FiniteDimensional F (HorizontalAlgebra.gradedPart F n d) :=
    FiniteDimensional.span_of_finite F
      ((List.finite_length_eq (Chord n) d).image (HorizontalAlgebra.ofWord F))
  exact FiniteDimensional.of_injective
    (LinearMap.codRestrict (HorizontalAlgebra.gradedPart F n d)
      ((toChords F n).toLinearMap.comp (gradedPart F n d).subtype)
      fun a => toChords_mem_gradedPart F a.2)
    fun a b h => Subtype.ext (toChords_injective F (congrArg Subtype.val h))

end ChordDiagram.DrinfeldKohnoLieAlgebra

namespace KZ

variable {n : ℕ}

/-- A sum over ordered pairs that vanishes on the diagonal, folded onto the pairs `i < j`. -/
theorem sum_increasingPair {M : Type*} [AddCommMonoid M] (g : Fin n → Fin n → M)
    (hd : ∀ i, g i i = 0) :
    ∑ p : Fin n × Fin n, g p.1 p.2 =
      ∑ q : IncreasingPair n, (g q.1.1 q.1.2 + g q.1.2 q.1.1) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ toIncreasing, Fintype.sum_option,
    Finset.sum_eq_zero (fun p hp => ?_), zero_add]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [filter_toIncreasing, Finset.sum_pair fun e => q.2.ne (Prod.ext_iff.1 e).1]
  · obtain ⟨a, b⟩ := p
    rw [Finset.mem_filter] at hp
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hp.2 (by simp [toIncreasing, h])
    · exact hd a
    · exact absurd hp.2 (by simp [toIncreasing, h, h.not_gt])

/-- The form in chord diagrams. -/
theorem toChords_form (z : KnizhnikZamolodchikov.configurationSpace n) (u : Fin n → ℂ) :
    toChords ℂ n (∑ a : IncreasingPair n, ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        KnizhnikZamolodchikov.oneForm a.1.1 a.1.2 a.2.ne z u) • gen ℂ a.1.1 a.1.2 a.2.ne) =
      ∑ p : Fin n × Fin n, pairForm p z.1 u • chordFamily ℂ n p.1 p.2 := by
  rw [sum_increasingPair (fun i j => pairForm (i, j) z.1 u • chordFamily ℂ n i j)
    (fun i => by simp [chordFamily]), map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, toChords_gen, chordFamily_of_ne ℂ n q.2.ne, chordFamily_of_ne ℂ n q.2.ne',
    HorizontalAlgebra.chord_comm ℂ q.1.2 q.1.1 q.2.ne', ← add_smul]
  refine congrArg (· • _) ?_
  rw [pairForm_apply, pairForm_apply, ← neg_sub (u q.1.1), ← neg_sub (z.1 q.1.1), neg_div_neg_eq]
  simp [KnizhnikZamolodchikov.oneForm]
  ring

/-- **Flatness.** Two values of the form at one configuration commute. -/
theorem lie_form_eq_zero (z : KnizhnikZamolodchikov.configurationSpace n) (u v : Fin n → ℂ) :
    ⁅(∑ a : IncreasingPair n, ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        KnizhnikZamolodchikov.oneForm a.1.1 a.1.2 a.2.ne z u) • gen ℂ a.1.1 a.1.2 a.2.ne :
        DrinfeldKohnoLieAlgebra ℂ n),
      ∑ a : IncreasingPair n, ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        KnizhnikZamolodchikov.oneForm a.1.1 a.1.2 a.2.ne z v) • gen ℂ a.1.1 a.1.2 a.2.ne⁆ = 0 := by
  refine toChords_injective ℂ ?_
  rw [LieHom.map_lie, toChords_form, toChords_form, map_zero, LieRing.of_associative_ring_bracket,
    sub_eq_zero]
  exact ((isAlgFlat_chordFamily n).comm z.1
    (fun i j h => by_contra fun e => z.2 i j e h) u v).eq

/-- Near each configuration a logarithm of `z i - z j` is a primitive of its form. -/
theorem exists_log_primitive (z : KnizhnikZamolodchikov.configurationSpace n) {i j : Fin n}
    (h : i ≠ j) : ∃ F : (Fin n → ℂ) → ℂ, ∀ᶠ w in 𝓝 z,
      HasFDerivAt F (KnizhnikZamolodchikov.oneForm i j h w) w.1 := by
  set L : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i -
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j with hL
  have hz : z.1 i - z.1 j ≠ 0 := sub_ne_zero.2 (z.2 i j h)
  set c : ℂ := (z.1 i - z.1 j)⁻¹ with hc
  refine ⟨fun w => Complex.log (c * L w), ?_⟩
  have hcont : Continuous fun w : KnizhnikZamolodchikov.configurationSpace n => c * L w.1 :=
    continuous_const.mul (L.continuous.comp continuous_subtype_val)
  have h1 : c * L z.1 = 1 := by simp [hL, hc, inv_mul_cancel₀ hz]
  filter_upwards [hcont.continuousAt.preimage_mem_nhds
    (Complex.isOpen_slitPlane.mem_nhds (h1.symm ▸ Complex.one_mem_slitPlane))] with w hw
  have hw' : w.1 i - w.1 j ≠ 0 := sub_ne_zero.2 (w.2 i j h)
  refine ((L.hasFDerivAt (x := w.1)).const_mul c |>.clog hw).congr_fderiv ?_
  ext u
  simp [KnizhnikZamolodchikov.oneForm, hL, hc]
  field_simp

end KZ

end
