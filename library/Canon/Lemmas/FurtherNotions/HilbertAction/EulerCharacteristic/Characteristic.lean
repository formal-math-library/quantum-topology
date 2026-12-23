/-
The equivariant Euler characteristic of the sheaves on the Hilbert schemes of the plane.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.GenericParameters
import Canon.Lemmas.FurtherNotions.HilbertAction.EulerCharacteristic.Additivity

/-!
# The equivariant Euler characteristic

The parts of one degree of the cohomology of a coherent sheaf on the Hilbert scheme have finite
dimension.  The alternating sum of their characters is a formal series, and the equivariant Euler
characteristic is its value.  It is an additive function of the coherent sheaves.

## Main definitions and results

* `Supplements.HilbertKTheory.eulerCharacteristic q t F`: the equivariant Euler characteristic.
* `Supplements.HilbertKTheory.hasCharacter_eulerCharacteristic`: it is the value of the series.
* `Supplements.HilbertKTheory.isAdditive_eulerCharacteristic`: it is additive.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site GradedModule Degree

variable {n : ℕ} {F G : Site {n} ⥤ ModuleCat.{0} ℂ} {K : Type*} [Field K] {q t : K}

/-- The Euler characteristic of a twist. -/
theorem eulerDimension_twist {w : ℤ × ℤ} (e : G ≅ shift w ⋙ F) :
    eulerDimension G = mulSeries (.single (-w) 1) (eulerDimension F) := funext fun v => by
  rw [mulSeries_single, one_mul, sub_neg_eq_add]
  refine finsum_congr fun i => congrArg _ (congrArg Nat.cast ?_)
  exact ((cohomologyIso e i ≪≫ cohomologyShiftIso F w i).app ⟨v⟩).toLinearEquiv.finrank_eq

variable [CharZero K]

/-- **The character of the cohomology has a value.** -/
theorem exists_hasCharacter_cohomology (hqt : AlgebraicIndependent ℚ ![q, t]) (hF : IsCoherent F)
    (i : ℕ) : ∃ x, HasCharacter q t (dimension (cohomology i F)) x := by
  classical
  refine exists_hasCharacter finite_basePiece (hqt.ne_zero 0) (hqt.ne_zero 1)
    (ε := MvPolynomial.aeval 0) (Finset.univ.image MvPolynomial.X) ∅ ?_ ?_
    ⟨hF.isFinite_cohomology i, by simp⟩
  · simp
  · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.union_empty,
      Set.forall_mem_range]
    refine fun p => ⟨by simp, baseDegree p, MvPolynomial.isWeightedHomogeneous_X _ _ _, fun h => ?_⟩
    obtain ⟨h1, h2⟩ := FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hqt h
    obtain ⟨a, k⟩ := p
    fin_cases a <;> simp [baseDegree, axis, degree] at h1 h2 <;> omega

theorem exists_hasCharacter_eulerDimension (hqt : AlgebraicIndependent ℚ ![q, t])
    (hF : IsCoherent F) : ∃ x, HasCharacter q t (eulerDimension F) x := by
  choose x hx using exists_hasCharacter_cohomology hqt hF
  have h : eulerDimension F = ∑ i ∈ Finset.range (Fintype.card (Frame n)),
      (-1) ^ i • dimension (cohomology i F) := funext fun w => by
    rw [eulerDimension_eq_sum, Finset.sum_apply]
    rfl
  rw [h]
  exact ⟨_, .sum (hqt.ne_zero 0) (hqt.ne_zero 1) fun i _ => (hx i).smul _⟩

open Classical in
variable (q t) in
/-- The **equivariant Euler characteristic** of a coherent sheaf: the value of the alternating sum
of the characters of its cohomology. -/
def eulerCharacteristic (F : Site {n} ⥤ ModuleCat.{0} ℂ) : K :=
  if h : ∃ x, HasCharacter q t (eulerDimension F) x then h.choose else 0

theorem hasCharacter_eulerCharacteristic (hqt : AlgebraicIndependent ℚ ![q, t])
    (hF : IsCoherent F) : HasCharacter q t (eulerDimension F) (eulerCharacteristic q t F) := by
  have h := exists_hasCharacter_eulerDimension hqt hF
  rw [eulerCharacteristic, dif_pos h]
  exact h.choose_spec

/-- **The equivariant Euler characteristic is additive.** -/
theorem isAdditive_eulerCharacteristic (hqt : AlgebraicIndependent ℚ ![q, t]) :
    IsAdditive q t (eulerCharacteristic q t (n := n)) where
  eq_add hF hG hH f g w h := by
    refine (hasCharacter_eulerCharacteristic hqt hG).unique (hqt.ne_zero 0) (hqt.ne_zero 1) ?_
    rw [eulerDimension_add hF hG hH f g w h]
    exact (hasCharacter_eulerCharacteristic hqt hF).add (hqt.ne_zero 0) (hqt.ne_zero 1)
      (hasCharacter_eulerCharacteristic hqt hH)
  eq_smul {F G} hF hG w e := by
    refine (hasCharacter_eulerCharacteristic hqt hG).unique (hqt.ne_zero 0) (hqt.ne_zero 1) ?_
    have h := (hasCharacter_eulerCharacteristic hqt hF).mulSeries (hqt.ne_zero 0) (hqt.ne_zero 1)
      (.single (-w) 1)
    rwa [← eulerDimension_twist e, laurentValue_single, Int.cast_one, one_mul, Prod.fst_neg,
      Prod.snd_neg, neg_neg, neg_neg] at h

end Supplements.HilbertKTheory

end
