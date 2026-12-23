/-
G(3), F(4) and D(2,1;α) are the simple Lie superalgebras with certain Chevalley generators.
-/
import Canon.Lemmas.ComparisonTheorems.BasicClassical.DTwoOneDatum
import Canon.Lemmas.LieSuper.Kac.ExceptionalDatum
import Canon.Lemmas.LieSuper.Ladder.Equiv

/-!
# `G(3)`, `F(4)` and `D(2,1;α)` by their Cartan matrices

Over an algebraically closed field of characteristic zero the notions `IsGThree` and `IsFFour`,
which are given by formulas for the bracket, are those of the classification: they hold for the
simple Lie superalgebras with Chevalley generators for one Cartan matrix.  The same is true of
`IsDTwoOneAlpha` over any field of characteristic zero, for `α` other than `0` and `-1`.

* `LieSuperalgebraB.isGThree_iff_isSimple`, `LieSuperalgebraB.isFFour_iff_isSimple`
* `LieSuperalgebraB.isDTwoOneAlpha_iff_isSimple`
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L}

/-- For `α` other than `0` and `-1`, a Lie superalgebra is **`D(2,1;α)`** exactly when it is simple
and has Chevalley generators, the first of them odd, whose matrix is Kac's Cartan matrix of
`D(2,1;α)` up to a rescaling of its rows. -/
theorem isDTwoOneAlpha_iff_isSimple {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ -1) : g.IsDTwoOneAlpha α ↔
    g.IsSimple ∧ ∃ d : g.CartanDatum (Fin 3),
      d.HasGram !![0, 1, α; -1, 2, 0; -1, 0, 2] (parityAt 3 0) := by
  have hσ : 1 + α + -1 + -α = 0 := by ring
  have h₁' : 1 + α ≠ 0 := fun h => h₁ (by linear_combination h)
  constructor
  · intro h
    have hi := (dTwoOne_isSubquotientOf _ _ _ hσ).isIsomorphic h
    obtain ⟨d, hp, c, hc, hA⟩ := ComparisonTheorems.BasicClassical.exists_cartanDatum_dTwoOne hσ h₁'
      (neg_ne_zero.2 one_ne_zero) (neg_ne_zero.2 h₀)
    obtain ⟨d', hA', hp'⟩ := d.exists_of_isIsomorphic hi
    refine ⟨(dTwoOne_isSimple two_ne_zero _ _ _ hσ h₁' (neg_ne_zero.2 one_ne_zero)
      (neg_ne_zero.2 h₀)).of_isIsomorphic hi, d', hp'.trans hp, fun i => c i * ![1, -1, -α] i,
      fun i => mul_ne_zero (hc i) (by fin_cases i <;> simp [h₀]), fun i j => ?_⟩
    rw [hA', hA, mul_assoc]
    congr 1
    fin_cases i <;> fin_cases j <;> simp [gramDTwoOne]
    ring
  · rintro ⟨hs, d, hp, c, hc, hA⟩
    have hG : d.HasGram (gramDTwoOne 1 α) (parityAt 3 0) := by
      refine ⟨hp, fun i => c i * ![-1, 1, α⁻¹] i,
        fun i => mul_ne_zero (hc i) (by fin_cases i <;> simp [h₀]), fun i j => ?_⟩
      rw [hA, mul_assoc]
      congr 1
      fin_cases i <;> fin_cases j <;> simp [gramDTwoOne, h₀]
      field_simp
    simpa using (ComparisonTheorems.BasicClassical.isDTwoOneAlpha_of_hasGram one_ne_zero h₀ h₁' d hs
      hG).2.2

variable [IsAlgClosed K]

/-- A Lie superalgebra is **`G(3)`** exactly when it is simple and has Chevalley generators, the
first of them odd, whose matrix is `gramG` up to a rescaling of its rows. -/
theorem isGThree_iff_isSimple : g.IsGThree ↔
    g.IsSimple ∧ ∃ d : g.CartanDatum (Fin 3), d.HasGram (gramG K) (parityAt 3 0) :=
  ⟨fun h => ⟨(gThree_isSimple K).of_isIsomorphic ((gThree_isGThree K).isIsomorphic h),
    h.exists_cartanDatum⟩, fun ⟨hs, d, hd⟩ => d.isGThree_of_hasGram hs hd⟩

/-- A Lie superalgebra is **`F(4)`** exactly when it is simple and has Chevalley generators, the
first of them odd, whose matrix is `gramF` up to a rescaling of its rows. -/
theorem isFFour_iff_isSimple : g.IsFFour ↔
    g.IsSimple ∧ ∃ d : g.CartanDatum (Fin 4), d.HasGram (gramF K) (parityAt 4 0) :=
  ⟨fun h => ⟨(fFour_isSimple K).of_isIsomorphic (IsSubquotientOf.isIsomorphic (fFour_isFFour K) h),
    h.exists_cartanDatum⟩, fun ⟨hs, d, hd⟩ => d.isFFour_of_hasGram hs hd⟩

end LieSuperalgebraB
