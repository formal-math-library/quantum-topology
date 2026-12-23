import Canon.Lemmas.FoamCategories.KRSS.ColouredFinite
import Canon.Lemmas.FoamCategories.KRSS.TrefoilTwoRanks
import Canon.Lemmas.FoamCategories.KRSS.ZeroRowClass

/-!
# The trefoil in the colour two

In the colour two the word `σ ^ 3` on two strands has classes of Hochschild degree zero in the
tridegrees `(-14, 0, 14)`, `(-8, 0, 10)`, `(-6, 0, 8)` and `(-2, 0, 6)`. Normalised they are
`a⁻⁴ q⁴ t⁻⁴`, `a⁻⁴ q⁻² t⁻²`, `a⁻⁴ q⁻⁴ t⁻²` and `a⁻⁴ q⁻⁸`: the symmetric colouring, whose
exponents of `q` are the negatives of those of the exterior colouring.

## Main results

* `FoamCat.nontrivial_trefoilTwo`.
* `FoamCat.colouredMonomial_trefoilTwo`.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer KnotsQuivers

/-- The two-cable of `σ ^ 3` is the word of the two-cable of the trefoil. -/
theorem cableWord_trefoilTwo :
    cableWord 2 (List.replicate 3 ((0 : Fin (2 - 1)), true)) =
      word (2 * 2) KFamily.trefoilTwoWord := by
  decide

/-- The coloured complex of a word whose cable is the word of `u` has the homology of the complex
of `u` with the symmetrizer on the first strands, moved by the exponent sum. -/
theorem nonempty_linearEquiv_HHH_colouredComplex (fam : KFamily ℚ) {n r : ℕ}
    (w : List (Fin (n - 1) × Bool)) (u : List (ℕ × Bool)) (h : cableWord r w = word (n * r) u)
    {N : ℕ} (hN : n * r = N) {e₀ : ℤ} (he : wordExp (word N u) = e₀) (a j b : ℤ) :
    Nonempty (HHH (fam.hmComplex r N u) (a + e₀) j (b - e₀) ≃ₗ[ℚ]
      HHH (colouredComplex fam.KE r w) a j b) := by
  subst hN he
  obtain ⟨e⟩ := fam.nonempty_linearEquiv_HHH_hmComplex r (n * r) u
    (a + wordExp (word (n * r) u)) j (b - wordExp (word (n * r) u))
  rw [add_sub_cancel_right, sub_add_cancel, ← h] at e
  rw [← h]
  exact ⟨e⟩

/-- The triply graded homology of the coloured complex of the trefoil in the colour two, in
Hochschild degree zero. -/
theorem finrank_HHH_trefoilTwo (fam : KFamily ℚ) (a b : ℤ) :
    Module.Finite ℚ (HHH (colouredComplex fam.KE 2
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) a 0 b) ∧
      Module.finrank ℚ (HHH (colouredComplex fam.KE 2
          (List.replicate 3 ((0 : Fin (2 - 1)), true))) a 0 b) =
        KFamily.symmetrizerRank 4 (a + 2) (b - 2) + KFamily.symmetrizerRank 3 a (b - 2) +
          (KFamily.symmetrizerRank 3 (a + 2) (b - 4) +
            KFamily.symmetrizerRank 2 a (b - 4)) := by
  obtain ⟨hE, hr⟩ := fam.finrank_trefoilTwo_zero
  have hw : wordExp (word 4 KFamily.trefoilTwoWord) = 12 := by
    simp [wordExp, word, KFamily.trefoilTwoWord, KFamily.blockTwoWord]
  obtain ⟨e⟩ := nonempty_linearEquiv_HHH_colouredComplex fam
    (List.replicate 3 ((0 : Fin (2 - 1)), true)) KFamily.trefoilTwoWord cableWord_trefoilTwo
    (N := 4) (by norm_num) hw a 0 b
  obtain ⟨-, hfin, -⟩ := hE (a + 12) 0 (b - 12)
  refine ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans ((hr _ _).trans ?_)⟩
  ring_nf

/-- In the colour two, for every family of symmetrizers, the trefoil has classes in four
tridegrees of Hochschild degree zero. -/
theorem nontrivial_trefoilTwo {S : (l : ℕ) → BimoduleComplex ℚ l} (hS : IsSymmetrizerFamily S)
    {x : ℤ × ℤ} (hx : x ∈ [(-14, 14), (-8, 10), (-6, 8), (-2, 6)]) :
    Nontrivial (ReducedBlockHomology (colouredComplex S 2
      (List.replicate 3 ((0 : Fin (2 - 1)), true))) 2 x.1 0 x.2) := by
  obtain ⟨fam, hfam, hfree⟩ := exists_kFamily_isSymmetrizerFamily ℚ
  obtain ⟨e⟩ := reducedBlockHomology_equiv_of_isSymmetrizerFamily hS hfam (r := 2) one_le_two
    (n := 2) one_le_two (List.replicate 3 ((0 : Fin (2 - 1)), true)) x.1 0 x.2
  have := (finrank_HHH_trefoilTwo fam x.1 x.2).1
  have := (finrank_HHH_trefoilTwo fam (x.1 - 2) x.2).1
  have hF : (colouredComplex fam.KE 2
      (List.replicate 3 ((0 : Fin (2 - 1)), true))).RightFreeUpToHtpy :=
    rightFreeUpToHtpy_colouredComplex (K := fam.KE) (r := 2) ((hfree 2).shift _ _) one_le_two _
  have : Nontrivial (ReducedBlockHomology (colouredComplex fam.KE 2
      (List.replicate 3 ((0 : Fin (2 - 1)), true))) 2 x.1 0 x.2) := by
    refine nontrivial_reducedBlockHomology_zero
      hF (by norm_num) 2
      ((Module.finrank_pos_iff (R := ℚ)).1 ?_) ((Module.finrank_zero_iff (R := ℚ)).1 ?_)
    · rw [(finrank_HHH_trefoilTwo fam x.1 x.2).2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    · rw [(finrank_HHH_trefoilTwo fam (x.1 - 2) x.2).2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
  exact e.toEquiv.nontrivial

/-- The monomials of these classes. -/
theorem colouredMonomial_trefoilTwo :
    colouredMonomial 2 3 2 (-14) 0 14 =
        AQTField.a ^ (-4 : ℤ) * AQTField.q ^ (4 : ℤ) * AQTField.t ^ (-4 : ℤ) ∧
      colouredMonomial 2 3 2 (-8) 0 10 =
        AQTField.a ^ (-4 : ℤ) * AQTField.q ^ (-2 : ℤ) * AQTField.t ^ (-2 : ℤ) ∧
      colouredMonomial 2 3 2 (-6) 0 8 =
        AQTField.a ^ (-4 : ℤ) * AQTField.q ^ (-4 : ℤ) * AQTField.t ^ (-2 : ℤ) ∧
      colouredMonomial 2 3 2 (-2) 0 6 =
        AQTField.a ^ (-4 : ℤ) * AQTField.q ^ (-8 : ℤ) * AQTField.t ^ (0 : ℤ) := by
  simp [colouredMonomial]

end FoamCat
