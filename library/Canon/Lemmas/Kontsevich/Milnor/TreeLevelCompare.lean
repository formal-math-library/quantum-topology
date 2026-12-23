/-
The integral modulo cycles of two string links and the Magnus expansions of their longitudes.
-/
import Canon.Lemmas.GroupTheory.MagnusCast
import Canon.Lemmas.Kontsevich.Milnor.AlgebraUniqueness
import Canon.Lemmas.Kontsevich.Milnor.MilnorCompare
import Canon.Lemmas.Kontsevich.Milnor.TreePart
import Canon.Tangle.MilnorInvariant

/-!
# The tree level of the Kontsevich integral and the Milnor invariants

For Morse string links with the same end points, the terms of the Kontsevich integral without
framing agree modulo cycles up to the degree `k` exactly when the Magnus expansions of words
representing the longitudes agree up to the degree `k`: the relation of the Kontsevich side
determines the terms from the series at the bottom ends and conversely, and the Milnor side
compares these series with the words.  Applied to one string link, this shows that its Milnor
invariants do not depend on the parallels and the words.

## Main results

* `Kontsevich.Milnor.forall_unframedTerm_sub_mem_cyclePart_iff_magnus`: the comparison.
* `Kontsevich.Milnor.magnus_sub_mem_degreeGE_of_isMorse`: two words for one
  longitude have the same Magnus expansion up to the level of the words.
* `TangleB.IsStringLink.IsMilnorInvariant.eq_wordCoeff`: the value of a Milnor invariant is the
  coefficient of any word of a sufficient level.
-/

open GradedCompletion

noncomputable section

namespace Kontsevich

namespace Milnor

open Jacobi Jacobi.Forest Jacobi.TangleSpace stringLinkIntegral

variable {m : ℕ} {p : Fin m → ℝ} {T T' : TangleB m 0}

/-- A Morse string link, compared with itself: the Magnus expansions over `ℂ` of two families of
words for its longitudes agree up to the level of the words. -/
theorem magnus_sub_mem_degreeGE_of_isMorse {k : ℕ} (hT : T.IsStringLink p) (hM : T.IsMorse)
    (w w' : Fin m → FreeGroup (Fin m)) (hw : ∀ j, hT.IsZeroFramedLongitudeWord k j (w j))
    (hw' : ∀ j, hT.IsZeroFramedLongitudeWord k j (w' j)) (j : Fin m) :
    (FreeGroup.magnus ℂ (Fin m) (w j) :
        GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) - FreeGroup.magnus ℂ (Fin m) (w' j) ∈
      degreeGE (FreeAlgebra.gradedPart ℂ (Fin m)) (k + 1) := by
  obtain ⟨M, Θ, ι, c, hMT, hML, hΘ, hc, -⟩ := exists_bottomValues hT hM
  exact (hc.bottomValue_sub_mem_degreeGE_iff hc hT hT hMT hMT hML hML hΘ hΘ w w' hw hw').1
    (fun j => by rw [sub_self]; exact Submodule.zero_mem _) j

/-- **The integral modulo cycles and the longitudes.**  For Morse string links with the same end
points and words for their zero-framed longitudes of level `k`, the terms of degree at most `k`
of the integrals without framing agree modulo cycles exactly when the Magnus expansions of the
words agree up to the degree `k`. -/
theorem forall_unframedTerm_sub_mem_cyclePart_iff_magnus {k : ℕ} (hT : T.IsStringLink p)
    (hT' : T'.IsStringLink p) (hM : T.IsMorse) (hM' : T'.IsMorse)
    (w w' : Fin m → FreeGroup (Fin m)) (hw : ∀ j, hT.IsZeroFramedLongitudeWord k j (w j))
    (hw' : ∀ j, hT'.IsZeroFramedLongitudeWord k j (w' j)) :
    (∀ d ≤ k, unframedTerm T d - unframedTerm T' d ∈
        cyclePart ℂ (fun _ : Fin m => SiteKind.interval)) ↔
      ∀ j, (FreeGroup.magnus ℂ (Fin m) (w j) :
          GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) -
        FreeGroup.magnus ℂ (Fin m) (w' j) ∈
          degreeGE (FreeAlgebra.gradedPart ℂ (Fin m)) (k + 1) := by
  obtain ⟨M, Θ, ι, c, hMT, hML, hΘ, hc, hKON⟩ := exists_bottomValues hT hM
  obtain ⟨M', Θ', ι', c', hMT', hML', hΘ', hc', hKON'⟩ := exists_bottomValues hT' hM'
  rw [forall_sub_mem_cyclePart_iff (a := fun j d => wordPart (M.bottomValue Θ j) d)
      (a' := fun j d => wordPart (M'.bottomValue Θ' j) d)
      (fun j => wordPart_bottomValue_zero hΘ hML j)
      (fun j => wordPart_bottomValue_zero hΘ' hML' j)
      (fun j => wordPart_bottomValue_one hΘ hML j) hKON hKON',
    ← hc.bottomValue_sub_mem_degreeGE_iff hc' hT hT' hMT hMT' hML hML' hΘ hΘ' w w' hw hw']
  refine forall_congr' fun j => ?_
  simp only [GradedCompletion.mem_degreeGE, map_sub, sub_eq_zero, component_ofSeriesCoeff]
  exact ⟨fun h d hd => h d (Nat.le_of_lt_succ hd), fun h d hd => h d (Nat.lt_succ_of_le hd)⟩

/-- Two words have the same Magnus expansion over `ℂ` up to the degree `k` exactly when their
integer coefficients on the words of length at most `k` agree. -/
theorem magnus_sub_mem_degreeGE_iff_int {k : ℕ} (g g' : FreeGroup (Fin m)) :
    (FreeGroup.magnus ℂ (Fin m) g : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) -
        FreeGroup.magnus ℂ (Fin m) g' ∈ degreeGE (FreeAlgebra.gradedPart ℂ (Fin m)) (k + 1) ↔
      ∀ I : List (Fin m), I.length ≤ k →
        FreeAlgebra.wordCoeffL ℤ (FreeMonoid.ofList I) (FreeGroup.magnus ℤ (Fin m) g :
            GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))) =
          FreeAlgebra.wordCoeffL ℤ (FreeMonoid.ofList I) (FreeGroup.magnus ℤ (Fin m) g' :
            GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))) := by
  rw [sub_mem_degreeGE_iff_seriesCoeff]
  refine forall_congr' fun I => ?_
  simp only [seriesCoeff_eq_wordCoeffL, FreeGroup.wordCoeffL_magnus_intCast ℂ, Int.cast_inj,
    Nat.lt_succ_iff]

end Milnor

end Kontsevich

namespace TangleB.IsStringLink

variable {m : ℕ} {p : Fin m → ℝ} {T : TangleB m 0} {hT : T.IsStringLink p}

/-- A word for a longitude of level `k` is one of every smaller level. -/
theorem IsZeroFramedLongitudeWord.mono {k k' : ℕ} {j : Fin m} {w : FreeGroup (Fin m)}
    (hw : hT.IsZeroFramedLongitudeWord k j w) (hk : k' ≤ k) :
    hT.IsZeroFramedLongitudeWord k' j w := by
  obtain ⟨h1, d, c, hc, h2⟩ := hw
  exact ⟨h1, d, c, hc, Subgroup.lowerCentralSeries_antitone _ hk h2⟩

/-- For a Morse string link the value of Milnor's invariant on `I` and `j` is the coefficient on
`I` of any word for the zero-framed longitude of the `j`-th string of level at least the length
of `I`, provided every string has such words. -/
theorem IsMilnorInvariant.eq_wordCoeff (hM : T.IsMorse) {I : List (Fin m)} {j : Fin m} {μ : ℤ}
    (h : hT.IsMilnorInvariant I j μ) {k : ℕ} (hk : I.length ≤ k)
    {w : Fin m → FreeGroup (Fin m)} (hw : ∀ i, hT.IsZeroFramedLongitudeWord k i (w i)) :
    μ = FreeAlgebra.wordCoeffL ℤ (FreeMonoid.ofList I) (FreeGroup.magnus ℤ (Fin m) (w j) :
      GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))) := by
  obtain ⟨-, k', v, hk', hv, rfl⟩ := h
  -- both words are words of the level of `I`
  have key := Kontsevich.Milnor.magnus_sub_mem_degreeGE_of_isMorse hT hM
    (Function.update w j v) w (k := I.length)
    (fun i => by
      rcases eq_or_ne i j with rfl | hi
      · rw [Function.update_self]
        exact hv.mono hk'
      · rw [Function.update_of_ne hi]
        exact (hw i).mono hk)
    (fun i => (hw i).mono hk) j
  rw [Function.update_self] at key
  have e := (Kontsevich.Milnor.magnus_sub_mem_degreeGE_iff_int _ _).1 key I le_rfl
  rw [← e, FreeAlgebra.wordCoeffL_apply_of_length (w := FreeMonoid.ofList I) rfl]
  rfl

/-- The coefficient on a non-empty `I` of a word of a level at least the length of `I` is a value
of Milnor's invariant. -/
theorem IsZeroFramedLongitudeWord.isMilnorInvariant_wordCoeff {k : ℕ} {j : Fin m}
    {w : FreeGroup (Fin m)} (hw : hT.IsZeroFramedLongitudeWord k j w) {I : List (Fin m)}
    (hI : I ≠ []) (hk : I.length ≤ k) :
    hT.IsMilnorInvariant I j (FreeAlgebra.wordCoeffL ℤ (FreeMonoid.ofList I)
      (FreeGroup.magnus ℤ (Fin m) w : GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m)))) :=
  ⟨hI, k, w, hk, hw, by
    rw [FreeAlgebra.wordCoeffL_apply_of_length (w := FreeMonoid.ofList I) rfl]; rfl⟩

end TangleB.IsStringLink

end
