import Canon.Lemmas.GroupTheory.MagnusCast
import Canon.Lemmas.Kontsevich.Milnor.TreeLevelCompare
import Canon.Lemmas.Kontsevich.MilnorFiniteType.IsotopyInvariance
import Canon.Lemmas.Kontsevich.MilnorFiniteType.WordExists

/-!
# Magnus expansions of the longitudes of string links

The Magnus expansions of words for the zero-framed longitudes of a string link are determined up to
the level of the words by the Milnor invariants, and so by the isotopy class.

## Main results

* `FurtherNotions.BracketedIntegral.magnus_sub_mem_degreeGE_of_fixedEndIsotopic`: isotopic string links.
* `FurtherNotions.BracketedIntegral.forall_magnus_sub_mem_degreeGE_iff`: the expansions agree exactly
  when the Milnor invariants do.
-/

open GradedCompletion
open FreeAlgebra (gradedPart)

namespace FurtherNotions.BracketedIntegral

variable {R : Type*} [CommRing R] [CharZero R]

/-- Two words have the same Magnus expansion up to the degree `k` exactly when their integer
coefficients on the non-empty words of length at most `k` agree. -/
theorem magnus_sub_mem_degreeGE_iff {X : Type*} {k : ℕ} {g g' : FreeGroup X} :
    (FreeGroup.magnus R X g : GradedCompletion (gradedPart R X)) - FreeGroup.magnus R X g' ∈
        degreeGE (gradedPart R X) (k + 1) ↔
      ∀ I : List X, I ≠ [] → I.length ≤ k →
        FreeAlgebra.wordCoeffL ℤ (FreeMonoid.ofList I) (FreeGroup.magnus ℤ X g :
            GradedCompletion (gradedPart ℤ X)) =
          FreeAlgebra.wordCoeffL ℤ (FreeMonoid.ofList I) (FreeGroup.magnus ℤ X g' :
            GradedCompletion (gradedPart ℤ X)) := by
  have e : ∀ g : FreeGroup X, FreeAlgebra.wordCoeffL ℤ (FreeMonoid.ofList [])
      (FreeGroup.magnus ℤ X g : GradedCompletion (gradedPart ℤ X)) = 1 := fun g => by
    rw [FreeAlgebra.wordCoeffL_apply_of_length (d := 0) rfl,
      FreeGroup.component_zero_eq_one (φ := FreeGroup.magnus ℤ X)
        (fun x => by rw [FreeGroup.component_magnus_of, if_pos rfl]) g]
    exact FreeAlgebra.repr_one_nil ℤ
  simp only [FreeAlgebra.mem_degreeGE_iff, map_sub, sub_eq_zero,
    FreeGroup.wordCoeffL_magnus_intCast R, Int.cast_inj]
  refine ⟨fun h I _ hI => h _ (Nat.lt_succ_of_le hI), fun h w hw => ?_⟩
  rcases eq_or_ne w (FreeMonoid.ofList []) with rfl | hne
  · rw [e, e]
  · exact h (FreeMonoid.toList w) hne (Nat.le_of_lt_succ hw)

variable {m : ℕ} {p : Fin m → ℝ} {T S : TangleB m 0}

/-- Words for the longitudes of isotopic string links have the same Magnus expansion up to their
level. -/
theorem magnus_sub_mem_degreeGE_of_fixedEndIsotopic
    {hT : T.IsStringLink p} {hS : S.IsStringLink p} (h : T.FixedEndIsotopic S) {k : ℕ} {j : Fin m}
    {w v : FreeGroup (Fin m)} (hw : hT.IsZeroFramedLongitudeWord k j w)
    (hv : hS.IsZeroFramedLongitudeWord k j v) :
    (FreeGroup.magnus R (Fin m) w : GradedCompletion (gradedPart R (Fin m))) -
      FreeGroup.magnus R (Fin m) v ∈ degreeGE (gradedPart R (Fin m)) (k + 1) :=
  magnus_sub_mem_degreeGE_iff.2 fun _ hI hIk =>
    (hw.isMilnorInvariant_wordCoeff hI hIk).eq_of_fixedEndIsotopic
      (hv.isMilnorInvariant_wordCoeff hI hIk)
      (fun _ hL => hL.exists_isZeroFramedLongitudeWord _ _) h

/-- The Magnus expansions of words for the longitudes of two string links agree up to the level of
the words exactly when the Milnor invariants do. -/
theorem forall_magnus_sub_mem_degreeGE_iff
    (hT : T.IsStringLink p) (hS : S.IsStringLink p) {k : ℕ} {w v : Fin m → FreeGroup (Fin m)}
    (hw : ∀ j, hT.IsZeroFramedLongitudeWord k j (w j))
    (hv : ∀ j, hS.IsZeroFramedLongitudeWord k j (v j)) :
    (∀ j, (FreeGroup.magnus R (Fin m) (w j) : GradedCompletion (gradedPart R (Fin m))) -
        FreeGroup.magnus R (Fin m) (v j) ∈ degreeGE (gradedPart R (Fin m)) (k + 1)) ↔
      ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length ≤ k →
        ∀ μ : ℤ, hT.IsMilnorInvariant I j μ ↔ hS.IsMilnorInvariant I j μ := by
  simp only [magnus_sub_mem_degreeGE_iff]
  refine ⟨fun h I j hI hIk μ => ?_, fun h j I hI hIk =>
    ((h I j hI hIk _).1 ((hw j).isMilnorInvariant_wordCoeff hI hIk)).eq
      ((hv j).isMilnorInvariant_wordCoeff hI hIk)⟩
  have h2 := (hw j).isMilnorInvariant_wordCoeff hI hIk
  have h3 := (hv j).isMilnorInvariant_wordCoeff hI hIk
  exact ⟨fun hμ => by rwa [hμ.eq h2, h j I hI hIk], fun hμ => by rwa [hμ.eq h3, ← h j I hI hIk]⟩

end FurtherNotions.BracketedIntegral
