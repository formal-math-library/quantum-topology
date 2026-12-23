/-
The tree part of the logarithm of the integral and the Milnor invariants determine each other.
-/
import Canon.Lemmas.Kontsevich.Milnor.LogTreeCongruence
import Canon.Lemmas.Kontsevich.Milnor.TreeLevelVanish

/-!
# The tree part and the Milnor invariants

For Morse string links all of whose longitudes have words of every level, the tree parts of the
logarithm of the Kontsevich integral in the degrees up to `k` and the Milnor invariants of length
at most `k + 1` determine each other, and the vanishing of these invariants below a length makes
the logarithm of `Z^t` vanish in the degrees below it.

## Main results

* `Kontsevich.forall_component_log_sub_mem_iff_isMilnorInvariant_iff_of_exists_word`: the
  equivalence up to a degree.
* `Kontsevich.component_log_mem_cyclePart_of_isMilnorInvariant_zero`: the vanishing.
-/

open GradedCompletion Jacobi Jacobi.TangleSpace

noncomputable section

namespace Kontsevich

open stringLinkIntegral

variable {m : ℕ} {p : Fin m → ℝ} {T T' : TangleB m 0}

/-- For Morse string links whose longitudes have words of level `k`, the logarithms agree up to the
degree `k`, modulo diagrams with a cycle, exactly when the Milnor invariants of length at most
`k + 1` agree. -/
theorem forall_component_log_sub_mem_iff_isMilnorInvariant_iff_of_exists_word {k : ℕ}
    (hT : T.IsStringLink p) (hT' : T'.IsStringLink p) (hM : T.IsMorse) (hM' : T'.IsMorse)
    (hw : ∀ j, ∃ w, hT.IsZeroFramedLongitudeWord k j w)
    (hw' : ∀ j, ∃ w, hT'.IsZeroFramedLongitudeWord k j w) :
    (∀ n ≤ k, component _ n (log (stringLinkIntegral T 0)) -
        component _ n (log (stringLinkIntegral T' 0)) ∈ cyclePart ℂ _) ↔
      ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length ≤ k →
        ∀ μ : ℤ, hT.IsMilnorInvariant I j μ ↔ hT'.IsMilnorInvariant I j μ := by
  choose w hw using hw
  choose w' hw' using hw'
  rw [forall_component_log_sub_mem_cyclePart_iff,
    Milnor.forall_unframedTerm_sub_mem_cyclePart_iff_magnus hT hT' hM hM' w w' hw hw']
  simp only [Milnor.magnus_sub_mem_degreeGE_iff_int]
  constructor
  · intro h I j hI hIk μ
    refine ⟨fun hμ => ?_, fun hμ => ?_⟩
    · rw [hμ.eq_wordCoeff hM hIk hw, h j I hIk]
      exact (hw' j).isMilnorInvariant_wordCoeff hI hIk
    · rw [hμ.eq_wordCoeff hM' hIk hw', ← h j I hIk]
      exact (hw j).isMilnorInvariant_wordCoeff hI hIk
  · intro h j I hIk
    rcases eq_or_ne I [] with rfl | hne
    · have e : ∀ g : FreeGroup (Fin m), FreeAlgebra.wordCoeffL ℤ (FreeMonoid.ofList [])
          (FreeGroup.magnus ℤ (Fin m) g : GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))) =
          1 := fun g => by
        rw [FreeAlgebra.wordCoeffL_apply_of_length (w := FreeMonoid.ofList []) (d := 0) rfl,
          FreeGroup.component_zero_eq_one (φ := FreeGroup.magnus ℤ (Fin m))
            (fun x => by rw [FreeGroup.component_magnus_of, if_pos rfl]) g]
        exact FreeAlgebra.repr_one_nil ℤ
      rw [e, e]
    · exact ((h I j hne hIk _).1 ((hw j).isMilnorInvariant_wordCoeff hne hIk)).eq_wordCoeff hM'
        hIk hw'

/-- For a Morse string link whose longitudes have words of level `K`, if its Milnor invariants
`μ(I j)` with `I` of length at most `K` vanish, then so does, modulo the diagrams with a cycle,
the logarithm for disjoint union of every series that represents `Z^t`, in the degrees at most
`K`. -/
theorem component_log_mem_cyclePart_of_isMilnorInvariant_zero {K : ℕ} (hT : T.IsStringLink p)
    (hM : T.IsMorse) (hw : ∀ j, ∃ w, hT.IsZeroFramedLongitudeWord K j w)
    (hμ : ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length ≤ K → hT.IsMilnorInvariant I j 0)
    {z : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))}
    (hz : ∀ n, IsIntegralTreePart T n (component _ n z)) {d : ℕ} (hd : d ≤ K) :
    component _ d (log z) ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk) := by
  choose w hw using hw
  refine component_log_mem_cyclePart_of_unframedTerm (k := K + 1) (fun n hn0 hn => ?_) hz
    (Nat.lt_succ_of_le hd)
  exact Milnor.unframedTerm_mem_cyclePart_of_magnus hT hM w hw
    (fun I j hI hIK => ((hμ I j hI hIK).eq_wordCoeff hM hIK hw).symm) hn0 (Nat.le_of_lt_succ hn)

end Kontsevich

end
