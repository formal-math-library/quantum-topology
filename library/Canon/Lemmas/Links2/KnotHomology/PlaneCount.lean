/-
The signed count of the bigon of the plane.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.HeegaardFloer.BigonDifferential

/-!
# The signed count of the bigon of the plane

The real axis and the unit circle without the point `-i` have two common points and one rigid disk,
the bigon from `-1` to `1`.  For classes of one Maslov index, not zero, the signed count is `1` or
`-1` from `-1` to `1` if the class of the bigon is among them, and zero otherwise.

## Main results

* `Published2.KnotHomologyLemmas.signedCount_eq_zero`, `isUnit_signedCount`,
  `signedCount_eq_zero_of_not`: the counts.
-/

open Set HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis.Orientation

open scoped Manifold ContDiff

noncomputable section

namespace Published2.KnotHomologyLemmas

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
  (o : CoherentOrientation 𝒥 realAxisTorus puncturedCircleTorus)

/-- Between other generators than `-1` and `1`, in this order, classes of an index `m ≠ 0` count
nothing. -/
theorem signedCount_eq_zero {x y : ↥(realAxisTorus ∩ puncturedCircleTorus)}
    {P : WhitneyClass realAxisTorus puncturedCircleTorus (x : Fin 1 → ℂ) y → Prop}
    (h : ¬ (x = genMinus ∧ y = genPlus)) {m : ℤ} (hm : m ≠ 0)
    (hP : ∀ φ, P φ → HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -Complex.I}) φ m) :
    o.signedCount standardStructure x y P = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
  · exact if_neg fun hφ => hm ((hasClassMaslovIndex_same_iff _ φ m).1 (hP φ hφ))
  · exact absurd ⟨rfl, rfl⟩ h
  · split_ifs
    · erw [unparametrizedModuli_reversed_eq_empty φ]
      exact finsum_mem_empty
    · rfl
  · exact if_neg fun hφ => hm ((hasClassMaslovIndex_same_iff _ φ m).1 (hP φ hφ))

variable {P : WhitneyClass realAxisTorus puncturedCircleTorus (genMinus : Fin 1 → ℂ) genPlus → Prop}

/-- If the class of the bigon counts, the count from `-1` to `1` is `1` or `-1`. -/
theorem isUnit_signedCount
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥)
    (h : P bigonClass) : IsUnit (o.signedCount standardStructure genMinus genPlus P) := by
  obtain ⟨ε, hε, -⟩ := existsUnique_sign_bigon o hJ
  have hsum : o.signedCount standardStructure genMinus genPlus P =
      o.diskSign (x := genMinus) (y := genPlus) standardStructure bigonClass
        {w | IsTranslate (planeDisk bigonDisk) w} := by
    refine (finsum_eq_single _ bigonClass fun φ hφ => ?_).trans ((if_pos h).trans ?_)
    · split_ifs
      · erw [unparametrizedModuli_eq_empty_of_ne_bigonClass hφ]
        exact finsum_mem_empty
      · rfl
    · erw [unparametrizedModuli_bigonClass]
      exact finsum_mem_singleton
  rw [hsum, Int.isUnit_iff]
  refine (diskSign_eq o hε).symm ▸ ?_
  obtain ⟨-, -, -, -, r, b, hr, -, -, -, -, hb, -, rfl⟩ := hε
  exact o.sign_eq_one_or _ _ r b hJ hr.1 hb

/-- If the class of the bigon does not count, nothing counts from `-1` to `1`. -/
theorem signedCount_eq_zero_of_not (h : ¬ P bigonClass) :
    o.signedCount standardStructure genMinus genPlus P = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  by_cases hφ : φ = bigonClass
  · exact if_neg (hφ ▸ h)
  · split_ifs
    · erw [unparametrizedModuli_eq_empty_of_ne_bigonClass hφ]
      exact finsum_mem_empty
    · rfl

end Published2.KnotHomologyLemmas
