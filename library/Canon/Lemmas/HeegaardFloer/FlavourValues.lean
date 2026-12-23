/-
The homology of each flavour of a complex with one generator and no differential.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour

/-!
# One generator, no differential

When a complex has one generator and no disk is counted, its homology of a flavour with levels
`L` is free on `L` over the ground ring, and the variable carries the level `i + 1` to the level
`i`.  For the levels `i < 0` this is the free module of rank one over the polynomials.

## Main results

* `HeegaardFloer.FlavourValues.exists_addEquiv`: the homology is free on the levels.
* `HeegaardFloer.FlavourValues.exists_linearEquiv_minus`: on the negative levels it is `R[X]`.
-/

open scoped Polynomial
open Polynomial

namespace HeegaardFloer.FlavourValues

variable {R : Type*} [CommRing R] {G : Type*} [Unique G] {L : Set ℤ} {c : G → G → ℤ → R}

/-- The homology of one generator without differential is free on the levels, the scalars acting
as scalars and the variable lowering the level by one. -/
theorem exists_addEquiv (hc : ∀ x y n, c x y n = 0) :
    ∃ Φ : levelHomology c L ≃+ (L →₀ R),
      (∀ (r : R) (v : levelHomology c L), Φ ((C r : R[X]) • v) = r • Φ v) ∧
      ∀ (v : levelHomology c L) (i : L),
        (∀ h : (i : ℤ) + 1 ∈ L, Φ ((X : R[X]) • v) i = Φ v ⟨(i : ℤ) + 1, h⟩) ∧
        ((i : ℤ) + 1 ∉ L → Φ ((X : R[X]) • v) i = 0) := by
  classical
  have hδ : levelDifferential c L = 0 :=
    Finsupp.lhom_ext fun p r => by simp [levelDifferential, hc]
  have hcyc : stableCycles (lowerLevel R G L) (levelDifferential c L) = ⊤ :=
    eq_top_iff.2 fun v _ P => by rw [hδ]; rfl
  have hbd : (Submodule.span R[X] (Module.AEval'.of (lowerLevel R G L) ''
      (LinearMap.range (levelDifferential c L) : Set _))).submoduleOf
        (stableCycles (lowerLevel R G L) (levelDifferential c L)) = ⊥ := by
    have h0 : Submodule.span R[X] (Module.AEval'.of (lowerLevel R G L) ''
        (LinearMap.range (levelDifferential c L) : Set _)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨u, hu, rfl⟩
      rw [hδ, LinearMap.range_zero] at hu
      rw [show u = 0 from hu, map_zero]
    rw [h0]
    exact Submodule.ker_subtype _
  let e : levelHomology c L ≃ₗ[R[X]] Module.AEval' (lowerLevel R G L) :=
    (Submodule.quotEquivOfEqBot _ hbd).trans
      ((LinearEquiv.ofEq _ _ hcyc).trans Submodule.topEquiv)
  let d : (G × L →₀ R) ≃ₗ[R] (L →₀ R) := Finsupp.domLCongr (Equiv.uniqueProd L G)
  have hd : ∀ (w : G × L →₀ R) (i : L), d w i = w (default, i) := fun w i => by
    simp [d, Finsupp.domLCongr]
  refine ⟨e.toAddEquiv.trans ((Module.AEval'.of (lowerLevel R G L)).symm.trans d).toAddEquiv,
    fun r v => ?_, fun v i => ?_⟩
  · change d ((Module.AEval'.of _).symm (e ((C r : R[X]) • v))) = r •
        d ((Module.AEval'.of _).symm (e v))
    rw [map_smul, Module.AEval.C_smul, map_smul, map_smul]
  · change (∀ h, d ((Module.AEval'.of _).symm (e ((X : R[X]) • v))) i =
        d ((Module.AEval'.of _).symm (e v)) ⟨_, h⟩) ∧
      ((i : ℤ) + 1 ∉ L → d ((Module.AEval'.of _).symm (e ((X : R[X]) • v))) i = 0)
    rw [map_smul, Module.AEval.of_symm_X_smul, Module.End.smul_def]
    simp only [hd]
    generalize (Module.AEval'.of (lowerLevel R G L)).symm (e v) = w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, Finsupp.add_apply]
      exact ⟨fun h => by rw [ha.1 h, hb.1 h], fun h => by rw [ha.2 h, hb.2 h, add_zero]⟩
    | single p r =>
      obtain ⟨x, j⟩ := p
      obtain rfl : x = default := Subsingleton.elim _ _
      simp only [lowerLevel, Finsupp.linearCombination_single]
      by_cases hj : (j : ℤ) - 1 ∈ L
      · rw [dif_pos hj, Finsupp.smul_single, smul_eq_mul, mul_one]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · by_cases hij : (i : ℤ) + 1 = j
          · have hi : i = ⟨(j : ℤ) - 1, hj⟩ := Subtype.ext (show (i : ℤ) = (j : ℤ) - 1 by omega)
            subst hi
            have : (⟨(j : ℤ) - 1 + 1, h⟩ : L) = j := Subtype.ext (by simp)
            simp
          · rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne]
            · simpa [Subtype.ext_iff] using hij
            · simp only [ne_eq, Prod.mk.injEq, Subtype.ext_iff, true_and]
              omega
        · rw [Finsupp.single_eq_of_ne]
          simp only [ne_eq, Prod.mk.injEq, Subtype.ext_iff, true_and]
          intro e
          exact h (by rw [show (i : ℤ) + 1 = j by omega]; exact j.2)
      · rw [dif_neg hj, smul_zero]
        refine ⟨fun h => ?_, fun _ => rfl⟩
        rw [Finsupp.single_eq_of_ne]
        · rfl
        · simp only [ne_eq, Prod.mk.injEq, Subtype.ext_iff, true_and]
          intro e
          exact hj (by rw [show (j : ℤ) - 1 = i by omega]; exact i.2)

/-- On the negative levels the homology of one generator without differential is the free module
of rank one over the polynomials. -/
theorem exists_linearEquiv_minus {c : G → G → ℤ → R} (hc : ∀ x y n, c x y n = 0) :
    Nonempty (levelHomology c Flavour.minus.levels ≃ₗ[R[X]] R[X]) := by
  classical
  obtain ⟨Φ, hC, hX⟩ := exists_addEquiv (L := Flavour.minus.levels) hc
  let top : Flavour.minus.levels := ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩
  let g := Φ.symm (Finsupp.single top 1)
  have hcoeff : ∀ (P : R[X]) (i : Flavour.minus.levels),
      Φ (P • g) i = P.coeff (-1 - (i : ℤ)).toNat := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq => intro i; simp [add_smul, hp i, hq i]
    | monomial n r =>
      intro i
      rw [← C_mul_X_pow_eq_monomial, mul_smul, hC, Finsupp.smul_apply, coeff_C_mul, coeff_X_pow,
        smul_eq_mul]
      congr 1
      clear r
      induction n generalizing i with
      | zero =>
        have hi : (i : ℤ) < 0 := i.2
        simp only [pow_zero, one_smul, g, AddEquiv.apply_symm_apply, Finsupp.single_apply,
          Subtype.ext_iff, top]
        split_ifs <;> first | rfl | omega
      | succ n ih =>
        have hi : (i : ℤ) < 0 := i.2
        rw [pow_succ', mul_smul]
        by_cases h : (i : ℤ) + 1 < 0
        · rw [(hX _ i).1 h, ih]
          simp only
          split_ifs <;> first | rfl | omega
        · rw [(hX _ i).2 h, if_neg]
          omega
  refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton R[X] _ g) ⟨fun P Q h => ?_,
    fun v => ?_⟩).symm⟩
  · ext n
    let i : Flavour.minus.levels := ⟨-1 - (n : ℤ), show -1 - (n : ℤ) < 0 by omega⟩
    have := congrArg (fun v => Φ v i) h
    simp only [LinearMap.toSpanSingleton_apply, hcoeff] at this
    simpa [i] using this
  · refine ⟨(Φ v).sum fun i r => monomial (-1 - (i : ℤ)).toNat r, Φ.injective (Finsupp.ext fun i =>
        ?_)⟩
    rw [LinearMap.toSpanSingleton_apply, hcoeff, Finsupp.sum, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg]
      have := i.2
      have := j.2
      simp only [Flavour.minus, Set.mem_Iio] at *
      exact fun e => hj (Subtype.ext (by omega))
    · intro hi
      simp [Finsupp.notMem_support_iff.1 hi]

end HeegaardFloer.FlavourValues
