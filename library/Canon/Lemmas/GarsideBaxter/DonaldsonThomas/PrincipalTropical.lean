import Canon.Cluster.DonaldsonThomas
import Canon.Lemmas.Cluster.TropicalValue
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PrincipalLift

/-!
# Least exponents along the runs of `A_prin`

In every seed of `A_prin` each coordinate is a quotient of polynomials with natural coefficients.
The least exponent of the coefficient `t j` in a Poisson coordinate follows the tropical run of
the basic point at `j`.

## Main statements

* `GarsideBaxter.DonaldsonThomas.hasTropicalValue_xMutationRun`: least exponents follow a run.
* `GarsideBaxter.DonaldsonThomas.exists_hasTropicalValue_principalARun`: every coordinate has one.
* `GarsideBaxter.DonaldsonThomas.hasTropicalValue_xLift_principalARun`: those of the Poisson
  coordinates.
-/

open Cluster MvPolynomial

namespace GarsideBaxter.DonaldsonThomas

variable {σ I : Type*} [DecidableEq σ] [DecidableEq I] {j : σ}

/-- The least exponent of an integral power. -/
theorem hasTropicalValue_zpow {w : FractionRing (MvPolynomial σ ℚ)} {v : ℤ}
    (h : HasTropicalValue j w v) (n : ℤ) : HasTropicalValue j (w ^ n) (n * v) := by
  simpa using hasTropicalValue_prod_zpow {()} (fun _ : Unit => n) fun _ _ => h

/-- **Least exponents follow a run of Poisson mutations as a tropical point.** -/
theorem hasTropicalValue_xMutationRun (ks : List I) :
    ∀ (ε : Matrix I I ℤ) {x : I → FractionRing (MvPolynomial σ ℚ)} {v : I → ℤ},
      (∀ i, HasTropicalValue j (x i) (v i)) →
        ∀ i, HasTropicalValue j (xMutationRun ε ks x i) (tropicalXRun ε ks v i) := by
  induction ks with
  | nil => exact fun _ _ _ h => h
  | cons k ks ih =>
    intro ε x v h
    refine ih _ fun i => ?_
    by_cases hi : i = k
    · simpa [xMutationValue, tropicalXMutation, hi] using (h k).inv
    · have hone : HasTropicalValue j (1 : FractionRing (MvPolynomial σ ℚ)) 0 := by
        simpa using hasTropicalValue_natCast j one_ne_zero
      simpa [xMutationValue, tropicalXMutation, hi, sub_eq_add_neg] using
        (h i).mul (hasTropicalValue_zpow
          (hone.add (hasTropicalValue_zpow (h k) (-Int.sign (ε i k)))) (-ε i k))

variable [Fintype I]

/-- **Every coordinate of every seed has a least exponent.** -/
theorem exists_hasTropicalValue_principalARun (ks : List I) :
    ∀ (ε : Matrix I I ℤ) {z : I ⊕ I → FractionRing (MvPolynomial σ ℚ)},
      (∀ s, ∃ v, HasTropicalValue j (z s) v) →
        ∀ s, ∃ v, HasTropicalValue j (principalARun ε ks z s) v := by
  induction ks with
  | nil => exact fun _ _ h => h
  | cons k ks ih =>
    intro ε z h
    choose v hv using h
    refine ih _ ?_
    rintro (i | i) <;> by_cases hi : i = k
    · have hm : ∀ e : I → ℕ, ∃ u, HasTropicalValue j (∏ l, z (.inl l) ^ e l) u := fun e =>
        ⟨_, by simpa using
          hasTropicalValue_prod_zpow Finset.univ (fun l => (e l : ℤ)) fun l _ => hv (.inl l)⟩
      obtain ⟨a, ha⟩ := hm fun l => (ε k l).toNat
      obtain ⟨b, hb⟩ := hm fun l => (-ε k l).toNat
      exact ⟨_, by simpa [principalAMutation, hi] using
        (hv (.inl k)).inv.mul (((hv (.inr k)).mul ha).add hb)⟩
    · exact ⟨_, by simpa [principalAMutation, hi] using hv (.inl i)⟩
    · exact ⟨_, by simpa [principalAMutation, hi] using (hv (.inr k)).inv⟩
    · have h := hasTropicalValue_zpow (hv (.inr k)) ((ε i k).toNat : ℤ)
      rw [zpow_natCast] at h
      exact ⟨v (.inr i) + (ε i k).toNat * v (.inr k), by
        simpa only [principalAMutation, Sum.elim_inr, if_neg hi] using (hv (.inr i)).mul h⟩

/-- The coordinates of the seeds of `A_prin` have least exponents of every variable. -/
theorem exists_hasTropicalValue_principalARun_X (ε : Matrix I I ℤ) (ks : List I)
    (j s : I ⊕ I) :
    ∃ v, HasTropicalValue j (principalARun ε ks (fun l =>
      algebraMap (MvPolynomial (I ⊕ I) ℚ) (FractionRing (MvPolynomial (I ⊕ I) ℚ)) (X l)) s) v :=
  exists_hasTropicalValue_principalARun ks ε (fun l => ⟨_, hasTropicalValue_X j l⟩) s

/-- **The least exponent of `t j` in a Poisson coordinate is the tropical run of the basic point
at `j`.** -/
theorem hasTropicalValue_xLift_principalARun {ε : Matrix I I ℤ} {ex : Finset I}
    (hε : ∀ i ∈ ex, ∀ l, ε i l = -ε l i) (ks : List ex) (j i : I) :
    HasTropicalValue (Sum.inr j)
      (xLift ((ks.map Subtype.val).foldl (matrixMutation id) ε)
        (principalARun ε (ks.map Subtype.val) fun l =>
          algebraMap (MvPolynomial (I ⊕ I) ℚ) (FractionRing (MvPolynomial (I ⊕ I) ℚ)) (X l)) i)
      (tropicalXRun ε (ks.map Subtype.val) (Pi.single j 1) i) := by
  rw [← xMutationRun_xLift_X ℚ hε ks]
  refine hasTropicalValue_xMutationRun (ks.map Subtype.val) ε (fun l => ?_) i
  rw [xLift_eq_prod_zpow]
  convert hasTropicalValue_prod_zpow Finset.univ (Sum.elim (ε l) (Pi.single l 1 : I → ℤ))
    fun s _ => hasTropicalValue_X (Sum.inr j) s using 1
  simp [Pi.single_apply, eq_comm]

end GarsideBaxter.DonaldsonThomas
