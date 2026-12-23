/-
Three homeomorphisms of the line with product one, some of them of finite order.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.FiniteOrder
import Canon.Lemmas.FurtherProofs.GraphManifold.StrictBound
import Canon.Lemmas.FurtherProofs.GraphManifold.ThreeFilled

/-!
# The translation numbers of homeomorphisms with product one

For three homeomorphisms of the line that commute with the translation by one and have product one,
a multiple of the translation numbers is bounded by integers with sum one if their sum is positive,
and a multiple of their negatives if it is negative.  The bound is strict at those homeomorphisms
that have finite order up to translations by integers.

## Main results

* `hasUnitBound_of_mul_eq_one`, `hasUnitBound_neg_of_mul_eq_one`.
-/

open CircleDeg1Lift Set

namespace FurtherProofs.GraphManifold

/-- The strict bound for units with product one, also if all three have finite order. -/
theorem hasUnitBound_of_mul_eq_one {f : Fin 3 → CircleDeg1Liftˣ} (hf : f 0 * f 1 * f 2 = 1)
    {F : Set (Fin 3)}
    (hF : ∀ j ∈ F, ∃ p q : ℤ, p ≠ 0 ∧ f j ^ p = translate (.ofAdd (q : ℝ)))
    (hs : 0 < ∑ j, translationNumber (f j)) : HasUnitBound F fun j => translationNumber (f j) := by
  have hF' : ∀ j ∈ F, ∃ q : ℕ, 0 < q ∧ ∃ p : ℤ, f j ^ q = translate (.ofAdd (p : ℝ)) :=
    fun j hj => by
      obtain ⟨p, q, hp, hpq⟩ := hF j hj
      rcases hp.lt_or_gt with hp | hp
      · refine ⟨(-p).toNat, by omega, -q, ?_⟩
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, hpq, ← map_inv, ← ofAdd_neg,
          Int.cast_neg]
      · refine ⟨p.toNat, by omega, q, ?_⟩
        rw [← zpow_natCast, Int.toNat_of_nonneg hp.le, hpq]
  by_cases hFu : F = univ
  · subst hFu
    refine hasUnitBound_univ_of_conj hf (fun j => ?_) hs
    obtain ⟨q, hq, p, hpq⟩ := hF' j (mem_univ j)
    obtain ⟨g, hg⟩ := exists_eq_conj_of_pow_eq hq hpq
    refine ⟨g, ?_⟩
    rwa [show translationNumber (f j) = p / q by
      rw [hg, Units.val_mul, Units.val_mul, translationNumber_conj_eq,
        translationNumber_translate]]
  · exact hasUnitBound_of_units hf hFu hF' hs

/-- The strict bound for units whose translation numbers have negative sum. -/
theorem hasUnitBound_neg_of_mul_eq_one {f : Fin 3 → CircleDeg1Liftˣ} (hf : f 0 * f 1 * f 2 = 1)
    {F : Set (Fin 3)}
    (hF : ∀ j ∈ F, ∃ p q : ℤ, p ≠ 0 ∧ f j ^ p = translate (.ofAdd (q : ℝ)))
    (hs : ∑ j, translationNumber (f j) < 0) :
    HasUnitBound F (-fun j => translationNumber (f j)) := by
  have h1 := (hasUnitBound_of_mul_eq_one (f := fun j => (f j.rev)⁻¹) (F := Fin.revPerm ⁻¹' F) (by
    change (f 2)⁻¹ * (f 1)⁻¹ * (f 0)⁻¹ = 1
    rw [← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, hf, inv_one]) (fun j hj => by
    obtain ⟨p, q, hp, hpq⟩ := hF _ hj
    exact ⟨-p, q, neg_ne_zero.2 hp, by simpa using hpq⟩) (by
    simp only [translationNumber_units_inv, Finset.sum_neg_distrib]
    exact neg_pos.2 ((Equiv.sum_comp Fin.revPerm
      fun j => translationNumber (f j)).trans_lt hs))).comp_perm Fin.revPerm
  convert h1 using 1
  · ext
    simp
  · ext
    simp

end FurtherProofs.GraphManifold
