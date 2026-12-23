/-
Lemmas only: homology modulo two of a graded complex with levels is read from the integral one.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.ReductionModTwo

/-!
# Universal coefficients modulo two

The plus homology modulo two is not zero in degree `k` if and only if some integral class of degree
`k` is not twice a class or some integral class of degree `k - 1` has order two.  So an isomorphism
of the integral groups that keeps the degrees keeps the degrees in which the homology modulo two is
not zero.

## Main results

* `FloerTheory.CorrectionTerm.exists_castTwo_ne_zero_iff`: the degrees of homology modulo two.
* `FloerTheory.CorrectionTerm.exists_castTwo_ne_zero_iff_of_equiv`: isomorphic integral groups.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
open FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels FloerAnalysis.PolynomialHomology

noncomputable section

namespace FloerTheory.CorrectionTerm

/-- The reduction of a chain has no larger support. -/
theorem reduceTwo_mem_supported {α : Type*} {s : Set α} {v : α →₀ ℤ}
    (hv : v ∈ Finsupp.supported ℤ ℤ s) : reduceTwo α v ∈ Finsupp.supported (ZMod 2) (ZMod 2) s :=
  (Finsupp.mem_supported' _ _).2 fun p hp => by
    rw [reduceTwo_apply, (Finsupp.mem_supported' _ _).1 hv p hp, Int.cast_zero]

/-- Twice a chain reduces to zero. -/
theorem reduceTwo_two_smul {α : Type*} (v : α →₀ ℤ) : reduceTwo α ((2 : ℤ) • v) = 0 :=
  Finsupp.ext fun p => by
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]

variable {G G' : Type*} [Finite G] [Finite G'] {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
  {M : G → ℤ} {M' : G' → ℤ} (H : IsGradedBy c M) (H' : IsGradedBy c' M')
  (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
    (levelDifferential c Flavour.infinity.levels v) = 0)
  (hsq' : ∀ v, levelDifferential c' Flavour.infinity.levels
    (levelDifferential c' Flavour.infinity.levels v) = 0)

include H

/-- A chain whose double is a boundary is half the boundary of a chain of one degree more. -/
theorem exists_boundary_eq_two_smul {k : ℤ} {w u : G × Flavour.plus.levels →₀ ℤ}
    (hw : w ∈ Finsupp.supported ℤ ℤ {p | levelDegree M p = k - 1}) {r : ℤ}
    (hu : levelDifferential c Flavour.plus.levels u = r • w) :
    ∃ v ∈ Finsupp.supported ℤ ℤ {p | levelDegree M p = k},
      levelDifferential c Flavour.plus.levels v = r • w := by
  classical
  refine ⟨u.filter fun p => levelDegree M p = k, filter_mem_supported u k, ?_⟩
  rw [(H.lowersByOne Flavour.plus.levels).map_filter, hu, Finsupp.filter_smul]
  congr 1
  exact (Finsupp.filter_eq_self_iff _ _).2 fun p hp => by
    by_contra hne
    exact hp ((Finsupp.mem_supported' ℤ _).1 hw p hne)

/-- Half the boundary of a chain of degree `k` has degree `k - 1`. -/
theorem mem_supported_of_boundary_eq_two_smul {k : ℤ} {v w : G × Flavour.plus.levels →₀ ℤ}
    (hv : v ∈ Finsupp.supported ℤ ℤ {p | levelDegree M p = k})
    (hw : levelDifferential c Flavour.plus.levels v = (2 : ℤ) • w) :
    w ∈ Finsupp.supported ℤ ℤ {p | levelDegree M p = k - 1} := by
  classical
  refine (Finsupp.mem_supported' ℤ _).2 fun p hp => ?_
  have he : v.filter (fun p => levelDegree M p = k) = v :=
    (Finsupp.filter_eq_self_iff _ _).2 fun q hq => by
      by_contra hne
      exact hq ((Finsupp.mem_supported' ℤ _).1 hv q hne)
  have h0 := DFunLike.congr_fun hw p
  rw [← he, (H.lowersByOne Flavour.plus.levels).map_filter,
    Finsupp.filter_apply_neg (fun q => levelDegree M q = k - 1) _ hp, Finsupp.smul_apply,
    smul_eq_mul] at h0
  omega

include hsq

/-- The differential modulo two squares to zero. -/
theorem castTwo_comp_self (v : G × Flavour.plus.levels →₀ ZMod 2) :
    levelDifferential (castTwo c) Flavour.plus.levels
      (levelDifferential (castTwo c) Flavour.plus.levels v) = 0 := by
  obtain ⟨v, -, rfl⟩ := exists_reduceTwo_eq Set.univ v
    ((Finsupp.mem_supported' _ _).2 fun p hp => absurd trivial hp)
  rw [← reduceTwo_levelDifferential H, ← reduceTwo_levelDifferential H, plus_comp_self H hsq,
    map_zero]

/-- **Universal coefficients modulo two**: the degrees in which the homology modulo two is not
zero. -/
theorem exists_castTwo_ne_zero_iff (k : ℤ) :
    (∃ a ∈ levelPlusPiece (castTwo c) M k, a ≠ 0) ↔
      (∃ g ∈ levelPlusPiece c M k, ∀ y, (C (2 : ℤ) : ℤ[X]) • y ≠ g) ∨
        ∃ g ∈ levelPlusPiece c M (k - 1), g ≠ 0 ∧ (C (2 : ℤ) : ℤ[X]) • g = 0 := by
  have H₂ := isGradedBy_castTwo H
  constructor
  · rintro ⟨a, ha, hne⟩
    obtain ⟨v₂, hv₂, hs, rfl⟩ := exists_of_mem_piece (H₂.commute .plus) ha
    obtain ⟨v, hv, rfl⟩ := exists_reduceTwo_eq _ v₂ hs
    -- the boundary of a lift is twice a cycle `w`
    have h0 := hv₂
    rw [← reduceTwo_levelDifferential H] at h0
    obtain ⟨w, hw⟩ := exists_eq_two_smul h0
    have hw0 : levelDifferential c Flavour.plus.levels w = 0 :=
      (smul_eq_zero.1 (show (2 : ℤ) • levelDifferential c Flavour.plus.levels w = 0 by
        rw [← map_smul, ← hw, plus_comp_self H hsq])).resolve_left two_ne_zero
    have hwk := mem_supported_of_boundary_eq_two_smul H hv hw
    by_cases hz : cycleClass (H.commute .plus) w hw0 = 0
    · obtain ⟨u, hu⟩ := (cycleClass_eq_zero _).1 hz
      obtain ⟨u', hu', hb⟩ := exists_boundary_eq_two_smul H hwk (r := 1) (by rw [hu, one_smul])
      have hcyc : levelDifferential c Flavour.plus.levels (v - (2 : ℤ) • u') = 0 := by
        rw [map_sub, map_smul, hb, one_smul, hw, sub_self]
      refine .inl ⟨cycleClass (H.commute .plus) _ hcyc, cycleClass_mem_piece _
        (sub_mem hv (Submodule.smul_mem _ _ hu')), fun y hy => hne ((cycleClass_eq_zero _).2 ?_)⟩
      simpa only [map_sub, reduceTwo_two_smul, sub_zero] using
        (exists_two_smul_iff H hsq _ hcyc).1 ⟨y, hy⟩
    · refine .inr ⟨_, cycleClass_mem_piece (H.commute .plus) hwk, hz, ?_⟩
      exact (C_smul_cycleClass (H.commute .plus) (2 : ℤ) w hw0).trans
        ((cycleClass_eq_zero _).2 ⟨v, hw⟩)
  · rintro (⟨g, hg, hne⟩ | ⟨g, hg, hne, h2⟩)
    · obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute .plus) hg
      refine ⟨cycleClass (H₂.commute .plus) (reduceTwo _ v)
        (by rw [← reduceTwo_levelDifferential H, hv, map_zero]),
        cycleClass_mem_piece _ (reduceTwo_mem_supported hs), fun h => ?_⟩
      obtain ⟨y, hy⟩ := (exists_two_smul_iff H hsq v hv).2 ((cycleClass_eq_zero _).1 h)
      exact hne y hy
    · obtain ⟨w, hw, hs, rfl⟩ := exists_of_mem_piece (H.commute .plus) hg
      obtain ⟨u, hu⟩ := (cycleClass_eq_zero _).1
        ((C_smul_cycleClass (H.commute .plus) (2 : ℤ) w hw).symm.trans h2)
      obtain ⟨v, hv, hb⟩ := exists_boundary_eq_two_smul H hs hu
      refine ⟨cycleClass (H₂.commute .plus) (reduceTwo _ v)
        (by rw [← reduceTwo_levelDifferential H, hb, reduceTwo_two_smul]),
        cycleClass_mem_piece _ (reduceTwo_mem_supported hv), fun h => hne ?_⟩
      obtain ⟨u₂, hu₂⟩ := (cycleClass_eq_zero _).1 h
      obtain ⟨u', -, rfl⟩ := exists_reduceTwo_eq Set.univ u₂
        ((Finsupp.mem_supported' _ _).2 fun p hp => absurd trivial hp)
      rw [← reduceTwo_levelDifferential H] at hu₂
      obtain ⟨w', hw'⟩ := exists_eq_two_smul (v := v - levelDifferential c _ u')
        (by rw [map_sub, hu₂, sub_self])
      refine (cycleClass_eq_zero _).2 ⟨w', ?_⟩
      have key : (2 : ℤ) • levelDifferential c Flavour.plus.levels w' = (2 : ℤ) • w := by
        rw [← map_smul, ← hw', map_sub, plus_comp_self H hsq, sub_zero, hb]
      exact smul_right_injective _ two_ne_zero key

include H' hsq'

/-- **Isomorphic integral groups** have homology modulo two in the same degrees. -/
theorem exists_castTwo_ne_zero_iff_of_equiv
    (e : levelHomology c Flavour.plus.levels ≃ₗ[ℤ[X]] levelHomology c' Flavour.plus.levels)
    (he : ∀ k g, g ∈ levelPlusPiece c M k ↔ e g ∈ levelPlusPiece c' M' k) (k : ℤ) :
    (∃ a ∈ levelPlusPiece (castTwo c) M k, a ≠ 0) ↔
      ∃ a ∈ levelPlusPiece (castTwo c') M' k, a ≠ 0 := by
  rw [exists_castTwo_ne_zero_iff H hsq, exists_castTwo_ne_zero_iff H' hsq',
    e.surjective.exists, e.surjective.exists]
  simp only [← he, e.surjective.forall, ← map_smul, ne_eq, EmbeddingLike.apply_eq_iff_eq,
    EmbeddingLike.map_eq_zero_iff]

end FloerTheory.CorrectionTerm

end
