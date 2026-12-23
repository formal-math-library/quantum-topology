/-
Lemmas only: signs of the generators do not move the bottom of a tower.
-/
import Canon.HeegaardFloer.InfinityImage
import Canon.Lemmas.HeegaardFloer.GradedTower

/-!
# A change of sign at generators

Counts multiplied by the signs of their two ends belong to the complex in the basis of the
generators with those signs.  The bottom of the tower over the integers is the same.

## Main results

* `FloerTheory.CorrectionTermTests.isLevelTowerBottom_gauge_iff`: the bottom is kept.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
  FloerAnalysis.PolynomialHomology FloerAnalysis.GradedTower FlavourLevels

noncomputable section

namespace FloerTheory.CorrectionTermTests

variable {G : Type*} {c c' : G → G → ℤ → ℤ} {σ : G → ℤˣ}

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G] {L : Set ℤ}
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : ℤ)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

variable (σ) in
/-- Every pair is multiplied by the sign of its generator. -/
def signPairs (L : Set ℤ) : (G × L →₀ ℤ) →ₗ[ℤ] (G × L →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun p => Finsupp.single p (σ p.1 : ℤ)

theorem signPairs_apply (L : Set ℤ) (v : G × L →₀ ℤ) (p : G × L) :
    signPairs σ L v p = σ p.1 * v p := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, mul_add]
  | single q r =>
    rcases eq_or_ne q p with rfl | hne
    · simp [signPairs, mul_comm]
    · simp [signPairs, Finsupp.single_eq_of_ne' hne]

theorem signPairs_signPairs (L : Set ℤ) (v : G × L →₀ ℤ) :
    signPairs σ L (signPairs σ L v) = v :=
  Finsupp.ext fun p => by
    rw [signPairs_apply, signPairs_apply, ← mul_assoc, Int.units_coe_mul_self, one_mul]

variable [Finite G] {M : G → ℤ}

/-- The change of signs carries one differential to the other. -/
theorem levelDifferential_signPairs (H : IsGradedBy c M) (H' : IsGradedBy c' M)
    (h : ∀ x y n, c' x y n = σ x * σ y * c x y n) (L : Set ℤ) (v : G × L →₀ ℤ) :
    levelDifferential c' L (signPairs σ L v) = signPairs σ L (levelDifferential c L v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    ext ⟨y, j⟩
    have hs : signPairs σ L (Finsupp.single (x, i) r) = Finsupp.single (x, i) (σ x * r) := by
      simp [signPairs, mul_comm]
    rw [hs, signPairs_apply,
      levelDifferential_single_apply (fun x y i _ => finite_of_finite H'.finite _ x y i),
      levelDifferential_single_apply (fun x y i _ => finite_of_finite H.finite _ x y i), h]
    linear_combination (σ y : ℤ) * r * c x y ((i : ℤ) - j) * Int.units_coe_mul_self (σ x)

/-- Degrees that compete for the bottom still compete after the change of signs. -/
theorem towerDegrees_subset_of_gauge (H : IsGradedBy c M) (H' : IsGradedBy c' M)
    (h : ∀ x y n, c' x y n = σ x * σ y * c x y n) (a : ℚ) :
    {q : ℚ | ∃ (k : ℤ) (g : levelHomology c Flavour.plus.levels),
      g ∈ levelPlusPiece c M k ∧ g ∈ levelInfinityImage c ∧
        (∀ r : ℤ, r ≠ 0 → C r • g ≠ 0) ∧ q = k + a} ⊆
    {q : ℚ | ∃ (k : ℤ) (g : levelHomology c' Flavour.plus.levels),
      g ∈ levelPlusPiece c' M k ∧ g ∈ levelInfinityImage c' ∧
        (∀ r : ℤ, r ≠ 0 → C r • g ≠ 0) ∧ q = k + a} := by
  rintro q ⟨k, g, hg, hi, hne, rfl⟩
  obtain ⟨u, hu, hug⟩ := exists_mem_infinityPiece H hg hi
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hu
  obtain rfl := (mapsToPlus_iff H v hv g).1 hug
  have hv' : levelDifferential c' Flavour.infinity.levels (signPairs σ _ v) = 0 := by
    rw [levelDifferential_signPairs H H' h, hv, map_zero]
  have hproj : plusProjection ℤ G (signPairs σ _ v) = signPairs σ _ (plusProjection ℤ G v) :=
    Finsupp.ext fun ⟨x, i⟩ => by
      rw [projection_apply, signPairs_apply, signPairs_apply, projection_apply]
  have hw' : levelDifferential c' Flavour.plus.levels
      (plusProjection ℤ G (signPairs σ _ v)) = 0 := by
    rw [← projection_differential H', hv', map_zero]
  refine ⟨k, cycleClass (H'.commute Flavour.plus) _ hw', cycleClass_mem_piece _
      ((Finsupp.mem_supported' ℤ _).2 fun ⟨x, i⟩ hp => ?_),
    Submodule.subset_span ⟨_, (mapsToPlus_iff H' _ hv' _).2 rfl⟩, fun r hr h0 => hne r hr ?_, rfl⟩
  · rw [projection_apply, signPairs_apply, (Finsupp.mem_supported' ℤ _).1 hs _ hp, mul_zero]
  · obtain ⟨w, hw⟩ := (cycleClass_eq_zero (H'.commute Flavour.plus)).1
      ((C_smul_cycleClass (H'.commute Flavour.plus) r _ hw').symm.trans h0)
    refine (C_smul_cycleClass (H.commute Flavour.plus) r _ _).trans
      ((cycleClass_eq_zero (H.commute Flavour.plus)).2 ⟨signPairs σ _ w, ?_⟩)
    rw [← signPairs_signPairs (σ := σ) _ (levelDifferential c _ (signPairs σ _ w)),
      ← levelDifferential_signPairs H H' h, signPairs_signPairs, hw, hproj, map_smul,
      signPairs_signPairs]

/-- **Signs at the generators keep the bottom of the tower.** -/
theorem isLevelTowerBottom_gauge_iff (H : IsGradedBy c M) (H' : IsGradedBy c' M)
    (h : ∀ x y n, c' x y n = σ x * σ y * c x y n) (a d : ℚ) :
    IsLevelTowerBottom c' M a d ↔ IsLevelTowerBottom c M a d := by
  have h' : ∀ x y n, c x y n = σ x * σ y * c' x y n := fun x y n => by
    rw [h, ← mul_assoc, mul_mul_mul_comm, Int.units_coe_mul_self, Int.units_coe_mul_self,
      one_mul, one_mul]
  unfold IsLevelTowerBottom IsLeastFreeDegree
  rw [Set.Subset.antisymm (towerDegrees_subset_of_gauge H' H h' a)
    (towerDegrees_subset_of_gauge H H' h a)]

end FloerTheory.CorrectionTermTests

end
