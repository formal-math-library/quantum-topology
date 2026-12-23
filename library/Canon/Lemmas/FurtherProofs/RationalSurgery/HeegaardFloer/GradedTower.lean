/-
The graded map from the infinity complex to the plus complex and the bottom of the tower.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.HeegaardFloer.HomogeneousClasses

/-!
# The tower of a graded complex with levels

Let finitely many generators carry counts `c x y n` that vanish for negative `n` and lower the
degree `M x + 2 i` of `[x, i]` by one.  Then the homologies of the flavours `∞` and `+` are the
direct sums of their pieces, `U` lowers the degree by two, `HF⁺` is zero in low degrees and `π` is
bijective in high degrees.  When moreover some class of `HF^∞` is killed by no scalar, as it is
when `HF^∞` is a copy of the Laurent polynomials, the tower has exactly one bottom.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open FurtherProofs.RationalSurgery

namespace GradedTower

open FloerAnalysis.FlavourLevels PolynomialHomology FloerAnalysis.PolynomialHomology

variable {R : Type*} [CommRing R] {G : Type*} [Finite G] {c : G → G → ℤ → R} {M : G → ℤ}

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {L : Set ℤ}
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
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

omit [Finite G] in
/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

omit [Finite G] in
/-- `U` on a generator whose lower neighbour is a level. -/
private theorem lowerLevel_single_of_mem {L : Set ℤ} {x : G} {i : L} {r : R}
    (h : (i : ℤ) - 1 ∈ L) :
    lowerLevel R G L (Finsupp.single (x, i) r) = Finsupp.single (x, ⟨(i : ℤ) - 1, h⟩) r := by
  simp only [lowerLevel, Finsupp.linearCombination_single]
  rw [dif_pos h, Finsupp.smul_single, smul_eq_mul, mul_one]

omit [Finite G] in
/-- `U` on a generator whose lower neighbour is no level. -/
private theorem lowerLevel_single_of_notMem {L : Set ℤ} {x : G} {i : L} {r : R}
    (h : (i : ℤ) - 1 ∉ L) : lowerLevel R G L (Finsupp.single (x, i) r) = 0 := by
  simp only [lowerLevel, Finsupp.linearCombination_single]
  rw [dif_neg h, smul_zero]

omit [Finite G] in
open Classical in
/-- A coordinate of `U` of a chain. -/
private theorem lowerLevel_apply_eq {L : Set ℤ} (v : G × L →₀ R) (x : G) (k : L) :
    lowerLevel R G L v (x, k) =
      if h : (k : ℤ) + 1 ∈ L then v (x, ⟨(k : ℤ) + 1, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    by_cases he : (i : ℤ) = (k : ℤ) + 1
    · have hk : (k : ℤ) + 1 ∈ L := by rw [← he]; exact i.2
      have hi : (i : ℤ) - 1 ∈ L := by rw [he, add_sub_cancel_right]; exact k.2
      have e₁ : (⟨(i : ℤ) - 1, hi⟩ : L) = k := Subtype.ext (show (i : ℤ) - 1 = k by omega)
      have e₂ : (⟨(k : ℤ) + 1, hk⟩ : L) = i := Subtype.ext he.symm
      rw [lowerLevel_single_of_mem hi, dif_pos hk, e₁, e₂]
      simp [Finsupp.single_apply]
    · have hR : (if h : (k : ℤ) + 1 ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) + 1, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) + 1 = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hR]
      by_cases hi : (i : ℤ) - 1 ∈ L
      · rw [lowerLevel_single_of_mem hi]
        refine Finsupp.single_eq_of_ne fun h' => he ?_
        have : (k : ℤ) = (i : ℤ) - 1 := congrArg (fun p : G × L => (p.2 : ℤ)) h'
        omega
      · rw [lowerLevel_single_of_notMem hi, Finsupp.zero_apply]

/-- The levels of a flavour have no gaps. -/
private theorem mem_levels_of_le (f : Flavour) {i j k : ℤ} (hk : k ∈ f.levels)
    (hi : i ∈ f.levels) (hkj : k ≤ j) (hji : j ≤ i) : j ∈ f.levels := by
  cases f <;> simp [Flavour.levels] at * <;> grind

/-- `U` commutes with the differential when no count has a negative multiplicity. -/
private theorem commute_lowerLevel (f : Flavour)
    (hfin : ∀ x y, ∀ i ∈ f.levels, {k | k ∈ f.levels ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) := by
  rw [commute_iff_eq]
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G f.levels (levelDifferential c f.levels v) =
    levelDifferential c f.levels (lowerLevel R G f.levels v)
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [lowerLevel_apply_eq]
    by_cases hn : (k : ℤ) + 1 ≤ i
    · have hk : (k : ℤ) + 1 ∈ f.levels := mem_levels_of_le f k.2 i.2 (by omega) hn
      have hi : (i : ℤ) - 1 ∈ f.levels := mem_levels_of_le f k.2 i.2 (by omega) (by omega)
      rw [dif_pos hk, lowerLevel_single_of_mem hi, levelDifferential_single_apply hfin,
        levelDifferential_single_apply hfin]
      exact congrArg (fun n => r * c x y n)
        (show (i : ℤ) - ((k : ℤ) + 1) = (i : ℤ) - 1 - k by omega)
    · have hl : c x y ((i : ℤ) - ((k : ℤ) + 1)) = 0 := hneg _ _ _ (by omega)
      have hr : c x y ((i : ℤ) - 1 - k) = 0 := hneg _ _ _ (by omega)
      refine Eq.trans (b := (0 : R)) ?_ ?_
      · split_ifs with hk
        · rw [levelDifferential_single_apply hfin]
          exact (congrArg (fun s => r * s) hl).trans (mul_zero r)
        · rfl
      · by_cases hi : (i : ℤ) - 1 ∈ f.levels
        · rw [lowerLevel_single_of_mem hi, levelDifferential_single_apply hfin]
          exact ((congrArg (fun s => r * s) hr).trans (mul_zero r)).symm
        · rw [lowerLevel_single_of_notMem hi, map_zero, Finsupp.zero_apply]

/-- The counts lower the degree `M x + 2 i` of `[x, i]` by one and vanish at negative levels. -/
structure IsGradedBy (c : G → G → ℤ → R) (M : G → ℤ) : Prop where
  /-- No count at a negative multiplicity. -/
  eq_zero_of_neg : ∀ x y n, n < 0 → c x y n = 0
  /-- A count from `[x, i]` to `[y, i - n]` lowers the degree by one. -/
  degree_eq : ∀ x y n, c x y n ≠ 0 → M x - M y + 2 * n = 1

variable (H : IsGradedBy c M)

include H

omit [Finite G] in
/-- Between two generators at most one multiplicity counts. -/
theorem IsGradedBy.finite (x y : G) : {n | c x y n ≠ 0}.Finite :=
  Set.Subsingleton.finite fun n hn m hm => by
    have := H.degree_eq x y n hn
    have := H.degree_eq x y m hm
    omega

/-- `U` commutes with the differential of every flavour. -/
theorem IsGradedBy.commute (f : Flavour) :
    Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) :=
  commute_lowerLevel f (fun x y i _ => finite_of_finite H.finite _ x y i) H.eq_zero_of_neg

/-- The differential has degree `-1`. -/
theorem IsGradedBy.lowersByOne (L : Set ℤ) :
    LowersByOne (levelDifferential c L) (levelDegree M) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ hne
  rw [levelDifferential_single_apply (fun x y i _ => finite_of_finite H.finite _ x y i),
    one_mul] at hne
  have := H.degree_eq x y _ hne
  simp only [levelDegree]
  omega

end GradedTower

end FurtherProofs.RationalSurgery.FloerAnalysis

end
