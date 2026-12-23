/-
Lemmas only: homogeneous hat cycles that generate the plus homology.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.GeneratorImage
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.HomogeneousImages

/-!
# Homogeneous cycles that generate the plus homology

A class that is homogeneous and goes to a generator of the plus homology is the class of one cycle
with both properties, and conversely.

## Main results

* `FurtherProofs.OpenBook.exists_homogeneous_cycle`: the cycle of a class.
* `FurtherProofs.OpenBook.isHomogeneousGenerator_cycleClass`: the class of a cycle.
* `FurtherProofs.OpenBook.IsPlusCycle.isHomogeneousGenerator`: the cycles of a pair of families.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels HeegaardFloer.PolynomialHomology
open HeegaardFloer.AnalyticDiagram ContactCurves.CobordismReduction
open FurtherProofs.ContactClass FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs)

noncomputable section

namespace FurtherProofs.OpenBook

variable {R : Type*} [CommRing R] {G : Type*}

/-- The inclusion of the hat chains in the chains on the levels `i ≥ 0`. -/
theorem inclusion_eq_levelShift (v : G × Flavour.hat.levels →₀ R) :
    IsHomogeneousGenerator.inclusion v =
      FloerTheory.LevelMap.levelShift R G 0 Flavour.hat.levels Flavour.plus.levels v := by
  refine Finsupp.induction_linear v (by simp [IsHomogeneousGenerator.inclusion])
    (fun a b ha hb => ?_) fun ⟨x, i, hi⟩ q => ?_
  · rw [map_add, ← ha, ← hb]
    exact Finsupp.mapDomain_add
  · obtain rfl : i = 0 := hi
    refine Finsupp.mapDomain_single.trans ?_
    have h0 : (0 : ℤ) + 0 ∈ Flavour.plus.levels := le_refl (0 : ℤ)
    simp only [FloerTheory.LevelMap.levelShift, Finsupp.linearCombination_single, dif_pos h0]
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {L : Set ℤ} {c : G → G → ℤ → R} [Finite G]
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

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {L L' : Set ℤ} (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    FloerTheory.LevelMap.levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [FloerTheory.LevelMap.levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

open Classical in
/-- A shift is a chain map when no arrow runs from a discarded level to a kept one. -/
private theorem levelShift_levelDifferential [Finite G] {L L' : Set ℤ} {c : G → G → ℤ → R}
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hfin' : ∀ x y, ∀ i ∈ L', {k | k ∈ L' ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (hL : ∀ i ∈ L, ∀ k ∈ L', (k - e ∈ L ↔ i + e ∈ L') ∨ i + e < k) (v : G × L →₀ R) :
    FloerTheory.LevelMap.levelShift R G e L L' (levelDifferential c L v) =
      levelDifferential c L' (FloerTheory.LevelMap.levelShift R G e L L' v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun q => ?_
    obtain ⟨y, k⟩ := q
    have hS : FloerTheory.LevelMap.levelShift R G e L L' (Finsupp.single (x, i) r) =
        if h : (i : ℤ) + e ∈ L' then Finsupp.single (x, ⟨(i : ℤ) + e, h⟩) r else 0 := by
      simp only [FloerTheory.LevelMap.levelShift, Finsupp.linearCombination_single]
      split_ifs <;> simp
    rw [levelShift_apply, hS]
    by_cases hk : (k : ℤ) - e ∈ L
    · rw [dif_pos hk, levelDifferential_single_apply hfin]
      by_cases hi : (i : ℤ) + e ∈ L'
      · rw [dif_pos hi, levelDifferential_single_apply hfin']
        have h : (i : ℤ) - ((k : ℤ) - e) = (i : ℤ) + e - k := by ring
        exact congrArg (fun n => r * c x y n) h
      · have hlt : (i : ℤ) + e < k := (hL i i.2 k k.2).resolve_left fun h => hi (h.1 hk)
        have h0 : c x y ((i : ℤ) - ((k : ℤ) - e)) = 0 := hneg x y _ (by omega)
        rw [dif_neg hi, map_zero]
        exact (congrArg (fun a => r * a) h0).trans (mul_zero r)
    · rw [dif_neg hk]
      by_cases hi : (i : ℤ) + e ∈ L'
      · have hlt : (i : ℤ) + e < k := (hL i i.2 k k.2).resolve_left fun h => hk (h.2 hi)
        have h0 : c x y ((i : ℤ) + e - k) = 0 := hneg x y _ (by omega)
        rw [dif_pos hi, levelDifferential_single_apply hfin']
        exact ((congrArg (fun a => r * a) h0).trans (mul_zero r)).symm
      · rw [dif_neg hi, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- Only finitely many levels `k ≥ 0` receive an arrow from a given level. -/
private theorem finite_plus {c : G → G → ℤ → R} (hneg : ∀ x y n, n < 0 → c x y n = 0) (x y : G)
    (i : ℤ) : {k | k ∈ Flavour.plus.levels ∧ c x y (i - k) ≠ 0}.Finite :=
  (Set.finite_Icc (0 : ℤ) i).subset fun k hk =>
    ⟨hk.1, not_lt.1 fun h => hk.2 (hneg x y _ (by omega))⟩

/-- `U` commutes with the differential of the plus flavour. -/
private theorem commute_plus [Finite G] {c : G → G → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) := by
  have hU : lowerLevel R G Flavour.plus.levels =
      FloerTheory.LevelMap.levelShift R G (-1) Flavour.plus.levels Flavour.plus.levels := by
    refine Finsupp.lhom_ext fun p r => ?_
    simp only [lowerLevel, FloerTheory.LevelMap.levelShift, Finsupp.linearCombination_single]
    by_cases h : (p.2 : ℤ) - 1 ∈ Flavour.plus.levels
    · have h' : (p.2 : ℤ) + -1 ∈ Flavour.plus.levels := by rwa [← sub_eq_add_neg]
      rw [dif_pos h, dif_pos h'] <;> rfl
    · have h' : ¬ (p.2 : ℤ) + -1 ∈ Flavour.plus.levels := by rwa [← sub_eq_add_neg]
      rw [dif_neg h, dif_neg h']
  rw [hU]
  exact (commute_iff_eq _ _).2 (LinearMap.ext fun v =>
    levelShift_levelDifferential (fun x y i _ => finite_plus hneg x y i)
      (fun x y i _ => finite_plus hneg x y i) hneg (-1)
      (fun i hi k hk => by
        have hi : 0 ≤ i := hi
        have hk : 0 ≤ k := hk
        show (0 ≤ k - -1 ↔ 0 ≤ i + -1) ∨ i + -1 < k
        omega) v)

variable [Finite G] {c : G → G → ℤ → ZMod 2} (hneg : ∀ x y n, n < 0 → c x y n = 0)
  {r : G → G → Prop}
include hneg

/-- The inclusion of the hat chains commutes with the differentials. -/
theorem levelShift_hat_plus (v : G × Flavour.hat.levels →₀ ZMod 2) :
    FloerTheory.LevelMap.levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels
        (levelDifferential c Flavour.hat.levels v) =
      levelDifferential c Flavour.plus.levels
        (FloerTheory.LevelMap.levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels v) :=
  levelShift_levelDifferential
    (fun _ _ _ _ => (Set.finite_singleton (0 : ℤ)).subset fun _ hk => hk.1)
    (fun x y i _ => finite_plus hneg x y i) hneg 0
    (fun i hi k hk => by
      have hi : i = 0 := hi
      have hk : 0 ≤ k := hk
      show (k - 0 = 0 ↔ 0 ≤ i + 0) ∨ i + 0 < k
      omega) v

/-- **The cycle of a homogeneous class** that goes to a generator of the plus homology. -/
theorem exists_homogeneous_cycle {g : levelHomology c Flavour.hat.levels}
    (hg : IsHomogeneousGenerator.model c r g) :
    ∃ (v : G × Flavour.hat.levels →₀ ZMod 2) (hv : levelDifferential c Flavour.hat.levels v = 0),
      cycleClass (commute_lowerLevel_hat c) v hv = g ∧
        (∀ p ∈ v.support, ∀ q ∈ v.support, r p.1 q.1) ∧
        ∀ u, levelDifferential c Flavour.plus.levels u = 0 →
          u ∈ LinearMap.range (levelDifferential c Flavour.plus.levels) ∨
            u - FloerTheory.LevelMap.levelShift (ZMod 2) G 0 Flavour.hat.levels
                Flavour.plus.levels v ∈
              LinearMap.range (levelDifferential c Flavour.plus.levels) := by
  obtain ⟨v', hv', e, hgen⟩ := exists_cycle_of_isHomogeneousGenerator hneg hg
  obtain ⟨⟨v, hv⟩, -, rfl, -, hr, -⟩ := hg
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  have hv0 := (mem_stableCycles (commute_lowerLevel_hat c)).1 hv
  refine ⟨v, hv0, rfl, hr, fun u hu => (hgen u hu).imp_right fun h => ?_⟩
  have h : u - FloerTheory.LevelMap.levelShift (ZMod 2) G 0 Flavour.hat.levels
      Flavour.plus.levels v' ∈ LinearMap.range (levelDifferential c Flavour.plus.levels) := h
  obtain ⟨w, hw⟩ := PolynomialHomology.sub_mem_range (commute_lowerLevel_hat c) (hv := hv')
    (hw := hv0) e
  have := add_mem h ⟨_, (levelShift_hat_plus hneg w).symm.trans (congrArg _ hw)⟩
  rwa [map_sub, sub_add_sub_cancel] at this

/-- **The class of a homogeneous cycle** that generates the plus homology. -/
theorem isHomogeneousGenerator_cycleClass {v : G × Flavour.hat.levels →₀ ZMod 2}
    (hv : levelDifferential c Flavour.hat.levels v = 0)
    (hr : ∀ p ∈ v.support, ∀ q ∈ v.support, r p.1 q.1)
    (hgen : ∀ u, levelDifferential c Flavour.plus.levels u = 0 →
      u ∈ LinearMap.range (levelDifferential c Flavour.plus.levels) ∨
        u - FloerTheory.LevelMap.levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels v ∈
          LinearMap.range (levelDifferential c Flavour.plus.levels)) :
    IsHomogeneousGenerator.model c r (cycleClass (commute_lowerLevel_hat c) v hv) := by
  have hcomm := commute_plus (R := ZMod 2) hneg
  have hw : levelDifferential c Flavour.plus.levels
      (FloerTheory.LevelMap.levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels v) =
        0 := by
    rw [← levelShift_hat_plus hneg, hv, map_zero]
  refine ⟨⟨_, (mem_stableCycles (commute_lowerLevel_hat c)).2 hv⟩,
    ⟨_, (mem_stableCycles hcomm).2 hw⟩, rfl, (inclusion_eq_levelShift v).symm, hr, fun g => ?_⟩
  obtain ⟨u, hu, rfl⟩ := exists_cycleClass_eq hcomm g
  rcases hgen u hu with h | h
  · refine ⟨0, ?_⟩
    rw [map_zero, zero_smul]
    exact ((cycleClass_eq_zero hcomm).2 h).symm
  · refine ⟨1, ?_⟩
    rw [map_one, one_smul]
    exact (cycleClass_eq hcomm (hw := hw) h).symm

omit [Finite G] hneg in
/-- **The class of such a cycle** of a pair of families is homogeneous and goes to a generator. -/
theorem IsPlusCycle.isHomogeneousGenerator {N : ℕ} {D : MultiDiagram N} {i j : Fin N} {hij : i ≠ j}
    {m : Fin D.k} {S : Set (D.Generator i j)} {P : D.PathOn}
    {x : S × Flavour.hat.levels →₀ ZMod 2} (hx : IsPlusCycle hij m S P x) :
    IsHomogeneousGenerator.model (restrictCoeff (discs m P) S S)
      (fun p q : S => (D.pair i j hij).HasDegreeDifference p.1 q.1 0)
      (cycleClass (commute_lowerLevel_hat _) x hx.cycle) := by
  have := (D.pair i j hij).finite_generator
  have : Finite S := Finite.of_injective (fun x : S => (x : D.Generator i j)) Subtype.val_injective
  refine isHomogeneousGenerator_cycleClass (fun x y n hn => if_pos hn) hx.cycle
    (fun p hp q hq => ?_) hx.generates
  obtain ⟨k, hk⟩ := hx.homogeneous p hp q hq
  rwa [Nat.cast_zero, zero_mul] at hk

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
