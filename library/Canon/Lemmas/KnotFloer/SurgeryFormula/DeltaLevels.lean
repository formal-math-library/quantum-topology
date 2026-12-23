/-
The plus complex of a graded diagram as a plus complex.
-/
import Canon.Lemmas.HeegaardFloer.GradedTower
import Canon.Lemmas.KnotFloer.SurgeryFormula.DeltaExtension
import Canon.Lemmas.KnotFloer.SurgeryFormula.DeltaLevels.Core

/-!
# Plus complexes of levels

Counts that vanish at negative levels, lower the degree `M x + 2 i` by one and square to zero give
on the pairs `[x, i]` with `i ≥ 0` a plus complex, whose homology has the type of `HF⁺`.

## Main results

* `SurgeryFormula.isPlusComplex_levels`, `SurgeryFormula.isPlusType_levels`.
* `SurgeryFormula.homologyPiece_levelResidue_zero`: without indeterminacy the residues are the
  degrees.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels
open scoped Polynomial

namespace KnotFloer.SurgeryFormula

variable {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2} {M : G → ℤ}

omit [Finite G] in
open Classical in
/-- A coordinate of a lowered chain. -/
private theorem lowerLevel_apply_mk {L : Set ℤ} (v : G × L →₀ ZMod 2) (x : G) (k : L) :
    lowerLevel (ZMod 2) G L v (x, k) =
      if h : (k : ℤ) - -1 ∈ L then v (x, ⟨(k : ℤ) - -1, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases he : u = x ∧ (i : ℤ) = (k : ℤ) - -1
    · obtain ⟨rfl, he⟩ := he
      have hk : (k : ℤ) - -1 ∈ L := by rw [← he]; exact i.2
      rw [dif_pos hk]
      obtain rfl : i = ⟨(k : ℤ) - -1, hk⟩ := Subtype.ext he
      simp
    · refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
      · split_ifs with h
        · rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero]
          intro h'
          obtain ⟨h1, h2⟩ := Prod.mk.inj h'
          have h3 : (i : ℤ) - 1 = k := congrArg Subtype.val h2
          exact he ⟨h1, by omega⟩
        · simp
      · split_ifs with h
        · rw [Finsupp.single_apply, if_neg]
          intro h'
          obtain ⟨h1, h2⟩ := Prod.mk.inj h'
          exact he ⟨h1, congrArg Subtype.val h2⟩
        · rfl

omit [Finite G] in
/-- The variable of the plus levels is onto. -/
theorem surjective_lowerLevel_plus :
    Function.Surjective (lowerLevel (ZMod 2) G Flavour.plus.levels) := by
  intro v
  have h (k : Flavour.plus.levels) : (k : ℤ) - -1 ∈ Flavour.plus.levels := by
    have hk : (0 : ℤ) ≤ k := k.2
    exact show (0 : ℤ) ≤ (k : ℤ) - -1 by omega
  let f : G × Flavour.plus.levels → G × Flavour.plus.levels :=
    fun p => (p.1, ⟨(p.2 : ℤ) - -1, h p.2⟩)
  have hf : Function.Injective f := fun p q hpq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
    have h3 : (p.2 : ℤ) - -1 = (q.2 : ℤ) - -1 := congrArg Subtype.val h2
    exact Prod.ext h1 (Subtype.ext (by omega))
  refine ⟨Finsupp.mapDomain f v, Finsupp.ext fun ⟨x, k⟩ => ?_⟩
  rw [lowerLevel_apply_mk, dif_pos (h k)]
  exact Finsupp.mapDomain_apply hf v (x, k)

/-- **The plus complex of graded counts.** -/
theorem isPlusComplex_levels (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.plus.levels
      (levelDifferential c Flavour.plus.levels v) = 0) :
    IsPlusComplex (lowerLevel (ZMod 2) G Flavour.plus.levels)
      (levelDifferential c Flavour.plus.levels) (levelDegree M) := by
  classical
  refine ⟨H.commute Flavour.plus, hsq, surjective_lowerLevel_plus, fun p q hq => ?_, ?_⟩
  · rw [mem_support_iff] at hq
    rw [← sub_eq_add_neg]
    exact H.lowersByOne Flavour.plus.levels p q hq
  · rintro ⟨x, i⟩ ⟨y, j⟩ hq
    rw [mem_support_iff, lowerLevel_apply_mk] at hq
    split_ifs at hq with h
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj (single_apply_ne_zero.1 hq).1
      have h3 : (j : ℤ) - -1 = i := congrArg Subtype.val h2
      simp only [levelDegree]
      omega
    · exact absurd rfl hq

/-- **Its homology has the type of `HF⁺`.** -/
theorem isPlusType_levels (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.plus.levels
      (levelDifferential c Flavour.plus.levels v) = 0) :
    IsPlusType (homologyPiece (lowerLevel (ZMod 2) G Flavour.plus.levels)
      (levelDifferential c Flavour.plus.levels) (levelDegree M)) := by
  obtain ⟨m, hm⟩ := (Set.finite_range M).bddBelow
  obtain ⟨ℓ, hℓ⟩ := (Set.finite_range M).bddAbove
  refine isPlusType_of_bounded (isPlusComplex_levels H hsq) (m := m) (ℓ := ℓ + 1) ?_ ?_
  · rintro ⟨x, i, hi⟩
    have := hm ⟨x, rfl⟩
    have : (0 : ℤ) ≤ i := hi
    simp only [levelDegree]
    omega
  intro k hk v hv hUv
  refine Finsupp.ext fun ⟨x, i⟩ => by_contra fun hne => ?_
  have hdeg : levelDegree M (x, i) = k := (mem_supported _ _).1 hv (mem_support_iff.2 hne)
  have hx := hℓ ⟨x, rfl⟩
  simp only [levelDegree] at hdeg
  have h1 : ((i : ℤ) - 1) ∈ Flavour.plus.levels := show (0 : ℤ) ≤ (i : ℤ) - 1 by omega
  have h2 := DFunLike.congr_fun hUv (x, ⟨(i : ℤ) - 1, h1⟩)
  rw [lowerLevel_apply_mk] at h2
  simp only [sub_neg_eq_add, sub_add_cancel, coe_zero, Pi.zero_apply] at h2
  split_ifs at h2 with h3
  · exact hne h2
  · exact h3 (show (0 : ℤ) ≤ (i : ℤ) - 1 - -1 by omega)

end KnotFloer.SurgeryFormula
