/-
The plus complex of a graded diagram as a plus complex.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.DeltaExtension
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.GradedTower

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

open Finsupp HeegaardFloer FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower
  FloerAnalysis.FlavourLevels
open scoped Polynomial

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (R : Type*) [CommRing R] (G : Type*) (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {R : Type*} [CommRing R] {G : Type*} {L L' : Set ℤ} (e : ℤ)
    (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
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

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq {R : Type*} [CommRing R] {G : Type*} {L : Set ℤ} :
    lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

variable {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2} {M : G → ℤ}

omit [Finite G] in
/-- The variable of the plus levels is onto. -/
theorem surjective_lowerLevel_plus :
    Function.Surjective (lowerLevel (ZMod 2) G Flavour.plus.levels) := by
  intro v
  refine ⟨levelShift (ZMod 2) G 1 Flavour.plus.levels Flavour.plus.levels v,
    Finsupp.ext fun ⟨x, k⟩ => ?_⟩
  have hk : (0 : ℤ) ≤ k := k.2
  rw [lowerLevel_eq, levelShift_apply,
    dif_pos (show (k : ℤ) - -1 ∈ Flavour.plus.levels from show (0 : ℤ) ≤ k - -1 by omega),
    levelShift_apply,
    dif_pos (show (k : ℤ) - -1 - 1 ∈ Flavour.plus.levels from show (0 : ℤ) ≤ k - -1 - 1 by omega)]
  congr 2
  exact Subtype.ext (show (k : ℤ) - -1 - 1 = k by omega)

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
    rw [mem_support_iff, lowerLevel_eq, levelShift_apply] at hq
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
  rw [lowerLevel_eq, levelShift_apply] at h2
  simp only [sub_neg_eq_add, sub_add_cancel, coe_zero, Pi.zero_apply] at h2
  split_ifs at h2 with h3
  · exact hne h2
  · exact h3 (show (0 : ℤ) ≤ (i : ℤ) - 1 - -1 by omega)

omit [Finite G] in
/-- Without indeterminacy the residues of the degrees are the degrees. -/
theorem homologyPiece_levelResidue_zero (L : Set ℤ) (k : ℤ) :
    homologyPiece (lowerLevel (ZMod 2) G L) (levelDifferential c L) (levelResidue 0 M)
        (k % ((0 : ℕ) : ℤ)) =
      homologyPiece (lowerLevel (ZMod 2) G L) (levelDifferential c L) (levelDegree M) k := by
  rw [Nat.cast_zero, Int.emod_zero]
  congr 1
  funext p
  simp [levelResidue]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula
