/-
Equivariant maps of levels of `+` are given by counts.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Counts
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelRegion

/-!
# The counts of an equivariant map

A linear map between complexes on the levels `i ≥ 0` that commutes with `U` is determined by its
values at level zero, so it is given by counts; they vanish for negative multiplicities and have
its degree.

## Main results

* `KnotFloer.SurgeryFormula.exists_levelMap_eq`: the counts of an equivariant map.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace KnotFloer.SurgeryFormula

variable {X Y : Type*}

open Classical in
/-- A coordinate of `U` times a chain. -/
private theorem lowerLevel_coord {R G : Type*} [CommRing R] {L : Set ℤ} (v : G × L →₀ R) (x : G)
    (k : L) :
    lowerLevel R G L v (x, k) =
      if h : (k : ℤ) + 1 ∈ L then v (x, ⟨(k : ℤ) + 1, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) - 1 = k
    · have hk : (k : ℤ) + 1 ∈ L := by rw [← he, sub_add_cancel]; exact i.2
      have hi : (i : ℤ) - 1 ∈ L := by rw [he]; exact k.2
      have e₁ : (⟨(i : ℤ) - 1, hi⟩ : L) = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) + 1, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) + 1 = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) + 1 ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) + 1, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) + 1 = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L => (p.2 : ℤ)) h').symm
      · simp

/-- **The counts of an equivariant map** of levels `i ≥ 0`. -/
theorem exists_levelMap_eq [Finite Y]
    (Φ : (X × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (Y × plusLevels →₀ ZMod 2))
    (hΦ : ∀ u, Φ (lowerLevel (ZMod 2) X plusLevels u) =
      lowerLevel (ZMod 2) Y plusLevels (Φ u)) :
    ∃ a : X → Y → ℤ → ZMod 2, (∀ x y n, n < 0 → a x y n = 0) ∧
      levelMap a plusLevels = Φ ∧
      ∀ (gr : X → ℤ) (gr' : Y → ℤ) (c : ℤ), IsHomogeneous (levelDegree gr) (levelDegree gr') c Φ →
        ∀ x y n, a x y n ≠ 0 → gr' y = gr x + 2 * n + c := by
  classical
  set a : X → Y → ℤ → ZMod 2 := fun x y n =>
    if h : 0 ≤ n then Φ (single (x, ⟨n, h⟩) 1) (y, ⟨0, le_refl (0 : ℤ)⟩) else 0 with ha
  have hneg : ∀ x y n, n < 0 → a x y n = 0 := fun x y n hn => dif_neg (not_le.2 hn)
  refine ⟨a, hneg, Counts.ext_entries fun ⟨x, i⟩ ⟨y, j⟩ => ?_, fun gr gr' c hh x y n hn => ?_⟩
  · rw [levelMap_single_apply (isSummable_of_bddBelow hneg bddBelow_Ici), one_mul]
    obtain ⟨j, hj⟩ := j
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, j = l := ⟨j.toNat, (Int.toNat_of_nonneg hj).symm⟩
    suffices H : ∀ v : X × plusLevels →₀ ZMod 2, ∀ i : plusLevels,
        v = single (x, i) 1 → Φ v (y, ⟨(l : ℤ), hj⟩) = a x y ((i : ℤ) - l) from
      (H _ i rfl).symm
    clear i
    induction l with
    | zero =>
      rintro _ ⟨i, hi⟩ rfl
      simp only [Nat.cast_zero, sub_zero, ha]
      split_ifs with h
      · rfl
      · exact absurd hi h
    | succ l ih =>
      rintro _ ⟨i, hi⟩ rfl
      have key : Φ (single (x, ⟨i, hi⟩) 1) (y, ⟨((l + 1 : ℕ) : ℤ), hj⟩) =
          Φ (lowerLevel (ZMod 2) X plusLevels (single (x, ⟨i, hi⟩) 1))
            (y, ⟨(l : ℤ), Int.natCast_nonneg l⟩) := by
        rw [hΦ, lowerLevel_coord]
        split_ifs with h
        · rfl
        · exact absurd (show (0 : ℤ) ≤ (l : ℤ) + 1 by omega) h
      rw [key, lowerLevel, linearCombination_single, one_smul]
      by_cases h : i - 1 ∈ plusLevels
      · rw [dif_pos h, ih (Int.natCast_nonneg l) _ ⟨i - 1, h⟩ rfl]
        exact congrArg _ (by push_cast; ring)
      · rw [dif_neg h, map_zero, Finsupp.zero_apply]
        have h : ¬ (0 : ℤ) ≤ i - 1 := h
        exact (hneg _ _ _ (by push_cast; omega)).symm
  · simp only [ha] at hn
    split_ifs at hn with h
    · have := hh (x, ⟨n, h⟩) (y, ⟨0, le_refl (0 : ℤ)⟩) (mem_support_iff.2 hn)
      simp only [levelDegree] at this
      omega
    · exact absurd rfl hn

end KnotFloer.SurgeryFormula

end
