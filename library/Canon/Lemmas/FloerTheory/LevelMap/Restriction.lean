/-
The maps of the flavours given by one set of coefficients are induced from the map on all levels.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Maps of flavours induced from the map on all levels

Coefficients that vanish for negative multiplicities give a map on every flavour.  The map on the
negative levels is the restriction of the map on all levels, and the map on the levels of `+` is
the map that it induces on the quotient.

## Main definitions and results

* `FloerTheory.LevelMap.levelShift`: `[x, i] ↦ [x, i + e]` between two sets of levels.
* `FloerTheory.LevelMap.levelShift_levelMap`: shifts of levels commute with the maps.
* `FloerTheory.LevelMap.levelMap_minus`: the map on `-` is the restriction.
* `FloerTheory.LevelMap.levelMap_plus`: the map on `+` is the induced one.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace FloerTheory.LevelMap

variable {R : Type*} [CommRing R] {G G' : Type*} [Finite G'] {L L' : Set ℤ}
  {c : G → G' → ℤ → R}

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
noncomputable def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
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

/-- A shift of levels commutes with a map given by coefficients that vanish for negative
multiplicities when no level that is kept lies below a level that is discarded. -/
theorem levelShift_levelMap (hfin : IsSummable c L) (hfin' : IsSummable c L')
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (hL : ∀ i ∈ L, ∀ k ∈ L', (k - e ∈ L ↔ i + e ∈ L') ∨ i + e < k) :
    levelShift R G' e L L' ∘ₗ levelMap c L = levelMap c L' ∘ₗ levelShift R G e L L' := by
  classical
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => Finsupp.ext fun ⟨y, k⟩ => ?_
  have hR : levelMap c L' (levelShift R G e L L' (Finsupp.single (x, i) r)) (y, k) =
      if (i : ℤ) + e ∈ L' then r * c x y ((i : ℤ) + e - k) else 0 := by
    simp only [levelShift, Finsupp.linearCombination_single]
    split_ifs with h
    · rw [Finsupp.smul_single, smul_eq_mul, mul_one, levelMap_single_apply hfin']
    · simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hR, levelShift_apply]
  rcases hL i i.2 k k.2 with hiff | hlt
  · by_cases h : (k : ℤ) - e ∈ L
    · rw [dif_pos h, if_pos (hiff.1 h), levelMap_single_apply hfin]
      congr 2
      dsimp only
      ring
    · rw [dif_neg h, if_neg fun h' => h (hiff.2 h')]
  · rw [hneg x y ((i : ℤ) + e - k) (by omega), mul_zero, ite_self]
    split_ifs with h
    · rw [levelMap_single_apply hfin, hneg _ _ _ (by dsimp only; omega), mul_zero]
    · rfl

/-- **The map on `-` is the restriction of the map on all levels.** -/
theorem levelMap_minus (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hfin : ∀ x y, {n | c x y n ≠ 0}.Finite) :
    levelShift R G' 0 Flavour.minus.levels Flavour.infinity.levels ∘ₗ
        levelMap c Flavour.minus.levels =
      levelMap c Flavour.infinity.levels ∘ₗ
        levelShift R G 0 Flavour.minus.levels Flavour.infinity.levels :=
  levelShift_levelMap (isSummable_of_finite hfin _) (isSummable_of_finite hfin _) hneg 0
    fun i hi k _ => by
      by_cases hk : k < 0
      · exact Or.inl ⟨fun _ => trivial, fun _ => show k - 0 < 0 by omega⟩
      · exact Or.inr (by have : i < 0 := hi; omega)

/-- **The map on `+` is induced from the map on all levels**: the projection carries the one to
the other. -/
theorem levelMap_plus (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hfin : ∀ x y, {n | c x y n ≠ 0}.Finite) :
    levelShift R G' 0 Flavour.infinity.levels Flavour.plus.levels ∘ₗ
        levelMap c Flavour.infinity.levels =
      levelMap c Flavour.plus.levels ∘ₗ
        levelShift R G 0 Flavour.infinity.levels Flavour.plus.levels :=
  levelShift_levelMap (isSummable_of_finite hfin _) (isSummable_of_finite hfin _) hneg 0
    fun i _ k hk => by
      by_cases hi : 0 ≤ i
      · exact Or.inl ⟨fun _ => show 0 ≤ i + 0 by omega, fun _ => trivial⟩
      · exact Or.inr (by have : 0 ≤ k := hk; omega)

end FloerTheory.LevelMap
