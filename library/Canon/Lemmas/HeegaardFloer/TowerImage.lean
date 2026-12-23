/-
The image of the infinity flavour in the plus flavour consists of the infinitely divisible classes.
-/
import Canon.Lemmas.HeegaardFloer.GradedTower

/-!
# The image of `π` and divisibility by `U`

For coefficients that lower the degree by one, a homogeneous class of the plus flavour is in the
image of `π` exactly when it is divisible by every power of `U`: preimages may be shifted up by
`U⁻¹`, and `π` is onto in high degrees.  So isomorphisms of plus homology modules that keep the
degrees keep the bottom of the tower.

## Main results

* `FloerAnalysis.GradedTower.mem_infinityImage_iff_forall_pow_smul`.
* `FloerAnalysis.GradedTower.isLevelTowerBottom_iff_of_equiv`.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

noncomputable section

namespace FloerAnalysis

namespace GradedTower

open FlavourLevels PolynomialHomology

section Levels

variable (R : Type*) [CommRing R] (G : Type*)

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

variable {R G} {L L' : Set ℤ}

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
        by_cases h : (k : ℤ) - e ∈ L
        · rw [dif_pos h]
          refine Finsupp.single_eq_of_ne fun h' => he ?_
          have h₂ : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rw [dif_neg h]
      refine Eq.trans ?_ hL.symm
      by_cases h : (i : ℤ) + e ∈ L'
      · rw [dif_pos h, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
        intro h'
        have h₂ : (k : ℤ) = i + e := congrArg (fun p : G × L' => (p.2 : ℤ)) h'
        exact he h₂.symm
      · rw [dif_neg h, smul_zero, Finsupp.zero_apply]

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- On all levels, opposite shifts are inverse to each other. -/
private theorem levelShift_levelShift {e e' : ℤ} (h : e + e' = 0)
    (v : G × Flavour.infinity.levels →₀ R) :
    levelShift R G e Flavour.infinity.levels Flavour.infinity.levels
      (levelShift R G e' Flavour.infinity.levels Flavour.infinity.levels v) = v := by
  refine Finsupp.ext fun ⟨x, i⟩ => ?_
  refine (levelShift_apply e _ x i).trans
    ((dif_pos (show (i : ℤ) - e ∈ Flavour.infinity.levels from trivial)).trans ?_)
  refine (levelShift_apply e' v x _).trans
    ((dif_pos (show (i : ℤ) - e - e' ∈ Flavour.infinity.levels from trivial)).trans ?_)
  exact congrArg (fun k : Flavour.infinity.levels => v (x, k))
    (Subtype.ext (show (i : ℤ) - e - e' = i by omega))

end Levels

variable {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R} {M : G → ℤ}

open Classical in
/-- `U` takes the part of a degree to the part two below. -/
theorem lowerLevel_filter (v : G × Flavour.plus.levels →₀ R) (j : ℤ) :
    lowerLevel R G Flavour.plus.levels (v.filter fun p => levelDegree M p = j) =
      (lowerLevel R G Flavour.plus.levels v).filter fun p => levelDegree M p = j - 2 := by
  refine Finsupp.ext fun ⟨x, i⟩ => ?_
  have hi : (0 : ℤ) ≤ i := i.2
  have h : (i : ℤ) - -1 ∈ Flavour.plus.levels := show (0 : ℤ) ≤ _ by omega
  rw [lowerLevel_eq, levelShift_apply, dif_pos h, Finsupp.filter_apply, Finsupp.filter_apply,
    levelShift_apply, dif_pos h]
  have e : (levelDegree M (x, i) = j - 2) ↔
      levelDegree M (x, (⟨(i : ℤ) - -1, h⟩ : Flavour.plus.levels)) = j := by
    simp only [levelDegree]
    omega
  by_cases hc : levelDegree M (x, (⟨(i : ℤ) - -1, h⟩ : Flavour.plus.levels)) = j
  · rw [if_pos hc, if_pos (e.2 hc)]
  · rw [if_neg hc, if_neg (mt e.1 hc)]

open Classical in
/-- A power of `U` takes the part of a degree to the part twice as much below. -/
theorem pow_lowerLevel_filter (v : G × Flavour.plus.levels →₀ R) (j : ℤ) (n : ℕ) :
    (lowerLevel R G Flavour.plus.levels ^ n) (v.filter fun p => levelDegree M p = j) =
      ((lowerLevel R G Flavour.plus.levels ^ n) v).filter
        fun p => levelDegree M p = j - 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, lowerLevel_filter]
    congr 2
    push_cast
    ring_nf

variable [Finite G] (H : IsGradedBy c M)

include H

/-- Every value of `π` is `U` of a value of `π`. -/
theorem exists_mem_infinityImage_X_smul {g : levelHomology c Flavour.plus.levels}
    (hg : g ∈ levelInfinityImage c) :
    ∃ g' ∈ levelInfinityImage c, (X : R[X]) • g' = g := by
  obtain ⟨h, hh⟩ := (mem_infinityImage_iff H g).1 hg
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (H.commute Flavour.infinity) h
  rw [(mapsToPlus_iff H v hv g).1 hh]
  let T := levelShift R G 1 Flavour.infinity.levels Flavour.infinity.levels
  have hU : lowerLevel R G Flavour.infinity.levels (T v) = v := by
    rw [lowerLevel_eq]
    exact levelShift_levelShift (by norm_num) v
  have hT : levelDifferential c Flavour.infinity.levels (T v) = 0 := by
    have hz := LinearMap.congr_fun (H.commute Flavour.infinity).eq (T v)
    rw [Module.End.mul_apply, Module.End.mul_apply, hU, hv, lowerLevel_eq] at hz
    rw [← levelShift_levelShift (add_neg_cancel 1)
      (levelDifferential c Flavour.infinity.levels (T v)), hz, map_zero]
  refine ⟨_, Submodule.subset_span ⟨_, (mapsToPlus_iff H (T v) hT _).2 rfl⟩, ?_⟩
  refine (X_smul_cycleClass (H.commute Flavour.plus) _ _).trans (cycleClass_eq _ ?_)
  suffices lowerLevel R G _ (plusProjection R G (T v)) = plusProjection R G v by
    rw [this, sub_self]; exact zero_mem _
  refine Finsupp.ext fun ⟨x, i⟩ => ?_
  have hi : (0 : ℤ) ≤ i := i.2
  rw [lowerLevel_eq, levelShift_apply,
    dif_pos (show (i : ℤ) - -1 ∈ Flavour.plus.levels from show (0 : ℤ) ≤ _ by omega),
    projection_apply, projection_apply, levelShift_apply,
    dif_pos (show (i : ℤ) - -1 - 1 ∈ Flavour.infinity.levels from trivial)]
  simp

/-- **The homogeneous image of `π` is what every power of `U` divides.** -/
theorem mem_infinityImage_iff_forall_pow_smul {k : ℤ} {g : levelHomology c Flavour.plus.levels}
    (hg : g ∈ levelPlusPiece c M k) :
    g ∈ levelInfinityImage c ↔
      ∀ n : ℕ, ∃ g' : levelHomology c Flavour.plus.levels, (X ^ n : R[X]) • g' = g := by
  classical
  refine ⟨fun hi n => ?_, fun hdiv => ?_⟩
  · suffices ∃ g' ∈ levelInfinityImage c, (X ^ n : R[X]) • g' = g from this.imp fun _ h => h.2
    induction n with
    | zero => exact ⟨g, hi, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      obtain ⟨g', hg', rfl⟩ := ih
      obtain ⟨g'', hg'', rfl⟩ := exists_mem_infinityImage_X_smul H hg'
      exact ⟨g'', hg'', by rw [pow_succ, mul_smul]⟩
  obtain ⟨k₁, hk₁⟩ := exists_bijective_high H
  obtain ⟨g', hg'⟩ := hdiv (k₁ - k).toNat
  set n := (k₁ - k).toNat
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.plus) hg
  obtain ⟨v', hv', rfl⟩ := exists_cycleClass_eq (H.commute Flavour.plus) g'
  replace hg' := (pow_smul_cycleClass (H.commute Flavour.plus) v' hv' n).symm.trans hg'
  obtain ⟨u, hu⟩ := sub_mem_range (H.commute Flavour.plus) hg'
  have hw := (H.lowersByOne Flavour.plus.levels).filter_cycle hv' (k + 2 * n)
  obtain ⟨h, -, hh⟩ := (hk₁ (k + 2 * n) (by omega)).1 _ (cycleClass_mem_piece (hv := hw)
    (H.commute Flavour.plus) (filter_mem_supported v' _))
  have hmem := Submodule.smul_mem (levelInfinityImage c) (X ^ n : R[X])
    (Submodule.subset_span ⟨h, hh⟩)
  replace hmem := (pow_smul_cycleClass (H.commute Flavour.plus) _ hw n) ▸ hmem
  refine Eq.subst (motive := fun z => z ∈ levelInfinityImage c) (cycleClass_eq _ ?_) hmem
  refine ⟨u.filter fun p => levelDegree M p = k + 1, ?_⟩
  rw [(H.lowersByOne Flavour.plus.levels).map_filter, hu, Finsupp.filter_sub,
    add_sub_cancel_right, pow_lowerLevel_filter, add_sub_cancel_right]
  congr 1
  refine Finsupp.filter_eq_self_iff _ _ |>.2 fun p hp => ?_
  by_contra hne
  exact hp ((Finsupp.mem_supported' R _).1 hs p hne)

variable {G' : Type*} [Finite G'] {c' : G' → G' → ℤ → R} {M' : G' → ℤ}

/-- **An isomorphism of plus homology that keeps the degrees keeps the bottom of the tower.** -/
theorem isLevelTowerBottom_iff_of_equiv (H' : IsGradedBy c' M')
    (e : levelHomology c Flavour.plus.levels ≃ₗ[R[X]] levelHomology c' Flavour.plus.levels)
    {a a' : ℚ} (hdeg : ∀ g q, (∃ k : ℤ, g ∈ levelPlusPiece c M k ∧ q = k + a) ↔
      ∃ k : ℤ, e g ∈ levelPlusPiece c' M' k ∧ q = k + a') (d : ℚ) :
    IsLevelTowerBottom c M a d ↔ IsLevelTowerBottom c' M' a' d := by
  have himage : ∀ g k k', g ∈ levelPlusPiece c M k → e g ∈ levelPlusPiece c' M' k' →
      (g ∈ levelInfinityImage c ↔ e g ∈ levelInfinityImage c') := fun g k k' hk hk' => by
    rw [mem_infinityImage_iff_forall_pow_smul H hk, mem_infinityImage_iff_forall_pow_smul H' hk']
    refine forall_congr' fun n => ⟨fun ⟨g', hg'⟩ => ⟨e g', by rw [← map_smul, hg']⟩,
      fun ⟨g', hg'⟩ => ⟨e.symm g', e.injective (by rw [map_smul, e.apply_symm_apply, hg'])⟩⟩
  have hkill : ∀ (g) (r : R), C r • g = 0 ↔ C r • e g = 0 := fun g r => by
    rw [← map_smul, LinearEquiv.map_eq_zero_iff]
  unfold IsLevelTowerBottom IsLeastFreeDegree
  refine iff_of_eq (congrArg (fun s => IsLeast s d) (Set.ext fun q => ?_))
  constructor
  · rintro ⟨k, g, hg, hi, hne, hq⟩
    obtain ⟨k', hk', hq'⟩ := (hdeg g q).1 ⟨k, hg, hq⟩
    exact ⟨k', e g, hk', (himage g k k' hg hk').1 hi, fun r hr => mt (hkill g r).2 (hne r hr), hq'⟩
  · rintro ⟨k', g', hg', hi, hne, hq'⟩
    obtain ⟨g, rfl⟩ := e.surjective g'
    obtain ⟨k, hk, hq⟩ := (hdeg g q).2 ⟨k', hg', hq'⟩
    exact ⟨k, g, hk, (himage g k k' hk hg').2 hi, fun r hr => mt (hkill g r).1 (hne r hr), hq⟩

end GradedTower

end FloerAnalysis
