/-
Images of bottom classes under maps that raise rational degrees by at most a given amount.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.ReductionModTwo
import Canon.Lemmas.FloerAnalysis.Flavours.BlockProduct
import Canon.Lemmas.HeegaardFloer.GradedTower

/-!
# Free classes in the image of `π` and their degrees

A chain of the infinity complex is free in `+` when no non-zero multiple of its image under `π`
is a boundary.  The bottom of a tower is the least degree of a homogeneous free cycle, and `U`
of that cycle is not free.  A free cycle has a free homogeneous part in some block, and a map
given by coefficients that raise the degree by at most `r + 2 n` raises the degrees of a chain by
at most `r`.

## Main definitions

* `FloerTheory.Poincare.IsFreeInPlus c v`: no non-zero multiple of `π v` is a boundary.
* `FloerTheory.Poincare.ratDegree q`: the degree `q x + 2 i` of `[x, i]`.

## Main results

* `FloerTheory.Poincare.exists_bottom_cycle`, `le_of_isFreeInPlus`: the bottom as a cycle.
* `FloerTheory.Poincare.exists_part_isFreeInPlus`: a free part.
* `FloerTheory.Poincare.ratDegree_le_of_mem_support_levelMap`: the degrees of an image.
-/

open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis FloerAnalysis.FlavourLevels
  FloerAnalysis.GradedTower FloerAnalysis.PolynomialHomology Set
open scoped Polynomial

noncomputable section

namespace FloerTheory.Poincare

variable {R : Type*} [CommRing R] {G G' : Type*} [Finite G] [Finite G']

/-- No non-zero multiple of the image of the chain in `+` is a boundary. -/
def IsFreeInPlus (c : G → G → ℤ → R) (v : G × Flavour.infinity.levels →₀ R) : Prop :=
  ∀ r : R, r ≠ 0 → r • plusProjection R G v ∉ LinearMap.range (levelMap c Flavour.plus.levels)

/-- The rational degree `q x + 2 i` of `[x, i]`. -/
def ratDegree (q : G → ℚ) {L : Set ℤ} (p : G × L) : ℚ :=
  q p.1 + 2 * ((p.2 : ℤ) : ℚ)

omit [Finite G] in
/-- A coordinate of `U` of a chain of the infinity complex. -/
private theorem lowerLevel_infinity_apply (v : G × Flavour.infinity.levels →₀ R) (x : G)
    (k : Flavour.infinity.levels) :
    lowerLevel R G Flavour.infinity.levels v (x, k) = v (x, ⟨(k : ℤ) + 1, trivial⟩) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  | single p r =>
    obtain ⟨y, i⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    rw [dif_pos (show (i : ℤ) - 1 ∈ Flavour.infinity.levels from trivial), Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply, Finsupp.single_apply]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq, Subtype.ext_iff]
    exact and_congr_right fun _ => sub_eq_iff_eq_add

variable {c : G → G → ℤ → R} {M : G → ℤ} {a d : ℚ}

/-- **The bottom of a tower as a cycle.** -/
theorem exists_bottom_cycle (H : IsGradedBy c M) (hd : IsLevelTowerBottom c M a d) :
    ∃ w : G × Flavour.infinity.levels →₀ R,
      (∀ p ∈ w.support, ratDegree (fun x => (M x : ℚ) + a) p = d) ∧
      levelMap c Flavour.infinity.levels w = 0 ∧ IsFreeInPlus c w ∧
      ¬ IsFreeInPlus c (lowerLevel R G Flavour.infinity.levels w) := by
  classical
  obtain ⟨⟨k, g, hg, hi, hne, rfl⟩, hleast⟩ := hd
  obtain ⟨h, hh, hhg⟩ := exists_mem_infinityPiece H hg hi
  obtain ⟨w, hw, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hh
  obtain rfl := (mapsToPlus_iff H w hw g).1 hhg
  have hsupp : ∀ p ∈ w.support, levelDegree M p = k := fun p hp => by
    by_contra hne'
    exact Finsupp.mem_support_iff.1 hp ((Finsupp.mem_supported' R _).1 hs p hne')
  refine ⟨w, fun p hp => ?_, hw, fun r hr hmem => hne r hr ?_, fun hfree => ?_⟩
  · have := hsupp p hp
    simp only [levelDegree] at this
    rw [ratDegree, ← this]
    push_cast
    ring
  · exact (C_smul_cycleClass (H.commute Flavour.plus) r _ _).trans
      ((cycleClass_eq_zero (H.commute Flavour.plus)).2 hmem)
  · have hw' : levelDifferential c Flavour.infinity.levels
        (lowerLevel R G Flavour.infinity.levels w) = 0 := by
      have := LinearMap.congr_fun (H.commute Flavour.infinity).eq w
      simp only [Module.End.mul_apply] at this
      rw [← this, hw, map_zero]
    have hs' : lowerLevel R G Flavour.infinity.levels w ∈
        Finsupp.supported R R {p | levelDegree M p = k - 2} := by
      refine (Finsupp.mem_supported' R _).2 fun ⟨y, j⟩ hp => ?_
      rw [lowerLevel_infinity_apply]
      refine Finsupp.notMem_support_iff.1 fun hm => hp ?_
      have := hsupp _ hm
      simp only [levelDegree, mem_ofPred_eq] at this ⊢
      omega
    have hp0 : levelDifferential c Flavour.plus.levels
        (plusProjection R G (lowerLevel R G Flavour.infinity.levels w)) = 0 := by
      rw [← projection_differential H, hw', map_zero]
    have := hleast ⟨k - 2, cycleClass (H.commute Flavour.plus) _ hp0,
      cycleClass_mem_piece (H.commute Flavour.plus) ((Finsupp.mem_supported' R _).2 fun ⟨y, j⟩ hp => by
        rw [projection_apply]
        exact (Finsupp.mem_supported' R _).1 hs' _ hp),
      Submodule.subset_span ⟨_, (mapsToPlus_iff H _ hw' _).2 rfl⟩, fun r hr h0 => hfree r hr
        ((cycleClass_eq_zero (H.commute Flavour.plus)).1
          ((C_smul_cycleClass (H.commute Flavour.plus) r _ hp0).symm.trans h0)), rfl⟩
    push_cast at this
    linarith

/-- **The bottom is at most the degree of a homogeneous free cycle.** -/
theorem le_of_isFreeInPlus [Nontrivial R] (H : IsGradedBy c M) (hd : IsLevelTowerBottom c M a d)
    {w : G × Flavour.infinity.levels →₀ R} {e : ℚ}
    (hs : ∀ p ∈ w.support, ratDegree (fun x => (M x : ℚ) + a) p = e)
    (hw : levelMap c Flavour.infinity.levels w = 0) (hfree : IsFreeInPlus c w) : d ≤ e := by
  classical
  obtain ⟨p₀, hp₀⟩ : w.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 =>
    hfree 1 one_ne_zero ⟨0, by rw [h0]; simp⟩
  have he := hs p₀ hp₀
  have hk : ∀ p ∈ w.support, levelDegree M p = levelDegree M p₀ := fun p hp => by
    have h1 := hs p hp
    rw [← he] at h1
    simp only [ratDegree] at h1
    have : ((M p.1 + 2 * (p.2 : ℤ) : ℤ) : ℚ) = ((M p₀.1 + 2 * (p₀.2 : ℤ) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hp0 : levelDifferential c Flavour.plus.levels (plusProjection R G w) = 0 := by
    rw [← projection_differential H, show levelDifferential c Flavour.infinity.levels w = 0 from hw,
      map_zero]
  have := hd.2 ⟨levelDegree M p₀, cycleClass (H.commute Flavour.plus) _ hp0,
    cycleClass_mem_piece (H.commute Flavour.plus) ((Finsupp.mem_supported' R _).2 fun ⟨y, j⟩ hp => by
      rw [projection_apply]
      exact Finsupp.notMem_support_iff.1 fun hm => hp (hk _ hm)),
    Submodule.subset_span ⟨_, (mapsToPlus_iff H _ hw _).2 rfl⟩, fun r hr h0 => hfree r hr
      ((cycleClass_eq_zero (H.commute Flavour.plus)).1
        ((C_smul_cycleClass (H.commute Flavour.plus) r _ hp0).symm.trans h0)), rfl⟩
  simp only [ratDegree, levelDegree] at he this
  push_cast at this
  linarith

variable {q : G → ℚ} {q' : G' → ℚ}

open Classical in
/-- Coefficients that lower the rational degree by one commute with taking a part. -/
theorem levelMap_filter (hq : ∀ x y n, c x y n ≠ 0 → q y = q x - 1 + 2 * n) {L : Set ℤ}
    (hfin : IsSummable c L) (v : G × L →₀ R) (e : ℚ) :
    levelMap c L (v.filter fun p => ratDegree q p = e) =
      (levelMap c L v).filter fun p => ratDegree q p = e - 1 := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.filter_zero]
  | add a b ha hb => rw [Finsupp.filter_add, map_add, ha, hb, map_add, Finsupp.filter_add]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, j⟩ => ?_
    rw [Finsupp.filter_apply, levelMap_single_apply hfin]
    by_cases h0 : c x y ((i : ℤ) - j) = 0
    · by_cases hx : ratDegree q (x, i) = e
      · rw [Finsupp.filter_single_of_pos (p := fun p => ratDegree q p = e) (h := hx),
          levelMap_single_apply hfin, h0]
        simp
      · rw [Finsupp.filter_single_of_neg (p := fun p => ratDegree q p = e) (h := hx), map_zero, h0]
        simp
    · have hd := hq x y _ h0
      push_cast at hd
      by_cases hx : ratDegree q (x, i) = e
      · rw [Finsupp.filter_single_of_pos (p := fun p => ratDegree q p = e) (h := hx),
          levelMap_single_apply hfin, if_pos]
        simp only [ratDegree] at hx ⊢
        linarith
      · rw [Finsupp.filter_single_of_neg (p := fun p => ratDegree q p = e) (h := hx), map_zero,
          if_neg, Finsupp.coe_zero, Pi.zero_apply]
        simp only [ratDegree] at hx ⊢
        exact fun h => hx (by linarith)

omit [Finite G] in
/-- **A map raises the degrees of a chain by at most its degree.** -/
theorem ratDegree_le_of_mem_support_levelMap {φ : G → G' → ℤ → R} {r : ℚ} {L : Set ℤ}
    (hfin : IsSummable φ L) (hφ : ∀ x y n, φ x y n ≠ 0 → q' y ≤ q x + r + 2 * n)
    {v : G × L →₀ R} {B : ℚ} (hv : ∀ p ∈ v.support, ratDegree q p ≤ B) :
    ∀ p ∈ (levelMap φ L v).support, ratDegree q' p ≤ B + r := by
  rintro ⟨y, j⟩ hp
  rw [Finsupp.mem_support_iff, levelMap_apply hfin] at hp
  obtain ⟨⟨x, i⟩, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have h1 := hφ x y _ (right_ne_zero_of_mul hne)
  have h2 := hv _ hx
  simp only [ratDegree] at h2 ⊢
  push_cast at h1
  linarith

omit [Finite G] in
/-- The natural map commutes with coefficients that vanish at negative multiplicities. -/
theorem plusProjection_levelMap {φ : G → G' → ℤ → R} (hφ : ∀ x y n, n < 0 → φ x y n = 0)
    (hfin : IsSummable φ Flavour.infinity.levels) (v : G × Flavour.infinity.levels →₀ R) :
    plusProjection R G' (levelMap φ Flavour.infinity.levels v) =
      levelMap φ Flavour.plus.levels (plusProjection R G v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    classical
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [projection_apply, levelMap_single_apply hfin]
    by_cases hi : (i : ℤ) ∈ Flavour.plus.levels
    · rw [show plusProjection R G (Finsupp.single (x, i) r) =
          Finsupp.single (x, (⟨(i : ℤ), hi⟩ : Flavour.plus.levels)) r by simp [plusProjection, hi],
        levelMap_single_apply (isSummable_hat_plus hφ).2]
    · have hk : (0 : ℤ) ≤ k := k.2
      have hi' : (i : ℤ) < 0 := lt_of_not_ge hi
      rw [show plusProjection R G (Finsupp.single (x, i) r) = 0 by simp [plusProjection, hi],
        map_zero, hφ _ _ _ (by dsimp only; omega), mul_zero, Finsupp.coe_zero, Pi.zero_apply]

omit [Finite G] in
/-- The natural map commutes with reading off a block. -/
theorem plusProjection_toBlock (S : Set G) (v : G × Flavour.infinity.levels →₀ R) :
    plusProjection R S (toBlock S Flavour.infinity.levels v) =
      toBlock S Flavour.plus.levels (plusProjection R G v) :=
  Finsupp.ext fun ⟨x, i⟩ => by simp [projection_apply, toBlock_apply]

omit [Finite G] in
/-- The natural map commutes with the inclusion of a block. -/
theorem plusProjection_ofBlock (S : Set G) (v : S × Flavour.infinity.levels →₀ R) :
    plusProjection R G (ofBlock S Flavour.infinity.levels v) =
      ofBlock S Flavour.plus.levels (plusProjection R S v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    by_cases hi : (i : ℤ) ∈ Flavour.plus.levels <;>
      simp [ofBlock, plusProjection, hi, Finsupp.mapDomain_single]

variable [IsDomain R]

/-- **A free cycle has a free part** in some block and some degree. -/
theorem exists_part_isFreeInPlus {ι : Type*} [Fintype ι] (σ : G → ι)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hfin : IsSummable c Flavour.infinity.levels)
    (hσ : ∀ x y n, c x y n ≠ 0 → σ x = σ y)
    (hq : ∀ x y n, c x y n ≠ 0 → q y = q x - 1 + 2 * n)
    {w : G × Flavour.infinity.levels →₀ R} {B : ℚ} (hB : ∀ p ∈ w.support, ratDegree q p ≤ B)
    (hw : levelMap c Flavour.infinity.levels w = 0) (hfree : IsFreeInPlus c w) :
    ∃ (b : ι) (e : ℚ) (w' : (σ ⁻¹' {b} : Set G) × Flavour.infinity.levels →₀ R), e ≤ B ∧
      (∀ p ∈ w'.support, ratDegree (fun x => q x.1) p = e) ∧
      levelMap (restrictCoeff c (σ ⁻¹' {b}) (σ ⁻¹' {b})) Flavour.infinity.levels w' = 0 ∧
      IsFreeInPlus (restrictCoeff c (σ ⁻¹' {b}) (σ ⁻¹' {b})) w' := by
  classical
  let part : ℚ → G × Flavour.infinity.levels →₀ R := fun e => w.filter fun p => ratDegree q p = e
  let S := w.support.image fun p => ratDegree q p
  have hsum : ∑ e ∈ S, part e = w := by
    refine Finsupp.ext fun p => ?_
    rw [Finsupp.finsetSum_apply]
    simp only [part, Finsupp.filter_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.1 fun hp => h (Finset.mem_image_of_mem _ hp)).symm
  have hpart : ∀ e, levelMap c Flavour.infinity.levels (part e) = 0 := fun e => by
    rw [levelMap_filter hq hfin, hw, Finsupp.filter_zero]
  have hr : ∀ b, RespectsBlock c (σ ⁻¹' {b}) (σ ⁻¹' {b}) := fun b => respectsBlock_of_label hσ {b}
  by_contra hno
  push Not at hno
  have hkill : ∀ e ∈ S, ∀ b, ∃ r : R, r ≠ 0 ∧ r • plusProjection R _
      (toBlock (σ ⁻¹' {b}) Flavour.infinity.levels (part e)) ∈
        LinearMap.range (levelMap (restrictCoeff c (σ ⁻¹' {b}) (σ ⁻¹' {b})) Flavour.plus.levels) :=
    fun e he b => by
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.1 he
    have hnf := hno b (ratDegree q p₀) (toBlock (σ ⁻¹' {b}) _ (part (ratDegree q p₀))) (hB p₀ hp₀)
      (fun p hp => by
        rw [Finsupp.mem_support_iff, toBlock_apply] at hp
        by_contra hne
        exact hp (Finsupp.filter_apply_neg _ _ hne))
      (by rw [← toBlock_levelMap (hr b) hfin, hpart, map_zero])
    simpa [IsFreeInPlus, and_comm] using hnf
  choose! r hr0 hrmem using hkill
  refine hfree (∏ e ∈ S, ∏ b, r e b)
    (Finset.prod_ne_zero_iff.2 fun e he => Finset.prod_ne_zero_iff.2 fun b _ => hr0 e he b) ?_
  rw [show plusProjection R G w = ∑ e ∈ S, plusProjection R G (part e) by rw [← map_sum, hsum],
    Finset.smul_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  rw [← sum_ofBlock_toBlock σ (plusProjection R G (part e)), Finset.smul_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  obtain ⟨k, hk⟩ : r e b ∣ ∏ e ∈ S, ∏ b, r e b :=
    (Finset.dvd_prod_of_mem (r e) (Finset.mem_univ b)).trans
      (Finset.dvd_prod_of_mem (fun e => ∏ b, r e b) he)
  obtain ⟨u, hu⟩ := hrmem e he b
  refine ⟨k • ofBlock (σ ⁻¹' {b}) Flavour.plus.levels u, ?_⟩
  rw [map_smul, levelMap_ofBlock (hr b) (isSummable_hat_plus hneg).2, hu, plusProjection_toBlock,
    map_smul, smul_smul, hk, mul_comm k]

end FloerTheory.Poincare

end
