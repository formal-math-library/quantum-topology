/-
A map that is not zero on the hat homology is not zero at the generator of the plus homology.
-/
import Canon.Lemmas.ContactCurves.CobordismReduction
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated

/-!
# The image of the generator of the plus homology

Let a hat class `g` over the field with two elements go to a generator of the plus homology.  Then
`U` is zero there and every hat class is a combination of `g` and the class of the arrows of
multiplicity one from `g`.  A map that commutes with the differentials in the multiplicities zero
and one carries the second class to the like class of the image of `g`.  So it is zero on the hat
homology when it is zero at `g`.

## Main definitions

* `FurtherProofs.ContactClass.nextMap c`: the coefficients of multiplicity one on the hat chains.

## Main results

* `FurtherProofs.ContactClass.levelMap_nextMap_add`: composites in multiplicity one.
* `FurtherProofs.ContactClass.exists_eq_add_nextMap`: the hat cycles.
* `FurtherProofs.ContactClass.apply_ne_zero_of_isHomogeneousGenerator`: the image of the
  generator.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open HeegaardFloer.PolynomialHomology HeegaardFloer.AnalyticDiagram
open ContactCurves.CobordismReduction
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {R : Type*} [CommRing R] {G G' G'' : Type*}

/-- The coefficients of multiplicity one as a map of the chains of the hat flavour. -/
def nextMap (c : G → G' → ℤ → R) :
    (G × Flavour.hat.levels →₀ R) →ₗ[R] (G' × Flavour.hat.levels →₀ R) :=
  levelMap (fun x y n => if n < 0 then 0 else c x y (n + 1)) Flavour.hat.levels

theorem levelMap_hat_single_apply [Finite G'] (c : G → G' → ℤ → R) (x : G) (y : G')
    (i k : Flavour.hat.levels) :
    levelMap c Flavour.hat.levels (Finsupp.single (x, i) 1) (y, k) = c x y 0 := by
  rw [levelMap_hat_cut c, levelMap_single_apply (isSummable_hat_plus (cut_neg c)).1, one_mul,
    show (i : ℤ) = 0 from i.2, show (k : ℤ) = 0 from k.2, if_neg (by simp)]
  rfl

/-- The composite of two maps of hat chains on a generator. -/
theorem levelMap_levelMap_hat_single_apply [Finite G'] [Finite G''] (a : G → G' → ℤ → R)
    (b : G' → G'' → ℤ → R) (x : G) (z : G'') (i k : Flavour.hat.levels) :
    levelMap b Flavour.hat.levels (levelMap a Flavour.hat.levels (Finsupp.single (x, i) 1)) (z, k) =
      ∑ᶠ y, a x y 0 * b y z 0 := by
  rw [levelMap_hat_cut a, levelMap_hat_cut b, ← LinearMap.comp_apply,
    (levelMap_comp_hat_plus (cut_neg a) (cut_neg b)).1, levelMap_hat_single_apply]
  simp [convolve]

/-- A convolution in multiplicity one. -/
theorem convolve_one [Finite G'] (a : G → G' → ℤ → R) (b : G' → G'' → ℤ → R) (x : G) (z : G'') :
    convolve a b x z 1 = ∑ᶠ y, a x y 0 * b y z 1 + ∑ᶠ y, a x y 1 * b y z 0 := by
  rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  simp [convolve, show Finset.Icc (0 : ℤ) 1 = {0, 1} from rfl]

/-- **The composite in multiplicity one.** -/
theorem levelMap_nextMap_add [Finite G'] [Finite G''] (a : G → G' → ℤ → R) (b : G' → G'' → ℤ → R)
    (v : G × Flavour.hat.levels →₀ R) :
    levelMap b Flavour.hat.levels (nextMap a v) + nextMap b (levelMap a Flavour.hat.levels v) =
      nextMap (convolve a b) v := by
  have key : levelMap b Flavour.hat.levels ∘ₗ nextMap a +
      nextMap b ∘ₗ levelMap a Flavour.hat.levels = nextMap (convolve a b) := by
    refine Finsupp.lhom_ext' fun ⟨x, i⟩ => LinearMap.ext_ring (Finsupp.ext fun ⟨z, k⟩ => ?_)
    simp only [nextMap, LinearMap.comp_apply, LinearMap.add_apply, Finsupp.lsingle_apply,
      Finsupp.add_apply, levelMap_levelMap_hat_single_apply, levelMap_hat_single_apply, lt_irrefl,
      if_false, zero_add]
    rw [convolve_one, add_comm]
  exact LinearMap.congr_fun key v

/-- Coefficients that agree in multiplicity one. -/
theorem nextMap_congr {a b : G → G' → ℤ → R} (h : ∀ x y, a x y 1 = b x y 1) :
    nextMap a = nextMap b :=
  levelMap_hat_congr fun x y => by simpa using h x y

theorem nextMap_eq_zero [Finite G'] {a : G → G' → ℤ → R} (h : ∀ x y, a x y 1 = 0) :
    nextMap a = 0 := by
  refine Finsupp.lhom_ext' fun ⟨x, i⟩ => LinearMap.ext_ring (Finsupp.ext fun ⟨y, k⟩ => ?_)
  simp only [nextMap, LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    Finsupp.coe_zero, Pi.zero_apply, levelMap_hat_single_apply, lt_irrefl, if_false, zero_add, h]

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {L L' : Set ℤ} (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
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
      have h1 : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have h2 : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (sub_eq_iff_eq_add.2 he.symm)
      rw [dif_pos hi, dif_pos hk, h1, h2]
      by_cases hu : u = x
      · subst hu
        simp
      · simp [Finsupp.single_apply, hu]
    · have h1 : ∀ h : (i : ℤ) + e ∈ L', ((u, ⟨(i : ℤ) + e, h⟩) : G × L') ≠ (x, k) := fun h h' => by
        have h3 := congrArg Subtype.val (Prod.mk.inj h').2
        exact he h3
      have h2 : ∀ h : (k : ℤ) - e ∈ L, ((u, i) : G × L) ≠ (x, ⟨(k : ℤ) - e, h⟩) := fun h h' => by
        have h3 := congrArg Subtype.val (Prod.mk.inj h').2
        exact he (eq_sub_iff_add_eq.1 h3)
      split_ifs <;> simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, smul_zero,
        Finsupp.single_apply, h1, h2, if_false]

open Classical in
/-- A coordinate of a chain that is shifted twice. -/
private theorem levelShift_levelShift_apply {L L' L'' : Set ℤ} (e e' : ℤ) (v : G × L →₀ R) (x : G)
    (k : L'') :
    levelShift R G e' L' L'' (levelShift R G e L L' v) (x, k) =
      if (k : ℤ) - e' ∈ L' then
        if h : (k : ℤ) - e' - e ∈ L then v (x, ⟨(k : ℤ) - e' - e, h⟩) else 0
      else 0 := by
  by_cases h : (k : ℤ) - e' ∈ L'
  · rw [levelShift_apply, dif_pos h, if_pos h]
    exact levelShift_apply e v x _
  · rw [levelShift_apply, dif_neg h, if_neg h]

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq {L : Set ℤ} : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · have h' : (p.2 : ℤ) + -1 ∈ L := by rwa [← sub_eq_add_neg]
    rw [dif_pos h, dif_pos h'] <;> rfl
  · have h' : ¬ (p.2 : ℤ) + -1 ∈ L := by rwa [← sub_eq_add_neg]
    rw [dif_neg h, dif_neg h']

/-- A coordinate of the differential of the hat flavour on a generator. -/
private theorem levelDifferential_hat_single_apply [Finite G] (c : G → G → ℤ → R) (x : G)
    (i : Flavour.hat.levels) (y : G) (k : Flavour.hat.levels) :
    levelDifferential c Flavour.hat.levels (Finsupp.single (x, i) 1) (y, k) =
      c x y ((i : ℤ) - k) := by
  have hi : (i : ℤ) = 0 := i.2
  have hk : (k : ℤ) = 0 := k.2
  rw [hi, hk, sub_zero]
  exact levelMap_hat_single_apply c x y i k

/-- A coordinate of the differential of the plus flavour on a generator. -/
private theorem levelDifferential_single_apply [Finite G] {c : G → G → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (x : G) (i : Flavour.plus.levels) (y : G)
    (k : Flavour.plus.levels) :
    levelDifferential c Flavour.plus.levels (Finsupp.single (x, i) 1) (y, k) =
      c x y ((i : ℤ) - k) := by
  change levelMap c Flavour.plus.levels (Finsupp.single (x, i) 1) (y, k) = _
  rw [levelMap_single_apply (isSummable_hat_plus hneg).2, one_mul]

open Classical in
/-- A shift is a chain map when no arrow runs from a discarded level to a kept one. -/
private theorem levelShift_levelDifferential [Finite G] {c : G → G → ℤ → R} {L L' : Set ℤ}
    (hL : ∀ (x : G) (i : L) (y : G) (k : L),
      levelDifferential c L (Finsupp.single (x, i) 1) (y, k) = c x y ((i : ℤ) - k))
    (hL' : ∀ (x : G) (i : L') (y : G) (k : L'),
      levelDifferential c L' (Finsupp.single (x, i) 1) (y, k) = c x y ((i : ℤ) - k))
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (h : ∀ i ∈ L, ∀ k ∈ L', (k - e ∈ L ↔ i + e ∈ L') ∨ i + e < k) (v : G × L →₀ R) :
    levelShift R G e L L' (levelDifferential c L v) =
      levelDifferential c L' (levelShift R G e L L' v) := by
  suffices key : levelShift R G e L L' ∘ₗ levelDifferential c L =
      levelDifferential c L' ∘ₗ levelShift R G e L L' from LinearMap.congr_fun key v
  refine Finsupp.lhom_ext' fun ⟨x, i⟩ => LinearMap.ext_ring (Finsupp.ext fun ⟨y, k⟩ => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have hs : levelShift R G e L L' (Finsupp.single (x, i) 1) =
      if h : (i : ℤ) + e ∈ L' then Finsupp.single (x, ⟨(i : ℤ) + e, h⟩) 1 else 0 := by
    simp only [levelShift, Finsupp.linearCombination_single, one_smul]
  rw [levelShift_apply, hs]
  by_cases h1 : (k : ℤ) - e ∈ L <;> by_cases h2 : (i : ℤ) + e ∈ L'
  · rw [dif_pos h1, dif_pos h2, hL, hL']
    exact congrArg (c x y) (show (i : ℤ) - ((k : ℤ) - e) = (i : ℤ) + e - k by ring)
  · rw [dif_pos h1, dif_neg h2, hL, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    rcases h i i.2 k k.2 with h | h
    · exact absurd (h.1 h1) h2
    · exact hneg x y _ (show (i : ℤ) - ((k : ℤ) - e) < 0 by omega)
  · rw [dif_neg h1, dif_pos h2, hL']
    rcases h i i.2 k k.2 with h | h
    · exact absurd (h.2 h2) h1
    · exact (hneg x y _ (show (i : ℤ) + e - k < 0 by omega)).symm
  · rw [dif_neg h1, dif_neg h2, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- On the plus flavour the variable commutes with the differential. -/
private theorem commute_plus [Finite G] {c : G → G → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) := by
  refine (commute_iff_eq _ _).2 (LinearMap.ext fun v => ?_)
  rw [Module.End.mul_apply, Module.End.mul_apply, lowerLevel_eq]
  refine levelShift_levelDifferential (levelDifferential_single_apply hneg)
    (levelDifferential_single_apply hneg) hneg (-1) (fun i hi k hk => ?_) v
  have hi' : 0 ≤ i := hi
  have hk' : 0 ≤ k := hk
  change (0 ≤ k - -1 ↔ 0 ≤ i + -1) ∨ i + -1 < k
  omega

/-- **The hat cycles.**  When every cycle of the plus complex is a boundary or homologous to the
hat cycle `v`, every hat cycle is, up to boundaries, a combination of `v` and the arrows of
multiplicity one from `v`. -/
theorem exists_eq_add_nextMap [Finite G] {c : G → G → ℤ → ZMod 2}
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    {v : G × Flavour.hat.levels →₀ ZMod 2} (hv : levelDifferential c Flavour.hat.levels v = 0)
    (hgen : ∀ u, levelDifferential c Flavour.plus.levels u = 0 →
      u ∈ LinearMap.range (levelDifferential c Flavour.plus.levels) ∨
        u - levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels v ∈
          LinearMap.range (levelDifferential c Flavour.plus.levels))
    {e : G × Flavour.hat.levels →₀ ZMod 2} (he : levelDifferential c Flavour.hat.levels e = 0) :
    ∃ (k l : ZMod 2) (b : G × Flavour.hat.levels →₀ ZMod 2),
      e = k • v + l • nextMap c v + levelDifferential c Flavour.hat.levels b := by
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have hcomm := commute_plus hneg
  set δ := levelDifferential c Flavour.plus.levels
  set δ₀ := levelDifferential c Flavour.hat.levels with hδ₀
  set ι := levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels with hι'
  set ρ := levelShift (ZMod 2) G 0 Flavour.plus.levels Flavour.hat.levels
  set U := lowerLevel (ZMod 2) G Flavour.plus.levels
  set V := levelShift (ZMod 2) G 1 Flavour.plus.levels Flavour.plus.levels
  have hι : ∀ v, ι (δ₀ v) = δ (ι v) :=
    levelShift_levelDifferential (levelDifferential_hat_single_apply c)
      (levelDifferential_single_apply hneg) hneg 0
      fun i hi k hk => by simp only [mH, mP] at hi hk ⊢; omega
  have hU : ∀ u, U u = levelShift (ZMod 2) G (-1) _ _ u := fun u => by rw [← lowerLevel_eq]
  have hUι : ∀ v, U (ι v) = 0 := fun v => Finsupp.ext fun ⟨x, k⟩ => by
    rw [hU, levelShift_levelShift_apply]
    have := k.2
    simp only [mH, mP] at this ⊢
    split_ifs
    · omega
    all_goals rfl
  have hUV : ∀ u, U (V u) = u := fun u => Finsupp.ext fun ⟨x, k⟩ => by
    rw [hU, levelShift_levelShift_apply]
    have := k.2
    simp only [mP] at this ⊢
    rw [if_pos (by omega), dif_pos (by omega)]
    congr
    omega
  have hρι : ∀ v, ρ (ι v) = v := fun u => Finsupp.ext fun ⟨x, k⟩ => by
    rw [levelShift_levelShift_apply]
    have := k.2
    simp only [mP, mH] at this ⊢
    rw [if_pos (by omega), dif_pos (by omega)]
    congr
    omega
  have hιρ : ∀ {u}, U u = 0 → ι (ρ u) = u := fun {u} hu => Finsupp.ext fun ⟨x, k⟩ => by
    rw [levelShift_levelShift_apply]
    have := k.2
    simp only [mP, mH] at this ⊢
    by_cases hk : (k : ℤ) = 0
    · rw [if_pos (by omega), dif_pos (by omega)]
      congr
      omega
    · rw [if_neg (by omega)]
      have h := DFunLike.congr_fun hu (x, ⟨(k : ℤ) - 1, (mP _).2 (by omega)⟩)
      rw [hU, levelShift_apply, dif_pos ((mP _).2 (by dsimp only; omega))] at h
      refine h.symm.trans (congrArg u (Prod.ext rfl (Subtype.ext ?_)))
      exact show (k : ℤ) - 1 - -1 = k by ring
  -- the arrows from level one
  have hVι : ∀ v, δ (V (ι v)) = V (ι (δ₀ v)) + ι (nextMap c v) := by
    have key : δ ∘ₗ V ∘ₗ ι = V ∘ₗ ι ∘ₗ δ₀ + ι ∘ₗ nextMap c := by
      refine Finsupp.lhom_ext' fun ⟨x, i, hi⟩ => LinearMap.ext_ring (Finsupp.ext fun ⟨y, k⟩ => ?_)
      obtain rfl : i = 0 := hi
      have h1 : V (ι (Finsupp.single (x, ⟨0, (mH _).2 rfl⟩) 1)) =
          Finsupp.single (x, ⟨1, (mP _).2 zero_le_one⟩) 1 := by
        have h0 : (0 : ℤ) + 0 ∈ Flavour.plus.levels := (mP _).2 le_rfl
        have h1 : (0 : ℤ) + 0 + 1 ∈ Flavour.plus.levels := (mP _).2 zero_le_one
        simp only [ι, V, levelShift, Finsupp.linearCombination_single, one_smul, dif_pos h0,
          dif_pos h1]
        congr
      simp only [LinearMap.comp_apply, LinearMap.add_apply, Finsupp.lsingle_apply,
        Finsupp.add_apply, h1]
      rw [levelDifferential_single_apply hneg]
      have hk := (mP _).1 k.2
      have h2 : ∀ k, δ₀ (Finsupp.single (x, ⟨0, (mH _).2 rfl⟩) 1) (y, k) = c x y 0 :=
        fun k => levelMap_hat_single_apply c x y _ k
      have h3 : ∀ k, nextMap c (Finsupp.single (x, ⟨0, (mH _).2 rfl⟩) 1) (y, k) = c x y 1 :=
        fun k => (levelMap_hat_single_apply _ x y _ k).trans (by simp)
      simp only [V, ι, levelShift_apply, h2, h3, mH, mP, sub_zero]
      obtain hk | hk | hk : (k : ℤ) = 0 ∨ (k : ℤ) = 1 ∨ 1 < (k : ℤ) := by omega
      · simp [hk]
      · simp [hk]
      · rw [hneg x y _ (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega),
          add_zero]
    exact LinearMap.congr_fun key
  obtain ⟨k, w, hw⟩ : ∃ (k : ZMod 2) (w : _), δ w = ι (e - k • v) := by
    rcases hgen (ι e) (by rw [← hι, he, map_zero]) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact ⟨0, w, by rw [hw, zero_smul, sub_zero]⟩
    · exact ⟨1, w, by rw [hw, one_smul, map_sub]⟩
  have hUw : δ (U w) = 0 := by
    rw [← Module.End.mul_apply, ← hcomm.eq, Module.End.mul_apply, hw, hUι]
  obtain ⟨l, y, hy⟩ : ∃ (l : ZMod 2) (y : _), δ y = U w - l • ι v := by
    rcases hgen (U w) hUw with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact ⟨0, w, by rw [hw, zero_smul, sub_zero]⟩
    · exact ⟨1, w, by rw [hw, one_smul]⟩
  set t := w - δ (V y) - l • V (ι v) with ht
  have hUt : U t = 0 := by
    rw [ht, map_sub, map_sub, map_smul, hUV, ← Module.End.mul_apply U, hcomm.eq,
      Module.End.mul_apply, hUV, hy]
    abel
  refine ⟨k, l, ρ t, ?_⟩
  have h1 : ι (δ₀ (ρ t)) = ι (e - k • v - l • nextMap c v) := by
    rw [hι, hιρ hUt, ht, map_sub, map_sub, map_smul, hw, ← LinearMap.comp_apply δ, hsq, hVι, hv,
      map_zero, map_zero, zero_add, LinearMap.zero_apply, sub_zero]
    simp only [map_sub, map_smul]
  have h2 := congrArg ρ h1
  rw [hρι, hρι] at h2
  rw [h2]
  abel

/-- A class that goes to a generator of the plus homology has a hat cycle to which every cycle of
the plus complex is homologous, if it is not a boundary. -/
theorem exists_cycle_of_isHomogeneousGenerator [Finite G] {c : G → G → ℤ → ZMod 2}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) {r : G → G → Prop}
    {g : levelHomology c Flavour.hat.levels} (hg : IsHomogeneousGenerator.model c r g) :
    ∃ (v : G × Flavour.hat.levels →₀ ZMod 2) (hv : levelDifferential c Flavour.hat.levels v = 0),
      cycleClass (commute_lowerLevel_hat c) v hv = g ∧
        ∀ u, levelDifferential c Flavour.plus.levels u = 0 →
          u ∈ LinearMap.range (levelDifferential c Flavour.plus.levels) ∨
            u - levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels v ∈
              LinearMap.range (levelDifferential c Flavour.plus.levels) := by
  have hcomm := commute_plus hneg
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, -, hgen⟩ := hg
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
  simp only [LinearEquiv.symm_apply_apply] at hvw
  have hw0 := (mem_stableCycles hcomm).1 hw
  obtain rfl : w = levelShift (ZMod 2) G 0 Flavour.hat.levels Flavour.plus.levels v := by
    rw [hvw]
    refine Finsupp.induction_linear v (by simp [IsHomogeneousGenerator.inclusion])
      (fun a b ha hb => ?_) fun ⟨x, i, hi⟩ q => ?_
    · rw [map_add, ← ha, ← hb]
      exact Finsupp.mapDomain_add
    · obtain rfl : i = 0 := hi
      refine Finsupp.mapDomain_single.trans ?_
      have h0 : (0 : ℤ) + 0 ∈ Flavour.plus.levels := le_refl (0 : ℤ)
      simp only [levelShift, Finsupp.linearCombination_single, dif_pos h0]
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rfl
  refine ⟨v, (mem_stableCycles (commute_lowerLevel_hat c)).1 hv, rfl, fun u hu => ?_⟩
  obtain ⟨k, hk⟩ := hgen (cycleClass hcomm u hu)
  obtain rfl | rfl : k = 0 ∨ k = 1 := (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) k
  · refine Or.inl ((cycleClass_eq_zero hcomm (hv := hu)).1 (hk.symm.trans ?_))
    rw [map_zero, zero_smul]
    rfl
  · refine Or.inr (PolynomialHomology.sub_mem_range hcomm (hv := hu) (hw := hw0)
      (hk.symm.trans ?_))
    rw [map_one, one_smul]
    rfl

/-- **The image of the generator.**  A map that commutes with the differentials in the
multiplicities zero and one and is not zero on the hat homology is not zero at a class that goes to
a generator of the plus homology. -/
theorem apply_ne_zero_of_isHomogeneousGenerator [Finite G] [Finite G'] {c : G → G → ℤ → ZMod 2}
    {c' : G' → G' → ℤ → ZMod 2} {f : G → G' → ℤ → ZMod 2}
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (hsq' : ∀ x y, convolve c' c' x y 1 = 0)
    (hcomm : ∀ x y, convolve f c' x y 1 = convolve c f x y 1)
    {m : levelHomology c Flavour.hat.levels →ₗ[(ZMod 2)[X]] levelHomology c' Flavour.hat.levels}
    (hm : InducesOnHomology (levelMap f Flavour.hat.levels) m)
    (hne : ∃ v, levelDifferential c Flavour.hat.levels v = 0 ∧ levelMap f Flavour.hat.levels v ∉
      LinearMap.range (levelDifferential c' Flavour.hat.levels))
    {r : G → G → Prop} {g : levelHomology c Flavour.hat.levels}
    (hg : IsHomogeneousGenerator.model c r g) : m g ≠ 0 := fun h0 => by
  obtain ⟨e, he, hfe⟩ := hne
  obtain ⟨v, hv, rfl, hgen⟩ := exists_cycle_of_isHomogeneousGenerator hneg hg
  obtain ⟨k, l, b, rfl⟩ := exists_eq_add_nextMap hneg hsq hv hgen he
  have hcomm₀ : ∀ v, levelMap f Flavour.hat.levels (levelDifferential c Flavour.hat.levels v) =
      levelDifferential c' Flavour.hat.levels (levelMap f Flavour.hat.levels v) :=
    LinearMap.congr_fun hm.1
  obtain ⟨w, hw⟩ : levelMap f Flavour.hat.levels v ∈
      LinearMap.range (levelDifferential c' Flavour.hat.levels) := by
    obtain ⟨hfv, h⟩ := hm.2.2 v ((mem_stableCycles (commute_lowerLevel_hat c)).2 hv)
    exact (cycleClass_eq_zero (commute_lowerLevel_hat c')
      (hv := (mem_stableCycles (commute_lowerLevel_hat c')).1 hfv)).1 (h.symm.trans h0)
  refine hfe ?_
  rw [map_add, map_add, map_smul, map_smul, hcomm₀]
  refine add_mem (add_mem (Submodule.smul_mem _ _ ⟨w, hw⟩) (Submodule.smul_mem _ _ ?_)) ⟨_, rfl⟩
  have h1 := levelMap_nextMap_add c f v
  have h2 := levelMap_nextMap_add c' c' w
  have hv' : levelMap c Flavour.hat.levels v = 0 := hv
  have hw' : levelMap c' Flavour.hat.levels w = levelMap f Flavour.hat.levels v := hw
  rw [← nextMap_congr hcomm, ← levelMap_nextMap_add f c' v, hv', map_zero, add_zero] at h1
  rw [nextMap_eq_zero hsq', LinearMap.zero_apply, hw', add_comm] at h2
  refine ⟨nextMap f v - nextMap c' w, ?_⟩
  change levelMap c' Flavour.hat.levels _ = _
  rw [map_sub, h1, eq_neg_of_add_eq_zero_right h2, sub_neg_eq_add]

end FurtherProofs.ContactClass

end
