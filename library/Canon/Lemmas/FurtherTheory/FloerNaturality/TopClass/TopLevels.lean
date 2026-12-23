/-
The highest class of the levels `i ≤ 0` and of the level zero.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated
import Canon.Lemmas.HeegaardFloer.GradedTower

/-!
# The highest class of the levels `i ≤ 0`

Let finitely many generators carry counts `c x y n` that lower the degree `M x + 2 i` of `[x, i]`
by one, with square zero.  The pairs `[x, i]` with `i ≤ 0` form a complex in which `U` is injective,
and the quotient by the image of `U` is the complex of the level zero.  So the homologies of the two
vanish above the same degree, and in that degree they agree: a cycle of the levels `i ≤ 0` gives the
highest class exactly when its part in the level zero does.

## Main definitions

* `FurtherTheory.FloerNaturality.levelShift`: `[x, i] ↦ [x, i + e]` between two sets of levels.
* `FurtherTheory.FloerNaturality.IsTopCycle c M L e θ`: the cycle `θ` of degree `e` in the levels
  `L` spans the homology of that degree, and there is none in higher degrees.

## Main results

* `FurtherTheory.FloerNaturality.isTopCycle_hat_iff`: the comparison.
* `FurtherTheory.FloerNaturality.exists_isTopCycle_nonPositive`: a cycle of the level zero with the
  highest class lifts.
-/

open Set HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis FloerAnalysis.FlavourLevels
  FloerAnalysis.GradedTower

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R} {M : G → ℤ} {L L' : Set ℤ}
  {e k : ℤ}

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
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
    · refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
      · split_ifs with h
        · rw [Finsupp.smul_single, Finsupp.single_apply, if_neg]
          intro h'
          exact he (congrArg (fun p : G × L' => (p.2 : ℤ)) h')
        · simp
      · split_ifs with h
        · rw [Finsupp.single_apply, if_neg]
          intro h'
          have h₂ : (i : ℤ) = k - e := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          exact he (by omega)
        · rfl

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y (i - k) := by
  change levelMap c L (Finsupp.single (x, i) r) (y, k) = _
  exact levelMap_single_apply hfin ..

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- A shift is a chain map when no arrow runs from a discarded level to a kept one. -/
private theorem levelShift_levelDifferential [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hfin' : ∀ x y, ∀ i ∈ L', {k | k ∈ L' ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (hL : ∀ i ∈ L, ∀ k ∈ L', (k - e ∈ L ↔ i + e ∈ L') ∨ i + e < k) (v : G × L →₀ R) :
    levelShift R G e L L' (levelDifferential c L v) =
      levelDifferential c L' (levelShift R G e L L' v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    have hc : (i : ℤ) - ((k : ℤ) - e) = (i : ℤ) + e - k := by ring
    have hs : levelShift R G e L L' (Finsupp.single (x, i) r) =
        if h : (i : ℤ) + e ∈ L' then Finsupp.single (x, ⟨(i : ℤ) + e, h⟩) r else 0 := by
      simp only [levelShift, Finsupp.linearCombination_single]
      split_ifs <;> simp
    rw [levelShift_apply, hs]
    by_cases hk : (k : ℤ) - e ∈ L <;> by_cases hi : (i : ℤ) + e ∈ L'
    · rw [dif_pos hk, dif_pos hi, levelDifferential_single_apply hfin,
        levelDifferential_single_apply hfin']
      exact congrArg (fun n => r * c x y n) hc
    · have hlt := (hL i i.2 k k.2).resolve_left fun h => hi (h.1 hk)
      have hn : (i : ℤ) - ((k : ℤ) - e) < 0 := by omega
      rw [dif_pos hk, dif_neg hi, map_zero, levelDifferential_single_apply hfin,
        Finsupp.coe_zero, Pi.zero_apply]
      exact mul_eq_zero_of_right r (hneg x y _ hn)
    · have hlt := (hL i i.2 k k.2).resolve_left fun h => hk (h.2 hi)
      have hn : (i : ℤ) + e - k < 0 := by omega
      rw [dif_neg hk, dif_pos hi, levelDifferential_single_apply hfin']
      exact (mul_eq_zero_of_right r (hneg x y _ hn)).symm
    · rw [dif_neg hk, dif_neg hi, map_zero, Finsupp.coe_zero, Pi.zero_apply]

variable (R L) in
/-- The chains of degree `k` in the levels `L`. -/
def degreeChains (M : G → ℤ) (k : ℤ) : Submodule R (G × L →₀ R) :=
  Finsupp.supported R R {p | levelDegree M p = k}

/-- The cycle `θ` of degree `e` in the levels `L` is no boundary, its multiples represent all
classes of that degree, and all cycles of higher degrees are boundaries. -/
structure IsTopCycle (c : G → G → ℤ → R) (M : G → ℤ) (L : Set ℤ) (e : ℤ) (θ : G × L →₀ R) :
    Prop where
  /-- The degree. -/
  mem_degreeChains : θ ∈ degreeChains R L M e
  /-- It is a cycle. -/
  differential_eq_zero : levelDifferential c L θ = 0
  /-- It is not a boundary. -/
  notMem_range : θ ∉ LinearMap.range (levelDifferential c L)
  /-- Its multiples represent all classes of its degree. -/
  exists_sub_mem_range : ∀ v ∈ degreeChains R L M e, levelDifferential c L v = 0 →
    ∃ r : R, v - r • θ ∈ LinearMap.range (levelDifferential c L)
  /-- There are no classes of higher degrees. -/
  mem_range_of_lt : ∀ k, e < k → ∀ v ∈ degreeChains R L M k, levelDifferential c L v = 0 →
    v ∈ LinearMap.range (levelDifferential c L)

/-- A shift of the levels by `i` raises the degree by `2 i`. -/
theorem levelShift_mem_degreeChains (i : ℤ) {v : G × L →₀ R} (hv : v ∈ degreeChains R L M k) :
    levelShift R G i L L' v ∈ degreeChains R L' M (k + 2 * i) := by
  refine (Finsupp.mem_supported' R _).2 fun ⟨x, j⟩ hj => ?_
  rw [levelShift_apply]
  split_ifs with h
  · refine (Finsupp.mem_supported' R _).1 hv _ fun (he : levelDegree M _ = k) => hj ?_
    simp only [levelDegree, mem_ofPred_eq] at he ⊢
    omega
  · rfl

open Classical in
/-- A chain of degree `k` is its part of degree `k`. -/
theorem filter_eq_self {v : G × L →₀ R} (hv : v ∈ degreeChains R L M k) :
    v.filter (fun p => levelDegree M p = k) = v :=
  (Finsupp.filter_eq_self_iff _ _).2 fun p hp => by
    by_contra hne
    exact hp ((Finsupp.mem_supported' R _).1 hv p hne)

variable [Finite G] (H : IsGradedBy c M)

include H

/-- A boundary of degree `k` is one of a chain of degree `k + 1`. -/
theorem exists_mem_degreeChains {v : G × L →₀ R} (hv : v ∈ degreeChains R L M k)
    (h : v ∈ LinearMap.range (levelDifferential c L)) :
    ∃ u ∈ degreeChains R L M (k + 1), levelDifferential c L u = v := by
  classical
  obtain ⟨u, rfl⟩ := h
  refine ⟨u.filter fun p => levelDegree M p = k + 1, filter_mem_supported _ _, ?_⟩
  rw [(H.lowersByOne L).map_filter, add_sub_cancel_right, filter_eq_self hv]

/-- The differential lowers the degree by one. -/
theorem levelDifferential_mem_degreeChains {v : G × L →₀ R} (hv : v ∈ degreeChains R L M k) :
    levelDifferential c L v ∈ degreeChains R L M (k - 1) := by
  classical
  rw [← filter_eq_self hv, (H.lowersByOne L).map_filter]
  exact filter_mem_supported _ _

omit [Finite G] H in
/-- The levels `i ≤ 0`: shifting down and up again removes nothing, and shifting up and down again
removes the level zero. -/
theorem levelShift_one_neg_one (v : G × Iic (0 : ℤ) →₀ R) :
    levelShift R G 1 (Iic 0) (Iic 0) (levelShift R G (-1) (Iic 0) (Iic 0) v) = v ∧
      levelShift R G (-1) (Iic 0) (Iic 0) (levelShift R G 1 (Iic 0) (Iic 0) v) =
        v - levelShift R G 0 Flavour.hat.levels (Iic 0)
          (levelShift R G 0 (Iic 0) Flavour.hat.levels v) := by
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  constructor
  · refine Finsupp.ext fun ⟨x, j, hj⟩ => ?_
    have hj' : j ≤ 0 := hj
    have h1 : j - 1 ∈ Iic (0 : ℤ) := mem_Iic.2 (by omega)
    have h2 : j - 1 - -1 ∈ Iic (0 : ℤ) := mem_Iic.2 (by omega)
    rw [levelShift_apply 1, dif_pos h1, levelShift_apply (-1), dif_pos h2]
    simp
  · refine Finsupp.ext fun ⟨x, j, hj⟩ => ?_
    have hj' : j ≤ 0 := hj
    by_cases h : j = 0
    · subst h
      have h1 : (0 : ℤ) - -1 ∉ Iic (0 : ℤ) := fun h' => by
        have := mem_Iic.1 h'
        omega
      have h2 : (0 : ℤ) - 0 ∈ Flavour.hat.levels := (mH _).2 (by omega)
      have h3 : (0 : ℤ) - 0 - 0 ∈ Iic (0 : ℤ) := mem_Iic.2 (by omega)
      rw [Finsupp.sub_apply, levelShift_apply (-1), dif_neg h1, levelShift_apply 0, dif_pos h2,
        levelShift_apply 0, dif_pos h3]
      simp
    · have h1 : j - -1 ∈ Iic (0 : ℤ) := mem_Iic.2 (by omega)
      have h2 : j - -1 - 1 ∈ Iic (0 : ℤ) := mem_Iic.2 (by omega)
      have h3 : j - 0 ∉ Flavour.hat.levels := fun h' => by
        have := (mH _).1 h'
        omega
      rw [Finsupp.sub_apply, levelShift_apply (-1), dif_pos h1, levelShift_apply 1, dif_pos h2,
        levelShift_apply 0, dif_neg h3]
      simp

omit [Finite G] H in
/-- A chain of the level zero is the part of itself in the level zero. -/
theorem levelShift_zero_zero (v : G × Flavour.hat.levels →₀ R) :
    levelShift R G 0 (Iic 0) Flavour.hat.levels
      (levelShift R G 0 Flavour.hat.levels (Iic 0) v) = v := by
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  refine Finsupp.ext fun ⟨x, j, hj⟩ => ?_
  obtain rfl : j = 0 := hj
  have h1 : (0 : ℤ) - 0 ∈ Iic (0 : ℤ) := mem_Iic.2 (by omega)
  have h2 : (0 : ℤ) - 0 - 0 ∈ Flavour.hat.levels := (mH _).2 (by omega)
  rw [levelShift_apply 0, dif_pos h1, levelShift_apply 0, dif_pos h2]
  simp

/-- The part in the level zero and `U` are chain maps. -/
theorem levelShift_nonPositive (v : G × Iic (0 : ℤ) →₀ R) :
    levelShift R G 0 (Iic 0) Flavour.hat.levels (levelDifferential c (Iic 0) v) =
        levelDifferential c Flavour.hat.levels (levelShift R G 0 (Iic 0) Flavour.hat.levels v) ∧
      levelShift R G (-1) (Iic 0) (Iic 0) (levelDifferential c (Iic 0) v) =
        levelDifferential c (Iic 0) (levelShift R G (-1) (Iic 0) (Iic 0) v) := by
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  have hf := fun (L : Set ℤ) x y i (_ : i ∈ L) => finite_of_finite (c := c) H.finite L x y i
  exact ⟨levelShift_levelDifferential (hf _) (hf _) H.eq_zero_of_neg 0 (fun i hi k hk => by
      simp only [mH, mem_Iic] at hi hk ⊢; omega) v,
    levelShift_levelDifferential (hf _) (hf _) H.eq_zero_of_neg (-1) (fun i hi k hk => by
      simp only [mem_Iic] at hi hk ⊢; omega) v⟩

variable (hsq : ∀ v, levelDifferential c (Iic 0) (levelDifferential c (Iic 0) v) = 0)

include hsq

/-- A cycle whose part in the level zero bounds is a boundary, when the cycles two degrees higher
are. -/
theorem mem_range_of_hat
    (hup : ∀ v ∈ degreeChains R (Iic 0) M (k + 2), levelDifferential c (Iic 0) v = 0 →
      v ∈ LinearMap.range (levelDifferential c (Iic 0)))
    {v : G × Iic (0 : ℤ) →₀ R} (hv : v ∈ degreeChains R (Iic 0) M k)
    (h0 : levelDifferential c (Iic 0) v = 0)
    (h : levelShift R G 0 (Iic 0) Flavour.hat.levels v ∈
      LinearMap.range (levelDifferential c Flavour.hat.levels)) :
    v ∈ LinearMap.range (levelDifferential c (Iic 0)) := by
  obtain ⟨u, hu, huv⟩ := exists_mem_degreeChains H (k := k) (by
    simpa using levelShift_mem_degreeChains (L' := Flavour.hat.levels) 0 hv) h
  let s := levelShift R G 0 Flavour.hat.levels (Iic 0) u
  have hs : s ∈ degreeChains R (Iic 0) M (k + 1) := by
    simpa using levelShift_mem_degreeChains (L' := Iic 0) 0 hu
  have hds := levelDifferential_mem_degreeChains H hs
  rw [add_sub_cancel_right] at hds
  have hw0 : levelShift R G 0 (Iic 0) Flavour.hat.levels
      (v - levelDifferential c (Iic 0) s) = 0 := by
    rw [map_sub, (levelShift_nonPositive H _).1, levelShift_zero_zero, huv, sub_self]
  let w := levelShift R G 1 (Iic 0) (Iic 0) (v - levelDifferential c (Iic 0) s)
  have hUw : levelShift R G (-1) (Iic 0) (Iic 0) w = v - levelDifferential c (Iic 0) s := by
    rw [(levelShift_one_neg_one _).2, hw0, map_zero, sub_zero]
  have hw : levelDifferential c (Iic 0) w = 0 := by
    rw [← (levelShift_one_neg_one (levelDifferential c (Iic 0) w)).1,
      (levelShift_nonPositive H w).2, hUw, map_sub, h0, hsq, sub_zero, map_zero]
  obtain ⟨t, ht⟩ := hup w (levelShift_mem_degreeChains 1 (sub_mem hv hds)) hw
  exact ⟨levelShift R G (-1) (Iic 0) (Iic 0) t + s, by
    rw [map_add, ← (levelShift_nonPositive H t).2, ht, hUw, sub_add_cancel]⟩

/-- A cycle of the level zero is the part of a cycle, when the cycles one degree higher are
boundaries. -/
theorem exists_levelShift_eq
    (hup : ∀ v ∈ degreeChains R (Iic 0) M (k + 1), levelDifferential c (Iic 0) v = 0 →
      v ∈ LinearMap.range (levelDifferential c (Iic 0)))
    {v : G × Flavour.hat.levels →₀ R} (hv : v ∈ degreeChains R Flavour.hat.levels M k)
    (h0 : levelDifferential c Flavour.hat.levels v = 0) :
    ∃ u ∈ degreeChains R (Iic 0) M k, levelDifferential c (Iic 0) u = 0 ∧
      levelShift R G 0 (Iic 0) Flavour.hat.levels u = v := by
  let s := levelShift R G 0 Flavour.hat.levels (Iic 0) v
  have hs : s ∈ degreeChains R (Iic 0) M k := by
    simpa using levelShift_mem_degreeChains (L' := Iic 0) 0 hv
  have hds := levelDifferential_mem_degreeChains H hs
  have hw0 : levelShift R G 0 (Iic 0) Flavour.hat.levels (levelDifferential c (Iic 0) s) = 0 := by
    rw [(levelShift_nonPositive H _).1, levelShift_zero_zero, h0]
  let w := levelShift R G 1 (Iic 0) (Iic 0) (levelDifferential c (Iic 0) s)
  have hUw : levelShift R G (-1) (Iic 0) (Iic 0) w = levelDifferential c (Iic 0) s := by
    rw [(levelShift_one_neg_one _).2, hw0, map_zero, sub_zero]
  have hw : levelDifferential c (Iic 0) w = 0 := by
    rw [← (levelShift_one_neg_one (levelDifferential c (Iic 0) w)).1,
      (levelShift_nonPositive H w).2, hUw, hsq, map_zero]
  have hwk : w ∈ degreeChains R (Iic 0) M (k + 1) := by
    have := levelShift_mem_degreeChains (L' := Iic 0) 1 hds
    rwa [show k - 1 + 2 * 1 = k + 1 by ring] at this
  obtain ⟨t, htk, ht⟩ := exists_mem_degreeChains H hwk (hup w hwk hw)
  refine ⟨s - levelShift R G (-1) (Iic 0) (Iic 0) t, sub_mem hs ?_, ?_, ?_⟩
  · have := levelShift_mem_degreeChains (L' := Iic 0) (-1) htk
    rwa [show k + 1 + 1 + 2 * -1 = k by ring] at this
  · rw [map_sub, ← (levelShift_nonPositive H t).2, ht, hUw, sub_self]
  · rw [map_sub, levelShift_zero_zero, sub_eq_self]
    refine Finsupp.ext fun ⟨x, j, hj⟩ => ?_
    obtain rfl : j = 0 := hj
    simp [levelShift_apply]

/-- **No classes in high degrees**: if the level zero has none above degree `e`, neither have the
levels `i ≤ 0`. -/
theorem mem_range_of_hat_of_lt
    (hhat : ∀ k, e < k → ∀ v ∈ degreeChains R Flavour.hat.levels M k,
      levelDifferential c Flavour.hat.levels v = 0 →
        v ∈ LinearMap.range (levelDifferential c Flavour.hat.levels)) (hk : e < k)
    {v : G × Iic (0 : ℤ) →₀ R} (hv : v ∈ degreeChains R (Iic 0) M k)
    (h0 : levelDifferential c (Iic 0) v = 0) :
    v ∈ LinearMap.range (levelDifferential c (Iic 0)) := by
  obtain ⟨m, hm⟩ := (Set.finite_range M).bddAbove
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m - k < n := ⟨(m - k).toNat + 1, by omega⟩
  induction n generalizing k v with
  | zero =>
    refine (?_ : v = 0) ▸ zero_mem _
    refine Finsupp.ext fun ⟨x, i, hi⟩ => (Finsupp.mem_supported' R _).1 hv _ fun
      (he : levelDegree M _ = k) => ?_
    have := hm ⟨x, rfl⟩
    rw [mem_Iic] at hi
    simp only [levelDegree] at he
    omega
  | succ n ih =>
    refine mem_range_of_hat H hsq (fun w hw hw0 => ih (by omega) hw hw0 (by omega)) hv h0
      (hhat k hk _ (by simpa using levelShift_mem_degreeChains (L' := Flavour.hat.levels) 0 hv) ?_)
    rw [← (levelShift_nonPositive H v).1, h0, map_zero]

/-- **The highest class is read in the level zero.** -/
theorem isTopCycle_hat_iff {θ : G × Iic (0 : ℤ) →₀ R} (hθ : θ ∈ degreeChains R (Iic 0) M e)
    (h0 : levelDifferential c (Iic 0) θ = 0) :
    IsTopCycle c M Flavour.hat.levels e (levelShift R G 0 (Iic 0) Flavour.hat.levels θ) ↔
      IsTopCycle c M (Iic 0) e θ := by
  have hdeg : ∀ {k} {v : G × Iic (0 : ℤ) →₀ R}, v ∈ degreeChains R (Iic 0) M k →
      levelShift R G 0 (Iic 0) Flavour.hat.levels v ∈ degreeChains R Flavour.hat.levels M k :=
    fun hv => by simpa using levelShift_mem_degreeChains (L' := Flavour.hat.levels) 0 hv
  have hcyc : ∀ {v : G × Iic (0 : ℤ) →₀ R}, levelDifferential c (Iic 0) v = 0 →
      levelDifferential c Flavour.hat.levels
        (levelShift R G 0 (Iic 0) Flavour.hat.levels v) = 0 := fun {v} hv => by
    rw [← (levelShift_nonPositive H v).1, hv, map_zero]
  have hbd : ∀ {v : G × Iic (0 : ℤ) →₀ R}, v ∈ LinearMap.range (levelDifferential c (Iic 0)) →
      levelShift R G 0 (Iic 0) Flavour.hat.levels v ∈
        LinearMap.range (levelDifferential c Flavour.hat.levels) := by
    rintro _ ⟨u, rfl⟩
    exact ⟨_, ((levelShift_nonPositive H u).1).symm⟩
  constructor
  · intro h
    have hup := fun k (hk : e < k) v hv =>
      mem_range_of_hat_of_lt H hsq h.mem_range_of_lt hk (v := v) hv
    refine ⟨hθ, h0, fun hr => h.notMem_range (hbd hr), fun v hv hv0 => ?_, hup⟩
    obtain ⟨r, hr⟩ := h.exists_sub_mem_range _ (hdeg hv) (hcyc hv0)
    refine ⟨r, mem_range_of_hat H hsq (hup _ (by omega)) (sub_mem hv (Submodule.smul_mem _ r hθ))
      (by rw [map_sub, map_smul, hv0, h0, smul_zero, sub_zero]) (by rwa [map_sub, map_smul])⟩
  · intro h
    refine ⟨hdeg hθ, hcyc h0, fun hr => h.notMem_range
      (mem_range_of_hat H hsq (h.mem_range_of_lt _ (by omega)) hθ h0 hr), fun v hv hv0 => ?_,
      fun k hk v hv hv0 => ?_⟩
    · obtain ⟨u, hu, hu0, rfl⟩ := exists_levelShift_eq H hsq (h.mem_range_of_lt _ (by omega)) hv hv0
      obtain ⟨r, hr⟩ := h.exists_sub_mem_range u hu hu0
      exact ⟨r, by simpa only [map_sub, map_smul] using hbd hr⟩
    · obtain ⟨u, hu, hu0, rfl⟩ := exists_levelShift_eq H hsq (h.mem_range_of_lt _ (by omega)) hv hv0
      exact hbd (h.mem_range_of_lt k hk u hu hu0)

/-- **A highest class of the level zero lifts.** -/
theorem exists_isTopCycle_nonPositive {θ : G × Flavour.hat.levels →₀ R}
    (h : IsTopCycle c M Flavour.hat.levels e θ) :
    ∃ θ', levelShift R G 0 (Iic 0) Flavour.hat.levels θ' = θ ∧ IsTopCycle c M (Iic 0) e θ' := by
  obtain ⟨u, hu, hu0, rfl⟩ := exists_levelShift_eq H hsq
    (fun v hv => mem_range_of_hat_of_lt H hsq h.mem_range_of_lt (by omega) hv)
    h.mem_degreeChains h.differential_eq_zero
  exact ⟨u, rfl, (isTopCycle_hat_iff H hsq hu hu0).1 h⟩

omit hsq H

omit [Finite G] in
/-- A single generator of highest degree gives the highest class of a vanishing differential. -/
theorem isTopCycle_single [Nontrivial R] (h0 : levelDifferential c Flavour.hat.levels = 0) {x : G}
    (hx : ∀ y, y ≠ x → M y < M x) :
    IsTopCycle c M Flavour.hat.levels (M x) (Finsupp.single (x, ⟨0, rfl⟩) 1) := by
  refine ⟨(Finsupp.mem_supported' R _).2 fun p hp => Finsupp.single_eq_of_ne fun he => hp ?_,
    by simp [h0], fun ⟨u, hu⟩ => ?_, fun v hv _ => ⟨v (x, ⟨0, rfl⟩), ?_⟩, fun k hk v hv _ => ?_⟩
  · subst he
    simp [levelDegree]
  · have := DFunLike.congr_fun hu (x, ⟨0, rfl⟩)
    simp [h0] at this
  · refine (?_ : v - _ = 0) ▸ zero_mem _
    refine Finsupp.ext fun ⟨y, i, hi⟩ => ?_
    obtain rfl : i = 0 := hi
    by_cases hy : y = x
    · subst hy
      simp
    · rw [Finsupp.sub_apply,
        (Finsupp.mem_supported' R _).1 hv _ fun (he : levelDegree M _ = _) => ?_]
      · simp [Ne.symm hy]
      · have := hx y hy
        simp only [levelDegree] at he
        omega
  · refine (?_ : v = 0) ▸ zero_mem _
    refine Finsupp.ext fun ⟨y, i, hi⟩ => (Finsupp.mem_supported' R _).1 hv _ fun
      (he : levelDegree M _ = _) => ?_
    obtain rfl : i = 0 := hi
    have : M y ≤ M x := by
      by_cases hy : y = x
      · rw [hy]
      · exact (hx y hy).le
    simp only [levelDegree] at he
    omega

variable {G' : Type*} [Finite G'] {c' : G' → G' → ℤ → R} {M' : G' → ℤ} {f : G → G' → ℤ → R}

omit [Finite G] in
open Classical in
/-- On the level zero, a map that keeps the degree commutes with taking the part of a degree. -/
theorem levelMap_hat_filter (hneg : ∀ x y n, n < 0 → f x y n = 0)
    (hdeg : ∀ x y, f x y 0 ≠ 0 → M' y = M x) (v : G × Flavour.hat.levels →₀ R) (k : ℤ) :
    levelMap f Flavour.hat.levels (v.filter fun p => levelDegree M p = k) =
      (levelMap f Flavour.hat.levels v).filter fun p => levelDegree M' p = k := by
  induction v using Finsupp.induction_linear with
  | zero => rw [Finsupp.filter_zero, map_zero, Finsupp.filter_zero]
  | add v w hv hw => rw [Finsupp.filter_add, map_add, map_add, Finsupp.filter_add, hv, hw]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, j⟩ => ?_
    have hi : (i : ℤ) = 0 := i.2
    have hj : (j : ℤ) = 0 := j.2
    rw [Finsupp.filter_apply, levelMap_single_apply (isSummable_hat_plus hneg).1]
    by_cases h1 : levelDegree M (x, i) = k
    · rw [Finsupp.filter_single_of_pos (fun p => levelDegree M p = k) h1,
        levelMap_single_apply (isSummable_hat_plus hneg).1]
      split_ifs with h2
      · rfl
      · refine mul_eq_zero_of_right _ (by_contra fun hne => h2 ?_)
        simp only [levelDegree, hi, hj] at h1 ⊢
        rw [hdeg x y (by simpa [hi, hj] using hne), h1]
    · rw [Finsupp.filter_single_of_neg (fun p => levelDegree M p = k) h1, map_zero,
        Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with h2
      · refine (mul_eq_zero_of_right _ (by_contra fun hne => h1 ?_)).symm
        simp only [levelDegree, hi, hj] at h2 ⊢
        rw [← hdeg x y (by simpa [hi, hj] using hne), h2]
      · rfl

/-- **The highest class is kept** by equivalences that keep the degree. -/
theorem IsTopCycle.map (H : IsGradedBy c M) (H' : IsGradedBy c' M') {N : ℕ}
    (hf : IsEquivUpTo N c c' f) (hdeg : ∀ x y, f x y 0 ≠ 0 → M' y = M x)
    {θ : G × Flavour.hat.levels →₀ R} (h : IsTopCycle c M Flavour.hat.levels e θ) :
    IsTopCycle c' M' Flavour.hat.levels e (levelMap f Flavour.hat.levels θ) := by
  classical
  have hfil := levelMap_hat_filter hf.eq_zero_of_neg hdeg
  have hcomm : ∀ v, levelDifferential c' Flavour.hat.levels (levelMap f Flavour.hat.levels v) =
    levelMap f Flavour.hat.levels (levelDifferential c Flavour.hat.levels v) := hf.hat_comm
  have lift : ∀ {k} {w : G' × Flavour.hat.levels →₀ R}, w ∈ degreeChains R Flavour.hat.levels M' k →
      levelDifferential c' Flavour.hat.levels w = 0 →
      ∃ v ∈ degreeChains R Flavour.hat.levels M k, levelDifferential c Flavour.hat.levels v = 0 ∧
        levelMap f Flavour.hat.levels v - w ∈
          LinearMap.range (levelDifferential c' Flavour.hat.levels) := fun {k w} hw hw0 => by
    obtain ⟨v, hv0, t, ht⟩ := hf.isHatBijective.2 w hw0
    refine ⟨v.filter fun p => levelDegree M p = k, filter_mem_supported _ _,
      (H.lowersByOne _).filter_cycle hv0 k, t.filter fun p => levelDegree M' p = k + 1, ?_⟩
    rw [hfil, (H'.lowersByOne _).map_filter, add_sub_cancel_right]
    refine (congrArg (Finsupp.filter _) ht).trans ?_
    rw [Finsupp.filter_sub, filter_eq_self hw]
  refine ⟨?_, by rw [hcomm, h.differential_eq_zero, map_zero], fun hr => h.notMem_range
    (hf.isHatBijective.1 θ h.differential_eq_zero hr), fun w hw hw0 => ?_, fun k hk w hw hw0 => ?_⟩
  · rw [← filter_eq_self h.mem_degreeChains, hfil]
    exact filter_mem_supported _ _
  · obtain ⟨v, hv, hv0, hvw⟩ := lift hw hw0
    obtain ⟨r, t, ht⟩ := h.exists_sub_mem_range v hv hv0
    refine ⟨r, ?_⟩
    have : w - r • levelMap f Flavour.hat.levels θ =
        levelMap f Flavour.hat.levels (v - r • θ) - (levelMap f Flavour.hat.levels v - w) := by
      rw [map_sub, map_smul]
      abel
    rw [this, ← ht, ← hcomm]
    exact sub_mem ⟨_, rfl⟩ hvw
  · obtain ⟨v, hv, hv0, hvw⟩ := lift hw hw0
    obtain ⟨t, rfl⟩ := h.mem_range_of_lt k hk v hv hv0
    rw [← sub_sub_cancel (levelMap f Flavour.hat.levels (levelDifferential c _ t)) w, ← hcomm]
    exact sub_mem ⟨_, rfl⟩ (by rwa [hcomm])

end FurtherTheory.FloerNaturality

end
