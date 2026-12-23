import Canon.Lemmas.Braid.DualGarsideValues
import Canon.Lemmas.Braid.OrthoschemeComplex.SimplexIsometry
import Mathlib.Data.Int.LeastGreatest

/-!
# Columns of the orthoscheme complex of the braid group

A column is the orbit of a simplex under right multiplication by the powers of `δ`. It is totally
ordered by the prefix order, so the height is injective on it, and each of its finite subsets whose
heights spread over at most `n - 1` is a simplex.

The profile of a point is the function on `ℤ` that goes down by one over every period of length
`n - 1` and whose clamp to `[0, 1]` gives the coordinates of the point. A profile whose jumps are
at heights of a column is the profile of exactly one point of that column.

## Main results

* `FurtherTheory.OrthoschemeSplitting.exists_point`, `point_ext`: points of a column and profiles.
* `FurtherTheory.OrthoschemeSplitting.coordDist_eq_dev`: the distance inside a simplex.
-/

open Finset Braid

namespace FurtherTheory.OrthoschemeSplitting

variable {n : ℕ}

/-- The period of the columns, `n - 1`, as an integer. -/
def width (n : ℕ) : ℤ := ((n - 1 : ℕ) : ℤ)

/-- On two strands or more the period is positive. -/
theorem width_pos (hn : 2 ≤ n) : 0 < width n := by
  rw [width]; omega

/-- The power `δ ^ m` has the height `m * width n`. -/
theorem dualRank_zpow (m : ℤ) : dualRank (dualGarside n ^ m) = m * width n :=
  toAdd_exponentSum_dualGarside_zpow n m

/-- Multiplying by `δ ^ m` on the right adds `m * width n` to the height. -/
theorem dualRank_mul_zpow (x : BraidGroup n) (m : ℤ) :
    dualRank (x * dualGarside n ^ m) = dualRank x + m * width n := by
  rw [Braid.OrthoschemeComplex.dualRank_mul, dualRank_zpow]

/-! ### Columns -/

/-- A set of braids that is totally ordered as the height says and stable under the powers of
`δ`. -/
structure IsColumn (S : Set (BraidGroup n)) : Prop where
  le_of_rank_le : ∀ x ∈ S, ∀ y ∈ S, dualRank x ≤ dualRank y → dualPrefixLE x y
  mul_zpow_mem : ∀ x ∈ S, ∀ m : ℤ, x * dualGarside n ^ m ∈ S

/-- The translates of a finite set of braids by the powers of `δ` from the right. -/
def orbit (A : Finset (BraidGroup n)) : Set (BraidGroup n) :=
  {v | ∃ x ∈ A, ∃ m : ℤ, v = x * dualGarside n ^ m}

/-- An element of the finite set is among its translates. -/
theorem mem_orbit {A : Finset (BraidGroup n)} {x : BraidGroup n} (h : x ∈ A) : x ∈ orbit A :=
  ⟨x, h, 0, by simp⟩

/-- The finite set is part of its translates. -/
theorem subset_orbit (A : Finset (BraidGroup n)) : (A : Set (BraidGroup n)) ⊆ orbit A :=
  fun _ h => mem_orbit h

/-- The translates of a part of a column stay in the column. -/
theorem orbit_subset {S : Set (BraidGroup n)} (hS : IsColumn S) {A : Finset (BraidGroup n)}
    (hA : (A : Set (BraidGroup n)) ⊆ S) : orbit A ⊆ S := by
  rintro _ ⟨x, hx, m, rfl⟩
  exact hS.mul_zpow_mem x (hA hx) m

/-- The powers of `δ` on the right keep the prefix order. -/
theorem le_mul_zpow {x y : BraidGroup n} (h : dualPrefixLE x y) (m : ℤ) :
    dualPrefixLE (x * dualGarside n ^ m) (y * dualGarside n ^ m) := by
  induction m using Int.induction_on with
  | zero => simpa using h
  | succ k ih =>
    rw [zpow_add_one, ← mul_assoc, ← mul_assoc, dualPrefixLE]
    rw [dualPrefixLE] at ih
    generalize x * dualGarside n ^ (k : ℤ) = u at ih ⊢
    generalize y * dualGarside n ^ (k : ℤ) = v at ih ⊢
    rw [show (u * dualGarside n)⁻¹ * (v * dualGarside n) =
      (dualGarside n)⁻¹ * (u⁻¹ * v) * dualGarside n by group]
    exact DualGarside.dualGarside_inv_conj_mem ih
  | pred k ih =>
    rw [zpow_sub_one, ← mul_assoc, ← mul_assoc, dualPrefixLE]
    rw [dualPrefixLE] at ih
    generalize x * dualGarside n ^ (-k : ℤ) = u at ih ⊢
    generalize y * dualGarside n ^ (-k : ℤ) = v at ih ⊢
    rw [show (u * (dualGarside n)⁻¹)⁻¹ * (v * (dualGarside n)⁻¹) =
      dualGarside n * (u⁻¹ * v) * (dualGarside n)⁻¹ by group]
    exact DualGarside.dualGarside_conj_mem ih

/-- A braid precedes its translates by non-negative powers of `δ`. -/
theorem le_self_mul_zpow (x : BraidGroup n) {m : ℤ} (hm : 0 ≤ m) :
    dualPrefixLE x (x * dualGarside n ^ m) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  rw [dualPrefixLE, inv_mul_cancel_left, zpow_natCast]
  exact pow_mem (dualGarside_mem_bandSubmonoid n) k

/-- The orbit of a simplex is a column. -/
theorem isColumn_orbit {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces) :
    IsColumn (orbit t) where
  le_of_rank_le := by
    obtain ⟨htot, a, -, b, -, hbet, hab⟩ := ht
    have hba : dualPrefixLE b (a * dualGarside n) := by
      rw [dualPrefixLE, show b⁻¹ * (a * dualGarside n) = (a⁻¹ * b)⁻¹ * dualGarside n by group]
      exact hab.2
    have later : ∀ x ∈ t, ∀ y ∈ t, ∀ m l : ℤ, m < l →
        dualPrefixLE (x * dualGarside n ^ m) (y * dualGarside n ^ l) := fun x hx y hy m l hml => by
      have h1 : dualPrefixLE x (y * dualGarside n ^ (1 : ℤ)) := by
        refine dualPrefixLE_trans (hbet x hx).2 (dualPrefixLE_trans hba ?_)
        simpa using le_mul_zpow (hbet y hy).1 1
      have h2 := le_mul_zpow h1 m
      rw [mul_assoc, ← zpow_add] at h2
      have h3 := le_self_mul_zpow (y * dualGarside n ^ (1 + m)) (m := l - (1 + m)) (by omega)
      rw [mul_assoc, ← zpow_add, add_sub_cancel] at h3
      exact dualPrefixLE_trans h2 h3
    rintro _ ⟨x, hx, m, rfl⟩ _ ⟨y, hy, l, rfl⟩ hr
    have back : dualPrefixLE (y * dualGarside n ^ l) (x * dualGarside n ^ m) →
        dualPrefixLE (x * dualGarside n ^ m) (y * dualGarside n ^ l) := fun h => by
      rw [Braid.OrthoschemeComplex.eq_of_dualPrefixLE_of_dualRank_eq h
        (le_antisymm (Braid.OrthoschemeComplex.dualRank_le_of_dualPrefixLE h) hr)]
      exact dualPrefixLE_refl _
    rcases lt_trichotomy m l with h | rfl | h
    · exact later x hx y hy m l h
    · rcases htot x hx y hy with h | h
      · exact le_mul_zpow h m
      · exact back (le_mul_zpow h m)
    · exact back (later y hy x hx l m h)
  mul_zpow_mem := by
    rintro _ ⟨x, hx, m, rfl⟩ l
    exact ⟨x, hx, m + l, by rw [mul_assoc, ← zpow_add]⟩

/-- Different braids of one column have different heights. -/
theorem IsColumn.injOn {S : Set (BraidGroup n)} (hS : IsColumn S) : Set.InjOn dualRank S :=
  fun x hx y hy he =>
    Braid.OrthoschemeComplex.eq_of_dualPrefixLE_of_dualRank_eq
      (hS.le_of_rank_le x hx y hy he.le) he

/-- A finite part of a column spreading over at most one period is a simplex. -/
theorem IsColumn.mem_faces {S : Set (BraidGroup n)} (hS : IsColumn S)
    {u : Finset (BraidGroup n)} (hu : u.Nonempty) (huS : (u : Set (BraidGroup n)) ⊆ S)
    (hb : ∀ x ∈ u, ∀ y ∈ u, dualRank y ≤ dualRank x + width n) :
    u ∈ (dualComplex n).faces := by
  obtain ⟨a, ha, hmin⟩ := u.exists_min_image dualRank hu
  obtain ⟨b, hbm, hmax⟩ := u.exists_max_image dualRank hu
  refine ⟨fun x hx y hy => (le_total (dualRank x) (dualRank y)).imp
      (hS.le_of_rank_le x (huS hx) y (huS hy)) (hS.le_of_rank_le y (huS hy) x (huS hx)),
    a, ha, b, hbm, fun x hx => ⟨hS.le_of_rank_le a (huS ha) x (huS hx) (hmin x hx),
      hS.le_of_rank_le x (huS hx) b (huS hbm) (hmax x hx)⟩,
    hS.le_of_rank_le a (huS ha) b (huS hbm) (hmin b hbm), ?_⟩
  have h := hS.le_of_rank_le b (huS hbm) (a * dualGarside n ^ (1 : ℤ))
    (hS.mul_zpow_mem a (huS ha) 1) (by rw [dualRank_mul_zpow, one_mul]; exact hb a ha b hbm)
  rw [dualPrefixLE, zpow_one] at h
  rwa [show (a⁻¹ * b)⁻¹ * dualGarside n = b⁻¹ * (a * dualGarside n) by group]

/-! ### Profiles -/

/-- The number of periods by which the place `i` lies below the height `r`. -/
def below (n : ℕ) (r i : ℤ) : ℤ := (r - i - 1) / width n + 1

/-- One period further up, `below` is one less. -/
theorem below_add_width (hn : 2 ≤ n) (r i : ℤ) : below n r (i + width n) = below n r i - 1 := by
  have hw := width_pos hn
  rw [below, below, show r - (i + width n) - 1 = r - i - 1 + (-1) * width n by ring,
    Int.add_mul_ediv_right _ _ hw.ne']
  ring

/-- A height raised by `k` periods makes `below` larger by `k`. -/
theorem below_add_mul (hn : 2 ≤ n) (r i k : ℤ) :
    below n (r + k * width n) i = below n r i + k := by
  have hw := width_pos hn
  rw [below, below, show r + k * width n - i - 1 = r - i - 1 + k * width n by ring,
    Int.add_mul_ediv_right _ _ hw.ne']
  ring

/-- For a fixed height `below` is non-increasing in the place. -/
theorem below_antitone (hn : 2 ≤ n) (r : ℤ) : Antitone (below n r) := fun i j h => by
  have := Int.ediv_le_ediv (width_pos hn) (show r - j - 1 ≤ r - i - 1 by omega)
  simp only [below]
  omega

/-- A jump of `below` is at a height congruent to the height. -/
theorem exists_eq_of_below_ne (hn : 2 ≤ n) {r j : ℤ} (h : below n r (j - 1) ≠ below n r j) :
    ∃ m : ℤ, j = r + m * width n := by
  have hw := width_pos hn
  by_contra hne
  refine h ?_
  have hmod : (r - j) % width n ≠ 0 := fun h0 => by
    refine hne ⟨-((r - j) / width n), ?_⟩
    have := Int.emod_add_mul_ediv (r - j) (width n)
    rw [h0] at this
    linarith [neg_mul ((r - j) / width n) (width n), mul_comm (width n) ((r - j) / width n)]
  have h1 := Int.emod_nonneg (r - j) hw.ne'
  have h2 := Int.emod_lt_of_pos (r - j) hw
  have e := Int.emod_add_mul_ediv (r - j) (width n)
  rw [below, below, show r - (j - 1) - 1 = (r - j) % width n + (r - j) / width n * width n by
      linarith [mul_comm (width n) ((r - j) / width n)],
    show r - j - 1 = ((r - j) % width n - 1) + (r - j) / width n * width n by
      linarith [mul_comm (width n) ((r - j) / width n)],
    Int.add_mul_ediv_right _ _ hw.ne', Int.add_mul_ediv_right _ _ hw.ne',
    Int.ediv_eq_zero_of_lt h1 h2,
    Int.ediv_eq_zero_of_lt (show 0 ≤ (r - j) % width n - 1 by omega)
      (show (r - j) % width n - 1 < width n by omega)]

/-- The profile of a point. -/
noncomputable def profile (p : OrthoschemeComplex n) (i : ℤ) : ℝ :=
  p.weight.sum fun v w => w * (below n (dualRank v) i : ℝ)

/-- A non-increasing function on `ℤ` that drops by one over each period. -/
structure IsProfile (n : ℕ) (T : ℤ → ℝ) : Prop where
  shift : ∀ i, T (i + width n) = T i - 1
  antitone : Antitone T

/-- The weights of a point add up to one. -/
theorem sum_weight_eq_one (p : OrthoschemeComplex n) :
    ∑ v ∈ p.weight.support, p.weight v = 1 := p.sum_weight

/-- The profile of a point is a profile. -/
theorem isProfile_profile (hn : 2 ≤ n) (p : OrthoschemeComplex n) : IsProfile n (profile p) where
  shift i := by
    simp only [profile, Finsupp.sum, below_add_width hn, Int.cast_sub, Int.cast_one, mul_sub,
      mul_one, Finset.sum_sub_distrib, sum_weight_eq_one]
  antitone i j h := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (by exact_mod_cast below_antitone hn _ h) (p.weight_nonneg v)

/-- A profile plus a constant is a profile. -/
theorem IsProfile.add_const {T : ℤ → ℝ} (h : IsProfile n T) (s : ℝ) :
    IsProfile n fun i => T i + s where
  shift i := by rw [h.shift]; ring
  antitone i j hij := by have := h.antitone hij; simp only; linarith

/-- Over `m` periods a profile drops by `m`. -/
theorem IsProfile.shift_mul {T : ℤ → ℝ} (h : IsProfile n T) (i m : ℤ) :
    T (i + m * width n) = T i - m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show i + (k + 1) * width n = i + k * width n + width n by ring, h.shift, ih]
    push_cast; ring
  | pred k ih =>
    have := h.shift (i + (-k - 1) * width n)
    rw [show i + (-k - 1) * width n + width n = i + -k * width n by ring, ih] at this
    push_cast at this ⊢
    linarith

/-- A function jumps only at heights of the set. -/
def Compatible (S : Set (BraidGroup n)) (T : ℤ → ℝ) : Prop :=
  ∀ r, T (r - 1) ≠ T r → ∃ v ∈ S, dualRank v = r

/-- The profile of a point of a column jumps only at heights of the column. -/
theorem compatible_profile (hn : 2 ≤ n) {S : Set (BraidGroup n)} (hS : IsColumn S)
    {p : OrthoschemeComplex n} (hp : (p.weight.support : Set (BraidGroup n)) ⊆ S) :
    Compatible S (profile p) := fun r hr => by
  obtain ⟨v, hv, hne⟩ : ∃ v ∈ p.weight.support,
      below n (dualRank v) (r - 1) ≠ below n (dualRank v) r := by
    by_contra hc
    push Not at hc
    exact hr (Finset.sum_congr rfl fun v hv => by simp only [hc v hv])
  obtain ⟨m, hm⟩ := exists_eq_of_below_ne hn hne
  exact ⟨_, hS.mul_zpow_mem v (hp hv) m, by rw [dualRank_mul_zpow, hm]⟩

/-- A constant adds no jumps. -/
theorem Compatible.add_const {S : Set (BraidGroup n)} {T : ℤ → ℝ} (h : Compatible S T) (s : ℝ) :
    Compatible S fun i => T i + s := fun r hr => h r fun e => hr (by simp only [e])

/-- The clamp of a real number to `[0, 1]`. -/
noncomputable def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Numbers of at least `1` are clamped to `1`. -/
theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by simp [clamp, h]

/-- Numbers of at most `0` are clamped to `0`. -/
theorem clamp_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp x = 0 := by
  simp [clamp, h]

/-- Numbers in `[0, 1]` are left alone by the clamp. -/
theorem clamp_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp x = x := by simp [clamp, h0, h1]

/-- Only numbers of at least `1` are clamped to `1`. -/
theorem one_le_of_clamp {x : ℝ} (h : clamp x = 1) : 1 ≤ x := by
  rcases le_total 1 x with h1 | h1
  · exact h1
  · rcases le_total x 0 with h0 | h0
    · rw [clamp_of_nonpos h0] at h; linarith
    · rw [clamp_of_mem h0 h1] at h; linarith

/-- Only numbers of at most `0` are clamped to `0`. -/
theorem nonpos_of_clamp {x : ℝ} (h : clamp x = 0) : x ≤ 0 := by
  rcases le_total x 0 with h0 | h0
  · exact h0
  · rcases le_total 1 x with h1 | h1
    · rw [clamp_of_one_le h1] at h; linarith
    · rw [clamp_of_mem h0 h1] at h; linarith

/-- The clamp is monotone. -/
theorem clamp_mono : Monotone clamp := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

/-- The coordinates are the clamped profile. -/
theorem coord_eq_clamp (hn : 2 ≤ n) (p : OrthoschemeComplex n) (i : ℤ) :
    Geometry.OrthoschemeComplex.coord p i = clamp (profile p i) := by
  have hw := width_pos hn
  obtain ⟨a, ha, hmin⟩ := p.weight.support.exists_min_image dualRank
    ((dualComplex n).isRelLowerSet_faces p.support_mem).1
  have hb : ∀ v ∈ p.weight.support, dualRank v ≤ dualRank a + width n := fun v hv =>
    DualChart.dualRank_le_add p.support_mem ha hv
  rcases lt_or_ge i (dualRank a) with hi | hi
  · rw [Geometry.OrthoschemeComplex.coord_eq_one fun v hv => hi.trans_le (hmin v hv),
      clamp_of_one_le]
    rw [← sum_weight_eq_one p]
    refine Finset.sum_le_sum fun v hv => le_mul_of_one_le_right (p.weight_nonneg v) ?_
    have h1 := hmin v hv
    have := Int.ediv_nonneg (show 0 ≤ dualRank v - i - 1 by omega) hw.le
    have h2 : 1 ≤ below n (dualRank v) i := by rw [below]; omega
    exact_mod_cast h2
  rcases lt_or_ge i (dualRank a + width n) with hi' | hi'
  · have e : profile p i = Geometry.OrthoschemeComplex.coord p i :=
      Finset.sum_congr rfl fun v hv => by
        have h1 := hmin v hv
        have h2 := hb v hv
        show p.weight v * (below n (dualRank v) i : ℝ) = if i < dualRank v then p.weight v else 0
        split_ifs with h
        · rw [below, Int.ediv_eq_zero_of_lt (by omega) (by omega)]
          simp
        · rw [below, show dualRank v - i - 1 = dualRank v - i - 1 + width n + (-1) * width n by
              ring, Int.add_mul_ediv_right _ _ hw.ne',
            Int.ediv_eq_zero_of_lt (by omega) (by omega)]
          simp
    rw [e, clamp_of_mem]
    · exact Finset.sum_nonneg fun v _ => by
        simp only; split_ifs
        exacts [p.weight_nonneg v, le_rfl]
    · refine (Finset.sum_le_sum (g := fun v => p.weight v) fun v _ => ?_).trans_eq
        (sum_weight_eq_one p)
      simp only; split_ifs
      exacts [le_rfl, p.weight_nonneg v]
  · rw [Geometry.OrthoschemeComplex.coord_eq_zero fun v hv => (hb v hv).trans hi',
      clamp_of_nonpos]
    refine Finset.sum_nonpos fun v hv => mul_nonpos_of_nonneg_of_nonpos (p.weight_nonneg v) ?_
    have h2 := hb v hv
    have := Int.ediv_neg_of_neg_of_pos (show dualRank v - i - 1 < 0 by omega) hw
    have h3 : below n (dualRank v) i ≤ 0 := by rw [below]; omega
    exact_mod_cast h3

/-- Two profiles with the same clamp are equal. -/
theorem IsProfile.eq_of_clamp {T U : ℤ → ℝ} (hT : IsProfile n T) (hU : IsProfile n U)
    (h : ∀ i, clamp (U i) = clamp (T i)) : U = T := by
  funext i
  set j := i + ⌊T i⌋ * width n
  have hTj : T j = T i - ⌊T i⌋ := hT.shift_mul i _
  have hUj : U j = U i - ⌊T i⌋ := hU.shift_mul i _
  have h0 : 0 ≤ T j := by rw [hTj]; linarith [Int.floor_le (T i)]
  have h1 : T j < 1 := by rw [hTj]; linarith [Int.lt_floor_add_one (T i)]
  have hc := h j
  rw [clamp_of_mem h0 h1.le] at hc
  suffices U j = T j by linarith
  rcases h0.eq_or_lt with hz | hpos
  · rw [← hz] at hc ⊢
    refine le_antisymm (nonpos_of_clamp hc) ?_
    have e1 := hT.shift (j - width n)
    have e2 := hU.shift (j - width n)
    rw [sub_add_cancel] at e1 e2
    have := h (j - width n)
    rw [clamp_of_one_le (show 1 ≤ T (j - width n) by linarith)] at this
    linarith [one_le_of_clamp this]
  · rcases le_total (U j) 0 with hn' | hn'
    · rw [clamp_of_nonpos hn'] at hc; linarith
    rcases le_total 1 (U j) with h1' | h1'
    · rw [clamp_of_one_le h1'] at hc; linarith
    · rwa [clamp_of_mem hn' h1'] at hc

/-- A point of a column has at a vertex the drop of its clamped profile. -/
theorem weight_eq (hn : 2 ≤ n) {S : Set (BraidGroup n)} (hS : IsColumn S)
    {p : OrthoschemeComplex n} (hp : (p.weight.support : Set (BraidGroup n)) ⊆ S)
    {v : BraidGroup n} (hv : v ∈ S) :
    p.weight v = clamp (profile p (dualRank v - 1)) - clamp (profile p (dualRank v)) := by
  classical
  rw [← coord_eq_clamp hn, ← coord_eq_clamp hn]
  exact Geometry.OrthoschemeComplex.weight_eq_coord_sub_coord
    (Finset.subset_insert v p.weight.support) (hS.injOn.mono (by
      rw [Finset.coe_insert]; exact Set.insert_subset hv hp)) (Finset.mem_insert_self _ _)

/-- A point of a column is determined by its profile. -/
theorem point_ext (hn : 2 ≤ n) {S : Set (BraidGroup n)} (hS : IsColumn S)
    {p q : OrthoschemeComplex n} (hp : (p.weight.support : Set (BraidGroup n)) ⊆ S)
    (hq : (q.weight.support : Set (BraidGroup n)) ⊆ S) (h : profile p = profile q) : p = q := by
  refine Geometry.OrthoschemeComplex.Point.ext (Finsupp.ext fun v => ?_)
  by_cases hv : v ∈ S
  · rw [weight_eq hn hS hp hv, weight_eq hn hS hq hv, h]
  · rw [Finsupp.notMem_support_iff.1 fun h' => hv (hp h'),
      Finsupp.notMem_support_iff.1 fun h' => hv (hq h')]

/-- A profile is at least `1` below some window of one period and at most `0` above it. -/
theorem IsProfile.exists_window {T : ℤ → ℝ} (hT : IsProfile n T) :
    ∃ lo, (∀ i, i < lo → 1 ≤ T i) ∧ ∀ i, lo + width n ≤ i → T i ≤ 0 := by
  classical
  have hbdd : ∀ z, T z < 1 → (⌊T 0⌋ - 1) * width n ≤ z := fun z hz => by
    by_contra hlt
    have := hT.antitone (le_of_not_ge hlt)
    have e := hT.shift_mul 0 (⌊T 0⌋ - 1)
    rw [zero_add] at e
    push_cast at e
    linarith [Int.floor_le (T 0)]
  have hne : ∃ z, T z < 1 := ⟨⌈T 0⌉ * width n, by
    have e := hT.shift_mul 0 ⌈T 0⌉
    rw [zero_add] at e
    rw [e]
    linarith [Int.le_ceil (T 0)]⟩
  obtain ⟨lo, hlo, hmin⟩ := Int.exists_least_of_bdd ⟨_, hbdd⟩ hne
  refine ⟨lo, fun i hi => not_lt.1 fun h => (hmin i h).not_gt hi, fun i hi => ?_⟩
  have := hT.antitone hi
  rw [hT.shift] at this
  linarith

/-- A telescoping sum over an interval of integers. -/
theorem sum_Icc_sub (f : ℤ → ℝ) (a b : ℤ) (h : a ≤ b + 1) :
    ∑ r ∈ Finset.Icc a b, (f (r - 1) - f r) = f (a - 1) - f b := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b + 1 - a by omega)
  induction k generalizing b with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, show b = a - 1 by omega, sub_self]
  | succ k ih =>
    rw [show Finset.Icc a b = insert b (Finset.Icc a (b - 1)) by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), ih (b - 1) (by omega) (by omega)]
    ring

/-- A profile that jumps only at heights of a column is the profile of a point of the column. -/
theorem exists_point (hn : 2 ≤ n) {S : Set (BraidGroup n)} (hS : IsColumn S) {T : ℤ → ℝ}
    (hT : IsProfile n T) (hc : Compatible S T) :
    ∃ q : OrthoschemeComplex n, (q.weight.support : Set (BraidGroup n)) ⊆ S ∧ profile q = T := by
  classical
  have hw := width_pos hn
  obtain ⟨lo, hlow, hhigh⟩ := hT.exists_window
  set R := Finset.Icc lo (lo + width n)
  set D : ℤ → ℝ := fun r => clamp (T (r - 1)) - clamp (T r) with hD
  let sel : ℤ → BraidGroup n := fun r => if h : ∃ v ∈ S, dualRank v = r then h.choose else 1
  have hsel : ∀ r, D r ≠ 0 → sel r ∈ S ∧ dualRank (sel r) = r := fun r hr => by
    have h : ∃ v ∈ S, dualRank v = r := hc r fun e => hr (by simp [hD, e])
    simp only [sel, dif_pos h]
    exact h.choose_spec
  have hD0 : ∀ r, 0 ≤ D r := fun r =>
    sub_nonneg.2 (clamp_mono (hT.antitone (by omega : r - 1 ≤ r)))
  set w : BraidGroup n →₀ ℝ := ∑ r ∈ R, Finsupp.single (sel r) (D r) with hw'
  have hval : ∀ v, w v = ∑ r ∈ R, if sel r = v then D r else 0 := fun v => by
    rw [hw', Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun r _ => Finsupp.single_apply
  have hmem : ∀ v ∈ w.support, ∃ r ∈ R, D r ≠ 0 ∧ sel r = v := fun v hv => by
    rw [Finsupp.mem_support_iff, hval] at hv
    obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
    exact ⟨r, hr, hne.2, hne.1⟩
  have hsub : (w.support : Set (BraidGroup n)) ⊆ S := fun v hv => by
    obtain ⟨r, -, hr, rfl⟩ := hmem v hv
    exact (hsel r hr).1
  have hsum : (w.sum fun _ r => r) = 1 := by
    rw [hw', ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
    simp only [Finsupp.sum_single_index]
    rw [sum_Icc_sub (fun r => clamp (T r)) lo (lo + width n) (by omega),
      clamp_of_one_le (hlow _ (by omega)), clamp_of_nonpos (hhigh _ le_rfl), sub_zero]
  have hne : w.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    rw [h0, Finsupp.sum_zero_index] at hsum
    exact zero_ne_one hsum
  have hface : w.support ∈ (dualComplex n).faces := hS.mem_faces hne hsub fun x hx y hy => by
    obtain ⟨r, hr, hr0, rfl⟩ := hmem x hx
    obtain ⟨r', hr', hr0', rfl⟩ := hmem y hy
    rw [(hsel r hr0).2, (hsel r' hr0').2]
    simp only [R, Finset.mem_Icc] at hr hr'
    omega
  let q : OrthoschemeComplex n :=
    { weight := w
      weight_nonneg := fun v => by
        rw [hval]
        exact Finset.sum_nonneg fun r _ => by split_ifs <;> simp [hD0]
      sum_weight := hsum
      support_mem := hface }
  have hcoord : ∀ i, Geometry.OrthoschemeComplex.coord q i = clamp (T i) := fun i => by
    show (w.sum fun v x => if i < dualRank v then x else 0) = _
    rw [hw', ← Finsupp.sum_finsetSum_index (fun _ => by simp)
      (fun _ _ _ => by split_ifs <;> simp)]
    rw [Finset.sum_congr rfl (g := fun r => if i < r then D r else 0) fun r _ => ?_,
      ← Finset.sum_filter]
    · rcases lt_or_ge i lo with hi | hi
      · rw [show R.filter (i < ·) = Finset.Icc lo (lo + width n) by
            ext x; simp only [R, Finset.mem_filter, Finset.mem_Icc]; omega,
          sum_Icc_sub (fun r => clamp (T r)) lo (lo + width n) (by omega),
          clamp_of_one_le (hlow _ (by omega)), clamp_of_nonpos (hhigh _ le_rfl), sub_zero,
          clamp_of_one_le (hlow _ hi)]
      rcases lt_or_ge i (lo + width n) with hi' | hi'
      · rw [show R.filter (i < ·) = Finset.Icc (i + 1) (lo + width n) by
            ext x; simp only [R, Finset.mem_filter, Finset.mem_Icc]; omega,
          sum_Icc_sub (fun r => clamp (T r)) (i + 1) (lo + width n) (by omega),
          clamp_of_nonpos (hhigh _ le_rfl), sub_zero, add_sub_cancel_right]
      · rw [show R.filter (i < ·) = ∅ by
            refine Finset.filter_eq_empty_iff.2 fun x hx => ?_
            simp only [R, Finset.mem_Icc] at hx
            omega,
          Finset.sum_empty, clamp_of_nonpos (hhigh i hi')]
    · rw [Finsupp.sum_single_index (by simp)]
      by_cases hr : D r = 0
      · simp [hr]
      · rw [(hsel r hr).2]
  exact ⟨q, hsub, hT.eq_of_clamp (isProfile_profile hn q) fun i => by
    rw [← coord_eq_clamp hn, hcoord]⟩

/-! ### The distance of profiles over one period -/

/-- The Euclidean distance of two functions over one period. -/
noncomputable def dev (n : ℕ) (T U : ℤ → ℝ) : ℝ :=
  √(∑ i ∈ Finset.Ico 0 (width n), (T i - U i) ^ 2)

/-- Moving a window of length `W` one step exchanges its two end terms. -/
theorem sum_Ico_shift_one {W : ℤ} (hW : 0 ≤ W) (g : ℤ → ℝ) (a : ℤ) :
    ∑ i ∈ Finset.Ico (a + 1) (a + 1 + W), g i =
      ∑ i ∈ Finset.Ico a (a + W), g i + g (a + W) - g a := by
  have h1 : ∑ i ∈ Finset.Ico a (a + W + 1), g i =
      ∑ i ∈ Finset.Ico a (a + W), g i + g (a + W) := by
    rw [show Finset.Ico a (a + W + 1) = insert (a + W) (Finset.Ico a (a + W)) by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), add_comm]
  have h2 : ∑ i ∈ Finset.Ico a (a + W + 1), g i =
      g a + ∑ i ∈ Finset.Ico (a + 1) (a + 1 + W), g i := by
    rw [show Finset.Ico a (a + W + 1) = insert a (Finset.Ico (a + 1) (a + 1 + W)) by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
  linarith

/-- All windows of one period of a periodic function have the same sum. -/
theorem sum_Ico_periodic {W : ℤ} (hW : 0 ≤ W) {g : ℤ → ℝ} (hg : ∀ i, g (i + W) = g i) (a : ℤ) :
    ∑ i ∈ Finset.Ico a (a + W), g i = ∑ i ∈ Finset.Ico 0 W, g i := by
  induction a using Int.induction_on with
  | zero => rw [zero_add]
  | succ k ih => rw [sum_Ico_shift_one hW, hg, ← ih]; ring
  | pred k ih =>
    have := sum_Ico_shift_one hW g (-k - 1)
    rw [hg, sub_add_cancel, ih] at this
    linarith

/-- The distance in coordinates of two points whose vertices have heights in one period is the
distance of their profiles. -/
theorem coordDist_eq_dev (hn : 2 ≤ n) {p q : OrthoschemeComplex n} {lo : ℤ}
    (hp : ∀ v ∈ p.weight.support, lo ≤ dualRank v ∧ dualRank v ≤ lo + width n)
    (hq : ∀ v ∈ q.weight.support, lo ≤ dualRank v ∧ dualRank v ≤ lo + width n) :
    Geometry.OrthoschemeComplex.coordDist p q = dev n (profile p) (profile q) := by
  have hw := width_pos hn
  have hwin : ∀ r : OrthoschemeComplex n,
      (∀ v ∈ r.weight.support, lo ≤ dualRank v ∧ dualRank v ≤ lo + width n) →
        ∀ i ∈ Finset.Ico lo (lo + width n),
          Geometry.OrthoschemeComplex.coord r i = profile r i := fun r hr i hi => by
    have hP := isProfile_profile hn r
    rw [Finset.mem_Ico] at hi
    have a1 : 1 ≤ profile r (lo - 1) := one_le_of_clamp <| by
      rw [← coord_eq_clamp hn]
      exact Geometry.OrthoschemeComplex.coord_eq_one fun v hv =>
        (by omega : lo - 1 < lo).trans_le (hr v hv).1
    have a2 : profile r (lo + width n) ≤ 0 := nonpos_of_clamp <| by
      rw [← coord_eq_clamp hn]
      exact Geometry.OrthoschemeComplex.coord_eq_zero fun v hv => (hr v hv).2
    have e1 := hP.shift (lo - 1)
    have e2 := hP.shift lo
    have b1 := hP.antitone (show i ≤ lo - 1 + width n by omega)
    have b2 := hP.antitone (show lo ≤ i from hi.1)
    rw [coord_eq_clamp hn, clamp_of_mem (by linarith) (by linarith)]
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).1 ?_
  show Geometry.OrthoschemeComplex.coordDist p q ^ 2 = dev n (profile p) (profile q) ^ 2
  rw [Geometry.OrthoschemeComplex.sq_coordDist hp hq, dev,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Finset.sum_congr rfl fun i hi => by rw [hwin p hp i hi, hwin q hq i hi],
    sum_Ico_periodic hw.le fun i => by
      rw [(isProfile_profile hn p).shift, (isProfile_profile hn q).shift]; ring]

end FurtherTheory.OrthoschemeSplitting
