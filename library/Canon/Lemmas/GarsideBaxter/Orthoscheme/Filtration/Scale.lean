import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Level
import Mathlib.Data.NNReal.Defs

/-!
# Shifts, scalings and the centre of weighted flags

A monotone map of the real line acts on weighted flags through the values and keeps adapted bases.
This gives shifts, scalings and constant flags. The mean of the values gives a splitting of the
space as the product of the line of constant flags and the centred flags.

* `GarsideBaxter.Orthoscheme.WeightedFlag.shift`, `scale`, `const`: the operations.
* `GarsideBaxter.Orthoscheme.WeightedFlag.dist_sq_eq_centre_add`: the splitting.
-/

open Module Finset
open scoped NNReal

namespace GarsideBaxter.Orthoscheme.WeightedFlag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*}

/-- The flag with the values moved by a monotone map. -/
noncomputable def mapValues (f : ℝ → ℝ) (hf : Monotone f) (v : WeightedFlag K V) :
    WeightedFlag K V where
  toFun x := (v x).map f
  map_zero' := by simp [v.map_zero']
  map_ne_top' x hx := by simpa using v.map_ne_top' x hx
  min_le_map_add' x y := by
    rw [← hf.withTop_map.map_min]
    exact hf.withTop_map (v.min_le_map_add' x y)
  map_smul' c hc x := by rw [v.map_smul' c hc]

/-- The values of a moved flag on an adapted basis. -/
theorem Adapted.mapValues {v : WeightedFlag K V} {b : Basis ι K V} {a : ι → ℝ} (h : v.Adapted b a)
    {f : ℝ → ℝ} (hf : Monotone f) : (v.mapValues f hf).Adapted b (f ∘ a) := fun x => by
  change (v x).map f = _
  rw [h x, Finset.apply_inf_eq_inf_comp_of_linearOrder (WithTop.map f) hf.withTop_map (by simp)]
  rfl

/-- The flag with every value raised by `s`. -/
noncomputable def shift (s : ℝ) (v : WeightedFlag K V) : WeightedFlag K V :=
  v.mapValues (· + s) fun _ _ h => add_le_add_left h s

/-- The flag with every value multiplied by `r ≥ 0`. -/
noncomputable def scale (r : ℝ≥0) (v : WeightedFlag K V) : WeightedFlag K V :=
  v.mapValues ((r : ℝ) * ·) fun _ _ h => mul_le_mul_of_nonneg_left h r.coe_nonneg

/-- The values of a shifted flag on an adapted basis. -/
theorem Adapted.shift {v : WeightedFlag K V} {b : Basis ι K V} {a : ι → ℝ} (h : v.Adapted b a)
    (s : ℝ) : (v.shift s).Adapted b fun i => a i + s :=
  h.mapValues _

/-- The values of a scaled flag on an adapted basis. -/
theorem Adapted.scale {v : WeightedFlag K V} {b : Basis ι K V} {a : ι → ℝ} (h : v.Adapted b a)
    (r : ℝ≥0) : (v.scale r).Adapted b fun i => (r : ℝ) * a i :=
  h.mapValues _

open scoped Classical in
/-- The flag with the value `s` at every nonzero vector. -/
noncomputable def const (s : ℝ) : WeightedFlag K V where
  toFun x := if x = 0 then ⊤ else s
  map_zero' := if_pos rfl
  map_ne_top' x hx := by simp [hx]
  min_le_map_add' x y := by
    by_cases hx : x = 0
    · simp [hx]
    · split_ifs <;> simp
  map_smul' c hc x := by simp [hc]

/-- A constant flag is adapted to every basis. -/
theorem adapted_const (b : Basis ι K V) (s : ℝ) :
    (const s : WeightedFlag K V).Adapted b fun _ => s := fun x => by
  classical
  change (if x = 0 then ⊤ else _) = _
  split_ifs with hx
  · simp [hx]
  · exact (Finset.inf_const
      (Finsupp.support_nonempty_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 hx)) _).symm

/-! ### Levels -/

/-- The levels of a shifted flag. -/
theorem level_shift (r : ℝ) (v : WeightedFlag K V) (s : ℝ) :
    (v.shift r).level s = v.level (s - r) := by
  ext x
  simp only [mem_level, shift, mapValues]
  cases v x with
  | top => simp
  | coe a =>
    rw [WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_le_coe, sub_le_iff_le_add]

/-- The levels of a scaled flag. -/
theorem level_scale {r : ℝ≥0} (hr : r ≠ 0) (v : WeightedFlag K V) (s : ℝ) :
    (v.scale r).level s = v.level (s / r) := by
  ext x
  simp only [mem_level, scale, mapValues]
  cases v x with
  | top => simp
  | coe a =>
    rw [WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_le_coe,
      div_le_iff₀' (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr))]

/-- The levels of a constant flag are trivial. -/
theorem level_const (c s : ℝ) :
    (const c : WeightedFlag K V).level s = if s ≤ c then ⊤ else ⊥ := by
  ext x
  simp only [mem_level, const]
  split_ifs with hx h h <;> simp_all

variable [Finite V] {v w : WeightedFlag K V}

/-! ### The mean -/

/-- The mean of the values of a flag on an adapted basis. -/
noncomputable def mean (v : WeightedFlag K V) : ℝ :=
  (dist v (const (-1)) ^ 2 - dist v (const 1) ^ 2) / (4 * finrank K V)

/-- The mean does not depend on the adapted basis. -/
theorem mean_eq_of_adapted [Fintype ι] {b : Basis ι K V} {a : ι → ℝ} (h : v.Adapted b a) :
    v.mean = (∑ i, a i) / Fintype.card ι := by
  rw [mean, dist_eq_of_adapted h (adapted_const b _), dist_eq_of_adapted h (adapted_const b _),
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← sum_sub_distrib, finrank_eq_card_basis b]
  rw [sum_congr rfl fun i _ => show (a i - -1) ^ 2 - (a i - 1) ^ 2 = 4 * a i by ring,
    ← Finset.mul_sum, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

/-- The mean of a scaled flag. -/
@[simp]
theorem mean_scale (r : ℝ≥0) (v : WeightedFlag K V) : (v.scale r).mean = r * v.mean := by
  obtain ⟨b, a, -, hv, -⟩ := exists_common_adapted v v
  rw [mean_eq_of_adapted (hv.scale r), mean_eq_of_adapted hv, ← Finset.mul_sum, mul_div_assoc]

/-- The flag shifted to mean zero. -/
noncomputable def centre (v : WeightedFlag K V) : WeightedFlag K V :=
  v.shift (-v.mean)

/-- A centred flag has mean zero. -/
@[simp]
theorem mean_centre (v : WeightedFlag K V) : v.centre.mean = 0 := by
  obtain ⟨b, a, -, hv, -⟩ := exists_common_adapted v v
  rw [centre, mean_eq_of_adapted (hv.shift _), sum_add_distrib, mean_eq_of_adapted hv]
  rcases Nat.eq_zero_or_pos (Fintype.card (Fin (finrank K V))) with h | h
  · simp [h]
  · have hcard : (Fintype.card (Fin (finrank K V)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring

/-- Centring a flag of mean zero does nothing. -/
theorem centre_eq_self (h : v.mean = 0) : v.centre = v := by
  obtain ⟨b, a, -, hv, -⟩ := exists_common_adapted v v
  refine (show v.centre.Adapted b a from ?_).eq hv
  simpa [centre, h] using hv.shift (-v.mean)

/-- The square of the distance is that of the centred flags plus that of the means. -/
theorem dist_sq_eq_centre_add (v w : WeightedFlag K V) :
    dist v w ^ 2 = dist v.centre w.centre ^ 2 + finrank K V * (v.mean - w.mean) ^ 2 := by
  obtain ⟨b, a, c, hv, hw⟩ := exists_common_adapted v w
  rw [dist_eq_of_adapted hv hw, centre, centre, dist_eq_of_adapted (hv.shift _) (hw.shift _),
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), mean_eq_of_adapted hv,
    mean_eq_of_adapted hw, Fintype.card_fin]
  set N : ℝ := ((finrank K V : ℕ) : ℝ) with hN
  rw [sum_congr rfl fun i _ => show (a i + -((∑ j, a j) / N) - (c i + -((∑ j, c j) / N))) ^ 2 =
      (a i - c i) ^ 2 - 2 * ((∑ j, a j) / N - (∑ j, c j) / N) * (a i - c i) +
        ((∑ j, a j) / N - (∑ j, c j) / N) ^ 2 by ring,
    sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← hN]
  rcases eq_or_ne N 0 with h | h
  · simp [h]
  · field_simp
    ring

/-! ### The constant flag `0` -/

/-- The distance from the flag `0`, in an apartment. -/
theorem dist_const_zero_eq [Fintype ι] {b : Basis ι K V} {a : ι → ℝ} (h : v.Adapted b a) :
    dist v (const 0) = √(∑ i, a i ^ 2) := by
  simp [dist_eq_of_adapted h (adapted_const b 0)]

end GarsideBaxter.Orthoscheme.WeightedFlag
