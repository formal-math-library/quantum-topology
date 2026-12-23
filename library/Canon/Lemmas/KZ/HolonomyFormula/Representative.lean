/-
Piecewise smooth representatives of the classes of paths of configurations.
-/
import Canon.Lemmas.KZ.PathTransport
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Piecewise smooth representatives of paths of configurations

A path of configurations of distinct points is homotopic, with fixed ends, to a polygonal one:
on a fine subdivision the straight segments stay in convex sets of configurations of distinct
points. A path that is continuously differentiable on the pieces of a finite subdivision is a
curve along which forms can be integrated.

## Main definitions

* `KZ.polygon`: the polygon through the values at the points `i / N`.

## Main results

* `FlatTransport.isCurve_of_contDiffOn_pieces`: piecewise smooth paths are curves.
* `KZ.exists_piecewise_affine_homotopic`: the representatives.
-/

open Set MeasureTheory
open scoped unitInterval

noncomputable section

namespace FlatTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A path that is continuously differentiable on every piece of a finite subdivision of
`[a, b]` is a curve. -/
theorem isCurve_of_contDiffOn_pieces {c : ℝ → E} {τ : ℕ → ℝ} (hτ : Monotone τ) {N : ℕ}
    (hc : ContinuousOn c (Icc (τ 0) (τ N)))
    (h : ∀ i < N, ContDiffOn ℝ 1 c (Icc (τ i) (τ (i + 1)))) : IsCurve c (τ 0) (τ N) := by
  refine ⟨hτ (Nat.zero_le N), hc, ⟨τ '' Set.Iic N, (Set.finite_Iic N).image τ |>.countable,
    fun t ht => ?_⟩, IntervalIntegrable.trans_iterate fun i hi => ?_⟩
  · obtain ⟨i, hi, hti⟩ : ∃ i < N, t ∈ Ioo (τ i) (τ (i + 1)) := by
      have key : ∀ j ≤ N, t < τ j → ∃ i < j, t ∈ Ioo (τ i) (τ (i + 1)) := by
        intro j
        induction j with
        | zero => exact fun _ h0 => absurd ht.1.1 h0.le.not_gt
        | succ j ih =>
          intro hj htj
          rcases lt_trichotomy t (τ j) with h1 | h1 | h1
          · obtain ⟨i, hi, hti⟩ := ih (Nat.le_of_succ_le hj) h1
            exact ⟨i, Nat.lt_succ_of_lt hi, hti⟩
          · exact absurd ⟨j, Nat.le_of_succ_le hj, h1.symm⟩ ht.2
          · exact ⟨j, Nat.lt_succ_self j, h1, htj⟩
      exact key N le_rfl ht.1.2
    exact ((h i hi).differentiableOn one_ne_zero t (Ioo_subset_Icc_self hti)).differentiableAt
      (Icc_mem_nhds hti.1 hti.2)
  · rcases (hτ (Nat.le_succ i)).eq_or_lt with he | hlt
    · simp only [he, IntervalIntegrable.refl]
    · have hd : IntervalIntegrable (derivWithin c (Icc (τ i) (τ (i + 1)))) volume
          (τ i) (τ (i + 1)) :=
        ((h i hi).continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).intervalIntegrable_of_Icc
          hlt.le
      refine hd.congr_ae ?_
      rw [Set.uIoc_of_le hlt.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
        derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)

end FlatTransport

namespace KZ

variable {n : ℕ}

/-- The polygon through the values of `f` at the points `i / N`, constant before `0` and after
`1`. -/
def polygon (f : ℝ → Fin n → ℂ) (N : ℕ) (t : ℝ) : Fin n → ℂ :=
  f 0 + ∑ i ∈ Finset.range N, (projIcc (0 : ℝ) 1 zero_le_one (N * t - i) : ℝ) •
    (FlatTransport.sample f N (i + 1) - FlatTransport.sample f N i)

/-- The polygon is continuous. -/
theorem continuous_polygon (f : ℝ → Fin n → ℂ) (N : ℕ) : Continuous (polygon f N) :=
  continuous_const.add (continuous_finsetSum _ fun _ _ =>
    (continuous_subtype_val.comp (continuous_projIcc.comp
      ((continuous_const.mul continuous_id).sub continuous_const))).smul continuous_const)

/-- On the `i`-th interval the polygon is the segment between the two values. -/
theorem polygon_eq_lineMap (f : ℝ → Fin n → ℂ) {N i : ℕ} (hi : i < N) {t : ℝ}
    (ht : t ∈ Icc ((i : ℝ) / N) ((i + 1 : ℕ) / N)) :
    polygon f N t = AffineMap.lineMap (FlatTransport.sample f N i)
      (FlatTransport.sample f N (i + 1)) (N * t - i) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have h1 : (i : ℝ) ≤ N * t := by
    have := ht.1
    rw [div_le_iff₀ hN] at this
    linarith
  have h2 : N * t ≤ (i : ℝ) + 1 := by
    have := ht.2
    rw [le_div_iff₀ hN] at this
    push_cast at this
    linarith
  have hsplit := Finset.sum_range_add_sum_Ico (fun j => (projIcc (0 : ℝ) 1 zero_le_one
    (N * t - j) : ℝ) • (FlatTransport.sample f N (j + 1) - FlatTransport.sample f N j)) hi
  have hlow : ∀ j ∈ Finset.range i, (projIcc (0 : ℝ) 1 zero_le_one (N * t - j) : ℝ) = 1 := by
    intro j hj
    have : (j : ℝ) + 1 ≤ i := by exact_mod_cast Finset.mem_range.1 hj
    rw [projIcc_of_right_le _ (by linarith)]
  have hhigh : ∀ j ∈ Finset.Ico (i + 1) N,
      (projIcc (0 : ℝ) 1 zero_le_one (N * t - j) : ℝ) = 0 := by
    intro j hj
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [projIcc_of_le_left _ (by linarith)]
  rw [polygon, ← hsplit, Finset.sum_range_succ,
    Finset.sum_eq_zero (s := Finset.Ico (i + 1) N) fun j hj => by rw [hhigh j hj, zero_smul],
    Finset.sum_congr rfl fun j hj => by rw [hlow j hj, one_smul],
    Finset.sum_range_sub (FlatTransport.sample f N),
    projIcc_of_mem _ ⟨by linarith, by linarith⟩, AffineMap.lineMap_apply_module]
  simp only [FlatTransport.sample, Nat.cast_zero, zero_div]
  module

/-- **Representatives.** Every path of configurations is homotopic, with fixed ends, to one that
is affine on the pieces of a finite uniform subdivision. -/
theorem exists_piecewise_affine_homotopic {x y : TopCat.configurationSpace (Fin n) ℂ}
    (γ : Path x y) :
    ∃ (δ : Path x y) (N : ℕ), 0 < N ∧ γ.Homotopic δ ∧ ∀ i < N,
      ∀ t ∈ Icc ((i : ℝ) / N) ((i + 1 : ℕ) / N), pathPoints δ t =
        AffineMap.lineMap (pathPoints δ ((i : ℝ) / N)) (pathPoints δ ((i + 1 : ℕ) / N))
          (N * t - i) := by
  obtain ⟨N, hN, hfine⟩ := FlatTransport.exists_isFine (isOpen_distinctTuples n)
    (continuous_pathPoints γ).continuousOn (mapsTo_pathPoints γ (Icc 0 1))
  set f := pathPoints γ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcover : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i < N, t ∈ Icc ((i : ℝ) / N) ((i + 1 : ℕ) / N) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · refine ⟨N - 1, by omega, ⟨div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le N 1) hN'.le, ?_⟩⟩
      rw [Nat.sub_add_cancel hN, div_self hN'.ne']
    · refine ⟨⌊(N : ℝ) * t⌋₊, ?_, ?_, ?_⟩
      · rw [Nat.floor_lt (by nlinarith [ht.1])]
        nlinarith
      · rw [div_le_iff₀ hN', mul_comm t]
        exact Nat.floor_le (by nlinarith [ht.1])
      · rw [le_div_iff₀ hN', mul_comm t]
        push_cast
        exact (Nat.lt_floor_add_one _).le
  -- the straight homotopy stays among distinct points
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Injective ((1 - u) • f t + u • polygon f N t) := by
    intro u hu t ht
    obtain ⟨i, hi, hti⟩ := hcover t ht
    obtain ⟨U, _, hU, hUX, hmaps⟩ := hfine i hi
    have hle : (i : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N := by gcongr; simp
    refine hUX (hU (hmaps hti) ?_ (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _))
    rw [polygon_eq_lineMap f hi hti]
    refine hU.lineMap_mem (hmaps (left_mem_Icc.2 hle)) (hmaps (right_mem_Icc.2 hle)) ⟨?_, ?_⟩
    · have := hti.1
      rw [div_le_iff₀ hN'] at this
      linarith
    · have := hti.2
      rw [le_div_iff₀ hN'] at this
      push_cast at this
      linarith
  have hends : polygon f N 0 = f 0 ∧ polygon f N 1 = f 1 := by
    constructor
    · rw [polygon_eq_lineMap f (i := 0) hN ⟨by simp, by positivity⟩]
      simp [FlatTransport.sample]
    · rw [polygon_eq_lineMap f (i := N - 1) (by omega) ⟨div_le_one_of_le₀
        (by exact_mod_cast Nat.sub_le N 1) hN'.le,
          by rw [Nat.sub_add_cancel hN, div_self hN'.ne']⟩,
        Nat.sub_add_cancel hN, Nat.cast_sub hN]
      simp [FlatTransport.sample, hN'.ne']
  have hf : ∀ t : I, f t = (γ t).1 := fun t => by simp [f, pathPoints]
  have hP : ∀ t : I, Function.Injective (polygon f N t) := fun t => by
    simpa using hinj 1 (right_mem_Icc.2 zero_le_one) t t.2
  let δ : Path x y :=
    ⟨⟨fun t => ⟨polygon f N t, hP t⟩,
        Continuous.subtype_mk ((continuous_polygon f N).comp continuous_subtype_val) hP⟩,
      Subtype.ext (hends.1.trans ((hf 0).trans (congrArg Subtype.val γ.source))),
      Subtype.ext (hends.2.trans ((hf 1).trans (congrArg Subtype.val γ.target)))⟩
  have hδ : ∀ t ∈ Icc (0 : ℝ) 1, pathPoints δ t = polygon f N t := fun t ht => by
    rw [pathPoints, Path.extend_apply _ ht]
    rfl
  refine ⟨δ, N, hN, ⟨{
    toFun := fun q => ⟨(1 - (q.1 : ℝ)) • f q.2 + (q.1 : ℝ) • polygon f N q.2,
      hinj _ q.1.2 _ q.2.2⟩
    continuous_toFun := Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((continuous_pathPoints γ).comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((continuous_polygon f N).comp (continuous_subtype_val.comp continuous_snd)))) _
    map_zero_left := fun t => Subtype.ext (by simp [hf])
    map_one_left := fun t => Subtype.ext
      (show (1 - (1 : ℝ)) • f t + (1 : ℝ) • polygon f N t = polygon f N t by simp)
    prop' := fun u t ht => Subtype.ext
      (show (1 - (u : ℝ)) • f t + (u : ℝ) • polygon f N t = (γ t).1 by
        rw [← hf]
        rcases ht with rfl | rfl
        · rw [Set.Icc.coe_zero, hends.1, ← add_smul, sub_add_cancel, one_smul]
        · rw [Set.Icc.coe_one, hends.2, ← add_smul, sub_add_cancel, one_smul]) }⟩,
    fun i hi t ht => ?_⟩
  have hsub := FlatTransport.Icc_div_subset (N := N) hi
  have hle : (i : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N := by gcongr; simp
  rw [hδ _ (hsub ht), hδ _ (hsub (left_mem_Icc.2 hle)), hδ _ (hsub (right_mem_Icc.2 hle)),
    polygon_eq_lineMap f hi ht, polygon_eq_lineMap f hi (left_mem_Icc.2 hle),
    polygon_eq_lineMap f hi (right_mem_Icc.2 hle), mul_div_cancel₀ _ hN'.ne',
    mul_div_cancel₀ _ hN'.ne']
  simp

end KZ

end
