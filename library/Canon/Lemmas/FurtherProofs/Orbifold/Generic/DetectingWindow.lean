/-
Perturbations on the ends of a four-dimensional orbifold which detect the cokernels of the
linearised equation and live in a given interval of time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingSpace

/-!
# Detecting perturbations in a given window

The perturbations which detect the cokernels of the linearised equation may live in any given
interval of late times.  Their factors may decay so fast that all their derivatives are small,
compared with given weights of the slice terms.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isDetecting_between`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (DeterminesOn exists_seq_bump)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The derivatives of smooth functions with compact support are bounded. -/
private theorem exists_abs_iteratedDeriv_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (m : ℕ) : ∃ C, ∀ t, |iteratedDeriv m φ t| ≤ C := by
  obtain ⟨C, hC⟩ := (hφ.continuous_iteratedFDeriv (m := m)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv m)
  refine ⟨C, fun t => ?_⟩
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hC t

/-- **Perturbations which detect the cokernels** and live at the times between `a` and `b`. -/
theorem QuaternionBundle.Ends.exists_isDetecting_between [Countable κ] (W : F.Ends N ε)
    (P : ∀ k, ℕ → SliceTerm (N k).bundle) (C : κ → ℕ → ℝ≥0) {R a b : ℝ} (ha : 0 < a) (hR : R < a)
    (hab : a < b) (hb : b ≤ max R 0 + 2) :
    ∃ D : PerturbationSpace F (lp (fun _ : ℕ => ℝ) 1), D.IsDetecting W (fun k => range (P k)) R ∧
      (∀ x ∈ D.domain, W.time x ∈ Icc a b) ∧ (∀ i w, D.coordinate i w = w i) ∧
      ∀ k, ∃ (j : ℕ → ℕ) (φ : ℕ → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (φ i)) ∧
        (∀ i, tsupport (φ i) ⊆ {t | ε k * t ∈ Icc a b}) ∧
        (∀ m, ∃ K, ∀ i t, C k (j i) * |iteratedDeriv m (φ i) t| ≤ K) ∧
        ∀ i, (W.toEnd k).IsWeightedTerm (P k (j i)) (φ i) {t | 0 < ε k * t} (D.term i).toFun := by
  classical
  -- the times
  set a' : κ → ℝ := fun k => ε k * ((a + b) / 2) - (b - a) / 2
  set b' : κ → ℝ := fun k => ε k * ((a + b) / 2) + (b - a) / 2
  have hab' (k : κ) (t : ℝ) (ht : t ∈ Icc (a' k) (b' k)) : ε k * t ∈ Icc a b := by
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;>
      simp only [a', b', h, mem_Icc] at ht ⊢ <;> constructor <;> linarith
  choose β hβ hβc hβO hβ0 using fun k => exists_seq_bump (Ioo (a' k) (b' k))
  have hβI (k : κ) (j : ℕ) : tsupport (β k j) ⊆ Icc (a' k) (b' k) :=
    (hβO k j).trans Ioo_subset_Icc_self
  choose Q hQ hQs hQJ hQl _ using fun (p : κ × ℕ × ℕ) =>
    W.isEndSystem.exists_isWeightedTerm (Φ := W.toEnd) p.1 (P p.1 p.2.1) (hβ p.1 p.2.2)
      (exists_abs_iteratedDeriv_le (hβ p.1 p.2.2) (hβc p.1 p.2.2)) ha
        fun t ht => (hab' p.1 t (hβI _ _ ht)).1
  choose m hm using fun (p : κ × ℕ × ℕ) =>
    exists_abs_iteratedDeriv_le (hβ p.1 p.2.2) (hβc p.1 p.2.2)
  have hQt (p : κ × ℕ × ℕ) : (Q p).support ⊆ (W.endAt p.1).map.target := by
    rw [hQs]
    rintro _ ⟨q, hq, rfl⟩
    exact (W.endAt p.1).map.map_source (((W.toEnd p.1).toEnd.mem_source_map _).2
      (ha.trans_le (hab' p.1 q.1 (hβI _ _ hq)).1))
  -- the space
  set L : Set M := {x | W.time x ≤ b} ∩ {x | a ≤ W.time x}
  have hL : IsCompact L := (W.isEndSystem.isCompact_le _).inter_right
    (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous)
  have hQL (p : κ × ℕ × ℕ) : (Q p).support ⊆ L := by
    rw [hQs]
    rintro _ ⟨⟨t, y⟩, ht, rfl⟩
    have h1 := hab' p.1 t (hβI _ _ ht)
    have h2 : W.time ((W.endAt p.1).map (t, y)) = ε p.1 * t := W.isEndSystem.apply_map p.1 (t, y)
      (((W.toEnd p.1).toEnd.mem_source_map _).2 (ha.trans_le h1.1))
    exact ⟨h2.trans_le h1.2, h1.1.trans_eq h2.symm⟩
  obtain ⟨ν, hν⟩ := exists_surjective_nat (Option (κ × ℕ × ℕ))
  set B : ℕ → ℝ≥0 := fun n => (ν n).elim 0 fun p =>
    (m p 0).toNNReal * (P p.1 p.2.1).majorant.bound +
      ∑ d ∈ Finset.range (n + 1), C p.1 p.2.1 * (m p d).toNNReal
  obtain ⟨D', s, hs, hD'⟩ := exists_perturbationSpace (ι := Unit) (fun _ => hL)
    (Q := fun _ n => (ν n).elim 0 Q)
    (fun _ n => by
      rcases ν n with _ | p
      · exact empty_subset _
      · exact hQL p)
    (fun _ n f g hfg => by
      rcases ν n with _ | p
      · rfl
      · exact hQJ p f g (hfg.mono (hQL p))) B
  obtain ⟨D, hD⟩ : ∃ D, D = D' () := ⟨_, rfl⟩
  obtain ⟨hDL, hDc, hDn, hDm, hDw⟩ := hD ▸ hD' ()
  -- the weights
  set j : ℕ → ℕ := fun n => (ν n).elim 0 fun p => p.2.1
  have key (k : κ) (n : ℕ) : ∃ (φ : ℝ → ℝ) (c : ℝ≥0), ContDiff ℝ ∞ φ ∧
      tsupport φ ⊆ {t | ε k * t ∈ Icc a b} ∧ (∀ d, ∃ K, ∀ t, |iteratedDeriv d φ t| ≤ K) ∧
        (∀ t, ‖φ t‖₊ ≤ c) ∧ c * (P k (j n)).majorant.bound ≤ s n * B n ∧
          (∀ d ≤ n, ∀ t, C k (j n) * |iteratedDeriv d φ t| ≤ s n * B n) ∧
            (W.toEnd k).IsWeightedTerm (P k (j n)) φ {t | 0 < ε k * t} (D.term n).toFun := by
    have h0 (h : ∀ A, F.IsConnection A → ∀ t, 0 < ε k * t → ∀ y,
        (D.term n).toFun A ((W.toEnd k).toEnd.map (t, y)) = 0) : ∃ (φ : ℝ → ℝ) (c : ℝ≥0),
          ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ {t | ε k * t ∈ Icc a b} ∧
          (∀ d, ∃ K, ∀ t, |iteratedDeriv d φ t| ≤ K) ∧ (∀ t, ‖φ t‖₊ ≤ c) ∧
          c * (P k (j n)).majorant.bound ≤ s n * B n ∧
          (∀ d ≤ n, ∀ t, C k (j n) * |iteratedDeriv d φ t| ≤ s n * B n) ∧
            (W.toEnd k).IsWeightedTerm (P k (j n)) φ {t | 0 < ε k * t} (D.term n).toFun :=
      ⟨0, 0, contDiff_const, by simp [tsupport], fun d => ⟨0, by simp⟩, by simp, by simp,
        fun d _ t => by simpa using mul_nonneg (s n).2 (B n).2,
        fun A hA t ht y => (h A hA t ht y).trans (zero_smul _ _).symm⟩
    rcases hn : ν n with _ | p
    · refine h0 fun A hA t ht y => ?_
      rw [hDn, hn]
      exact smul_zero (s n : ℝ)
    by_cases hk : p.1 = k
    · obtain ⟨k', i, l⟩ := p
      obtain rfl : k' = k := hk
      set p : κ × ℕ × ℕ := ⟨k', i, l⟩ with hp
      have hj : j n = i := by simp only [j, hn, Option.elim_some, hp]
      have hBn : B n = (m p 0).toNNReal * (P k' i).majorant.bound +
          ∑ d ∈ Finset.range (n + 1), C k' i * (m p d).toNNReal := by
        simp only [B, hn, Option.elim_some, hp]
      have hφ (d : ℕ) (t : ℝ) : |iteratedDeriv d (fun t => s n * β k' l t) t| ≤ s n * m p d := by
        rw [iteratedDeriv_const_mul_field, abs_mul, NNReal.abs_eq]
        exact mul_le_mul_of_nonneg_left (hm p d t) (s n).2
      refine ⟨fun t => s n * β k' l t, s n * (m p 0).toNNReal, contDiff_const.mul (hβ k' l), ?_,
        fun d => ⟨_, hφ d⟩, fun t => ?_, ?_, fun d hd t => ?_, fun A hA t ht y => ?_⟩
      · exact (closure_mono (Function.support_mul_subset_right _ _)).trans fun t ht =>
          hab' k' t (hβI k' l ht)
      · rw [nnnorm_mul, NNReal.nnnorm_eq]
        refine mul_le_mul' le_rfl (NNReal.coe_le_coe.1 (le_trans ?_ (Real.le_coe_toNNReal _)))
        simpa using hm p 0 t
      · rw [hj, hBn, mul_assoc]
        exact mul_le_mul' le_rfl le_self_add
      · rw [hj, hBn]
        refine (mul_le_mul_of_nonneg_left (hφ d t) (C k' i).2).trans ?_
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left
          (Real.le_coe_toNNReal _) (C k' i).2) ?_) (s n).2
        exact_mod_cast (Finset.single_le_sum (f := fun d => C k' i * (m p d).toNNReal)
          (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hd))).trans le_add_self
      · rw [hDn, hn, hj]
        exact (congrArg ((s n : ℝ) • ·) (hQ p A hA t ht y)).trans (smul_smul _ _ _)
    · refine h0 fun A hA t ht y => ?_
      rw [hDn, hn]
      refine (congrArg ((s n : ℝ) • ·) ((Q p).eq_zero fun h => ?_)).trans (smul_zero (s n : ℝ))
      exact (W.isEndSystem.disjoint hk).notMem_of_mem_left (hQt p h)
        ((W.toEnd k).toEnd.map.map_source (((W.toEnd k).toEnd.mem_source_map _).2 ht))
  choose φ c h1 h2 h3 h4 h5 h6 h7 using key
  refine ⟨D, ⟨fun {x} hx => ?_, fun {x} hx => ?_, fun n => ?_, fun k => ⟨fun n => P k (j n), φ k,
    c k, NNReal.summable_of_le (h5 k) hs, h4 k, fun n => .inr (mem_range_self _), h7 k⟩, fun k =>
      ⟨a' k, b' k, ?_, fun t ht => ?_, β k, hβ0 k, ?_⟩⟩, fun x hx => ?_, hDc, fun k =>
        ⟨j, φ k, h1 k, h2 k, fun d => ?_, h7 k⟩⟩
  · exact hR.trans_le (hDL ▸ hx : x ∈ L).2
  · exact (hDL ▸ hx : x ∈ L).1.trans hb
  · obtain ⟨t, ht⟩ := hDm n
    refine fun f h x hfh => (ht f x).trans (((congrArg (_ * ·) ?_)).trans (ht h x).symm)
    rcases ν n with _ | p
    · rfl
    · exact hQl p f h x hfh
  · simp only [a', b']
    linarith
  · exact hR.trans_le (hab' k t (Ioo_subset_Icc_self ht)).1
  · rintro _ ⟨i, rfl⟩ l
    obtain ⟨n, hn⟩ := hν (some ⟨k, i, l⟩)
    obtain ⟨w, hw⟩ := hDw n
    refine ⟨w, ?_⟩
    rw [hw, hn]
    exact ⟨hQ ⟨k, i, l⟩, fun A x hx => (Q ⟨k, i, l⟩).eq_zero fun h => hx (hQt _ h)⟩
  · exact ⟨(hDL ▸ hx : x ∈ L).2, (hDL ▸ hx : x ∈ L).1⟩
  · choose K hK using fun n => h3 k n d
    refine ⟨(∑' n, s n * B n : ℝ≥0) + ∑ n ∈ Finset.range d, C k (j n) * |K n|, fun n t => ?_⟩
    rcases le_or_gt d n with hn | hn
    · refine (h6 k n d hn t).trans (le_add_of_le_of_nonneg ?_
        (Finset.sum_nonneg fun i _ => by positivity))
      exact_mod_cast hs.le_tsum n fun _ _ => zero_le
    · refine le_add_of_nonneg_of_le (NNReal.coe_nonneg _) (le_trans ?_ (Finset.single_le_sum
        (f := fun n => C k (j n) * |K n|) (fun i _ => by positivity) (Finset.mem_range.2 hn)))
      exact mul_le_mul_of_nonneg_left ((hK n t).trans (le_abs_self _)) (NNReal.coe_nonneg _)

end FurtherProofs.Orbifold
