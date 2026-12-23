/-
Changes of time which carry given times to given times.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changes of time

Two strictly increasing systems of as many times in `[0, 1]`, both from `0` to `1`, are carried
one to the other by a smooth change of time of the line with positive derivative which commutes
with the shift by one, so that it serves for closed curves as well as for arcs.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_timeChange`.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace FurtherTheory.ColouredRelUnique

/-- A smooth monotone step of height one in every period, which rises only between `A` and `B`. -/
theorem exists_periodicStep {A B : ℝ} (hA : 0 < A) (hAB : A < B) (hB : B < 1) :
    ∃ T : ℝ → ℝ, ContDiff ℝ ∞ T ∧ Monotone T ∧ (∀ s, T (s + 1) = T s + 1) ∧
      (∀ s ∈ Icc 0 A, T s = 0) ∧ ∀ s ∈ Icc B 1, T s = 1 := by
  have hd : 0 < B - A := sub_pos.2 hAB
  let T : ℝ → ℝ := fun s => (⌊s⌋ : ℝ) + Real.smoothTransition ((Int.fract s - A) / (B - A))
  have hle : ∀ {r : ℝ}, r ≤ A → Real.smoothTransition ((r - A) / (B - A)) = 0 := fun h =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hd.le)
  have hge : ∀ {r : ℝ}, B ≤ r → Real.smoothTransition ((r - A) / (B - A)) = 1 := fun h =>
    Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))
  have hloc : ∀ (m : ℤ), ∀ s ∈ Ioo ((m : ℝ) - 1 + B) (m + 1 + A),
      T s = m + Real.smoothTransition ((s - m - A) / (B - A)) := by
    intro m s hs
    rcases lt_or_ge s m with h | h
    · have hf : ⌊s⌋ = m - 1 := Int.floor_eq_iff.2
        ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
      simp only [T, Int.fract, hf]
      rw [hge (by push_cast; linarith [hs.1]), hle (by linarith)]
      push_cast
      ring
    · rcases lt_or_ge s (m + 1) with h' | h'
      · have hf : ⌊s⌋ = m := Int.floor_eq_iff.2 ⟨h, h'⟩
        simp only [T, Int.fract, hf]
      · have hf : ⌊s⌋ = m + 1 := Int.floor_eq_iff.2
          ⟨by push_cast; linarith, by push_cast; linarith [hs.2]⟩
        simp only [T, Int.fract, hf]
        rw [hle (by push_cast; linarith [hs.2]), hge (by linarith)]
        push_cast
        ring
  refine ⟨T, contDiff_iff_contDiffAt.2 fun s => ?_, fun x y hxy => ?_, fun s => ?_,
    fun s hs => ?_, fun s hs => ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq
      (f := fun r => (⌊s⌋ : ℝ) + Real.smoothTransition ((r - ⌊s⌋ - A) / (B - A))) ?_ ?_
    · exact (contDiff_const.add (Real.smoothTransition.contDiff.comp
        (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const _))).contDiffAt
    · exact Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith [Int.floor_le s])
        (by linarith [Int.lt_floor_add_one s])) (hloc ⌊s⌋)
  · rcases eq_or_lt_of_le (Int.floor_le_floor hxy) with h | h
    · simp only [T, Int.fract, h]
      gcongr
      exact Real.smoothTransition.monotone (by gcongr)
    · have h1 : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast h
      simp only [T]
      linarith [Real.smoothTransition.le_one ((Int.fract x - A) / (B - A)),
        Real.smoothTransition.nonneg ((Int.fract y - A) / (B - A))]
  · simp only [T, Int.fract_add_one, Int.floor_add_one]
    push_cast
    ring
  · rw [hloc 0 s ⟨by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩]
    push_cast
    rw [sub_zero, hle hs.2, zero_add]
  · rw [hloc 0 s ⟨by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩]
    push_cast
    rw [sub_zero, hge hs.1, zero_add]

/-- **Given times are carried to given times by a change of time.** -/
theorem exists_timeChange {N : ℕ} {t t' : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (ht' : StrictMono t') (h0 : t 0 = 0) (h0' : t' 0 = 0) (h1 : t (Fin.last N) = 1)
    (h1' : t' (Fin.last N) = 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧ (∀ s, φ (s + 1) = φ s + 1) ∧
      ∀ k, φ (t k) = t' k := by
  have hgap : ∀ k : Fin N, t k.castSucc < t k.succ := fun k => ht Fin.castSucc_lt_succ
  have hgap' : ∀ k : Fin N, t' k.castSucc < t' k.succ := fun k => ht' Fin.castSucc_lt_succ
  have h01 : ∀ k, t k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨h0 ▸ ht.monotone (Fin.zero_le k), h1 ▸ ht.monotone (Fin.le_last k)⟩
  have hstep : ∀ k : Fin N, ∃ T : ℝ → ℝ, ContDiff ℝ ∞ T ∧ Monotone T ∧
      (∀ s, T (s + 1) = T s + 1) ∧ (∀ s ∈ Icc 0 (t k.castSucc), T s = 0) ∧
      ∀ s ∈ Icc (t k.succ) 1, T s = 1 := by
    intro k
    obtain ⟨T, a, b, c, d, e⟩ := exists_periodicStep
      (A := (2 * t k.castSucc + t k.succ) / 3) (B := (t k.castSucc + 2 * t k.succ) / 3)
      (by linarith [(h01 k.castSucc).1, hgap k]) (by linarith [hgap k])
      (by linarith [(h01 k.succ).2, hgap k])
    exact ⟨T, a, b, c, fun s hs => d s ⟨hs.1, by linarith [hs.2, hgap k]⟩,
      fun s hs => e s ⟨by linarith [hs.1, hgap k], hs.2⟩⟩
  choose T hTs hTm hT1 hTl hTr using hstep
  -- a small slope
  obtain ⟨ε, hε, hεk⟩ : ∃ ε > (0 : ℝ), ∀ k : Fin N, ε < t' k.succ - t' k.castSucc := by
    refine ⟨1 / 2 * ((Finset.univ.image fun k : Fin N => t' k.succ - t' k.castSucc) ∪ {1}).min'
      (by simp), ?_, fun k => ?_⟩
    · refine mul_pos (by norm_num) ((Finset.lt_min'_iff _ _).2 fun y hy => ?_)
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hy
      rcases hy with ⟨k, -, rfl⟩ | rfl
      · exact sub_pos.2 (hgap' k)
      · exact one_pos
    · have hle := Finset.min'_le
        ((Finset.univ.image fun k : Fin N => t' k.succ - t' k.castSucc) ∪ {1}) _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      linarith [hgap' k]
  let c : Fin N → ℝ := fun k => t' k.succ - t' k.castSucc - ε * (t k.succ - t k.castSucc)
  have hc : ∀ k, 0 < c k := fun k => by
    have := mul_le_mul_of_nonneg_left
      (show t k.succ - t k.castSucc ≤ 1 by linarith [(h01 k.succ).2, (h01 k.castSucc).1]) hε.le
    simp only [c]
    linarith [hεk k]
  let φ : ℝ → ℝ := fun s => ε * s + ∑ k, c k * T k s
  have hval : ∀ j, φ (t j) = t' j := by
    intro j
    induction j using Fin.induction with
    | zero =>
      simp only [φ, h0, mul_zero, zero_add, h0']
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hTl k 0 ⟨le_rfl, (h01 _).1⟩, mul_zero]
    | succ j ih =>
      have hdiff : ∑ k, c k * T k (t j.succ) = (∑ k, c k * T k (t j.castSucc)) + c j := by
        rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · rw [hTl j _ ⟨(h01 _).1, le_rfl⟩, hTr j _ ⟨le_rfl, (h01 _).2⟩]
          ring
        · intro k _ hk
          rcases lt_or_gt_of_ne hk with h | h
          · rw [hTr k _ ⟨ht.monotone (Fin.succ_le_succ_iff.2 h.le), (h01 _).2⟩,
              hTr k _ ⟨ht.monotone (Fin.succ_le_castSucc_iff.2 h), (h01 _).2⟩, sub_self]
          · rw [hTl k _ ⟨(h01 _).1, ht.monotone (Fin.succ_le_castSucc_iff.2 h)⟩,
              hTl k _ ⟨(h01 _).1, ht.monotone (Fin.castSucc_le_castSucc_iff.2 h.le)⟩, sub_self]
        · simp
      simp only [φ] at ih ⊢
      rw [hdiff]
      simp only [c]
      linarith
  have hsum : ε + ∑ k, c k = 1 := by
    have h := hval (Fin.last N)
    simp only [φ, h1, h1'] at h
    rw [Finset.sum_congr rfl fun k _ => by rw [hTr k 1 ⟨(h01 _).2, le_rfl⟩]] at h
    simpa using h
  refine ⟨φ, ?_, fun s => ?_, fun s => ?_, hval⟩
  · exact (contDiff_const.mul contDiff_id).add
      (ContDiff.sum fun k _ => contDiff_const.mul (hTs k))
  · have hd : HasDerivAt φ (ε * 1 + ∑ k, c k * deriv (T k) s) s :=
      ((hasDerivAt_id s).const_mul ε).add (HasDerivAt.fun_sum fun k _ =>
        (((hTs k).differentiable (by simp)) s).hasDerivAt.const_mul (c k))
    rw [hd.deriv, mul_one]
    have : 0 ≤ ∑ k, c k * deriv (T k) s :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hc k).le ((hTm k).deriv_nonneg)
    linarith
  · simp only [φ, hT1, mul_add, mul_one, Finset.sum_add_distrib]
    linarith [hsum]

end FurtherTheory.ColouredRelUnique

end
