/-
Limits of positive tuples of flags that are pairwise transversal are positive.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.IntervalMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.CornerCriterion
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.FlagTopology
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Limits of positive tuples

The flag of an upper unitriangular `v` is transversal to `E⁻` exactly when the minors of `v` on
its first rows and last columns do not vanish.  In frames that converge, the coordinates of
positive tuples converge to totally non-negative unitriangular matrices; when the limit flags are
pairwise transversal these minors of the limit steps do not vanish, so the steps are totally
positive and the limit tuple is positive.

## Main results

* `GarsideBaxter.HigherTeichmuller.exists_smul_pair_iff_trailing_minor_ne_zero`: transversality
  in the chart.
* `GarsideBaxter.HigherTeichmuller.isPositiveTuple_of_tendsto`: the limit is positive.
-/

open scoped MatrixGroups
open Matrix FockGoncharov Filter Topology
open GarsideBaxter.IsTotallyPositiveUpperTriangular (minor_nonneg)

namespace GarsideBaxter.HigherTeichmuller

variable {ι : Type*} {m : ℕ}

/-- A minor on the first columns in the reverse order is, up to a sign, that on the last ones. -/
private theorem leadingMinor_submatrix_rev_ne_zero_iff (v : Matrix (Fin m) (Fin m) ℝ) {n : ℕ}
    (hn : n ≤ m) : leadingMinor (v.submatrix id Fin.rev) n hn ≠ 0 ↔
      (v.submatrix (Fin.castLE hn) (Anosov.trailing hn)).det ≠ 0 := by
  have h : (v.submatrix id Fin.rev).submatrix (Fin.castLE hn) (Fin.castLE hn) =
      (v.submatrix (Fin.castLE hn) (Anosov.trailing hn)).submatrix id Fin.revPerm := by
    ext i j
    simp [Anosov.trailing]
  rw [leadingMinor, h, det_permute', mul_ne_zero_iff]
  simp

/-- **Transversality in the chart.**  The pair of `v E⁻` and `E⁻` can be carried to `(E⁺, E⁻)`
exactly when the minors of `v` on its first rows and last columns do not vanish. -/
theorem exists_smul_pair_iff_trailing_minor_ne_zero (v : GL (Fin m) ℝ) :
    (∃ g : GL (Fin m) ℝ, g • v • minusFlag m = plusFlag m ∧ g • minusFlag m = minusFlag m) ↔
      ∀ (n : ℕ) (hn : n ≤ m),
        ((v : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hn) (Anosov.trailing hn)).det
          ≠ 0 := by
  set w : GL (Fin m) ℝ := revFrame with hw
  have hwm : minusFlag m = w • plusFlag m := minusFlag_eq_smul_plusFlag
  have hvw : ((v * w : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) =
      (v : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.rev := by
    rw [Units.val_mul, mul_coe_revFrame]
  simp only [← leadingMinor_submatrix_rev_ne_zero_iff]
  rw [hwm, smul_smul]
  constructor
  · rintro ⟨g, hg, hgm⟩ n hn
    rw [← hwm] at hgm
    rw [smul_smul, smul_plusFlag_eq_self_iff] at hg
    have hlow := (smul_minusFlag_eq_self_iff g⁻¹).1 (inv_smul_eq_iff.2 hgm.symm)
    rw [← hvw, leadingMinor, show v * w = g⁻¹ * (g * (v * w)) from (inv_mul_cancel_left _ _).symm,
      Units.val_mul _ _, submatrix_castLE_mul_upper _ hg, det_mul,
      det_of_isLowerTriangular (((g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix
        (Fin.castLE hn) (Fin.castLE hn))
        fun i j hij => hlow (show Fin.castLE hn i < Fin.castLE hn j from hij),
      det_of_isUpperTriangular (M := ((g * (v * w) : GL (Fin m) ℝ) :
        Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hn) (Fin.castLE hn))
        fun i j hij => hg (show Fin.castLE hn j < Fin.castLE hn i from hij)]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ hi => g⁻¹.det_ne_zero ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ hi => (g * (v * w)).det_ne_zero ?_)
    · rw [det_of_isLowerTriangular _ fun a b hab => hlow hab]
      exact Finset.prod_eq_zero (Finset.mem_univ _) hi
    · rw [det_of_isUpperTriangular fun a b hab => hg hab]
      exact Finset.prod_eq_zero (Finset.mem_univ _) hi
  · intro h
    obtain ⟨L, U, hL, hL1, hU, -, hQ⟩ := exists_lower_mul_upper h
    have hLdet : L.det ≠ 0 := by simp [det_of_isLowerTriangular _ hL, hL1]
    set l : GL (Fin m) ℝ := GeneralLinearGroup.mkOfDetNeZero L hLdet
    refine ⟨l⁻¹, ?_, ?_⟩
    · rw [smul_smul, smul_plusFlag_eq_self_iff, Units.val_mul, hvw, hQ, ← Matrix.mul_assoc,
        show ((l⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) * L = 1 from l.inv_mul,
        Matrix.one_mul]
      exact hU
    · rw [← hwm, inv_smul_eq_iff, eq_comm, smul_minusFlag_eq_self_iff]
      exact fun i j hij => hL hij

/-- **Limits of positive tuples.**  A limit of positive tuples of flags whose members are
pairwise transversal is positive. -/
theorem isPositiveTuple_of_tendsto (U : Ultrafilter ι) {n : ℕ} {F : ι → Fin n → RealFlag m}
    {G : Fin n → RealFlag m} (hF : ∀ i, IsPositiveTuple (F i))
    (hlim : ∀ k, Tendsto (fun i => F i k) U (𝓝 (G k)))
    (htr : ∀ j k, j ≠ k → ∃ g : GL (Fin m) ℝ, g • G j = plusFlag m ∧ g • G k = minusFlag m) :
    IsPositiveTuple G := by
  classical
  choose g u hu hFk using hF
  obtain ⟨i₀⟩ := U.neBot.nonempty_of_mem univ_mem |>.to_subtype |>.map Subtype.val
  rcases n with _ | _ | n
  · exact ⟨1, u i₀, hu i₀, fun k => k.elim0⟩
  · induction hG : G 0 using QuotientGroup.induction_on with
    | H h => exact ⟨h⁻¹, u i₀, hu i₀, fun k => by
        rw [Fin.fin_one_eq_zero k, if_pos (by simp), hG, coe_eq_smul_plusFlag, inv_smul_smul]⟩
  obtain ⟨g₀, h0, h1⟩ := htr 0 1 (by simp)
  -- converging frames of the first two flags
  obtain ⟨N, hN, hN0, hNev⟩ := exists_normalisation h0 h1
  set a : ι → GL (Fin m) ℝ := fun i => N (F i 0, F i 1)
  have ha : Tendsto a U (𝓝 g₀) := hN0 ▸ hN.tendsto.comp ((hlim 0).prodMk_nhds (hlim 1))
  set t : ι → GL (Fin m) ℝ := fun i => a i * (g i)⁻¹
  have htd : ∀ᶠ i in U, (t i : Matrix (Fin m) (Fin m) ℝ).IsDiag := by
    filter_upwards [((hlim 0).prodMk_nhds (hlim 1)).eventually hNev] with i hi
    refine isDiag_of_smul_eq_self ?_ ?_
    · have := hFk i 0
      simp at this
      rw [mul_smul, inv_smul_eq_iff.2 this.symm]
      exact hi.1
    · have := hFk i 1
      simp at this
      rw [mul_smul, inv_smul_eq_iff.2 this.symm]
      exact hi.2
  -- the limits of the coordinates
  have hP : ∀ j, j + 1 < n + 2 → ∃ w : GL (Fin m) ℝ,
      (w : Matrix (Fin m) (Fin m) ℝ).BlockTriangular id ∧ (∀ i, w i i = 1) ∧
      (∀ hj : j + 1 < n + 2, g₀ • G ⟨j + 1, hj⟩ = w • minusFlag m) ∧
      Tendsto (fun i => t i * ((List.range j).map (u i)).prod * (t i)⁻¹) U (𝓝 w) := fun j hj => by
    have htk : IsTransverse (plusFlag m) (g₀ • G ⟨j + 1, hj⟩) :=
      h0 ▸ IsTransverse.smul (htr 0 ⟨j + 1, hj⟩ (by simp [Fin.ext_iff])) g₀
    obtain ⟨w, hwb, hw1, hwe⟩ := isTransverse_plusFlag_iff.1 htk
    obtain ⟨hv, hvev⟩ := tendsto_flagChart hwb hw1
      (show Tendsto (fun i => a i • F i ⟨j + 1, hj⟩) U (𝓝 (w • minusFlag m)) from
        hwe ▸ ha.smul (hlim ⟨j + 1, hj⟩))
    refine ⟨w, hwb, hw1, fun _ => hwe, hv.congr' ?_⟩
    filter_upwards [hvev, htd] with i hi hti
    obtain ⟨hPb, hP1⟩ := isUpperTriangular_prod (hu i) j
    refine (conj_eq_of_smul_eq hti hPb hP1 hi.1 hi.2.1 ?_).symm
    have := hFk i ⟨j + 1, hj⟩
    rw [if_neg (by simp)] at this
    simp only [Nat.add_sub_cancel] at this
    rw [← this, smul_smul, inv_mul_cancel_right]
    exact hi.2.2
  choose w hwb hw1 hwG hwlim using hP
  -- a diagonal sign that makes the torus elements of one sign
  obtain ⟨s, hs, hss⟩ : ∃ s : GL (Fin m) ℝ, (s : Matrix (Fin m) (Fin m) ℝ).IsDiag ∧
      ∀ᶠ i in U, ∀ a b, 0 < (s * t i) a a * (s * t i) b b := by
    set σ : Fin m → ℝ := fun a => if ∀ᶠ i in U, 0 < t i a a then 1 else -1
    have hσ : ∀ a, σ a * σ a = 1 := fun a => by simp only [σ]; split_ifs <;> norm_num
    refine ⟨⟨diagonal σ, diagonal σ, by simp [diagonal_mul_diagonal, hσ],
      by simp [diagonal_mul_diagonal, hσ]⟩, isDiag_diagonal _, ?_⟩
    have hpos : ∀ a, ∀ᶠ i in U, 0 < σ a * t i a a := fun a => by
      by_cases h : ∀ᶠ i in U, 0 < t i a a
      · filter_upwards [h] with i hi
        simp only [σ, if_pos h, one_mul]
        exact hi
      · filter_upwards [Ultrafilter.eventually_not.2 h, htd] with i hi hti
        simp only [σ, if_neg h, neg_one_mul, neg_pos]
        exact lt_of_le_of_ne (not_lt.1 hi) (apply_self_ne_zero_of_isDiag hti a)
    filter_upwards [eventually_all.2 hpos] with i hi a b
    simpa [diagonal_mul] using mul_pos (hi a) (hi b)
  -- the steps of the limit
  set u' : ℕ → GL (Fin m) ℝ := fun j =>
    if hj : j + 2 < n + 2 then s * ((w j (by omega))⁻¹ * w (j + 1) hj) * s⁻¹ else u i₀ j
  have hsteps : ∀ j, IsTotallyPositiveUnipotent (u' j) := fun j => by
    by_cases hj : j + 2 < n + 2
    swap
    · simp only [u', dif_neg hj]
      exact hu i₀ j
    simp only [u', dif_pos hj]
    set x : GL (Fin m) ℝ := s * ((w j (by omega))⁻¹ * w (j + 1) hj) * s⁻¹
    have hx : Tendsto (fun i => (s * t i) * u i j * (s * t i)⁻¹) U (𝓝 x) := by
      have h := ((tendsto_const_nhds (x := s)).mul ((hwlim j (by omega)).inv.mul
        (hwlim (j + 1) hj))).mul (tendsto_const_nhds (x := s⁻¹))
      refine h.congr fun i => ?_
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      group
    have hTP : ∀ᶠ i in U, IsTotallyPositiveUnipotent ((s * t i) * u i j * (s * t i)⁻¹) := by
      filter_upwards [hss, htd] with i hi hti
      exact isTotallyPositiveUnipotent_conj (by
        rw [Units.val_mul, ← hs.diagonal_diag, ← hti.diagonal_diag, diagonal_mul_diagonal]
        exact isDiag_diagonal _) hi (hu i j)
    have hxM := (Units.continuous_val.tendsto _).comp hx
    have hxe : ∀ p q, Tendsto (fun i => ((s * t i) * u i j * (s * t i)⁻¹) p q) U (𝓝 (x p q)) :=
      fun p q => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hxM p) q
    refine isTotallyPositiveUnipotent_of_corner (fun p q hpq => ?_) (fun p => ?_)
      (fun k r c hr hc => ?_) fun k hk => ?_
    · exact tendsto_nhds_unique (hxe p q) (tendsto_const_nhds.congr'
        (hTP.mono fun i hi => (hi.2.1 hpq).symm))
    · exact tendsto_nhds_unique (hxe p p) (tendsto_const_nhds.congr'
        (hTP.mono fun i hi => (hi.1 p).symm))
    · exact ge_of_tendsto ((((continuous_id.matrix_submatrix r c).matrix_det).tendsto _).comp hxM)
        (hTP.mono fun i hi => minor_nonneg hi.2 hr hc)
    · refine (exists_smul_pair_iff_trailing_minor_ne_zero x).1 ?_ k hk
      obtain ⟨h, hp, hq⟩ := htr ⟨j + 2, hj⟩ ⟨j + 1, by omega⟩ (by simp [Fin.ext_iff])
      have hsm := smul_minusFlag_of_isDiag hs
      have hsm' : s⁻¹ • minusFlag m = minusFlag m := inv_smul_eq_iff.2 hsm.symm
      refine ⟨h * g₀⁻¹ * w j (by omega) * s⁻¹, ?_, ?_⟩
      · rw [smul_smul, show h * g₀⁻¹ * w j _ * s⁻¹ * x = h * g₀⁻¹ * w (j + 1) hj * s⁻¹ by
            simp only [x]; group, mul_smul, hsm', mul_smul, mul_smul, ← hwG (j + 1) hj hj,
          inv_smul_smul]
        exact hp
      · rw [mul_smul, hsm', mul_smul, mul_smul, ← hwG j (by omega) (by omega), inv_smul_smul]
        exact hq
  refine ⟨s * g₀, u', hsteps, fun k => ?_⟩
  obtain ⟨k, hk⟩ := k
  rcases k with _ | k
  · rw [if_pos rfl, mul_smul]
    exact (congrArg (s • ·) h0).trans (smul_plusFlag_of_isDiag hs)
  rw [if_neg (by simp), mul_smul, hwG k hk hk]
  simp only [Nat.add_sub_cancel]
  have hwprod : ∀ j (hj : j + 1 < n + 2),
      ((List.range j).map u').prod = s * w j hj * s⁻¹ := by
    intro j
    induction j with
    | zero =>
      intro hj
      have : w 0 hj = 1 := tendsto_nhds_unique (hwlim 0 hj) (by simp)
      simp [this]
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ih (by omega)]
      simp only [u', dif_pos hj]
      group
  rw [hwprod k hk, smul_smul_minusFlag_of_isDiag hs]

end GarsideBaxter.HigherTeichmuller
