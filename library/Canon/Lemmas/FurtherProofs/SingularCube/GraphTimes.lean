/-
Times between the graphs of two functions on a manifold.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Times between two graphs

The part between the graphs of two functions on a manifold is carried to the part between two times
by a change of the time, which may be a given translation over a closed set.

## Main result

* `FurtherProofs.SingularCube.exists_time_of_graphs`
-/

open Set Filter Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

open RibbonGraphB (exists_smooth_increasing_glue)

/-- An increasing function which is the identity near zero and lies between `-1` and `1`. -/
private theorem exists_clamp : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, 0 < deriv σ t) ∧
    (∀ t, |t| ≤ 1 / 2 → σ t = t) ∧ ∀ t, |σ t| < 1 := by
  have h1 (t : ℝ) : HasDerivAt (fun t => Real.exp t / 8 - 1) (Real.exp t / 8) t :=
    ((Real.hasDerivAt_exp t).div_const 8).sub_const 1
  have h2 (t : ℝ) : HasDerivAt (fun t => 1 - Real.exp (-t) / 8) (Real.exp (-t) / 8) t := by
    have h2 := (((hasDerivAt_neg t).exp).div_const 8).const_sub 1
    exact h2.congr_deriv (by ring)
  have h3 (t : ℝ) : 0 < deriv id t := by rw [deriv_id]; exact one_pos
  obtain ⟨f, hf, hf', h4, h5⟩ := exists_smooth_increasing_glue
    (f := fun t => Real.exp t / 8 - 1) (g := id) (by fun_prop) contDiff_id
    (fun t => by rw [(h1 t).deriv]; positivity) h3 (show (-1 : ℝ) < -1 / 2 by norm_num) (by
      have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
      show Real.exp (-1) / 8 - 1 < -1 / 2
      linarith)
  obtain ⟨σ, hσ, hσ', h6, h7⟩ := exists_smooth_increasing_glue
    (g := fun t => 1 - Real.exp (-t) / 8) hf (by fun_prop) hf'
    (fun t => by rw [(h2 t).deriv]; positivity) (show (1 / 2 : ℝ) < 1 by norm_num) (by
      have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
      rw [h5 _ (by norm_num)]
      show (1 / 2 : ℝ) < 1 - Real.exp (-1) / 8
      linarith)
  have hm := strictMono_of_deriv_pos hσ'
  refine ⟨σ, hσ, hσ', fun t ht => ?_, fun t => abs_lt.2 ⟨?_, ?_⟩⟩
  · rw [h6 t (abs_le.1 ht).2, h5 t (by linarith [(abs_le.1 ht).1]), id]
  · refine lt_of_lt_of_le ?_ (hm.monotone (min_le_left t (-1)))
    rw [h6 _ ((min_le_right _ _).trans (by norm_num)), h4 _ (min_le_right _ _)]
    linarith [Real.exp_pos (min t (-1))]
  · refine lt_of_le_of_lt (hm.monotone (le_max_left t 1)) ?_
    rw [h7 _ (le_max_right _ _)]
    linarith [Real.exp_pos (-max t 1)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y] [NormalSpace Y] [SigmaCompactSpace Y]

/-- **The times between two graphs.**  Near the times `s` and `s'` they run from the graphs, and
over the closed set `B` they are `e + t` for `t` between zero and one. -/
theorem exists_time_of_graphs {h h' : C^∞⟮I, Y; 𝓘(ℝ), ℝ⟯} (hh : ∀ y, h y + 2 ≤ h' y) {s s' : ℝ}
    (hs : s + 1 / 2 < 0) (hs' : 1 < s' - 1 / 2) {B N : Set Y} (hB : IsClosed B) (hN : IsOpen N)
    (hBN : B ⊆ N) {c c' e : ℝ} (hc : ∀ y ∈ N, h y = c) (hc' : ∀ y ∈ N, h' y = c')
    (he : c + 1 / 2 < e) (he' : e + 1 < c' - 1 / 2) :
    ∃ u : ℝ × Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ u ∧
      (∀ p : ℝ × Y, 0 < deriv (fun t => u (t, p.2)) p.1) ∧
      (∀ p, |p.1 - s| ≤ 1 / 2 → u p = h p.2 + (p.1 - s)) ∧
      (∀ p, |p.1 - s'| ≤ 1 / 2 → u p = h' p.2 + (p.1 - s')) ∧
      (∀ p, h p.2 - 1 < u p ∧ u p < h' p.2 + 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, u (t, y) = e + t) ∧
      ∀ y ∉ N, ∀ y' ∉ N, h y = h y' → h' y = h' y' → ∀ t, u (t, y) = u (t, y') := by
  obtain ⟨σ, hσ, hσ', h0, h1⟩ := exists_clamp
  have hσd (r c t : ℝ) : HasDerivAt (fun t => c + σ (t - r)) (deriv σ (t - r)) t := by
    have h2 := ((hσ.differentiable (by simp) (t - r)).hasDerivAt.comp t
      ((hasDerivAt_id t).sub_const r)).const_add c
    simpa using h2
  have hσc (r c : ℝ) : ContDiff ℝ ∞ fun t => c + σ (t - r) := by fun_prop
  have hσp (r c t : ℝ) : 0 < deriv (fun t => c + σ (t - r)) t := (hσd r c t).deriv ▸ hσ' _
  have hσ2 (r : ℝ) : σ (r + 1 / 2 - r) = 1 / 2 := by
    rw [add_sub_cancel_left]
    exact h0 _ (by norm_num [abs_of_pos])
  have hσ3 (r : ℝ) : σ (r - 1 / 2 - r) = -(1 / 2) := by
    rw [sub_sub_cancel_left]
    exact h0 _ (by norm_num [abs_of_pos])
  -- off the set `B`
  obtain ⟨f, hf, hf', h2, h3⟩ := exists_smooth_increasing_glue (hσc s 0) (hσc s' 2) (hσp s 0)
    (hσp s' 2) (show s + 1 / 2 < s' - 1 / 2 by linarith) (by
      rw [hσ2, hσ3]
      norm_num)
  -- over the set `B`
  have he1 (t : ℝ) : 0 < deriv (fun t => e + t) t := by simp
  obtain ⟨g₁, hg₁, hg₁', h4, h5⟩ := exists_smooth_increasing_glue (hσc s c)
    (g := fun t => e + t) (by fun_prop) (hσp s c) he1 hs (by
      rw [hσ2]
      linarith)
  obtain ⟨g, hg, hg', h6, h7⟩ := exists_smooth_increasing_glue hg₁ (hσc s' c') hg₁' (hσp s' c')
    hs' (by
      rw [hσ3, h5 _ zero_le_one]
      linarith)
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) I
    hN.isClosed_compl hB (disjoint_compl_left_iff_subset.2 hBN)
  let χ (t : ℝ) : ℝ := Real.smoothTransition ((t - (s + 1 / 2)) / (s' - s - 1))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχm : Monotone χ := fun t t' ht => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hχ' (t : ℝ) : 0 ≤ deriv χ t := hχm.deriv_nonneg
  have hχ0 {t : ℝ} (ht : t ≤ s + 1 / 2) : χ t = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχ1 {t : ℝ} (ht : s' - 1 / 2 ≤ t) : χ t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  let u (p : ℝ × Y) : ℝ := (1 - κ p.2) * (h p.2 + f p.1 + (h' p.2 - h p.2 - 2) * χ p.1) +
    κ p.2 * g p.1
  have hκN {y : Y} (hy : y ∉ N) : κ y = 0 := hκ0.self_of_nhdsSet _ hy
  have hu (p : ℝ × Y) : 0 < deriv (fun t => u (t, p.2)) p.1 := by
    have h8 := ((((hf.differentiable (by simp) p.1).hasDerivAt.const_add (h p.2)).add
      ((hχ.differentiable (by simp) p.1).hasDerivAt.const_mul (h' p.2 - h p.2 - 2))).const_mul
        (1 - κ p.2)).add ((hg.differentiable (by simp) p.1).hasDerivAt.const_mul (κ p.2))
    have h9 : 0 < deriv f p.1 + (h' p.2 - h p.2 - 2) * deriv χ p.1 :=
      add_pos_of_pos_of_nonneg (hf' _) (mul_nonneg (by linarith [hh p.2]) (hχ' _))
    refine h8.deriv ▸ ?_
    rcases (hκ p.2).1.eq_or_lt with h10 | h10
    · rw [← h10]
      simpa using h9
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hκ p.2).2) h9.le)
        (mul_pos h10 (hg' _))
  have hm (y : Y) : StrictMono fun t => u (t, y) := strictMono_of_deriv_pos fun t => hu (t, y)
  -- near the graphs
  have h8 {p : ℝ × Y} (hp : p.1 ≤ s + 1 / 2) : u p = h p.2 + σ (p.1 - s) := by
    simp only [u, hχ0 hp, h2 _ hp, h6 _ (by linarith), h4 _ hp]
    by_cases hy : p.2 ∈ N
    · rw [hc _ hy]
      ring
    · rw [hκN hy]
      ring
  have h9 {p : ℝ × Y} (hp : s' - 1 / 2 ≤ p.1) : u p = h' p.2 + σ (p.1 - s') := by
    simp only [u, hχ1 hp, h3 _ hp, h7 _ hp]
    by_cases hy : p.2 ∈ N
    · rw [hc _ hy, hc' _ hy]
      ring
    · rw [hκN hy]
      ring
  refine ⟨u, ?_, hu, fun p hp => ?_, fun p hp => ?_, fun p => ⟨?_, ?_⟩, fun t ht y hy => ?_,
    fun y hy y' hy' h10 h11 t => ?_⟩
  · have hs {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) :
        ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × Y => k p.1 :=
      hk.contMDiff.comp contMDiff_fst
    have hs' (k : C^∞⟮I, Y; 𝓘(ℝ), ℝ⟯) :
        ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × Y => k p.2 :=
      k.contMDiff.comp contMDiff_snd
    exact ((contMDiff_const.sub (hs' κ)).mul (((hs' h).add (hs hf)).add
      ((((hs' h').sub (hs' h)).sub contMDiff_const).mul (hs hχ)))).add ((hs' κ).mul (hs hg))
  · rw [h8 (by linarith [(abs_le.1 hp).2]), h0 _ hp]
  · rw [h9 (by linarith [(abs_le.1 hp).1]), h0 _ hp]
  · have h10 := (abs_lt.1 (h1 (min p.1 s - s))).1
    refine lt_of_lt_of_le ?_ ((hm p.2).monotone (min_le_left p.1 s))
    rw [h8 ((min_le_right p.1 s).trans (by linarith))]
    linarith
  · have h10 := (abs_lt.1 (h1 (max p.1 s' - s'))).2
    refine lt_of_le_of_lt ((hm p.2).monotone (le_max_left p.1 s')) ?_
    rw [h9 ((sub_le_self _ (by norm_num)).trans (le_max_right p.1 s'))]
    linarith
  · simp only [u, hκ1.self_of_nhdsSet y hy, h6 t ht.2, h5 t ht.1]
    ring
  · simp only [u, hκN hy, hκN hy', h10, h11]

end FurtherProofs.SingularCube
