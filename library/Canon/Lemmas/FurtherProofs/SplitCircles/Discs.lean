/-
The discs of the split circles: their closures, and their complement in the plane.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# The discs of the split circles

The closure of discs in a row consists of the closed discs, and the complement of this closure is
connected.

## Main results

* `FurtherProofs.SplitCircles.IsRow.mem_closure`: the closure of the discs.
* `FurtherProofs.SplitCircles.IsRow.isPreconnected_compl`: its complement is connected.
-/

open Set Metric

namespace FurtherProofs.SplitCircles

variable {K : Set ℝ} {c r R : ℝ} {x : ℝ × ℝ}

/-- Squares of distances in the complex plane, in coordinates. -/
theorem dist_sq (c : ℝ) (x : ℝ × ℝ) :
    dist (Complex.equivRealProdCLM.symm x) c ^ 2 = (x.1 - c) ^ 2 + x.2 ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- The discs are the points near their centres in the complex plane. -/
theorem discs_eq_preimage (hr : 0 ≤ r) :
    discs K r = Complex.equivRealProdCLM.symm ⁻¹' thickening r ((↑) '' K) := by
  ext x
  simp [discs, disc, mem_thickening_iff, ← sq_lt_sq₀ dist_nonneg hr, dist_sq]

/-- A disc is open. -/
theorem isOpen_disc (c r : ℝ) : IsOpen (disc c r) := isOpen_lt (by fun_prop) continuous_const

/-- The discs are open. -/
theorem isOpen_discs (K : Set ℝ) (r : ℝ) : IsOpen (discs K r) :=
  isOpen_biUnion fun c _ => isOpen_disc c r

/-- The closure of discs with a closed set of centres consists of the closed discs. -/
theorem mem_closure_discs (hr : 0 < r) (hK : IsClosed K) :
    x ∈ closure (discs K r) ↔ ∃ c ∈ K, (x.1 - c) ^ 2 + x.2 ^ 2 ≤ r ^ 2 := by
  rw [discs_eq_preimage hr.le]
  refine (congrArg (x ∈ ·)
    (Complex.equivRealProdCLM.symm.toHomeomorph.preimage_closure _).symm).to_iff.trans ?_
  rw [mem_preimage, closure_thickening hr,
    (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap K hK).cthickening_eq_biUnion_closedBall
      hr.le]
  simp [← sq_le_sq₀ dist_nonneg hr.le, dist_sq]

/-- The closure of a disc. -/
theorem mem_closure_disc (hr : 0 < r) :
    x ∈ closure (disc c r) ↔ (x.1 - c) ^ 2 + x.2 ^ 2 ≤ r ^ 2 := by
  simpa [discs] using mem_closure_discs (x := x) hr (isClosed_singleton (x := c))

/-- The centres of discs in a row are a closed set. -/
theorem IsRow.isClosed (hK : IsRow K r R) : IsClosed K :=
  isClosed_of_pairwise_le_dist (ε := 2 * R) (mul_pos zero_lt_two (hK.pos.trans_le hK.lt.le))
    fun _ hc _ hc' h => hK.le hc hc' h

/-- The points off the closures of discs in a row. -/
theorem IsRow.notMem_closure (hK : IsRow K r R) :
    x ∉ closure (discs K r) ↔ ∀ c ∈ K, r ^ 2 < (x.1 - c) ^ 2 + x.2 ^ 2 := by
  simp [mem_closure_discs hK.pos hK.isClosed]

/-- **The complement of the closures of discs in a row is connected.** -/
theorem IsRow.isPreconnected_compl (hK : IsRow K r R) : IsPreconnected (closure (discs K r))ᶜ := by
  have hr := hK.pos
  have hR := hK.lt
  -- a vertical line off the discs
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ∀ c ∈ K, r ^ 2 < (ξ - c) ^ 2 := by
    rcases K.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · simp
    refine ⟨c + R, fun c' hc' => ?_⟩
    rcases eq_or_ne c' c with rfl | h
    · nlinarith
    · have := hK.le hc' hc h
      rcases abs_cases (c' - c) with h | h <;> nlinarith
  refine isPreconnected_of_forall (ξ, 0) fun y hy => ?_
  obtain ⟨N, hN, hyN⟩ : ∃ N, r ^ 2 < N ^ 2 ∧ ∀ z ∈ uIcc y.2 N, y.2 ^ 2 ≤ z ^ 2 := by
    rcases le_total 0 y.2 with h | h
    · refine ⟨y.2 + (r + 1), by nlinarith, fun z hz => ?_⟩
      rw [uIcc_of_le (le_add_of_nonneg_right (add_nonneg hr.le zero_le_one))] at hz
      exact pow_le_pow_left₀ h hz.1 _
    · refine ⟨y.2 - (r + 1), by nlinarith, fun z hz => ?_⟩
      rw [uIcc_of_ge (sub_le_self _ (add_nonneg hr.le zero_le_one))] at hz
      nlinarith [hz.2]
  refine ⟨{y.1} ×ˢ uIcc y.2 N ∪ (univ ×ˢ {N} ∪ {ξ} ×ˢ univ), ?_, by simp, by simp, ?_⟩
  · rintro x (⟨hx, hz⟩ | ⟨-, hz⟩ | ⟨hx, -⟩) <;> refine hK.notMem_closure.2 fun c hc => ?_
    · rw [mem_singleton_iff.1 hx]
      exact (hK.notMem_closure.1 hy c hc).trans_le (add_le_add le_rfl (hyN _ hz))
    · rw [mem_singleton_iff.1 hz]
      exact lt_add_of_nonneg_of_lt (sq_nonneg (x.1 - c)) hN
    · rw [mem_singleton_iff.1 hx]
      exact lt_add_of_lt_of_nonneg (hξ c hc) (sq_nonneg x.2)
  · exact (isPreconnected_singleton.prod isPreconnected_uIcc).union (y.1, N) (by simp) (by simp)
      ((isPreconnected_univ.prod isPreconnected_singleton).union (ξ, N) (by simp) (by simp)
        (isPreconnected_singleton.prod isPreconnected_univ))

end FurtherProofs.SplitCircles
