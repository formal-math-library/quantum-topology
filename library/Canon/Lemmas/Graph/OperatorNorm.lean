import Canon.Lemmas.Graph.SmallNorm.Rigid
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The norm of a graph is the norm of an operator

The norm `PointedGraph.graphNorm` of a graph is computed on real vectors with finite support.  It
is finite exactly when the adjacency matrix is the matrix of a bounded operator on the square
summable complex functions on the vertices, and then it is the norm of this operator.

## Main results

* `PointedGraph.graphNorm_eq_enorm`: the comparison.
-/

open scoped ENNReal

namespace PointedGraph

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- The bound for real vectors holds for complex ones. -/
theorem sum_norm_sq_le (G : PointedGraph V) {c : ℝ} (h : SmallNormGraph.NormLE G.adj c)
    (s t : Finset V) (x : V → ℂ) :
    ∑ w ∈ t, ‖∑ v ∈ s, (G.adj w v : ℂ) * x v‖ ^ 2 ≤ c ^ 2 * ∑ v ∈ s, ‖x v‖ ^ 2 := by
  have e (w : V) : ‖∑ v ∈ s, (G.adj w v : ℂ) * x v‖ ^ 2 =
      (∑ v ∈ s, (G.adj w v : ℝ) * (x v).re) ^ 2 + (∑ v ∈ s, (G.adj w v : ℝ) * (x v).im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have e' (v : V) : ‖x v‖ ^ 2 = (x v).re ^ 2 + (x v).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [e, e', Finset.sum_add_distrib, mul_add]
  exact add_le_add (h s t _) (h s t _)

/-- The combination of the columns of a bounded matrix obeys the bound. -/
theorem norm_le_of_forall_apply (G : PointedGraph V) {c : ℝ} (hc : 0 ≤ c)
    (h : SmallNormGraph.NormLE G.adj c) (s : Finset V) (x : V → ℂ) {y : lp (fun _ : V => ℂ) 2}
    (hy : ∀ w, y w = ∑ v ∈ s, (G.adj w v : ℂ) * x v) :
    ‖y‖ ≤ c * ‖∑ v ∈ s, lp.single 2 v (x v)‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun t => ?_
  have h1 := lp.norm_sum_single (E := fun _ : V => ℂ) (p := 2) (by norm_num) x s
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h1 ⊢
  rw [mul_pow, h1]
  simpa only [hy] using G.sum_norm_sq_le h s t x

/-- **The norm of a graph is the norm of its adjacency matrix as an operator.**  If the adjacency
matrix of the graph `G` is the matrix of a bounded operator on the square summable complex
functions on the vertices, then `G.graphNorm` is the norm of this operator.  There is such an
operator whenever `G.graphNorm` is finite. -/
theorem graphNorm_eq_enorm (G : PointedGraph V) :
    (∀ A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2,
      (∀ v w, A (lp.single 2 v 1) w = G.adj w v) → G.graphNorm = ‖A‖ₑ) ∧
    (G.graphNorm ≠ ∞ → ∃ A : lp (fun _ : V => ℂ) 2 →L[ℂ] lp (fun _ : V => ℂ) 2,
      ∀ v w, A (lp.single 2 v 1) w = G.adj w v) := by
  refine ⟨fun A hA => ?_, fun htop => ?_⟩
  · have hs (s : Finset V) (x : V → ℂ) (w : V) : A (∑ v ∈ s, lp.single 2 v (x v)) w =
        ∑ v ∈ s, (G.adj w v : ℂ) * x v := by
      rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show lp.single 2 v (x v) = x v • lp.single (E := fun _ : V => ℂ) 2 v 1 by
        rw [← lp.single_smul, smul_eq_mul, mul_one], map_smul, lp.coeFn_smul, Pi.smul_apply, hA,
        smul_eq_mul, mul_comm]
    have hle : G.graphNorm ≤ ENNReal.ofReal ‖A‖ := by
      rw [SmallNormGraph.graphNorm_le_iff G (norm_nonneg A)]
      intro s t x
      have h1 := lp.norm_sum_single (E := fun _ : V => ℂ) (p := 2) (by norm_num)
        (fun v => (x v : ℂ)) s
      have h2 := lp.sum_rpow_le_norm_rpow (by norm_num)
        (A (∑ v ∈ s, lp.single 2 v (x v : ℂ))) t
      have h3 := A.le_opNorm (∑ v ∈ s, lp.single 2 v (x v : ℂ))
      simp only [hs, ENNReal.toReal_ofNat, Real.rpow_ofNat, Complex.norm_real,
        Real.norm_eq_abs, sq_abs] at h1 h2
      have h4 (w : V) : ‖∑ v ∈ s, (G.adj w v : ℂ) * (x v : ℂ)‖ ^ 2 =
          (∑ v ∈ s, (G.adj w v : ℝ) * x v) ^ 2 := by
        rw [show ∑ v ∈ s, (G.adj w v : ℂ) * (x v : ℂ) = (∑ v ∈ s, (G.adj w v : ℝ) * x v : ℝ) by
          push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [h4] at h2
      rw [← h1, ← mul_pow]
      exact h2.trans (by gcongr)
    have htop : G.graphNorm ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hb := (SmallNormGraph.graphNorm_le_iff G ENNReal.toReal_nonneg).1
      (ENNReal.ofReal_toReal htop).ge
    refine le_antisymm (hle.trans_eq (ofReal_norm _)) ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop]
    refine ENNReal.ofReal_le_ofReal (A.opNorm_le_bound ENNReal.toReal_nonneg fun f => ?_)
    have hf := lp.hasSum_single (by norm_num) f
    refine le_of_tendsto_of_tendsto' ((A.continuous.tendsto f).comp hf).norm
      (hf.norm.const_mul _) fun s => ?_
    exact G.norm_le_of_forall_apply ENNReal.toReal_nonneg hb s f (hs s f)
  · have hb := (SmallNormGraph.graphNorm_le_iff G ENNReal.toReal_nonneg).1
      (ENNReal.ofReal_toReal htop).ge
    have hcol (v : V) : Memℓp (fun w => (G.adj w v : ℂ)) 2 := memℓp_gen' (C := _) fun t => by
      simpa using G.sum_norm_sq_le hb {v} t 1
    refine ⟨LinearMap.extendOfNorm
      (Finsupp.linearCombination ℂ fun v => (⟨_, hcol v⟩ : lp (fun _ : V => ℂ) 2))
      (Finsupp.linearCombination ℂ fun v => lp.single (E := fun _ : V => ℂ) 2 v 1), fun v w => ?_⟩
    have h := LinearMap.extendOfNorm_eq
      (f := Finsupp.linearCombination ℂ fun v => (⟨_, hcol v⟩ : lp (fun _ : V => ℂ) 2))
      (e := Finsupp.linearCombination ℂ fun v => lp.single (E := fun _ : V => ℂ) 2 v 1)
      (fun f => ?_) ⟨G.graphNorm.toReal, fun x => ?_⟩ (Finsupp.single v 1)
    · simp only [Finsupp.linearCombination_single, one_smul] at h
      rw [h]
    · refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) f)
        (Filter.Eventually.of_forall fun s => ⟨∑ v ∈ s, Finsupp.single v (f v), ?_⟩)
      simp only [map_sum, Finsupp.linearCombination_single, ← lp.single_smul, smul_eq_mul, mul_one]
    · have e : Finsupp.linearCombination ℂ (fun v => lp.single (E := fun _ : V => ℂ) 2 v 1) x =
          ∑ v ∈ x.support, lp.single 2 v (x v) := by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, ← lp.single_smul, smul_eq_mul,
          mul_one]
      rw [e]
      refine G.norm_le_of_forall_apply ENNReal.toReal_nonneg hb x.support x fun w => ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun v _ => mul_comm _ _

end PointedGraph
