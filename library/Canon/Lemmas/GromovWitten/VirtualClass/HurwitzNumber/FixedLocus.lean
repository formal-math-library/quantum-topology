/-
The integrals over the fixed maps to the projective line as Hurwitz numbers.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.HurwitzNumber.Graphs
import Canon.Lemmas.GromovWitten.VirtualClass.HurwitzNumber.Vertices

/-!
# The fixed maps to the line

The integral over the fixed maps to the projective line with a numbered graph, against the inverse
of the Euler class of the virtual normal bundle, is the number of covers that belong to the graph.

## Main results

* `GromovWitten.integral_line_eq_hurwitzWeight`
-/

open Finset FurtherNotions GromovWitten.TorusKnotBrane GromovWitten.FixedMaps FurtherTheory
open scoped Nat

noncomputable section

namespace GromovWitten

variable {g d a b e : ℕ}

/-- A product over the edges at the vertices. -/
theorem prod_edgeDegrees (Γ : FixedGraph g d 0 a b e) (F : Bool → ℕ → ℂ) :
    ∏ v : Fin a ⊕ Fin b, ((edgeDegrees Γ.ends (fun i => Γ.degree i) v).map (F v.isRight)).prod =
      ∏ k, F false (Γ.degree k) * F true (Γ.degree k) := by
  have h {l : ℕ} (p : Fin e → Fin l) (G : Fin e → ℂ) :
      ∏ u, (((List.finRange e).filter fun k => p k = u).map G).prod = ∏ k, G k := by
    rw [← prod_fiberwise univ p]
    refine prod_congr rfl fun u _ => ?_
    rw [← List.prod_toFinset G ((List.nodup_finRange e).filter _)]
    exact prod_congr (by ext; simp) fun _ _ => rfl
  rw [Fintype.prod_sum_type, prod_mul_distrib]
  simp only [edgeDegrees_inl, edgeDegrees_inr, List.map_map, Sum.isRight_inl, Sum.isRight_inr]
  exact congrArg₂ _ (h _ _) (h _ _)

/-- **The integral over the fixed maps** to the line with a numbered graph, `j` of whose branch
points are at `0` and `k` at `∞`. -/
theorem integral_line_eq_hurwitzWeight (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) {t : ℂ}
    (ht : t ≠ 0) {j k : ℕ} (hj : ∑ u, branchNumber Γ (.inl u) = j)
    (hk : ∑ u, branchNumber Γ (.inr u) = k) :
    let W := fun v : Fin a ⊕ Fin b => if v.isRight then -t else t
    (-1) ^ k * t ^ (j + k) * FixedLocus.integral (fun i => Γ.genus (finSumFinEquiv.symm i))
        (fun i => ![W (finSumFinEquiv.symm i)])
        (fun j s => (finSumFinEquiv (bif s then .inr (Γ.ends j).2 else .inl (Γ.ends j).1), 0))
        (fun _ => ![2]) (fun j => Γ.degree j) (fun _ => []) = hurwitzWeight j Γ := by
  intro W
  have hW (v) : W v ≠ 0 := by
    dsimp only [W]
    split_ifs
    exacts [neg_ne_zero.2 ht, ht]
  let μ := edgeDegrees Γ.ends fun i => Γ.degree i
  let I (v : Fin a ⊕ Fin b) : ℂ := DeligneMumford.integral (Γ.genus v) _ (FixedLocus.vertexClass
    (Γ.genus v) ![W v] ((μ v).map fun k : ℕ => W v / (k : ℂ)) []).1
  let A (s : ℂ) (k : ℕ) : ℂ := (k : ℂ) ^ k / ((k ! : ℂ) * s ^ k)
  have he : 0 < e := Fin.pos_iff_nonempty.2 (by
    by_contra h
    have := not_nonempty_iff.1 h
    exact hd.ne' (Γ.degree_sum.symm.trans (by simp)))
  have hI (v) : W v ^ branchNumber Γ v * ((μ v).map (A (W v))).prod * I v =
      PowerSeries.coeff (branchNumber Γ v) (transitiveSeries (μ v)) := by
    have hpos : ∀ k ∈ μ v, 0 < k := List.forall_mem_map.2 fun i _ => Γ.degree_pos i
    have hne : μ v ≠ [] := edgeDegrees_ne_nil Γ.connected he _ v
    refine integral_vertexClass_map hpos hne (hW v) ?_
    have h1 := List.length_pos_of_ne_nil hne
    have h2 := List.length_le_sum_of_one_le (μ v) hpos
    have h3 : (μ v).sum + (μ v).length = _ := sum_edgeDegrees_add_length _ v
    rw [branchNumber, ← h3]
    omega
  have hz : FixedLocus.branches (fun i => ![W (finSumFinEquiv.symm i)])
      (fun j s =>
        (finSumFinEquiv (bif s then .inr (Γ.ends j).2 else .inl (Γ.ends j).1), (0 : Fin 1)))
      (fun j => Γ.degree j) (fun _ => []) = fun i => (μ (finSumFinEquiv.symm i)).map fun k : ℕ =>
        W (finSumFinEquiv.symm i) / (k : ℂ) := funext fun i =>
    (FixedLocus.branches_bipartite _ _ _ _ _ _).trans (by simp [μ, edgeDegrees, Function.comp_def])
  have hC : ∏ v, ((μ v).map (A (W v))).prod =
      ∏ k, coverClass t ![t] ![2] (Γ.degree k : ℕ) :=
    (prod_edgeDegrees Γ fun s => A (if s then -t else t)).trans
      (prod_congr rfl fun k _ => (coverClass_line ht (Γ.degree_pos k)).symm)
  have hr : (-1) ^ k * t ^ (j + k) = ∏ v, W v ^ branchNumber Γ v := by
    rw [Fintype.prod_sum_type]
    simp only [W, Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, if_true, if_false,
      prod_pow_eq_pow_sum, hj, hk]
    rw [neg_pow t, pow_add]
    ring
  rw [FixedLocus.integral_eq_prod_integral, hz, ← mul_div_assoc, hr, hurwitzWeight, if_pos hj]
  refine congrArg (· / _) ?_
  rw [← prod_congr rfl fun v _ => hI v, prod_mul_distrib, prod_mul_distrib, hC, mul_assoc]
  refine congrArg _ (congrArg₂ _ (prod_congr rfl fun k _ => ?_) ?_)
  · simp [W]
  · exact finSumFinEquiv.symm.prod_comp I

end GromovWitten
