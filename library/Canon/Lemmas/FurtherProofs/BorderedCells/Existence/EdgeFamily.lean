/-
The edge covers of a disc in a family.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.EdgeCover

/-!
# Edge covers that depend continuously on the corners

For one or two sides the weights of an edge cover are explicit functions of the corners, so it can
be chosen in such a way that its value at a point inside the disc depends continuously on the point
and on the corners.

## Main definitions

* `FurtherProofs.BorderedCells.edgeMap`: the edge cover with given corners.

## Main results

* `FurtherProofs.BorderedCells.isEdgeCover_edgeMap`: it is one.
* `FurtherProofs.BorderedCells.tendsto_edgeMap`: its continuity.
-/

open Set Filter Metric
open scoped Real Topology

noncomputable section

namespace FurtherProofs.BorderedCells

open FloerTheory.BorderedNice FloerTheory.BorderedNice.EdgeCover

/-- The value on the circle, at the angle `s`, of the sum with one pole, at the angle `α`. -/
def poleValue (α s : ℝ) : ℝ :=
  -(Real.cos ((s - α) / 2) / Real.sin ((s - α) / 2))

/-- The weights of the edge cover with one or two sides. -/
def edgeWeight (m : ℕ) (θ : ℕ → ℝ) (j : Fin m) : ℝ :=
  if m = 1 then 1 else if (j : ℕ) = 0 then poleValue (θ 2) (θ 1) - poleValue (θ 2) (θ 3)
    else poleValue (θ 0) (θ 3) - poleValue (θ 0) (θ 1)

/-- The constant of the edge cover with one or two sides. -/
def edgeConst (m : ℕ) (θ : ℕ → ℝ) : ℝ :=
  -∑ j : Fin m, edgeWeight m θ j * poleValue (θ (2 * j)) (θ 1)

/-- **The edge cover** with one or two sides and the given corners. -/
def edgeMap (m : ℕ) (θ : ℕ → ℝ) (z : ℂ) : ℂ :=
  stripValue (poleSum (poleAt θ) (edgeWeight m θ) (edgeConst m θ) z)

variable {m : ℕ} {θ : ℕ → ℝ}

/-- The sine in the value is not zero between different corners. -/
theorem sin_corner_ne_zero (hlt : ∀ i < 2 * m, θ i < θ (i + 1)) (hlast : θ (2 * m) = θ 0 + 2 * π)
    {i j : ℕ} (hi : i < 2 * m) (hj : j < 2 * m) (hij : i ≠ j) :
    Real.sin ((θ i - θ j) / 2) ≠ 0 := by
  have hmono : ∀ {a b : ℕ}, a < b → b ≤ 2 * m → θ a < θ b := fun {a b} hab hb => by
    induction b, hab using Nat.le_induction with
    | base => exact hlt a (by omega)
    | succ b hab ih => exact (ih (by omega)).trans (hlt b (by omega))
  have hin : ∀ {a : ℕ}, a < 2 * m → θ 0 ≤ θ a ∧ θ a < θ 0 + 2 * π := fun {a} ha =>
    ⟨by rcases Nat.eq_zero_or_pos a with rfl | h; exacts [le_rfl, (hmono h ha.le).le],
      hlast ▸ hmono ha le_rfl⟩
  intro h0
  have h1 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hin hi, hin hj])
    (by linarith [hin hi, hin hj])).1 h0
  rcases lt_or_gt_of_ne hij with h | h
  · linarith [hmono h hj.le]
  · linarith [hmono h hi.le]

/-- The weights and the constant make a sum with the given corners. -/
theorem isWeights_edge (hm : m = 1 ∨ m = 2) (hlt : ∀ i < 2 * m, θ i < θ (i + 1))
    (hlast : θ (2 * m) = θ 0 + 2 * π) : IsWeights m θ (edgeWeight m θ) (edgeConst m θ) := by
  have hsum : ∀ i < m, poleSum (fun j : Fin m => circlePoint (θ (2 * j))) (edgeWeight m θ)
      (edgeConst m θ) (circlePoint (θ (2 * i + 1))) =
        ((∑ j : Fin m, edgeWeight m θ j *
          (poleValue (θ (2 * j)) (θ (2 * i + 1)) - poleValue (θ (2 * j)) (θ 1)) : ℝ) : ℂ) :=
    fun i hi => by
      rw [poleSum_circlePoint fun j => sin_corner_ne_zero hlt hlast (by omega) (by omega)
        (by omega)]
      simp only [angleFun, edgeConst, mul_sub, Finset.sum_sub_distrib, poleValue]
      rw [neg_add_eq_sub]
  rcases hm with rfl | rfl
  · refine ⟨one_pos, fun i => by simp [edgeWeight], hlt, hlast, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [hsum 0 hi]
    simp
  · have h0 := hlt 0 (by omega)
    have h1 := hlt 1 (by omega)
    have h2 := hlt 2 (by omega)
    have h3 := hlt 3 (by omega)
    rw [show 3 + 1 = 2 * 2 from rfl, hlast] at h3
    simp only [zero_add, show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl] at h0 h1 h2
    have hA : poleValue (θ 0) (θ 1) < poleValue (θ 0) (θ 3) :=
      neg_lt_neg (cot_lt_cot (by linarith) (by linarith) (by linarith))
    have hper : poleValue (θ 2) (θ 1 + 2 * π) = poleValue (θ 2) (θ 1) := by
      simp only [poleValue]
      rw [show (θ 1 + 2 * π - θ 2) / 2 = (θ 1 - θ 2) / 2 + π by ring, Real.cos_add_pi,
        Real.sin_add_pi, neg_div_neg_eq]
    have hB : poleValue (θ 2) (θ 3) < poleValue (θ 2) (θ 1) := by
      rw [← hper]
      exact neg_lt_neg (cot_lt_cot (by linarith) (by linarith) (by linarith))
    refine ⟨two_pos, Fin.forall_fin_two.2 ⟨?_, ?_⟩, hlt, hlast, fun i hi => ?_⟩
    · simpa [edgeWeight] using hB
    · simpa [edgeWeight] using hA
    · rw [hsum i hi]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp
      · refine Complex.ofReal_eq_zero.2 ?_
        simp [edgeWeight, Fin.sum_univ_two]
        ring

/-- **It is an edge cover.** -/
theorem isEdgeCover_edgeMap (hm : m = 1 ∨ m = 2) (hlt : ∀ i < 2 * m, θ i < θ (i + 1))
    (hlast : θ (2 * m) = θ 0 + 2 * π) : IsEdgeCover m θ (edgeMap m θ) :=
  (isWeights_edge hm hlt hlast).isEdgeCover

/-- **Its value depends continuously on the corners and the point.** -/
theorem tendsto_edgeMap (hm : m = 1 ∨ m = 2) (hlt : ∀ i < 2 * m, θ i < θ (i + 1))
    (hlast : θ (2 * m) = θ 0 + 2 * π) {ι : Type*} {l : Filter ι} {Θ : ι → ℕ → ℝ} {ζ : ι → ℂ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hΘ : ∀ i < 2 * m, Tendsto (fun n => Θ n i) l (𝓝 (θ i)))
    (hζ : Tendsto ζ l (𝓝 z)) :
    Tendsto (fun n => edgeMap m (Θ n) (ζ n)) l (𝓝 (edgeMap m θ z)) := by
  have hpole : ∀ i < 2 * m, ∀ j < 2 * m, i ≠ j →
      Tendsto (fun n => poleValue (Θ n i) (Θ n j)) l (𝓝 (poleValue (θ i) (θ j))) :=
    fun i hi j hj hij =>
      have h := ((hΘ j hj).sub (hΘ i hi)).div_const 2
      (((Real.continuous_cos.tendsto _).comp h).div ((Real.continuous_sin.tendsto _).comp h)
        (sin_corner_ne_zero hlt hlast hj hi hij.symm)).neg
  have hw : ∀ j : Fin m, Tendsto (fun n => edgeWeight m (Θ n) j) l (𝓝 (edgeWeight m θ j)) := by
    intro j
    rcases hm with rfl | rfl
    · simpa [edgeWeight] using tendsto_const_nhds
    · unfold edgeWeight
      simp only [show ¬(2 = 1) by omega, if_false]
      split_ifs
      · exact (hpole 2 (by omega) 1 (by omega) (by omega)).sub
          (hpole 2 (by omega) 3 (by omega) (by omega))
      · exact (hpole 0 (by omega) 3 (by omega) (by omega)).sub
          (hpole 0 (by omega) 1 (by omega) (by omega))
  have hr : Tendsto (fun n => edgeConst m (Θ n)) l (𝓝 (edgeConst m θ)) :=
    (tendsto_finsetSum _ fun j _ => (hw j).mul
      (hpole (2 * j) (by omega) 1 (by omega) (by omega))).neg
  have hslit : poleSum (poleAt θ) (edgeWeight m θ) (edgeConst m θ) z ∈ Complex.slitPlane := by
    have h := (isEdgeCover_edgeMap hm hlt hlast).re_mem z hz
    rw [edgeMap, (stripValue_re_im _).1] at h
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rw [h0, div_self Real.pi_ne_zero] at h
      exact lt_irrefl _ h.2
    · rw [h0, Complex.arg_zero, zero_div] at h
      exact lt_irrefl _ h.1
  refine (((continuousAt_clog hslit).tendsto.comp ?_).div_const _ : Tendsto _ l _)
  refine ((Complex.continuous_ofReal.tendsto _).comp hr).add (tendsto_finsetSum _ fun j _ =>
    ((Complex.continuous_ofReal.tendsto _).comp (hw j)).mul ?_)
  have hp : Tendsto (fun n => poleAt (Θ n) j) l (𝓝 (poleAt θ j)) := by
    have hc : Continuous circlePoint := by
      unfold circlePoint
      fun_prop
    exact (hc.tendsto _).comp (hΘ (2 * j) (by omega))
  refine ((tendsto_const_nhds.mul (hp.add hζ)).div (hp.sub hζ) (sub_ne_zero.2 fun h => ?_) :
    Tendsto _ l _)
  rw [mem_ball_zero_iff, ← h, norm_circlePoint] at hz
  exact lt_irrefl _ hz

end FurtherProofs.BorderedCells
