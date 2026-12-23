/-
The curves of a leaf never go to the left, or never to the right.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.MovedCurves
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.FillingSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.TurnedLeaf

/-!
# The curves of a leaf

A pair of pants times the circle with two solid tori is glued to itself with a large twist, to an
L-space.  So its curves pass over their mirror images with one sign, and none of them turns round
the puncture.  As only bounded slopes are passed both ways, the curves are free of curls: in this
basis all of them go to the right, or all of them go to the left.

## Main results

* `GraphManifold.exists_hasCurves_leaf`: a basis in which the curves go in one direction.
-/

open Set Filter
open scoped OnePoint MatrixGroups

namespace FurtherProofs.GraphManifold

open Words

/-- In some basis the lines of a leaf go to the right, or all of them go to the left. -/
theorem exists_hasCurves_leaf {B C : Gluing} (h : (Code.node B .solid C .solid).IsReduced) :
    ∃ g W, (Code.node B .solid C .solid).HasCurves g W ∧ (∀ a ∈ W.lines, ¬ IsTurning a) ∧
      ((∀ a ∈ W.lines, ∀ n, a n ≠ 1) ∨ ∀ a ∈ W.lines, ∀ n, a n ≠ 3) := by
  obtain ⟨k, hk⟩ := exists_not_noLSpace_self (fun _ _ => Code.fillingSlopes_interval _) h
  let A : Gluing := ⟨!![-k, 1; 1 - k ^ 2, k], by rw [Matrix.det_fin_two_of]; ring⟩
  let g : SL(2, ℤ) := ⟨!![1, 0; k, 1], by simp⟩
  let G : Gluing := ⟨!![-1, 0; -k, 1], by simp⟩
  obtain ⟨W, hW⟩ := (Code.node B .solid C .solid).exists_hasCurves g
  have hL := hk k le_rfl A rfl
  rw [hW.noLSpace_iff hW (by simp [A, g, sq]), not_not, SignedCurves.eq_natAbs_cross_iff,
    W.lines_reflect] at hL
  obtain ⟨h0, ε, hε⟩ := hL
  have hturn : ∀ a ∈ W.lines, ¬ IsTurning a := by
    rintro _ ⟨c, τ, -, rfl⟩ ha
    refine SignedCurves.excess_reflect_ne_zero (c := c) (isTurning_line_iff.1 ?_) (h0 c c)
    rcases Int.units_eq_one_or τ with rfl | rfl
    · exact ha
    · exact backwards_backwards (line (W.word c)) ▸ ha.backwards
  -- the slopes that are passed both ways are bounded
  obtain ⟨b, hb⟩ := Gluing.exists_rat_smul_eq_zero (h.1 rfl)
  obtain ⟨c, hc⟩ := Gluing.exists_rat_smul_eq_zero (h.2.2.1 rfl)
  obtain ⟨N, hN⟩ := exists_fillingSlopes_subset hb hc (Code.fillingSlopes_interval _)
  have hslope : ∀ x ∈ mixedSlopes ray W.lines, ∃ y : ℝ, x = y ∧ |y| < N + |(k : ℝ)| := by
    rw [hW.mixedSlopes_eq (G := G) (by simp [G, g])]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hN hx
    have e : G.toGL • (y : OnePoint ℝ) = if (G.1 0 1 : ℝ) * y + G.1 1 1 = 0 then ∞ else
        (((G.1 0 0 * y + G.1 1 0) / (G.1 0 1 * y + G.1 1 1) : ℝ) : OnePoint ℝ) :=
      OnePoint.smul_some_eq_ite
    refine ⟨-y - k, e.trans (by simp [G, sub_eq_add_neg]), ?_⟩
    rw [← neg_add', abs_neg]
    exact (abs_add_le _ _).trans_lt (add_lt_add_left (abs_lt.2 hy) _)
  obtain ⟨u, hu, hS⟩ := W.exists_isLine
  have hu1 : u 1 ≠ 0 := fun h1 => by
    obtain ⟨y, hy, -⟩ := hslope _ (isGeometry.slope_mem_mixedSlopes hu hS)
    rw [slope, if_pos h1] at hy
    exact OnePoint.infty_ne_coe _ hy
  have hray : ∀ n : ℤ, N + |k| ≤ |n| → ∃ ε, IsOneWay ε W.lines {ray ![n, 1]} := fun n hn =>
    isGeometry.exists_isOneWay_ray (by simp [isCoprime_one_right]) fun hmem => by
      obtain ⟨y, hy, hy'⟩ := hslope _ hmem
      obtain rfl : (n : ℝ) = y := by simpa [slope] using hy
      exact hn.not_gt (by exact_mod_cast hy')
  refine ⟨g, W, hW, hturn, forall_ne_one_or hu1 (fun a ha => ⟨hturn a ha, hS a ha⟩)
    (hε.symm isGeometry) ?_⟩
  filter_upwards [eventually_ge_atTop (N + |k|)] with n hn
  exact ⟨hray n (hn.trans (le_abs_self n)), hray (-n) (hn.trans (abs_neg n ▸ le_abs_self n))⟩

end FurtherProofs.GraphManifold
