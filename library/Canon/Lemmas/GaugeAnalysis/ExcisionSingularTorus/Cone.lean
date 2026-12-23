/-
A periodic conformal factor with the cone angle pi at the lattice points of a plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.InstantonFloer.Webs.Bifold

/-!
# The factor of a cone angle `π`

In the coordinates `w = (x₂, x₃)` of four-space the factor is `1 / (4 |w|)` within an eighth of a
lattice point, `1` outside a quarter of all of them, and positive between.  Pulled back by `z ↦ z²`
it gives the flat metric near the lattice points.

## Main results

* `GaugeAnalysis.Excision.SingularTorus.coneFactor_add`: it is periodic.
* `GaugeAnalysis.Excision.SingularTorus.contDiffAt_coneFactor`: it is smooth off the lattice planes.
* `GaugeAnalysis.Excision.SingularTorus.coneFactor_near`: near a lattice plane it is `1 / (4 |w|)`.
-/

noncomputable section

namespace GaugeAnalysis.Excision.SingularTorus

open scoped ContDiff Topology
open Set Filter
open InstantonWeb (Coord)

/-- The squared distance of the last two coordinates from the nearest lattice point. -/
def latticeDistSq (p : Coord 4) : ℝ := (p 2 - round (p 2)) ^ 2 + (p 3 - round (p 3)) ^ 2

/-- One within an eighth of a lattice point, zero beyond a quarter. -/
def coneCutoff (q : ℝ) : ℝ := Real.smoothTransition ((1 / 16 - q) * (64 / 3))

/-- The factor as a function of the squared distance. -/
def coneProfile (q : ℝ) : ℝ := 1 + coneCutoff q * ((4 * Real.sqrt q)⁻¹ - 1)

/-- The conformal factor. -/
def coneFactor (p : Coord 4) : ℝ := coneProfile (latticeDistSq p)

/-- The last two coordinates are not both integers. -/
def IsOffPlanes (p : Coord 4) : Prop := ¬ ((∃ a : ℤ, p 2 = a) ∧ ∃ b : ℤ, p 3 = b)

/-- The distance is zero on the lattice planes only. -/
theorem latticeDistSq_pos {p : Coord 4} (hp : IsOffPlanes p) : 0 < latticeDistSq p := by
  by_contra h
  rw [latticeDistSq] at h
  have h2 := sq_nonneg (p 2 - round (p 2))
  have h3 := sq_nonneg (p 3 - round (p 3))
  have e2 : (p 2 - round (p 2)) ^ 2 = 0 := by linarith
  have e3 : (p 3 - round (p 3)) ^ 2 = 0 := by linarith
  exact hp ⟨⟨_, sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 e2)⟩,
    ⟨_, sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 e3)⟩⟩

/-- The cut-off lies between zero and one. -/
theorem coneCutoff_mem (q : ℝ) : 0 ≤ coneCutoff q ∧ coneCutoff q ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Beyond a quarter the factor is one. -/
theorem coneProfile_far {q : ℝ} (h : 1 / 16 ≤ q) : coneProfile q = 1 := by
  rw [coneProfile, coneCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul,
    add_zero]

/-- Within an eighth it is the factor of the cone. -/
theorem coneProfile_near {q : ℝ} (h : q ≤ 1 / 64) : coneProfile q = (4 * Real.sqrt q)⁻¹ := by
  rw [coneProfile, coneCutoff, Real.smoothTransition.one_of_one_le (by linarith), one_mul,
    add_sub_cancel]

/-- It is positive. -/
theorem coneProfile_pos {q : ℝ} (h : 0 < q) : 0 < coneProfile q := by
  obtain ⟨h0, h1⟩ := coneCutoff_mem q
  have hq : 0 < (4 * Real.sqrt q)⁻¹ := inv_pos.2 (by positivity)
  rcases eq_or_lt_of_le h1 with e | e
  · rw [coneProfile, e, one_mul, add_sub_cancel]
    exact hq
  · rw [coneProfile]
    nlinarith

/-- The factor is positive off the lattice planes. -/
theorem coneFactor_pos {p : Coord 4} (hp : IsOffPlanes p) : 0 < coneFactor p :=
  coneProfile_pos (latticeDistSq_pos hp)

/-- It is periodic in the lattice. -/
theorem coneFactor_add {p v : Coord 4} (hv : ∀ k, ∃ n : ℤ, v k = n) :
    coneFactor (p + v) = coneFactor p := by
  obtain ⟨a, ha⟩ := hv 2
  obtain ⟨b, hb⟩ := hv 3
  rw [coneFactor, coneFactor, latticeDistSq, latticeDistSq, PiLp.add_apply, PiLp.add_apply, ha,
    hb, round_add_intCast, round_add_intCast]
  push_cast
  congr 1
  ring

/-- Near the lattice planes through zero it is that of the cone. -/
theorem coneFactor_near {p : Coord 4} (h : p 2 ^ 2 + p 3 ^ 2 ≤ 1 / 64) :
    coneFactor p = (4 * Real.sqrt (p 2 ^ 2 + p 3 ^ 2))⁻¹ := by
  have hr : ∀ x : ℝ, x ^ 2 ≤ 1 / 64 → round x = 0 := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_le.1 (show |x| ≤ 1 / 8 from
      abs_le_of_sq_le_sq (by linarith) (by norm_num))
    rw [round_eq, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have e : latticeDistSq p = p 2 ^ 2 + p 3 ^ 2 := by
    rw [latticeDistSq, hr _ (by nlinarith [sq_nonneg (p 3)]),
      hr _ (by nlinarith [sq_nonneg (p 2)])]
    simp
  rw [coneFactor, e, coneProfile_near h]

/-- The nearest integer is locally constant away from the half integers. -/
theorem eventually_round_eq {x : ℝ} (h : |x - round x| < 1 / 2) :
    ∀ᶠ y in 𝓝 x, round y = round x := by
  have hc : ContinuousAt (fun y : ℝ => |y - round x|) x := by fun_prop
  filter_upwards [hc.eventually_lt continuousAt_const h] with y hy
  have h1 := round_le y (round x)
  have h2 := abs_sub_le (round y : ℝ) y (round x)
  rw [abs_sub_comm (round y : ℝ) y] at h2
  have h3 : |((round y - round x : ℤ) : ℝ)| < 1 := by push_cast; linarith
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at h3
  exact h3

/-- Near a half integer the distance from the integers stays above a quarter. -/
theorem eventually_far {x : ℝ} (h : ¬ |x - round x| < 1 / 2) :
    ∀ᶠ y : ℝ in 𝓝 x, (1 / 4 : ℝ) ≤ |y - round y| := by
  have hc : ContinuousAt (fun y : ℝ => |x - y|) x := by fun_prop
  filter_upwards [hc.eventually_lt continuousAt_const
    (show |x - x| < (1 / 4 : ℝ) by norm_num)] with y hy
  have h1 := round_le x (round y)
  have h2 := abs_sub_le x y (round y)
  linarith [not_lt.1 h]

/-- The factor is smooth off the lattice planes. -/
theorem contDiffAt_coneFactor {p : Coord 4} (hp : IsOffPlanes p) :
    ContDiffAt ℝ ∞ coneFactor p := by
  have hk : ∀ k : Fin 4, ContinuousAt (fun y : Coord 4 => y k) p := fun k =>
    (PiLp.continuous_apply 2 _ k).continuousAt
  have one : ∀ k : Fin 4, (k = 2 ∨ k = 3) → ¬ |p k - round (p k)| < 1 / 2 →
      ContDiffAt ℝ ∞ coneFactor p := fun k hk23 hh => by
    refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (1 : ℝ)) ?_
    filter_upwards [(hk k).eventually (eventually_far hh)] with y hy
    refine coneProfile_far ?_
    have h4 : (1 / 4 : ℝ) ^ 2 ≤ (y k - round (y k)) ^ 2 := by
      rw [← sq_abs (y k - round (y k))]
      exact pow_le_pow_left₀ (by norm_num) hy 2
    rcases hk23 with rfl | rfl <;>
      (rw [latticeDistSq]; nlinarith [sq_nonneg (y 2 - round (y 2)), sq_nonneg (y 3 - round (y 3))])
  by_cases h2 : |p 2 - round (p 2)| < 1 / 2
  · by_cases h3 : |p 3 - round (p 3)| < 1 / 2
    · let q : Coord 4 → ℝ := fun y => (y 2 - round (p 2)) ^ 2 + (y 3 - round (p 3)) ^ 2
      have hq : ContDiffAt ℝ ∞ q p := by
        have c : ∀ k : Fin 4, ContDiffAt ℝ ∞ (fun y : Coord 4 => y k) p := fun k =>
          (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ) (i := k)).contDiffAt
        exact (((c 2).sub contDiffAt_const).pow 2).add (((c 3).sub contDiffAt_const).pow 2)
      have he : coneFactor =ᶠ[𝓝 p] fun y => coneProfile (q y) := by
        filter_upwards [(hk 2).eventually (eventually_round_eq h2),
          (hk 3).eventually (eventually_round_eq h3)] with y hy2 hy3
        simp [coneFactor, latticeDistSq, q, hy2, hy3]
      refine ContDiffAt.congr_of_eventuallyEq ?_ he
      have hq0 : q p ≠ 0 := (latticeDistSq_pos hp).ne'
      have hχ : ContDiffAt ℝ ∞ (fun y => coneCutoff (q y)) p :=
        Real.smoothTransition.contDiff.contDiffAt.comp p
          ((contDiffAt_const.sub hq).mul contDiffAt_const)
      exact contDiffAt_const.add (hχ.mul (((contDiffAt_const.mul (hq.sqrt hq0)).inv
        (mul_ne_zero four_ne_zero (Real.sqrt_ne_zero'.2 (latticeDistSq_pos hp)))).sub
          contDiffAt_const))
    · exact one 3 (Or.inr rfl) h3
  · exact one 2 (Or.inl rfl) h2

end GaugeAnalysis.Excision.SingularTorus

end
