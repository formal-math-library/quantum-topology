/-
The crossings of the winding curve in the band and the turns of a lift there.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingCurve
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Crossings of the winding curve in the band

A family that meets the band in radii has periodic sets of levels.  If the longitude's radius is
none of them, the crossings of the winding curve inside the band are the angles of the levels
`q - 2 π k`, where `q` is a level in the period left of `s₀` and `k ≤ a + b`.  A lift of a map
to the circle that is `1` on the family makes `C + ℓ q - k` turns there, for the turns `ℓ q` of
the lift along the core and a number `C` that does not depend on `a` and `b`.

## Main definitions

* `FloerAnalysis.Surgery.turns`: the number of turns, rounded, of a real function at an angle.
* `FloerAnalysis.Surgery.coreLevel`: the angle of a point of the core in the period left of `s₀`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery

/-- The number of turns of `H` at `θ`, rounded. -/
def turns (H : ℝ → ℝ) (θ : ℝ) : ℤ :=
  round (H θ / (2 * π))

/-- A whole number of turns is that number. -/
theorem turns_eq {H : ℝ → ℝ} {θ : ℝ} {k : ℤ} (h : H θ = k * (2 * π)) : turns H θ = k := by
  rw [turns, h, mul_div_assoc, div_self (by positivity), mul_one, round_intCast]

/-- The angle of the point `u` of the core that lies in the period left of `s₀`. -/
def coreLevel (s₀ : ℝ) (u : Circle) : ℝ :=
  toIcoMod Real.two_pi_pos (s₀ - 2 * π) (Complex.arg u)

/-- It lies in that period. -/
theorem coreLevel_mem (s₀ : ℝ) (u : Circle) : coreLevel s₀ u ∈ Ico (s₀ - 2 * π) s₀ := by
  simpa [coreLevel] using toIcoMod_mem_Ico Real.two_pi_pos (s₀ - 2 * π) (Complex.arg u)

/-- It is an angle of the point. -/
theorem exp_coreLevel (s₀ : ℝ) (u : Circle) : Circle.exp (coreLevel s₀ u) = u := by
  conv_rhs => rw [← Circle.exp_arg u]
  refine Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos (s₀ - 2 * π) (Complex.arg u), ?_⟩
  have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (s₀ - 2 * π) (Complex.arg u)
  rw [zsmul_eq_mul] at this
  rw [coreLevel, Int.cast_neg]
  linarith

/-- An angle in that period is the level of its point. -/
theorem coreLevel_exp {s₀ q : ℝ} (hq : q ∈ Ico (s₀ - 2 * π) s₀) :
    coreLevel s₀ (Circle.exp q) = q := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (exp_coreLevel s₀ (Circle.exp q))
  have h := coreLevel_mem s₀ (Circle.exp q)
  have hπ := Real.two_pi_pos
  have h1 : (m : ℝ) < 1 := by nlinarith [hq.1, h.2]
  have h2 : (-1 : ℝ) < m := by nlinarith [hq.2, h.1]
  have : m = 0 := by
    have : m < 1 := by exact_mod_cast h1
    have : (-1 : ℤ) < m := by exact_mod_cast h2
    omega
  simpa [this] using hm

variable {s₀ : ℝ}

variable {S : Type*} [TopologicalSpace S] {ι : Type*} [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
  {α : ι → Circle → S} {L : ι → Set ℝ}

/-- The levels of a radial family are periodic. -/
theorem IsRadialFamily.add_int_mul_mem_iff (hα : IsRadialFamily G α L) (hG : IsBand G) (i : ι)
    (x : ℝ) (k : ℤ) : x + k * (2 * π) ∈ L i ↔ x ∈ L i := by
  rw [← hα.mem_iff i (x + k * (2 * π), 0) (by simp), ← hα.mem_iff i (x, 0) (by simp),
    hG.periodic_int]

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
