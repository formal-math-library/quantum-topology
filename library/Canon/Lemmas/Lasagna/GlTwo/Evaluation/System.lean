/-
Capped systems: surfaces with marked cone points, cut into families of levels.
-/
import Canon.Lemmas.Lasagna.GlTwo.BallProduct
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.RegularLevel

/-!
# Capped systems

A surface of space-time with finitely many cone points `cᵢ`, whose directions at each point go
strictly upwards, is cut into families of levels: for a set `J` of the points, the family `J`
lives at the heights above the points outside `J` and below the caps of those in `J`, and consists
of the surface less the cones at the points of `J`.  Just above `cᵢ` the family `J ∖ {i}` is the
disjoint union of the family `J` and of the section of the cone at `cᵢ`, which lies in a ball
round `cᵢ`.  A capped system records these families, over a space `P` of parameters.

## Main definitions and results

* `Lasagna.GlTwo.CappedSystem P ι`: the structure.
* `CappedSystem.IsGood`, `CappedSystem.volume_not_isGood_eq_zero`: heights regular for all
  families are almost all heights.
-/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- A surface with upward cone points, cut into families of levels, over parameters `P`. -/
structure CappedSystem (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] (ι : Type)
    [DecidableEq ι] where
  /-- The heights of the cone points. -/
  height : ι → P → ℝ
  /-- They move smoothly. -/
  height_contDiff' : ∀ i, ContDiff ℝ ∞ (height i)
  /-- The thicknesses of the caps. -/
  cap : ι → P → ℝ
  /-- They vary continuously. -/
  cap_continuous' : ∀ i, Continuous (cap i)
  /-- They are positive. -/
  cap_pos' : ∀ i p, 0 < cap i p
  /-- The places of the cone points in space. -/
  centre : ι → P → R3
  /-- They move smoothly. -/
  centre_contDiff' : ∀ i, ContDiff ℝ ∞ (centre i)
  /-- The radii of balls round the sections. -/
  radius : ι → P × ℝ → ℝ
  /-- They vary smoothly over the caps. -/
  radius_contDiff' : ∀ i, ContDiffOn ℝ ∞ (radius i)
    {q | height i q.1 < q.2 ∧ q.2 < height i q.1 + cap i q.1}
  /-- They are positive over the caps. -/
  radius_pos' : ∀ i q, height i q.1 < q.2 → q.2 < height i q.1 + cap i q.1 → 0 < radius i q
  /-- The surface less the cones at the points of a set. -/
  family : Finset ι → LevelFamily (P × ℝ)
  /-- It lives above the other points and below the caps of these. -/
  dom_family' : ∀ J q, q ∈ (family J).dom ↔
    (∀ i ∈ J, q.2 < height i q.1 + cap i q.1) ∧ ∀ i ∉ J, height i q.1 < q.2
  /-- It is a surface. -/
  isSurfaceOver' : ∀ J p, (family J).IsSurfaceOver p
  /-- The sections of the cones. -/
  sect : ι → LevelFamily (P × ℝ)
  /-- They live over the caps. -/
  dom_sect' : ∀ i, (sect i).dom = {q | height i q.1 < q.2 ∧ q.2 < height i q.1 + cap i q.1}
  /-- Every height of a cap is regular. -/
  sect_regular' : ∀ i, ∀ q ∈ (sect i).dom, (sect i).IsRegular q
  /-- A section lies in its ball. -/
  sect_mem_ball' : ∀ i, ∀ q ∈ (sect i).dom, ∀ x, (q, x) ∈ (sect i).carrier →
    x ∈ Metric.ball (centre i q.1) (radius i q)
  /-- The family of a set with `i` misses the closed ball of `i`. -/
  family_notMem_ball' : ∀ J, ∀ i ∈ J, ∀ q ∈ (family J).dom, q ∈ (sect i).dom → ∀ x,
    (q, x) ∈ (family J).carrier → x ∉ Metric.closedBall (centre i q.1) (radius i q)
  /-- Above `cᵢ` the family without `i` is that with `i` and the section. -/
  isUnion' : ∀ J, ∀ i ∈ J, (family (J.erase i)).IsUnion (family J) (sect i)
    ((family J).dom ∩ (sect i).dom)
  /-- The balls of two points are disjoint at common heights. -/
  balls_disjoint' : ∀ i j, i ≠ j → ∀ q ∈ (sect i).dom, q ∈ (sect j).dom →
    Disjoint (Metric.closedBall (centre i q.1) (radius i q))
      (Metric.closedBall (centre j q.1) (radius j q))
  /-- Locally in the parameter the surface is bounded below. -/
  exists_empty' : ∀ p₀, ∃ U ∈ nhds p₀, ∃ t₀, ∀ p ∈ U, ∀ t ≤ t₀, ∀ J x,
    (p, t) ∈ (family J).dom → ((p, t), x) ∉ (family J).carrier

namespace CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]

/-- The height is regular for every family that lives there. -/
def IsGood (X : CappedSystem P ι) (q : P × ℝ) : Prop :=
  ∀ J, q ∈ (X.family J).dom → (X.family J).IsRegular q

/-- Almost all heights over a parameter are good. -/
theorem volume_not_isGood_eq_zero [Fintype ι] (X : CappedSystem P ι) (p : P) :
    volume {t : ℝ | ¬ X.IsGood (p, t)} = 0 := by
  refine measure_mono_null (t := ⋃ J : Finset ι,
    {t : ℝ | (p, t) ∈ (X.family J).dom ∧ ¬ (X.family J).IsRegular (p, t)}) (fun t ht => ?_)
    (measure_iUnion_null fun J => LevelFamily.volume_irregular_eq_zero (X.isSurfaceOver' J p))
  simp only [IsGood, mem_ofPred_eq, not_forall] at ht
  obtain ⟨J, hJ, hr⟩ := ht
  exact mem_iUnion.2 ⟨J, hJ, hr⟩

/-- Every interval has a good height. -/
theorem exists_isGood [Fintype ι] (X : CappedSystem P ι) (p : P) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, X.IsGood (p, t) := by
  by_contra! h
  have h0 : volume (Ioo a b) = 0 := measure_mono_null h (X.volume_not_isGood_eq_zero p)
  simp [Real.volume_Ioo] at h0
  exact absurd h0 (not_le.2 hab)

end CappedSystem

end Lasagna.GlTwo

end
