/-
A closed two-torus in the interior of the cylinder over the flat three-torus.
-/
import Canon.Lemmas.InstantonFloer.CylinderProductChart
import Canon.Lemmas.Manifold.FlatTorusCentredChart
import Canon.Lemmas.Manifold.HalfSpaceAffineChart

/-!
# A two-torus at the middle level of the cylinder over the flat three-torus

In the cylinder `[0, 1] × ℝ³ / ℤ³` with coordinates `(t, q₀, q₁, q₂)` the two-torus
`t = 1/2, q₀ = 0` is a closed surface in the interior.

## Main definitions

* `InstantonFloer.TorusAxis.levelTorus`: the two-torus `t = 1/2, q₀ = 0`.
* `Manifold.exchangePairs`: the exchange `(y₀, y₁, y₂, y₃) ↦ (y₂, y₃, y₀, y₁)` of `ℝ⁴`.

## Main results

* `InstantonFloer.TorusAxis.exists_chart_lift`: charts of the cylinder whose coordinates are the
  level and the coordinates of lifts to `ℝ³`, up to a translation.
* `InstantonFloer.TorusAxis.exists_chart_levelTorus`: around each of its points the two-torus is
  cut out by the last two coordinates of a chart of the cylinder.
-/

open Set Topology
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace

noncomputable section

namespace Manifold

/-- The exchange `(y₀, y₁, y₂, y₃) ↦ (y₂, y₃, y₀, y₁)` of the first two coordinates of `ℝ⁴`
with the last two. -/
def exchangePairs : EuclideanSpace ℝ (Fin (3 + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => WithLp.toLp 2 ![y 2, y 3, y 0, y 1]
      invFun := fun y => WithLp.toLp 2 ![y 2, y 3, y 0, y 1]
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp
      map_smul' := by
        intro c x; ext i; fin_cases i <;> simp
      left_inv := by
        intro y; ext i; fin_cases i <;> simp
      right_inv := by
        intro y; ext i; fin_cases i <;> simp }

/-- The first coordinate after the exchange is the third one before it. -/
@[simp] theorem exchangePairs_apply_zero (y : EuclideanSpace ℝ (Fin (3 + 1))) :
    exchangePairs y 0 = y 2 := rfl

/-- The third coordinate after the exchange is the first one before it. -/
@[simp] theorem exchangePairs_apply_two (y : EuclideanSpace ℝ (Fin (3 + 1))) :
    exchangePairs y 2 = y 0 := rfl

/-- The fourth coordinate after the exchange is the second one before it. -/
@[simp] theorem exchangePairs_apply_three (y : EuclideanSpace ℝ (Fin (3 + 1))) :
    exchangePairs y 3 = y 1 := rfl

end Manifold

namespace InstantonFloer.TorusAxis

open OrientedCylinder Manifold.FlatTorus

/-- A real number at distance less than `1` from a number `r` that goes to `0` in the circle
`ℝ / ℤ` goes to `0` exactly when it is `r`. -/
theorem coe_eq_zero_iff_of_abs_sub_lt {s r : ℝ} (hr : (r : AddCircle (1 : ℝ)) = 0)
    (h : |s - r| < 1) : (s : AddCircle (1 : ℝ)) = 0 ↔ s = r := by
  constructor
  · intro hs
    have h0 : ((s - r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hs, hr, sub_zero]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h0
    have hn' : (n : ℝ) = s - r := by simpa using hn
    have hlt : |(n : ℝ)| < 1 := hn' ▸ h
    have hn0 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.1 this
    rw [hn0, Int.cast_zero] at hn'
    linarith
  · rintro rfl
    exact hr

/-- **Charts of the cylinder in lifted coordinates.**  Around a point `x` of the cylinder
`[0, 1] × ℝ³ / ℤ³` below the level `1`, whose point of the torus is the image of `b ∈ ℝ³`, there
is a chart of the smooth structure whose first coordinate is the level and whose other
coordinates at a point `y` are those of `w - b`, for a lift `w` of the point of the torus of `y`
with all coordinates within `ε` of those of `b`. -/
theorem exists_chart_lift {x : Space 3 (FlatTorus 3)} (hx : ((toProd x).1 : ℝ) < 1)
    {b : EuclideanSpace ℝ (Fin 3)} (hb : proj b = (toProd x).2) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 (FlatTorus 3)), x ∈ ψ.source ∧
      ∀ y ∈ ψ.source, (ψ y).1 0 = ((toProd y).1 : ℝ) ∧
        ∃ w : EuclideanSpace ℝ (Fin 3), proj w = (toProd y).2 ∧ (∀ i, |w i - b i| < ε) ∧
          ∀ j : Fin 3, (ψ y).1 j.succ = w j - b j := by
  obtain ⟨φ, hφ, hbφ, h⟩ := exists_translationChart b hε
  refine ⟨prodChart (toProd x).1 φ, prodChart_mem_maximalAtlas _ hφ,
    (mem_prodChart_source _ _ _).2 ⟨mem_chart_source _ _, hb ▸ hbφ⟩, fun y hy => ?_⟩
  obtain ⟨-, hy2⟩ := (mem_prodChart_source _ _ _).1 hy
  obtain ⟨w, hw, hwε, hφy⟩ := h _ hy2
  refine ⟨?_, w, hw, hwε, fun j => ?_⟩
  · rw [prodChart_apply_zero, Icc_chartedSpaceChartAt_of_le_top hx, IccLeftChart_apply]
    simp
  · rw [prodChart_apply_succ, hφy]
    rfl

/-- The two-torus `t = 1/2, q₀ = 0` in the cylinder `[0, 1] × ℝ³ / ℤ³`. -/
def levelTorus : Set (Space 3 (FlatTorus 3)) :=
  {p | ((toProd p).1 : ℝ) = 1 / 2 ∧ (toProd p).2 0 = 0}

/-- A point of the cylinder lies on the two-torus exactly when its level is `1/2` and the first
coordinate of its point of the torus is `0`. -/
theorem mem_levelTorus {p : Space 3 (FlatTorus 3)} :
    p ∈ levelTorus ↔ ((toProd p).1 : ℝ) = 1 / 2 ∧ (toProd p).2 0 = 0 :=
  Iff.rfl

/-- The two-torus `t = 1/2, q₀ = 0` is a closed subset of the cylinder. -/
theorem isClosed_levelTorus : IsClosed levelTorus := by
  have h : Continuous fun p : Space 3 (FlatTorus 3) => toProd p :=
    (Manifold.ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × FlatTorus 3) _).symm.continuous
  have h0 : Continuous fun q : FlatTorus 3 => q 0 := continuous_apply 0
  exact (isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp h))
    continuous_const).inter (isClosed_eq (h0.comp (continuous_snd.comp h)) continuous_const)

/-- Around each of its points the two-torus `t = 1/2, q₀ = 0` is the set where the last two
coordinates of a chart of the cylinder vanish. -/
theorem exists_chart_levelTorus {x : Space 3 (FlatTorus 3)} (hx : x ∈ levelTorus) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 (FlatTorus 3)), x ∈ φ.source ∧
      ∀ y ∈ φ.source, y ∈ levelTorus ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0 := by
  obtain ⟨b, hb⟩ := proj_surjective (toProd x).2
  have hb0 : (b 0 : AddCircle (1 : ℝ)) = 0 := by
    have h := hx.2
    rw [← hb] at h
    exact h
  have hx1 : ((toProd x).1 : ℝ) < 1 := by
    rw [hx.1]
    norm_num
  obtain ⟨ψ, hψ, hxψ, hψc⟩ := exists_chart_lift hx1 hb (ε := 1 / 2) (by norm_num)
  obtain ⟨hx0, wx, -, hwx, hxc⟩ := hψc x hxψ
  have h0 : 0 < (ψ x).1 0 := by
    rw [hx0, hx.1]
    norm_num
  have h1 : 0 < (Manifold.exchangePairs (ψ x).1 +
      (WithLp.toLp 2 ![1, 0, -(1 / 2), 0] : EuclideanSpace ℝ (Fin (3 + 1)))) 0 := by
    have h2 := hxc 1
    have h3 := abs_lt.1 (hwx 1)
    change 0 < (ψ x).1 2 + 1
    change (ψ x).1 2 = wx 1 - b 1 at h2
    rw [h2]
    linarith [h3.1]
  obtain ⟨φ, hφ, hxφ, hsub, hφc⟩ := Manifold.exists_chart_affine hψ Manifold.exchangePairs
    (WithLp.toLp 2 ![1, 0, -(1 / 2), 0] : EuclideanSpace ℝ (Fin (3 + 1))) hxψ h0 h1
  refine ⟨φ, hφ, hxφ, fun y hy => ?_⟩
  obtain ⟨hy0, w, hw, hwε, hyc⟩ := hψc y (hsub hy)
  have e2 : (φ y).1 2 = ((toProd y).1 : ℝ) - 1 / 2 := by
    rw [hφc y hy, ← hy0]
    change (ψ y).1 0 + -(1 / 2) = _
    ring
  have e3 : (φ y).1 3 = w 0 - b 0 := by
    rw [hφc y hy, ← hyc 0]
    change (ψ y).1 1 + 0 = _
    rw [add_zero]
    rfl
  have hlt : |w 0 - b 0| < 1 := (hwε 0).trans (by norm_num)
  have hq : (toProd y).2 0 = 0 ↔ w 0 = b 0 := by
    rw [← hw]
    exact coe_eq_zero_iff_of_abs_sub_lt hb0 hlt
  rw [mem_levelTorus, e2, e3, hq, sub_eq_zero, sub_eq_zero]

end InstantonFloer.TorusAxis
