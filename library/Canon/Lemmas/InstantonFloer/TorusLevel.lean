/-
A closed two-torus in the interior of the cylinder over the flat three-torus that crosses the
product of the segment with a coordinate circle once.
-/
import Canon.Lemmas.InstantonFloer.TorusLevelChart
import Canon.Lemmas.InstantonFloer.TorusWink

/-!
# A two-torus at the middle level of the cylinder over the flat three-torus

In the cylinder `[0, 1] × ℝ³ / ℤ³` with coordinates `(t, q₀, q₁, q₂)` take the two-torus
`t = 1/2, q₀ = 0`.  It is a closed surface in the interior of the cylinder, and it meets the
product `[0, 1] × {q₁ = 0, q₂ = 0}` of the segment with a coordinate circle in the single point
`(1/2, 0)`, where the two surfaces cross transversely: in the coordinates of the cylinder the
product is the plane of the first two coordinates and the two-torus a plane of the last two.

## Main results

* `InstantonFloer.TorusAxis.levelTorus_inter_cylinderOver`: the two-torus meets the product over
  the coordinate circle in one point.
* `InstantonFloer.TorusAxis.isCobordismCurve_levelTorus`: the two-torus is closed, is cut out by
  two coordinates away from the product over the circle, misses the two ends of the cylinder and
  crosses the product over the circle transversely in its single point on it.
-/

open Set Topology
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer.TorusAxis

open OrientedCylinder Manifold.FlatTorus

/-- The two-torus `t = 1/2, q₀ = 0` does not meet the two ends of the cylinder. -/
theorem preimage_incl_levelTorus : cylinder.incl ⁻¹' levelTorus = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  rcases y with y | y
  · have h : ((⊥ : Icc (0 : ℝ) 1) : ℝ) = 1 / 2 := by
      have h1 : cylinder.incl (Sum.inl y) ∈ levelTorus := hy
      rw [cylinder_incl_inl] at h1
      exact h1.1
    norm_num [Set.Icc.coe_bot] at h
  · have h : ((⊤ : Icc (0 : ℝ) 1) : ℝ) = 1 / 2 := by
      have h1 : cylinder.incl (Sum.inr y) ∈ levelTorus := hy
      rw [cylinder_incl_inr] at h1
      exact h1.1
    norm_num [Set.Icc.coe_top] at h

/-- The two-torus `t = 1/2, q₀ = 0` meets the product of the segment with the coordinate circle
`q₁ = 0, q₂ = 0` in the single point `(1/2, 0)`. -/
theorem levelTorus_inter_cylinderOver :
    levelTorus ∩ cylinderOver (range (circle 0 0)) =
      {(ofProd ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1), proj 0) :
        Space 3 (FlatTorus 3))} := by
  ext p
  rw [mem_inter_iff, mem_levelTorus, mem_cylinderOver, range_circle_zero, mem_singleton_iff]
  constructor
  · rintro ⟨⟨ht, h0⟩, h1, h2⟩
    have hq : (toProd p).2 = proj 0 := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hp : toProd p = ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1), proj 0) :=
      Prod.ext (Subtype.ext ht) hq
    exact (Manifold.ModelChange.equiv _ (Icc (0 : ℝ) 1 × FlatTorus 3) _).symm.injective hp
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- At the point `(1/2, 0)` a chart of the cylinder shows the product of the segment with the
coordinate circle `q₁ = 0, q₂ = 0` as the plane of the first two coordinates and the two-torus
`t = 1/2, q₀ = 0` as the plane of the last two coordinates through the point: the two surfaces
cross transversely. -/
theorem exists_chart_levelTorus_cross :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 (FlatTorus 3)),
      (ofProd ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1), proj 0) :
        Space 3 (FlatTorus 3)) ∈ φ.source ∧
      ∀ y ∈ φ.source, (y ∈ cylinderOver (range (circle 0 0)) ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
        (y ∈ levelTorus ↔
          (φ y).1 0 = (φ (ofProd ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1),
            proj 0) : Space 3 (FlatTorus 3))).1 0 ∧
          (φ y).1 1 = (φ (ofProd ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1),
            proj 0) : Space 3 (FlatTorus 3))).1 1) := by
  set x₀ : Space 3 (FlatTorus 3) :=
    ofProd ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1), proj 0) with hx₀
  have hx1 : ((toProd x₀).1 : ℝ) < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  have hb : proj (0 : EuclideanSpace ℝ (Fin 3)) = (toProd x₀).2 := rfl
  obtain ⟨ψ, hψ, hxψ, hψc⟩ := exists_chart_lift hx1 hb (ε := 1 / 2) (by norm_num)
  have hz : ∀ i : Fin 3, (((0 : EuclideanSpace ℝ (Fin 3)) i : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    fun i => by simp
  -- the coordinates of the point itself
  obtain ⟨hx0, w₀, hw₀, hw₀ε, hxc⟩ := hψc x₀ hxψ
  have e0 : (ψ x₀).1 0 = 1 / 2 := hx0
  have e1 : (ψ x₀).1 1 = 0 := by
    have h1 : (w₀ 0 : AddCircle (1 : ℝ)) = 0 := congrFun hw₀ 0
    have h2 := (coe_eq_zero_iff_of_abs_sub_lt (hz 0) ((hw₀ε 0).trans (by norm_num))).1 h1
    have h3 := hxc 0
    change (ψ x₀).1 1 = w₀ 0 - (0 : EuclideanSpace ℝ (Fin 3)) 0 at h3
    rw [h3, h2, sub_self]
  refine ⟨ψ, hψ, hxψ, fun y hy => ?_⟩
  obtain ⟨hy0, w, hw, hwε, hyc⟩ := hψc y hy
  have hq : ∀ i : Fin 3, (toProd y).2 i = 0 ↔ w i = (0 : EuclideanSpace ℝ (Fin 3)) i :=
    fun i => by
      rw [← hw]
      exact coe_eq_zero_iff_of_abs_sub_lt (hz i) ((hwε i).trans (by norm_num))
  have c1 : (ψ y).1 1 = w 0 - (0 : EuclideanSpace ℝ (Fin 3)) 0 := hyc 0
  have c2 : (ψ y).1 2 = w 1 - (0 : EuclideanSpace ℝ (Fin 3)) 1 := hyc 1
  have c3 : (ψ y).1 3 = w 2 - (0 : EuclideanSpace ℝ (Fin 3)) 2 := hyc 2
  refine ⟨?_, ?_⟩
  · rw [mem_cylinderOver, range_circle_zero, c2, c3, sub_eq_zero, sub_eq_zero]
    exact and_congr (hq 1) (hq 2)
  · rw [mem_levelTorus, e0, e1, hy0, c1, sub_eq_zero]
    exact and_congr Iff.rfl (hq 0)

/-- In the cylinder over the flat three-torus, the two-torus `t = 1/2, q₀ = 0` with the surface
`[0, 1] × {q₁ = 0, q₂ = 0}`: it is closed; away from the surface it is cut out by the last two
coordinates of a chart; it does not meet the two ends of the cylinder; and its single point on
the surface is a transverse point, where a chart shows the surface as the plane of the first two
coordinates and the two-torus as a plane of the last two. -/
theorem isCobordismCurve_levelTorus :
    IsClosed levelTorus ∧
      (∀ x ∈ levelTorus \ cylinderOver (range (circle 0 0)),
        ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 (FlatTorus 3)), x ∈ φ.source ∧
          ∀ y ∈ φ.source, y ∈ levelTorus ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
      cylinder.incl ⁻¹' levelTorus =
        Sum.inl '' (∅ : Set (FlatTorus 3)) ∪ Sum.inr '' (∅ : Set (FlatTorus 3)) ∧
      ∃ F : Finset (Space 3 (FlatTorus 3)),
        ∀ x ∈ levelTorus ∩ cylinderOver (range (circle 0 0)),
          (x ∈ F ∧ ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 (FlatTorus 3)),
            x ∈ φ.source ∧ ∀ y ∈ φ.source,
              (y ∈ cylinderOver (range (circle 0 0)) ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
              (y ∈ levelTorus ↔ (φ y).1 0 = (φ x).1 0 ∧ (φ y).1 1 = (φ x).1 1)) ∨
          (x ∉ F ∧ ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 (FlatTorus 3)),
            x ∈ φ.source ∧ ∀ y ∈ φ.source,
              (y ∈ cylinderOver (range (circle 0 0)) ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
              (y ∈ levelTorus ↔ (φ y).1 1 = 0 ∧ (φ y).1 3 = 0 ∧ 0 ≤ (φ y).1 2)) := by
  refine ⟨isClosed_levelTorus, fun x hx => exists_chart_levelTorus hx.1, ?_,
    {(ofProd ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1), proj 0) :
      Space 3 (FlatTorus 3))}, fun x hx => Or.inl ?_⟩
  · rw [preimage_incl_levelTorus]
    simp
  · rw [levelTorus_inter_cylinderOver, mem_singleton_iff] at hx
    subst hx
    exact ⟨Finset.mem_singleton_self _, exists_chart_levelTorus_cross⟩

end InstantonFloer.TorusAxis
