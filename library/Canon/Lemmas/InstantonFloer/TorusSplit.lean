/-
A closed two-torus in the interior of the cylinder over the flat three-torus that does not meet
the product of the segment with a coordinate circle.
-/
import Canon.Lemmas.InstantonFloer.TorusGluing
import Canon.Lemmas.InstantonFloer.TorusLevel

/-!
# A two-torus beside the product surface in the cylinder over the flat three-torus

In the cylinder `[0, 1] × ℝ³ / ℤ³` with coordinates `(t, q₀, q₁, q₂)` take the two-torus
`t = 3/4, q₁ = 1/2`.  It is a closed surface in the interior of the cylinder that does not meet
the product `[0, 1] × {q₁ = 0, q₂ = 0}` of the segment with a coordinate circle, so that the
union of the two is a surface with two pieces: a smooth submanifold of codimension two that is
not connected.

## Main definitions

* `InstantonFloer.TorusAxis.sideTorus`: the two-torus `t = 3/4, q₁ = 1/2`.
* `Manifold.exchangeSide`: the exchange `(y₀, y₁, y₂, y₃) ↦ (y₁, y₃, y₀, y₂)` of `ℝ⁴`.

## Main results

* `InstantonFloer.TorusAxis.exists_chart_sideTorus`: around each of its points the two-torus is
  cut out by the last two coordinates of a chart of the cylinder.
* `InstantonFloer.TorusAxis.isSmoothSubmanifold_union_sideTorus`: the union of the product
  surface and the two-torus is a smooth submanifold of codimension two.
* `InstantonFloer.TorusAxis.exists_chart_arc_union_sideTorus`: around each point of the vertical
  arc through the origin a chart cuts out the union by its last two coordinates and the arc by
  its last three.
* `InstantonFloer.TorusAxis.not_isPreconnected_union_sideTorus`,
  `InstantonFloer.TorusAxis.isConnected_cylinderOver`: the union is not connected, while the
  product surface is.
-/

open Set Topology
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace

noncomputable section

namespace Manifold

/-- The exchange `(y₀, y₁, y₂, y₃) ↦ (y₁, y₃, y₀, y₂)` of the coordinates of `ℝ⁴`. -/
def exchangeSide : EuclideanSpace ℝ (Fin (3 + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => WithLp.toLp 2 ![y 1, y 3, y 0, y 2]
      invFun := fun y => WithLp.toLp 2 ![y 2, y 0, y 3, y 1]
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp
      map_smul' := by
        intro c x; ext i; fin_cases i <;> simp
      left_inv := by
        intro y; ext i; fin_cases i <;> simp
      right_inv := by
        intro y; ext i; fin_cases i <;> simp }

/-- The first coordinate after the exchange is the second one before it. -/
@[simp] theorem exchangeSide_apply_zero (y : EuclideanSpace ℝ (Fin (3 + 1))) :
    exchangeSide y 0 = y 1 := rfl

/-- The third coordinate after the exchange is the first one before it. -/
@[simp] theorem exchangeSide_apply_two (y : EuclideanSpace ℝ (Fin (3 + 1))) :
    exchangeSide y 2 = y 0 := rfl

/-- The fourth coordinate after the exchange is the third one before it. -/
@[simp] theorem exchangeSide_apply_three (y : EuclideanSpace ℝ (Fin (3 + 1))) :
    exchangeSide y 3 = y 2 := rfl

end Manifold

namespace InstantonFloer.TorusAxis

open OrientedCylinder Manifold.FlatTorus

/-- The two-torus `t = 3/4, q₁ = 1/2` in the cylinder `[0, 1] × ℝ³ / ℤ³`. -/
def sideTorus : Set (Space 3 (FlatTorus 3)) :=
  {p | ((toProd p).1 : ℝ) = 3 / 4 ∧ (toProd p).2 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))}

/-- A point of the cylinder lies on the two-torus exactly when its level is `3/4` and the
second coordinate of its point of the torus is `1/2`. -/
theorem mem_sideTorus {p : Space 3 (FlatTorus 3)} :
    p ∈ sideTorus ↔
      ((toProd p).1 : ℝ) = 3 / 4 ∧ (toProd p).2 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
  Iff.rfl

/-- The two-torus `t = 3/4, q₁ = 1/2` is a closed subset of the cylinder. -/
theorem isClosed_sideTorus : IsClosed sideTorus := by
  have h : Continuous fun p : Space 3 (FlatTorus 3) => toProd p :=
    (Manifold.ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × FlatTorus 3) _).symm.continuous
  have h1 : Continuous fun q : FlatTorus 3 => q 1 := continuous_apply 1
  exact (isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp h))
    continuous_const).inter (isClosed_eq (h1.comp (continuous_snd.comp h)) continuous_const)

/-- The class of `1/2` in the circle `ℝ / ℤ` is not zero. -/
theorem coe_half_ne_zero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h
  have hn' : (n : ℝ) = 1 / 2 := by simpa using hn
  have h1 : (0 : ℝ) < n := by rw [hn']; norm_num
  have h2 : (n : ℝ) < 1 := by rw [hn']; norm_num
  have h3 : 0 < n := by exact_mod_cast h1
  have h4 : n < 1 := by exact_mod_cast h2
  omega

/-- The two-torus `t = 3/4, q₁ = 1/2` has a point. -/
theorem sideTorus_nonempty : sideTorus.Nonempty :=
  ⟨ofProd ((⟨3 / 4, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1),
    proj (WithLp.toLp 2 ![0, 1 / 2, 0])), rfl, rfl⟩

/-- The two-torus `t = 3/4, q₁ = 1/2` does not meet the two ends of the cylinder. -/
theorem preimage_incl_sideTorus : cylinder.incl ⁻¹' sideTorus = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  rcases y with y | y
  · have h : ((⊥ : Icc (0 : ℝ) 1) : ℝ) = 3 / 4 := by
      have h1 : cylinder.incl (Sum.inl y) ∈ sideTorus := hy
      rw [cylinder_incl_inl] at h1
      exact h1.1
    norm_num [Set.Icc.coe_bot] at h
  · have h : ((⊤ : Icc (0 : ℝ) 1) : ℝ) = 3 / 4 := by
      have h1 : cylinder.incl (Sum.inr y) ∈ sideTorus := hy
      rw [cylinder_incl_inr] at h1
      exact h1.1
    norm_num [Set.Icc.coe_top] at h

/-- The two-torus `t = 3/4, q₁ = 1/2` does not meet the product of the segment with the
coordinate circle `q₁ = 0, q₂ = 0`. -/
theorem disjoint_cylinderOver_sideTorus :
    Disjoint (cylinderOver (range (circle 0 0))) sideTorus := by
  refine disjoint_left.2 fun p hp hs => coe_half_ne_zero ?_
  rw [mem_cylinderOver, range_circle_zero] at hp
  rw [← hs.2, hp.1]
  simp

/-- The lower half of the cylinder does not meet the two-torus `t = 3/4, q₁ = 1/2`: its levels
are at most `1/2`. -/
theorem preimage_lowerHalf_sideTorus :
    (lowerHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) ⁻¹' sideTorus = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have h : ((toProd (lowerHalf p)).1 : ℝ) = 3 / 4 := hp.1
  rw [coe_fst_toProd_lowerHalf] at h
  have h1 : ((toProd p).1 : ℝ) ≤ 1 := (toProd p).1.2.2
  linarith

/-- Around each of its points the two-torus `t = 3/4, q₁ = 1/2` is the set where the last two
coordinates of a chart of the cylinder vanish. -/
theorem exists_chart_sideTorus {x : Space 3 (FlatTorus 3)} (hx : x ∈ sideTorus) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 (FlatTorus 3)), x ∈ φ.source ∧
      ∀ y ∈ φ.source, y ∈ sideTorus ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0 := by
  obtain ⟨b, hb⟩ := proj_surjective (toProd x).2
  have hb1 : (proj b : FlatTorus 3) 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hb]
    exact hx.2
  have hx1 : ((toProd x).1 : ℝ) < 1 := by
    rw [hx.1]
    norm_num
  obtain ⟨ψ, hψ, hxψ, hψc⟩ := exists_chart_lift hx1 hb (ε := 1 / 2) (by norm_num)
  obtain ⟨hx0, wx, -, hwx, hxc⟩ := hψc x hxψ
  have h0 : 0 < (ψ x).1 0 := by
    rw [hx0, hx.1]
    norm_num
  have h1 : 0 < (Manifold.exchangeSide (ψ x).1 +
      (WithLp.toLp 2 ![1, 0, -(3 / 4), 0] : EuclideanSpace ℝ (Fin (3 + 1)))) 0 := by
    have h2 := hxc 0
    have h3 := abs_lt.1 (hwx 0)
    change 0 < (ψ x).1 1 + 1
    change (ψ x).1 1 = wx 0 - b 0 at h2
    rw [h2]
    linarith [h3.1]
  obtain ⟨φ, hφ, hxφ, hsub, hφc⟩ := Manifold.exists_chart_affine hψ Manifold.exchangeSide
    (WithLp.toLp 2 ![1, 0, -(3 / 4), 0] : EuclideanSpace ℝ (Fin (3 + 1))) hxψ h0 h1
  refine ⟨φ, hφ, hxφ, fun y hy => ?_⟩
  obtain ⟨hy0, w, hw, hwε, hyc⟩ := hψc y (hsub hy)
  have e2 : (φ y).1 2 = ((toProd y).1 : ℝ) - 3 / 4 := by
    rw [hφc y hy, ← hy0]
    change (ψ y).1 0 + -(3 / 4) = _
    ring
  have e3 : (φ y).1 3 = w 1 - b 1 := by
    rw [hφc y hy, ← hyc 1]
    change (ψ y).1 2 + 0 = _
    rw [add_zero]
    rfl
  have hlt : |w 1 - b 1| < 1 := (hwε 1).trans (by norm_num)
  have hq : (toProd y).2 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ↔ w 1 = b 1 := by
    rw [← hw, ← hb1]
    exact proj_apply_eq_iff hlt
  rw [mem_sideTorus, e2, e3, hq, sub_eq_zero, sub_eq_zero]

/-- The product of the segment with the coordinate circle `q₁ = 0, q₂ = 0` is a closed subset
of the cylinder. -/
theorem isClosed_cylinderOver_circle : IsClosed (cylinderOver (range (circle 0 0))) :=
  (isSmoothSubmanifold_cylinderOver (isSmoothSubmanifold_range_circle_zero 0)).1

/-- **The surface with two pieces is a smooth submanifold.**  The union of the product of the
segment with the coordinate circle `q₁ = 0, q₂ = 0` and the two-torus `t = 3/4, q₁ = 1/2` is a
smooth submanifold of codimension two of the cylinder: around a point of one piece, a chart
adapted to that piece is restricted to the complement of the other piece, which is closed. -/
theorem isSmoothSubmanifold_union_sideTorus :
    IsSmoothSubmanifold (𝓡∂ (3 + 1)) (cylinderOver (range (circle 0 0)) ∪ sideTorus) := by
  have hK := isSmoothSubmanifold_cylinderOver (isSmoothSubmanifold_range_circle_zero 0)
  refine ⟨hK.1.union isClosed_sideTorus, fun x hx => ?_⟩
  rcases hx with hx | hx
  · obtain ⟨φ, hφ, hxφ, hφc⟩ := hK.2 x hx
    refine ⟨φ.restr sideTorusᶜ, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ (3 + 1))) hφ
      isClosed_sideTorus.isOpen_compl, ?_, fun y hy => ?_⟩
    · rw [OpenPartialHomeomorph.restr_source, isClosed_sideTorus.isOpen_compl.interior_eq]
      exact ⟨hxφ, fun hs => disjoint_left.1 disjoint_cylinderOver_sideTorus hx hs⟩
    · rw [OpenPartialHomeomorph.restr_source, isClosed_sideTorus.isOpen_compl.interior_eq] at hy
      change _ ↔ ∀ i : Fin (3 + 1), 3 + 1 ≤ i.val + 2 → (𝓡∂ (3 + 1)) (φ y) i = 0
      rw [← hφc y hy.1]
      exact ⟨fun h => h.resolve_right hy.2, Or.inl⟩
  · obtain ⟨φ, hφ, hxφ, hφc⟩ := exists_chart_sideTorus hx
    refine ⟨φ.restr (cylinderOver (range (circle 0 0)))ᶜ,
      restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ (3 + 1))) hφ hK.1.isOpen_compl, ?_,
      fun y hy => ?_⟩
    · rw [OpenPartialHomeomorph.restr_source, hK.1.isOpen_compl.interior_eq]
      exact ⟨hxφ, fun hs => disjoint_left.1 disjoint_cylinderOver_sideTorus hs hx⟩
    · rw [OpenPartialHomeomorph.restr_source, hK.1.isOpen_compl.interior_eq] at hy
      have h1 : y ∈ cylinderOver (range (circle 0 0)) ∪ sideTorus ↔ y ∈ sideTorus :=
        ⟨fun h => h.resolve_left hy.2, Or.inr⟩
      rw [h1, hφc y hy.1]
      change _ ↔ ∀ i : Fin (3 + 1), 3 + 1 ≤ i.val + 2 → (φ y).1 i = 0
      simp [Fin.forall_fin_succ]

/-- **Charts adapted to the surface with two pieces and the vertical arc.**  Around every point
of the vertical arc through the origin of the torus there is a chart of the cylinder in which
the union of the product surface `[0, 1] × {q₁ = 0, q₂ = 0}` and the two-torus
`t = 3/4, q₁ = 1/2` is cut out by the vanishing of the last two coordinates, and the arc by the
vanishing of the last three: a chart adapted to the product surface and the arc, restricted to
the complement of the two-torus. -/
theorem exists_chart_arc_union_sideTorus (t : unitInterval) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 (FlatTorus 3)),
      arc (proj 0) t ∈ φ.source ∧
      ∀ y ∈ φ.source,
        (y ∈ cylinderOver (range (circle 0 0)) ∪ sideTorus ↔
          (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
        (y ∈ range (arc (proj 0)) ↔ (φ y).1 1 = 0 ∧ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) := by
  obtain ⟨p, hpt⟩ : ∃ p : Space 3 (FlatTorus 3), arc (proj 0) t = p := ⟨_, rfl⟩
  have hp : (toProd p).2 = proj 0 := mem_range_arc.1 ⟨t, hpt⟩
  have hmem : p ∈ cylinderOver (range (circle 0 0)) := by
    rw [mem_cylinderOver, hp]
    exact proj_mem_range_circle 0 0
  obtain ⟨φ, hφ, hpφ, hφc⟩ := exists_chart_arc p
  refine ⟨φ.restr sideTorusᶜ, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ (3 + 1))) hφ
    isClosed_sideTorus.isOpen_compl, ?_, fun y hy => ?_⟩
  · rw [hpt, OpenPartialHomeomorph.restr_source, isClosed_sideTorus.isOpen_compl.interior_eq]
    exact ⟨hpφ, fun hs => disjoint_left.1 disjoint_cylinderOver_sideTorus hmem hs⟩
  · rw [OpenPartialHomeomorph.restr_source, isClosed_sideTorus.isOpen_compl.interior_eq] at hy
    obtain ⟨h1, h2⟩ := hφc y hy.1
    rw [hp] at h1 h2
    refine ⟨?_, ?_⟩
    · have h3 : y ∈ cylinderOver (range (circle 0 0)) ∪ sideTorus ↔
          y ∈ cylinderOver (range (circle 0 0)) := ⟨fun h => h.resolve_right hy.2, Or.inl⟩
      rw [h3, mem_cylinderOver, range_circle_zero]
      exact h1
    · rw [mem_range_arc]
      exact h2

/-- The product of the segment with a coordinate circle in the first direction is connected. -/
theorem isConnected_cylinderOver (a : EuclideanSpace ℝ (Fin 3)) :
    IsConnected (cylinderOver (range (circle 0 a))) := by
  have himg : cylinderOver (range (circle 0 a)) =
      (fun z : Icc (0 : ℝ) 1 × ℝ => (ofProd (z.1, curve 0 a z.2) : Space 3 (FlatTorus 3))) ''
        univ := by
    ext p
    rw [mem_cylinderOver, range_circle, ← range_curve, image_univ]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨((toProd p).1, s), by
        change ofProd ((toProd p).1, curve 0 a s) = p
        rw [hs]
        exact (Manifold.ModelChange.equiv _ (Icc (0 : ℝ) 1 × FlatTorus 3) _).apply_symm_apply p⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.2, rfl⟩
  rw [himg]
  refine isConnected_univ.image _ (Continuous.continuousOn ?_)
  exact (Manifold.ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × FlatTorus 3) _).continuous.comp
    (continuous_fst.prodMk ((contMDiff_curve 0 a).continuous.comp continuous_snd))

/-- **The surface with two pieces is not connected.**  The union of the product of the segment
with the coordinate circle `q₁ = 0, q₂ = 0` and the two-torus `t = 3/4, q₁ = 1/2` is the union
of two disjoint nonempty closed sets. -/
theorem not_isPreconnected_union_sideTorus :
    ¬ IsPreconnected (cylinderOver (range (circle 0 0)) ∪ sideTorus) := by
  intro h
  obtain ⟨p, hp⟩ := (isConnected_cylinderOver 0).nonempty
  obtain ⟨q, hq⟩ := sideTorus_nonempty
  obtain ⟨z, -, hz1, hz2⟩ := (isPreconnected_closed_iff.1 h) _ _ isClosed_cylinderOver_circle
    isClosed_sideTorus Subset.rfl ⟨p, Or.inl hp, hp⟩ ⟨q, Or.inr hq, hq⟩
  exact disjoint_left.1 disjoint_cylinderOver_sideTorus hz1 hz2

end InstantonFloer.TorusAxis
