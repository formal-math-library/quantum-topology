/-
The Heisenberg nilmanifold, its fundamental group and the circle over the first coordinate axis.
-/
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic

/-!
# The Heisenberg nilmanifold

The integral Heisenberg group acts freely and properly discontinuously on `ℝ³`; the quotient is
a closed 3-manifold, the Heisenberg nilmanifold, whose fundamental group is therefore (the
opposite of) the integral Heisenberg group, a group that is not commutative.

The circle covered by the first coordinate axis carries the class `(1, 0, 0)`, which is not
central: this is the source of subsets whose fundamental group has a non-normal image.

## Main definitions and results

* `HeisenbergInt`: the integral Heisenberg group, and its action on `ℝ × ℝ × ℝ`.
* `HeisenbergNilmanifold`: the quotient, with the covering map `HeisenbergNilmanifold.proj`.
* `HeisenbergNilmanifold.fundamentalGroupEquiv`: its fundamental group.
* `HeisenbergNilmanifold.circle`, `HeisenbergNilmanifold.circleLoop`: the circle covered by the
  first coordinate axis and the loop around it.
* `HeisenbergNilmanifold.fundamentalGroupEquiv_circleLoop`: the class of that loop is `(1, 0, 0)`.
-/

open Topology unitInterval

/-- The integral Heisenberg group: triples of integers with the multiplication
`(a, b, c) * (a', b', c') = (a + a', b + b', c + c' + a * b')`. -/
@[ext] structure HeisenbergInt where
  /-- The first coordinate. -/
  a : ℤ
  /-- The second coordinate. -/
  b : ℤ
  /-- The central coordinate. -/
  c : ℤ

namespace HeisenbergInt

/-- The multiplication `(a, b, c) * (a', b', c') = (a + a', b + b', c + c' + a * b')`. -/
instance instMul : Mul HeisenbergInt :=
  ⟨fun g h => ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b⟩⟩

/-- The unit `(0, 0, 0)`. -/
instance instOne : One HeisenbergInt := ⟨⟨0, 0, 0⟩⟩

/-- The inverse `(a, b, c)⁻¹ = (-a, -b, -c + a * b)`. -/
instance instInv : Inv HeisenbergInt := ⟨fun g => ⟨-g.a, -g.b, -g.c + g.a * g.b⟩⟩

/-- The first coordinate of a product. -/
theorem mul_a (g h : HeisenbergInt) : (g * h).a = g.a + h.a := rfl

/-- The second coordinate of a product. -/
theorem mul_b (g h : HeisenbergInt) : (g * h).b = g.b + h.b := rfl

/-- The central coordinate of a product. -/
theorem mul_c (g h : HeisenbergInt) : (g * h).c = g.c + h.c + g.a * h.b := rfl

/-- The first coordinate of the unit. -/
theorem one_a : (1 : HeisenbergInt).a = 0 := rfl

/-- The second coordinate of the unit. -/
theorem one_b : (1 : HeisenbergInt).b = 0 := rfl

/-- The central coordinate of the unit. -/
theorem one_c : (1 : HeisenbergInt).c = 0 := rfl

/-- The first coordinate of an inverse. -/
theorem inv_a (g : HeisenbergInt) : g⁻¹.a = -g.a := rfl

/-- The second coordinate of an inverse. -/
theorem inv_b (g : HeisenbergInt) : g⁻¹.b = -g.b := rfl

/-- The central coordinate of an inverse. -/
theorem inv_c (g : HeisenbergInt) : g⁻¹.c = -g.c + g.a * g.b := rfl

/-- The integral Heisenberg group is a group. -/
instance instGroup : Group HeisenbergInt :=
  Group.ofLeftAxioms
    (fun g h k => by
      ext <;> simp only [mul_a, mul_b, mul_c] <;> ring)
    (fun g => by
      ext <;> simp only [mul_a, mul_b, mul_c, one_a, one_b, one_c] <;> ring)
    (fun g => by
      ext <;> simp only [mul_a, mul_b, mul_c, inv_a, inv_b, inv_c, one_a, one_b, one_c] <;> ring)

/-- The integral Heisenberg group acts on `ℝ³` by
`(a, b, c) • (x, y, z) = (x + a, y + b, z + c + a * y)`. -/
instance instSMul : SMul HeisenbergInt (ℝ × ℝ × ℝ) :=
  ⟨fun g v => (v.1 + g.a, v.2.1 + g.b, v.2.2 + g.c + g.a * v.2.1)⟩

/-- The formula for the action of the integral Heisenberg group on `ℝ³`. -/
theorem smul_def (g : HeisenbergInt) (v : ℝ × ℝ × ℝ) :
    g • v = (v.1 + g.a, v.2.1 + g.b, v.2.2 + g.c + g.a * v.2.1) := rfl

/-- The formula `smul_def` defines an action of the integral Heisenberg group on `ℝ³`. -/
instance instMulAction : MulAction HeisenbergInt (ℝ × ℝ × ℝ) where
  one_smul v := by
    rw [smul_def]
    simp [one_a, one_b, one_c]
  mul_smul g h v := by
    simp only [smul_def, mul_a, mul_b, mul_c, Int.cast_add, Int.cast_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

end HeisenbergInt

/-- The Heisenberg nilmanifold: the quotient of `ℝ³` by the action of the integral Heisenberg
group. -/
abbrev HeisenbergNilmanifold : Type :=
  Quotient (MulAction.orbitRel HeisenbergInt (ℝ × ℝ × ℝ))

namespace HeisenbergNilmanifold

open HeisenbergInt

/-- The quotient map from `ℝ³` onto the Heisenberg nilmanifold. -/
def proj : ℝ × ℝ × ℝ → HeisenbergNilmanifold := Quotient.mk _

/-- An integer of absolute value less than one is zero. -/
theorem int_eq_zero_of_abs_lt {n : ℤ} (h : |(n : ℝ)| < 1) : n = 0 := by
  have : |n| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.1 this

/-- The quotient map onto the Heisenberg nilmanifold is a covering map with group the integral
Heisenberg group. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap proj HeisenbergInt where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul g := by
    show Continuous fun v : ℝ × ℝ × ℝ => g • v
    simp only [smul_def]
    fun_prop
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := by
    refine ⟨Metric.ball e (1 / 4), Metric.ball_mem_nhds e (by norm_num), ?_⟩
    rintro g ⟨v, ⟨u, hu, rfl⟩, hv⟩
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hu hv
    simp only [smul_def, Real.dist_eq] at hu hv
    obtain ⟨hu1, hu2, hu3⟩ := hu
    obtain ⟨hv1, hv2, hv3⟩ := hv
    rw [abs_lt] at hu1 hu2 hu3 hv1 hv2 hv3
    have ha : g.a = 0 := int_eq_zero_of_abs_lt (by rw [abs_lt]; constructor <;> linarith)
    have hb : g.b = 0 := int_eq_zero_of_abs_lt (by rw [abs_lt]; constructor <;> linarith)
    rw [ha] at hv3
    simp only [Int.cast_zero, zero_mul, add_zero] at hv3
    have hc : g.c = 0 := int_eq_zero_of_abs_lt (by rw [abs_lt]; constructor <;> linarith)
    ext
    · rw [ha, one_a]
    · rw [hb, one_b]
    · rw [hc, one_c]

/-- The quotient map onto the Heisenberg nilmanifold is continuous. -/
theorem continuous_proj : Continuous proj := isQuotientCoveringMap_proj.continuous

/-- Points of one orbit have the same image in the Heisenberg nilmanifold. -/
theorem proj_smul (g : HeisenbergInt) (v : ℝ × ℝ × ℝ) : proj (g • v) = proj v :=
  isQuotientCoveringMap_proj.map_smul g

/-- Two points of `ℝ³` have the same image in the Heisenberg nilmanifold exactly when they lie in
one orbit. -/
theorem proj_eq_proj_iff {v w : ℝ × ℝ × ℝ} : proj v = proj w ↔ ∃ g : HeisenbergInt, g • w = v :=
  isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit

/-- The base point of the Heisenberg nilmanifold: the image of the origin. -/
def base : HeisenbergNilmanifold := proj 0

/-- The fundamental group of the Heisenberg nilmanifold is the opposite of the integral
Heisenberg group. -/
noncomputable def fundamentalGroupEquiv :
    FundamentalGroup HeisenbergNilmanifold base ≃* HeisenbergIntᵐᵒᵖ :=
  isQuotientCoveringMap_proj.fundamentalGroupEquiv (⟨0, rfl⟩ : proj ⁻¹' {base})

/-- The class of a loop at the base point corresponds to the group element that carries the
origin to the end point of the lift of the loop starting at the origin. -/
theorem fundamentalGroupEquiv_eq_op_iff (γ : Path base base) (g : HeisenbergInt) :
    fundamentalGroupEquiv (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        MulOpposite.op g ↔
      g • (0 : ℝ × ℝ × ℝ) = isQuotientCoveringMap_proj.isCoveringMap.liftPath γ 0 γ.source 1 :=
  isQuotientCoveringMap_proj.fundamentalGroupToMulOpposite_apply_eq_Iff

/-- A continuous real function on the unit interval with integer values that vanishes at `0`
vanishes identically. -/
theorem eq_zero_of_continuous_of_int {f : I → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    (hint : ∀ t, ∃ n : ℤ, f t = n) (t : I) : f t = 0 := by
  choose n hn using hint
  have hcont : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    exact (continuous_congr hn).1 hf
  have h := PreconnectedSpace.constant inferInstance hcont (x := t) (y := 0)
  rw [hn t, h, ← hn 0, h0]

/-- The circle in the Heisenberg nilmanifold covered by the first coordinate axis of `ℝ³`. -/
def circle : Set HeisenbergNilmanifold := proj '' {v | v.2.1 = 0 ∧ v.2.2 = 0}

/-- The base point lies on the circle. -/
theorem base_mem_circle : base ∈ circle := ⟨0, ⟨rfl, rfl⟩, rfl⟩

/-- The base point, as a point of the circle. -/
abbrev circleBase : circle := ⟨base, base_mem_circle⟩

/-- The loop that runs once around the circle: the image of the segment from the origin to
`(1, 0, 0)`. -/
def circleLoop : Path circleBase circleBase where
  toFun t := ⟨proj ((t : ℝ), 0, 0), ⟨((t : ℝ), 0, 0), ⟨rfl, rfl⟩, rfl⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_proj.comp ?_) _
    fun_prop
  source' := by
    apply Subtype.ext
    show proj (((0 : I) : ℝ), 0, 0) = proj 0
    simp
    rfl
  target' := by
    apply Subtype.ext
    show proj (((1 : I) : ℝ), 0, 0) = proj 0
    rw [← proj_smul ⟨1, 0, 0⟩ 0, smul_def]
    simp

/-- The class of the loop around the circle is the element `(1, 0, 0)`. -/
theorem fundamentalGroupEquiv_circleLoop :
    fundamentalGroupEquiv (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (circleLoop.map continuous_subtype_val))) =
      MulOpposite.op ⟨1, 0, 0⟩ := by
  rw [fundamentalGroupEquiv_eq_op_iff]
  have h : (⟨fun t : I => ((t : ℝ), (0 : ℝ), (0 : ℝ)), by fun_prop⟩ : C(I, ℝ × ℝ × ℝ)) =
      isQuotientCoveringMap_proj.isCoveringMap.liftPath
        (circleLoop.map continuous_subtype_val) 0 (circleLoop.map continuous_subtype_val).source :=
    (isQuotientCoveringMap_proj.isCoveringMap.eq_liftPath_iff' _).2
      ⟨rfl, by
        show (((0 : I) : ℝ), (0 : ℝ), (0 : ℝ)) = 0
        simp⟩
  rw [← h, smul_def]
  simp

end HeisenbergNilmanifold
