/-
The Clifford annulus in the exterior of the trefoil: its width and the winding map along it.
-/
import Canon.Lemmas.Knot.TorusKnotWinding

/-!
# The Clifford annulus of the trefoil

The trefoil `T(2, 3)` lies on the Clifford torus of the 3-sphere, and the tubes
`Knot.TorusKnotTube.tube 2 3 h k` of the trefoil cut the Clifford torus along two curves parallel
to the knot.  The part of the Clifford torus outside the open tube is an annulus, the *cabling
annulus* of the trefoil.  In the coordinates `Knot.TorusKnotTube.polar 2 3` of the sphere near the
Clifford torus, `(t, c + i s) ↦ (cos (π/4 - s) e^{i(3t - 2c)}, sin (π/4 - s) e^{i(2t + 3c)})`, the
Clifford torus is `s = 0`, two points `(t, c)` and `(t', c')` of it coincide exactly when
`(t' - t, c' - c)` lies in a lattice whose second coordinates are the multiples of `2π/13`, the
knot is `c ∈ (2π/13) ℤ`, and the tube has radius `ε/√2` in the coordinate `c + i s`.  So the annulus
is the set of the points `polar 2 3 (t, c)` with `ε/√2 ≤ c ≤ 2π/13 - ε/√2`.

## Main results

* `Knot.TorusKnotTube.annulusPos`: the affine parametrisation of the interval
  `[ε/√2, 2π/13 - ε/√2]` by `[0, 1]`.
* `Knot.TorusKnotTube.milnorFun_polar`: the function `milnorFun` in the coordinates of the sphere
  near the Clifford torus.
* `Knot.TorusKnotTube.exists_windingMap_annulus`: a map of the exterior of the trefoil to the
  circle which, along the annulus, is the sixth power of the circle coordinate times a function
  of the position across the annulus.
-/

open scoped Manifold ContDiff
open Set Metric Real unitInterval

noncomputable section

namespace Knot.TorusKnotTube

/-- The position across the Clifford annulus of the trefoil: the displacement `c` along the
Clifford torus, from `ε/√2` on one boundary circle (`u = 0`) to `2π/13 - ε/√2` on the other
(`u = 1`). -/
def annulusPos (u : ℝ) : ℝ :=
  (1 - u) * (eps 2 3 / √2) + u * (2 * π / 13 - eps 2 3 / √2)

/-- The position across the annulus at the first boundary circle. -/
theorem annulusPos_zero : annulusPos 0 = eps 2 3 / √2 := by
  simp [annulusPos]

/-- The position across the annulus at the second boundary circle. -/
theorem annulusPos_one : annulusPos 1 = 2 * π / 13 - eps 2 3 / √2 := by
  simp [annulusPos]

/-- The position across the annulus depends continuously on the parameter. -/
theorem continuous_annulusPos : Continuous annulusPos := by
  unfold annulusPos
  fun_prop

/-- The radius of the tube of the trefoil, in the coordinate `c + i s`, is positive. -/
theorem eps_div_sqrt_two_pos : 0 < eps 2 3 / √2 :=
  div_pos (eps_pos 2 3) (by positivity)

/-- The tube of the trefoil is thin: twice its radius is less than the distance `2π/13` between
neighbouring strands of the knot on the Clifford torus. -/
theorem eps_div_sqrt_two_lt : eps 2 3 / √2 < π / 13 := by
  have h1 : eps 2 3 / √2 ≤ eps 2 3 :=
    div_le_self (eps_pos 2 3).le (Real.one_le_sqrt.2 (by norm_num))
  have h2 : eps 2 3 = 1 / 28 := by
    unfold eps
    norm_num
  have h3 := Real.two_le_pi
  have h4 : (1 : ℝ) / 28 < π / 13 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  linarith

/-- The position across the annulus stays between the two boundary circles. -/
theorem annulusPos_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    annulusPos u ∈ Icc (eps 2 3 / √2) (2 * π / 13 - eps 2 3 / √2) := by
  have h := eps_div_sqrt_two_lt
  obtain ⟨h0, h1⟩ := hu
  unfold annulusPos
  constructor
  · nlinarith
  · nlinarith

/-- The position across the annulus is positive. -/
theorem annulusPos_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 < annulusPos u :=
  lt_of_lt_of_le eps_div_sqrt_two_pos (annulusPos_mem_Icc hu).1

/-- The position across the annulus is less than the distance `2π/13` between neighbouring
strands of the knot. -/
theorem annulusPos_lt {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : annulusPos u < 2 * π / 13 :=
  lt_of_le_of_lt (annulusPos_mem_Icc hu).2 (by linarith [eps_div_sqrt_two_pos])

/-- The function `milnorFun` in the coordinates of the sphere near the Clifford torus: `e^{ipqt}`
times a function of the coordinate `c + i s`. -/
theorem milnorFun_polar (p q : ℤ) (t : ℝ) (ζ : ℂ) :
    milnorFun p q (polar p q (t, ζ)) = Complex.exp (p * q * t * Complex.I) * coreFun p q ζ := by
  unfold polar coreFun
  rw [milnorFun_torusPoint, mul_sub]
  congr 1
  · rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- The exterior of a tube of a torus knot lies in the complement of the knot. -/
theorem exterior_subset_compl_range (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) :
    (tube p q h k).exterior ⊆ (range (torusKnot p q h 0))ᶜ := by
  rintro x hx ⟨t, rfl⟩
  refine hx (mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, by simp⟩, ?_⟩)
  exact (tube p q h k).core 0 t

/-- **The winding map along the Clifford annulus of the trefoil.**  There is a continuous map `ρ`
of the exterior of the trefoil to the circle whose value at the point of the Clifford annulus
with circle coordinate `t` and position `u` across the annulus is `e^{6it} g(u)`, for a continuous
function `g` of the position: the direction of the function `milnorFun`, whose values there are
`e^{6it} (e^{-4ic} - e^{9ic})`. -/
theorem exists_windingMap_annulus (h : Int.gcd 2 3 = 1) (k : ℤ) :
    ∃ (ρ : C(↥(tube 2 3 h k).exterior, Circle)) (g : C(I, Circle)),
      ∀ (x : ↥(tube 2 3 h k).exterior) (t : ℝ) (u : I),
        ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
          polar 2 3 (t, ((annulusPos u : ℝ) : ℂ)) → ρ x = Circle.exp t ^ (6 : ℤ) * g u := by
  have hne : ∀ u : I, coreFun 2 3 ((annulusPos u : ℝ) : ℂ) ≠ 0 := by
    intro u
    refine coreFun_ofReal_ne_zero (Or.inl (by norm_num)) (annulusPos_pos u.2) ?_
    have := annulusPos_lt u.2
    push_cast
    linarith
  have hcont : Continuous fun u : I => coreFun 2 3 ((annulusPos u : ℝ) : ℂ) :=
    ((contDiff_coreFun 2 3).continuous).comp
      (Complex.continuous_ofReal.comp (continuous_annulusPos.comp continuous_subtype_val))
  let ι : C(↥(tube 2 3 h k).exterior, ↥(range (torusKnot 2 3 h 0))ᶜ) :=
    ⟨Set.inclusion (exterior_subset_compl_range 2 3 h k), continuous_inclusion _⟩
  refine ⟨(windingMap 2 3 h).comp ι, Circle.unitVectorMap _ hcont hne, fun x t u hx => ?_⟩
  have hval : milnorFun 2 3 ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
      ((‖coreFun 2 3 ((annulusPos u : ℝ) : ℂ)‖ : ℝ) : ℂ) *
        ((Circle.exp t ^ (6 : ℤ) * Circle.unitVector _ (hne u) : Circle) : ℂ) := by
    rw [hx, milnorFun_polar, Circle.coe_mul, Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul,
      mul_left_comm, ← Circle.norm_mul_unitVector]
    congr 2
    push_cast
    ring
  obtain ⟨_, h2⟩ := Circle.eq_unitVector (norm_pos_iff.2 (hne u)) hval
  exact h2.symm

end Knot.TorusKnotTube
