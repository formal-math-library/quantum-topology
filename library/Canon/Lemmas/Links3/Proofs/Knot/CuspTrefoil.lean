import Canon.Lemmas.Links3.Covering.PolynomialRoots
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.TubeCoordinates
import Canon.Published3.Knot.MilnorMap
import Canon.Published3.Knot.TorusKnotOfRadii

/-!
# The trefoil as the link of a cusp

Some proofs use the trefoil `t ↦ (4/5 ζ², 3/5 ζ³)` of the 3-sphere, the covering of the complement
of the cuspidal curve by the roots of a cubic, and the angle of the equation of the trefoil. They
are the official torus knot on the torus of these radii, the official covering of an algebraic
function and the official Milnor map of a polynomial.
-/

noncomputable section

open Canon Canon.KnotExample Canon.SphereThree Metric Polynomial
open scoped Real

namespace Published3.Links.CuspTrefoil

/-- **The trefoil.** The curve `t ↦ (4/5 ζ², 3/5 ζ³)`, where `ζ = exp (2πit)`, is the official torus
knot of type `(3, 2)` on the torus with the radii `4/5` and `3/5`, run with period one. -/
theorem trefoilPoint_agreement (h : IsCoprime (3 : ℤ) 2) (t : ℝ) :
    trefoilPoint t = torusKnotOfRadii 3 2 h (4 / 5) (3 / 5) (by norm_num) (by norm_num)
      (by norm_num) 0 (2 * π * t) := by
  refine Subtype.ext ?_
  show _ = Knot.torusPoint (4 / 5) (3 / 5) ((2 : ℤ) * (2 * π * t)) ((3 : ℤ) * (2 * π * t))
  have h2 : ((2 : ℤ) : ℝ) * (2 * π * t) = 2 * π * (2 * t) := by push_cast; ring
  have h3 : ((3 : ℤ) : ℝ) * (2 * π * t) = 2 * π * (3 * t) := by push_cast; ring
  rw [h2, h3]
  rfl

/-- The cubic `X³ - 3zX + 2w` with the parameter `(z, w)`. -/
def cubic (b : ℂ × ℂ) : ℂ[X] := X ^ 3 - C (3 * b.1) * X + C (2 * b.2)

/-- The degree of the cubic. -/
theorem natDegree_cubic (b : ℂ × ℂ) : (cubic b).natDegree = 3 := by
  unfold cubic
  compute_degree!

/-- The values of the cubic. -/
theorem eval_cubic (b : ℂ × ℂ) (x : ℂ) :
    (cubic b).eval x = x ^ 3 - 3 * b.1 * x + 2 * b.2 := by
  simp [cubic]

/-- The values of the derivative of the cubic. -/
theorem eval_derivative_cubic (b : ℂ × ℂ) (x : ℂ) :
    (derivative (cubic b)).eval x = 3 * (x ^ 2 - b.1) := by
  simp [cubic]
  ring

/-- The cuspidal curve is the singular set of the three-valued algebraic function given by the
cubic. -/
theorem singularSet_cubic : AlgebraicFunction.singularSet cubic 3 = cuspCurve := by
  ext b
  have h0 : cubic b ≠ 0 := fun h => by simpa [h] using natDegree_cubic b
  constructor
  · intro hb
    by_contra hc
    refine hb ?_
    have hn : (cubic b).roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun x => by
      by_contra hx
      rw [not_le, count_roots, one_lt_rootMultiplicity_iff_isRoot h0, IsRoot.def, IsRoot.def,
        eval_cubic, eval_derivative_cubic] at hx
      have h1 : b.1 = x ^ 2 := by linear_combination -hx.2 / 3
      refine hc ⟨x, Prod.ext h1.symm ?_⟩
      simp only
      linear_combination -hx.1 / 2 - 3 / 2 * x * h1
    have hs : {w : ℂ | (cubic b).eval w = 0} = ((cubic b).roots.toFinset : Set ℂ) := by
      ext w
      simp [h0]
    rw [hs, Set.encard_coe_eq_coe_finsetCard, Multiset.toFinset_card_of_nodup hn,
      IsAlgClosed.card_roots_eq_natDegree, natDegree_cubic]
  · rintro ⟨x, rfl⟩ h
    refine AlgebraicFunction.eval_derivative_ne_zero (w := x) (p := cubic) (n := 3) (not_not.2 h)
      (natDegree_cubic _).le ?_ ?_
    · rw [eval_cubic]
      ring
    · rw [eval_derivative_cubic]
      ring

/-- A pair of a parameter and a root is determined by the root and the first parameter. -/
theorem cubicMap_of_eval {b : ℂ × ℂ} {x : ℂ} (h : (cubic b).eval x = 0) :
    cubicMap (x, b.1) = b := by
  rw [eval_cubic] at h
  refine Prod.ext rfl ?_
  simp only [cubicMap]
  linear_combination -h / 2

/-- The first entry of a pair is a root of the cubic with the parameters of the pair. -/
theorem eval_cubicMap (y : ℂ × ℂ) : (cubic (cubicMap y)).eval y.1 = 0 := by
  rw [eval_cubic]
  simp only [cubicMap]
  ring

/-- **The covering by the roots of the cubic.** The covering of the complement of the cuspidal curve
is the official root covering of the algebraic function given by the cubic: a homeomorphism over
that complement sends the pair of a parameter `(z, w)` and a root `x` to `(x, z)`. -/
theorem cubicCover_agreement :
    ∃ e : {x : (ℂ × ℂ) × ℂ // x.1 ∉ AlgebraicFunction.singularSet cubic 3 ∧
        (cubic x.1).eval x.2 = 0} ≃ₜ ↥(cubicMap ⁻¹' cuspCurveᶜ),
      (∀ x, (e x).1 = (x.1.2, x.1.1.1)) ∧
        ∀ x, (cubicCover (e x)).1 = (AlgebraicFunction.rootCovering cubic 3 x).1 := by
  refine ⟨⟨⟨fun x => ⟨(x.1.2, x.1.1.1), ?_⟩, fun y => ⟨(cubicMap y.1, y.1.1), ?_, eval_cubicMap _⟩,
    fun x => ?_, fun y => rfl⟩, ?_, ?_⟩, fun x => rfl, fun x => cubicMap_of_eval x.2.2⟩
  · rw [Set.mem_preimage, cubicMap_of_eval x.2.2, ← singularSet_cubic]
    exact x.2.1
  · rw [singularSet_cubic]
    exact y.2
  · exact Subtype.ext (Prod.ext (cubicMap_of_eval x.2.2) rfl)
  · exact (by fun_prop : Continuous fun x : {x : (ℂ × ℂ) × ℂ //
      x.1 ∉ AlgebraicFunction.singularSet cubic 3 ∧ (cubic x.1).eval x.2 = 0} =>
        (x.1.2, x.1.1.1)).subtype_mk _
  · exact ((continuous_cubicMap.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val)).subtype_mk _

/-- The equation `(5/3 w)² - (5/4 z)³` of the trefoil, as a polynomial in two variables. -/
def cusp : MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.C (5 / 3) * MvPolynomial.X 1) ^ 2 - (MvPolynomial.C (5 / 4) * MvPolynomial.X 0) ^ 3

/-- The point of the unit sphere of `ℂ²` with the complex coordinates of a point of the unit sphere
of `ℝ⁴`, as a bijection. -/
def complexSphere : SphereThree ≃ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 where
  toFun q := ⟨!₂[firstCoord q, secondCoord q], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simpa [Complex.normSq_eq_norm_sq] using normSq_firstCoord_add q⟩
  invFun z := ofCoords (z.1 0) (z.1 1) (by
    have h := mem_sphere_zero_iff_norm.1 z.2
    rwa [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq] at h)
  left_inv q := ext_coord (firstCoord_ofCoords _ _ _) (secondCoord_ofCoords _ _ _)
  right_inv z := by
    ext i
    fin_cases i
    exacts [firstCoord_ofCoords _ _ _, secondCoord_ofCoords _ _ _]

/-- The bijection of the two spheres is continuous. -/
theorem continuous_complexSphere : Continuous complexSphere := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  exacts [continuous_firstCoord, continuous_secondCoord]

/-- The polynomial takes the values of the equation of the trefoil. -/
theorem eval_cusp (q : SphereThree) :
    MvPolynomial.eval (complexSphere q).1 cusp = cuspEquation q := by
  simp [cusp, complexSphere, cuspEquation]

/-- **The angle of the equation of the trefoil.** It is the official Milnor map of the polynomial
`(5/3 w)² - (5/4 z)³` on the unit sphere of `ℂ²`, where the trefoil is the set of the zeros. -/
theorem cuspAngle_agreement :
    ∃ e : ↥(tubeCore trefoilTube)ᶜ ≃ₜ {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
        MvPolynomial.eval z.1 cusp ≠ 0},
      (∀ q, (e q).1.1 = !₂[firstCoord q.1, secondCoord q.1]) ∧
        ∀ q, cuspAngle q = milnorMap cusp 1 (e q) := by
  refine ⟨(continuous_complexSphere.homeoOfEquivCompactToT2).subtype fun q => ?_, fun q => rfl,
    fun q => Circle.ext ?_⟩
  · show q ∉ tubeCore trefoilTube ↔ MvPolynomial.eval (complexSphere q).1 cusp ≠ 0
    rw [eval_cusp, Ne, cuspEquation_eq_zero_iff, tubeCore_trefoilTube]
  · show cuspEquation q.1 / _ = MvPolynomial.eval (complexSphere q.1).1 cusp / _
    rw [← eval_cusp]
    rfl

end Published3.Links.CuspTrefoil
