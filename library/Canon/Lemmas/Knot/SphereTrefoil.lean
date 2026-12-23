/-
The trefoil on the Clifford torus of the 3-sphere is knotted.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.TrefoilLoops

/-!
# A knotted circle in the 3-sphere

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`.  The curve `s ↦ (s², s³) / √2`, `s` in the unit
circle, is a trefoil lying on the Clifford torus; in the coordinates `(z₁, z₂)` scaled by `√2` it
is the set of the points of the sphere with `z₁³ = z₂²`.

The cubic `X³ - 3 z₁ X + 2 z₂` has distinct roots exactly off that set, so the complement of the
curve maps to the space of cubics with distinct roots, over which the space of ordered roots is a
covering (`CubicCovering.isCoveringMapOn_coeffMap`).  Two explicit loops of the complement permute
the roots by a transposition and by a cyclic permutation, which do not commute; so the
fundamental group of the complement is not commutative, whereas that of the complement of a great
circle is infinite cyclic.

## Main results

* `Knot.SphereTrefoil.curve`: the trefoil curve, and `Knot.SphereTrefoil.tube`: an embedding of
  the solid torus `S¹ × D²` in the 3-sphere whose core circle is the trefoil curve.
* `Knot.SphereTrefoil.exists_mul_ne_mul_fundamentalGroup_compl_range_curve`: the fundamental group
  of the complement of the trefoil curve is not commutative.
* `Knot.SphereTrefoil.not_exists_homeomorph_image_range_curve`: no homeomorphism of the 3-sphere
  maps the trefoil curve onto the great circle `Sphere3.greatCircle`, the unknot.
* `Knot.SphereTrefoil.not_ambientIsotopic_range_curve_greatCircle`: the trefoil curve is not
  ambient isotopic to the unknot.
* `Knot.SphereTrefoil.range_curve_eq_setOf`, `Knot.SphereTrefoil.tube_image_setOf`: the trefoil
  curve, and the images under the tube of the curves `z ↦ (zⁿ, z / 2)` of the solid torus, as
  explicit subsets of the sphere.
-/

open Topology Set unitInterval CubicCovering CoveringLift

namespace Knot.SphereTrefoil

/-! ### Complex coordinates -/

/-- The first complex coordinate of a point of `ℝ⁴ = ℂ²`, scaled by `√2`. -/
noncomputable def zOne (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ⟨Real.sqrt 2 * x 0, Real.sqrt 2 * x 1⟩

/-- The second complex coordinate of a point of `ℝ⁴ = ℂ²`, scaled by `√2`. -/
noncomputable def zTwo (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ⟨Real.sqrt 2 * x 2, Real.sqrt 2 * x 3⟩

/-- The point of `ℝ⁴ = ℂ²` with scaled complex coordinates `a` and `b`. -/
noncomputable def pt (a b : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[a.re / Real.sqrt 2, a.im / Real.sqrt 2, b.re / Real.sqrt 2, b.im / Real.sqrt 2]

/-- The square root of `2` is not zero. -/
theorem sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'

/-- The square of the square root of `2`. -/
theorem sqrt_two_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- The first scaled coordinate of `pt a b` is `a`. -/
@[simp] theorem zOne_pt (a b : ℂ) : zOne (pt a b) = a := by
  have := sqrt_two_ne_zero
  apply Complex.ext <;> simp [zOne, pt] <;> field_simp

/-- The second scaled coordinate of `pt a b` is `b`. -/
@[simp] theorem zTwo_pt (a b : ℂ) : zTwo (pt a b) = b := by
  have := sqrt_two_ne_zero
  apply Complex.ext <;> simp [zTwo, pt] <;> field_simp

/-- A point of `ℝ⁴` is determined by its two scaled complex coordinates. -/
theorem pt_zOne_zTwo (x : EuclideanSpace ℝ (Fin 4)) : pt (zOne x) (zTwo x) = x := by
  have := sqrt_two_ne_zero
  ext i
  fin_cases i <;> simp [pt, zOne, zTwo]

/-- The first scaled coordinate is continuous. -/
theorem continuous_zOne : Continuous zOne := by
  have h : zOne = fun x : EuclideanSpace ℝ (Fin 4) =>
      Complex.equivRealProdCLM.symm (Real.sqrt 2 * x 0, Real.sqrt 2 * x 1) := by
    funext x
    rfl
  rw [h]
  fun_prop

/-- The second scaled coordinate is continuous. -/
theorem continuous_zTwo : Continuous zTwo := by
  have h : zTwo = fun x : EuclideanSpace ℝ (Fin 4) =>
      Complex.equivRealProdCLM.symm (Real.sqrt 2 * x 2, Real.sqrt 2 * x 3) := by
    funext x
    rfl
  rw [h]
  fun_prop

/-- The map `pt` is continuous. -/
theorem continuous_pt {T : Type*} [TopologicalSpace T] {a b : T → ℂ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun t => pt (a t) (b t) := by
  unfold pt
  fun_prop

/-- The squared norm of a point in terms of its scaled coordinates. -/
theorem two_mul_norm_sq (x : EuclideanSpace ℝ (Fin 4)) :
    2 * ‖x‖ ^ 2 = Complex.normSq (zOne x) + Complex.normSq (zTwo x) := by
  have h2 := sqrt_two_mul_self
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs, zOne, zTwo, Complex.normSq_mk]
  nlinarith [h2]

/-- The norm of `pt a b`. -/
theorem norm_pt_eq_one {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 2) : ‖pt a b‖ = 1 := by
  have h1 := two_mul_norm_sq (pt a b)
  rw [zOne_pt, zTwo_pt, h] at h1
  have h2 : ‖pt a b‖ ^ 2 = 1 := by linarith
  nlinarith [norm_nonneg (pt a b)]

/-! ### The trefoil curve -/

/-- On the unit sphere the squared moduli of the scaled coordinates add up to `2`. -/
theorem normSq_add_normSq (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Complex.normSq (zOne x) + Complex.normSq (zTwo x) = 2 := by
  rw [← two_mul_norm_sq, mem_sphere_zero_iff_norm.1 x.2]
  norm_num

/-- The coefficients `(a, b) = (-3 z₁, 2 z₂)` of the cubic `X³ + a X + b` attached to a point of
`ℂ²`, in the scaled coordinates. -/
noncomputable def coeff (x : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ := (-3 * zOne x, 2 * zTwo x)

/-- The coefficient map is continuous. -/
theorem continuous_coeff : Continuous coeff :=
  (continuous_const.mul continuous_zOne).prodMk (continuous_const.mul continuous_zTwo)

/-- The cubic attached to a point has distinct roots unless `z₁³ = z₂²`. -/
theorem coeff_mem_base_iff (x : EuclideanSpace ℝ (Fin 4)) :
    coeff x ∈ base ↔ zOne x ^ 3 ≠ zTwo x ^ 2 := by
  have h : 4 * (coeff x).1 ^ 3 + 27 * (coeff x).2 ^ 2 = 108 * (zTwo x ^ 2 - zOne x ^ 3) := by
    simp only [coeff]
    ring
  change 4 * (coeff x).1 ^ 3 + 27 * (coeff x).2 ^ 2 ≠ 0 ↔ _
  rw [h]
  constructor
  · intro h1 h2
    apply h1
    rw [h2]
    ring
  · intro h1 h2
    apply h1
    have h3 : zTwo x ^ 2 - zOne x ^ 3 = 0 := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · norm_num at h4
      · exact h4
    linear_combination -h3

/-- The trefoil curve on the Clifford torus of the 3-sphere: `s ↦ (s², s³) / √2`. -/
noncomputable def curve (s : Circle) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨pt ((s : ℂ) ^ 2) ((s : ℂ) ^ 3), by
    rw [mem_sphere_zero_iff_norm]
    apply norm_pt_eq_one
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_pow, norm_pow, Circle.norm_coe]
    norm_num⟩

/-- The first scaled coordinate of a point of the trefoil curve. -/
theorem zOne_curve (s : Circle) : zOne (curve s) = (s : ℂ) ^ 2 := zOne_pt _ _

/-- The second scaled coordinate of a point of the trefoil curve. -/
theorem zTwo_curve (s : Circle) : zTwo (curve s) = (s : ℂ) ^ 3 := zTwo_pt _ _

/-- The trefoil curve is the set of the points of the sphere with `z₁³ = z₂²`. -/
theorem mem_range_curve_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ range curve ↔ zOne x ^ 3 = zTwo x ^ 2 := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [zOne_curve, zTwo_curve]
    ring
  · intro h
    have hsum := normSq_add_normSq x
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsum
    have hn : ‖zOne x‖ ^ 3 = ‖zTwo x‖ ^ 2 := by
      rw [← norm_pow, ← norm_pow, h]
    have h1 : ‖zOne x‖ = 1 := by
      have ht := norm_nonneg (zOne x)
      have hfac : (‖zOne x‖ - 1) * (‖zOne x‖ ^ 2 + 2 * ‖zOne x‖ + 2) = 0 := by
        nlinarith
      rcases mul_eq_zero.1 hfac with h0 | h0
      · linarith
      · nlinarith
    have h2 : ‖zTwo x‖ = 1 := by
      have hu := norm_nonneg (zTwo x)
      rw [h1] at hn
      nlinarith
    have hz1 : zOne x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hs : ‖zTwo x / zOne x‖ = 1 := by
      rw [norm_div, h1, h2, div_one]
    refine ⟨⟨zTwo x / zOne x, mem_sphere_zero_iff_norm.2 hs⟩, Subtype.ext ?_⟩
    change pt ((zTwo x / zOne x) ^ 2) ((zTwo x / zOne x) ^ 3) = x
    have e1 : (zTwo x / zOne x) ^ 2 = zOne x := by
      rw [div_pow, ← h]
      field_simp
    have e2 : (zTwo x / zOne x) ^ 3 = zTwo x := by
      have : (zTwo x / zOne x) ^ 3 = (zTwo x / zOne x) ^ 2 * (zTwo x / zOne x) := by ring
      rw [this, e1]
      field_simp
    rw [e1, e2, pt_zOne_zTwo]

/-- Off the trefoil curve the cubic attached to a point of the sphere has distinct roots. -/
theorem coeff_mem_base_iff_notMem (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    coeff x ∈ base ↔ x ∉ range curve := by
  rw [coeff_mem_base_iff, mem_range_curve_iff]

/-! ### A tube around the trefoil curve -/

/-- The unnormalised tube around the trefoil curve, in scaled coordinates:
`(s, w) ↦ (s² (1 + w / 2), s³)`. -/
noncomputable def tubeFun (p : Circle × Metric.closedBall (0 : ℂ) 1) : EuclideanSpace ℝ (Fin 4) :=
  pt ((p.1 : ℂ) ^ 2 * (1 + (p.2 : ℂ) / 2)) ((p.1 : ℂ) ^ 3)

/-- The first scaled coordinate of a point of the unnormalised tube. -/
theorem zOne_tubeFun (p : Circle × Metric.closedBall (0 : ℂ) 1) :
    zOne (tubeFun p) = (p.1 : ℂ) ^ 2 * (1 + (p.2 : ℂ) / 2) := zOne_pt _ _

/-- The second scaled coordinate of a point of the unnormalised tube. -/
theorem zTwo_tubeFun (p : Circle × Metric.closedBall (0 : ℂ) 1) :
    zTwo (tubeFun p) = (p.1 : ℂ) ^ 3 := zTwo_pt _ _

/-- The unnormalised tube is continuous. -/
theorem continuous_tubeFun : Continuous tubeFun := by
  have h1 : Continuous fun p : Circle × Metric.closedBall (0 : ℂ) 1 => (p.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : Circle × Metric.closedBall (0 : ℂ) 1 => (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  exact continuous_pt (by fun_prop) (by fun_prop)

/-- The norm of a point of the unnormalised tube is positive. -/
theorem norm_tubeFun_pos (p : Circle × Metric.closedBall (0 : ℂ) 1) : 0 < ‖tubeFun p‖ := by
  have h := two_mul_norm_sq (tubeFun p)
  rw [zOne_tubeFun, zTwo_tubeFun] at h
  have h3 : Complex.normSq ((p.1 : ℂ) ^ 3) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_pow, Circle.norm_coe]
    norm_num
  have h4 := Complex.normSq_nonneg ((p.1 : ℂ) ^ 2 * (1 + (p.2 : ℂ) / 2))
  by_contra hneg
  have h0 : ‖tubeFun p‖ = 0 := le_antisymm (not_lt.1 hneg) (norm_nonneg _)
  rw [h0] at h
  nlinarith

/-- The tube around the trefoil curve: the unnormalised tube, pushed radially to the sphere. -/
noncomputable def tube (p : Circle × Metric.closedBall (0 : ℂ) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖tubeFun p‖⁻¹ • tubeFun p, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_tubeFun_pos p).ne']⟩

/-- The tube is continuous. -/
theorem continuous_tube : Continuous tube := by
  unfold tube
  refine Continuous.subtype_mk ?_ _
  exact (continuous_tubeFun.norm.inv₀ fun p => (norm_tubeFun_pos p).ne').smul continuous_tubeFun

/-- The scaled coordinates are real-linear. -/
theorem zOne_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : zOne (c • x) = (c : ℂ) * zOne x := by
  apply Complex.ext <;> simp [zOne] <;> ring

/-- The scaled coordinates are real-linear. -/
theorem zTwo_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : zTwo (c • x) = (c : ℂ) * zTwo x := by
  apply Complex.ext <;> simp [zTwo] <;> ring

/-- The cube map is injective on the disc of radius `1 / 2` around `1`. -/
theorem eq_of_cube_eq {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (h : (1 + w / 2) ^ 3 = (1 + w' / 2) ^ 3) : w = w' := by
  have hfac : (w - w') * ((1 + w / 2) ^ 2 + (1 + w / 2) * (1 + w' / 2) + (1 + w' / 2) ^ 2) = 0 := by
    linear_combination 2 * h
  rcases mul_eq_zero.1 hfac with h0 | h0
  · exact sub_eq_zero.1 h0
  · exfalso
    have hre := congrArg Complex.re h0
    have b1 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg w]
    have b2 : w'.re ^ 2 + w'.im ^ 2 ≤ 1 := by
      have : ‖w'‖ ^ 2 = w'.re ^ 2 + w'.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg w']
    simp [pow_two] at hre
    nlinarith [sq_nonneg (w.re + 1), sq_nonneg (w'.re + 1), sq_nonneg w.im, sq_nonneg w'.im,
      sq_nonneg (w.im - w'.im), sq_nonneg (w.im + w'.im), sq_nonneg (w.re - w'.re),
      sq_nonneg (w.re + w'.re + 2)]

/-- The tube is injective. -/
theorem injective_tube : Function.Injective tube := by
  rintro ⟨s, w⟩ ⟨s', w'⟩ h
  have h' : ‖tubeFun (s, w)‖⁻¹ • tubeFun (s, w) = ‖tubeFun (s', w')‖⁻¹ • tubeFun (s', w') :=
    congrArg Subtype.val h
  have hp := norm_tubeFun_pos (s, w)
  have hp' := norm_tubeFun_pos (s', w')
  have e2 := congrArg zTwo h'
  rw [zTwo_smul, zTwo_smul, zTwo_tubeFun, zTwo_tubeFun] at e2
  have hn := congrArg norm e2
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Circle.norm_coe, Circle.norm_coe, Complex.norm_real,
    Complex.norm_real, norm_inv, norm_inv, norm_norm, norm_norm] at hn
  have hnorm : ‖tubeFun (s, w)‖⁻¹ = ‖tubeFun (s', w')‖⁻¹ := by simpa using hn
  rw [hnorm] at h'
  have h'' : tubeFun (s, w) = tubeFun (s', w') :=
    smul_right_injective _ (inv_ne_zero hp'.ne') h'
  have a1 := congrArg zOne h''
  have a2 := congrArg zTwo h''
  rw [zOne_tubeFun, zOne_tubeFun] at a1
  rw [zTwo_tubeFun, zTwo_tubeFun] at a2
  have a1' : (s : ℂ) ^ 2 * (1 + (w : ℂ) / 2) = (s' : ℂ) ^ 2 * (1 + (w' : ℂ) / 2) := a1
  have a2' : (s : ℂ) ^ 3 = (s' : ℂ) ^ 3 := a2
  have hs : (s : ℂ) ≠ 0 := s.coe_ne_zero
  have hs' : (s' : ℂ) ≠ 0 := s'.coe_ne_zero
  have hcube : (1 + (w : ℂ) / 2) ^ 3 = (1 + (w' : ℂ) / 2) ^ 3 := by
    have h6 : (s : ℂ) ^ 6 * (1 + (w : ℂ) / 2) ^ 3 = (s : ℂ) ^ 6 * (1 + (w' : ℂ) / 2) ^ 3 := by
      have c1 : ((s : ℂ) ^ 2 * (1 + (w : ℂ) / 2)) ^ 3 =
          ((s' : ℂ) ^ 2 * (1 + (w' : ℂ) / 2)) ^ 3 := by
        rw [a1']
      have c2 : (s' : ℂ) ^ 6 = (s : ℂ) ^ 6 := by
        have : ((s' : ℂ) ^ 3) ^ 2 = ((s : ℂ) ^ 3) ^ 2 := by rw [a2']
        linear_combination this
      calc (s : ℂ) ^ 6 * (1 + (w : ℂ) / 2) ^ 3 = ((s : ℂ) ^ 2 * (1 + (w : ℂ) / 2)) ^ 3 := by ring
        _ = ((s' : ℂ) ^ 2 * (1 + (w' : ℂ) / 2)) ^ 3 := c1
        _ = (s' : ℂ) ^ 6 * (1 + (w' : ℂ) / 2) ^ 3 := by ring
        _ = (s : ℂ) ^ 6 * (1 + (w' : ℂ) / 2) ^ 3 := by rw [c2]
    exact mul_left_cancel₀ (pow_ne_zero 6 hs) h6
  have hw : (w : ℂ) = w' :=
    eq_of_cube_eq (mem_closedBall_zero_iff.1 w.2) (mem_closedBall_zero_iff.1 w'.2) hcube
  have hA : (1 + (w' : ℂ) / 2) ≠ 0 := by
    intro h0
    have : (w' : ℂ) = -2 := by linear_combination 2 * h0
    have hb : ‖(w' : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w'.2
    rw [this] at hb
    norm_num at hb
  rw [hw] at a1'
  have hsq : (s : ℂ) ^ 2 = (s' : ℂ) ^ 2 := mul_right_cancel₀ hA a1'
  have hss : (s : ℂ) = s' := by
    have : (s : ℂ) ^ 2 * s = (s : ℂ) ^ 2 * s' := by
      calc (s : ℂ) ^ 2 * s = (s : ℂ) ^ 3 := by ring
        _ = (s' : ℂ) ^ 3 := a2'
        _ = (s' : ℂ) ^ 2 * s' := by ring
        _ = (s : ℂ) ^ 2 * s' := by rw [hsq]
    exact mul_left_cancel₀ (pow_ne_zero 2 hs) this
  exact Prod.ext (Circle.coe_injective hss) (Subtype.ext hw)

/-- The tube is a topological embedding of the solid torus in the 3-sphere. -/
theorem isEmbedding_tube : IsEmbedding tube :=
  (continuous_tube.isClosedEmbedding injective_tube).isEmbedding

/-- The tube maps the core circle of the solid torus onto the trefoil curve. -/
theorem tube_image_core : tube '' {p | (p.2 : ℂ) = 0} = range curve := by
  have key : ∀ s : Circle, tube (s, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = curve s := by
    intro s
    apply Subtype.ext
    have h1 : tubeFun (s, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) =
        pt ((s : ℂ) ^ 2) ((s : ℂ) ^ 3) := by
      unfold tubeFun
      simp
    have h2 : ‖pt ((s : ℂ) ^ 2) ((s : ℂ) ^ 3)‖ = 1 := mem_sphere_zero_iff_norm.1 (curve s).2
    change ‖tubeFun (s, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)‖⁻¹ •
      tubeFun (s, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = pt ((s : ℂ) ^ 2) ((s : ℂ) ^ 3)
    rw [h1, h2, inv_one, one_smul]
  ext x
  constructor
  · rintro ⟨⟨s, w⟩, hw, rfl⟩
    have hw' : w = ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := Subtype.ext hw
    rw [hw', key]
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨(s, ⟨0, Metric.mem_closedBall_self zero_le_one⟩), rfl, key s⟩

/-! ### Loops in the complement -/

/-- The complement of the trefoil curve in the 3-sphere. -/
abbrev Compl : Type := ↥(range curve)ᶜ

/-- The coefficient map on the complement of the trefoil curve. -/
noncomputable def toCoeff (x : Compl) : ℂ × ℂ := coeff x.1

/-- The coefficient map is continuous on the complement. -/
theorem continuous_toCoeff : Continuous toCoeff :=
  continuous_coeff.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- On the complement the cubic has distinct roots. -/
theorem toCoeff_mem_base (x : Compl) : toCoeff x ∈ base :=
  (coeff_mem_base_iff_notMem x.1).2 x.2

/-- The point of the complement with scaled coordinates `a` and `b`. -/
noncomputable def mk (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 2)
    (hne : a ^ 3 ≠ b ^ 2) : Compl :=
  ⟨⟨pt a b, mem_sphere_zero_iff_norm.2 (norm_pt_eq_one h)⟩, by
    rw [mem_compl_iff, mem_range_curve_iff]
    change ¬ zOne (pt a b) ^ 3 = zTwo (pt a b) ^ 2
    rw [zOne_pt, zTwo_pt]
    exact hne⟩

/-- The coefficients of the cubic at the point `mk a b`. -/
theorem toCoeff_mk (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 2)
    (hne : a ^ 3 ≠ b ^ 2) : toCoeff (mk a b h hne) = (-3 * a, 2 * b) := by
  change coeff (pt a b) = _
  simp [coeff]

/-- Points of the complement with the same scaled coordinates are equal. -/
theorem mk_eq_mk {a b a' b' : ℂ} (ha : a = a') (hb : b = b')
    (h : Complex.normSq a + Complex.normSq b = 2) (hne : a ^ 3 ≠ b ^ 2)
    (h' : Complex.normSq a' + Complex.normSq b' = 2) (hne' : a' ^ 3 ≠ b' ^ 2) :
    mk a b h hne = mk a' b' h' hne' := by
  subst ha hb
  rfl

/-- A point of the complement depends continuously on its scaled coordinates. -/
theorem continuous_mk {T : Type*} [TopologicalSpace T] {a b : T → ℂ} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ t, Complex.normSq (a t) + Complex.normSq (b t) = 2)
    (hne : ∀ t, a t ^ 3 ≠ b t ^ 2) : Continuous fun t => mk (a t) (b t) (h t) (hne t) :=
  Continuous.subtype_mk (Continuous.subtype_mk (continuous_pt ha hb) _) _

/-- The complex number `√2`. -/
noncomputable def rt : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

/-- The square of the complex number `√2`. -/
theorem rt_sq : rt ^ 2 = 2 := by
  unfold rt
  rw [← Complex.ofReal_pow, pow_two, sqrt_two_mul_self]
  norm_num

/-- The squared modulus of the complex number `√2`. -/
theorem normSq_rt : Complex.normSq rt = 2 := by
  unfold rt
  rw [Complex.normSq_ofReal, sqrt_two_mul_self]

/-- The complex number `√2` is not zero. -/
theorem rt_ne_zero : rt ≠ 0 := by
  intro h
  have := rt_sq
  rw [h] at this
  norm_num at this

/-- The unit complex number `e^{iθ}`. -/
noncomputable def ex (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

/-- The number `e^{iθ}` has modulus `1`. -/
theorem normSq_ex (θ : ℝ) : Complex.normSq (ex θ) = 1 := by
  rw [Complex.normSq_eq_norm_sq, ex, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The number `e^{iθ}` is not zero. -/
theorem ex_ne_zero (θ : ℝ) : ex θ ≠ 0 := Complex.exp_ne_zero _

/-- The map `θ ↦ e^{iθ}` is continuous. -/
theorem continuous_ex : Continuous ex := by
  unfold ex
  fun_prop

/-- The value of `e^{iθ}` at `θ = 0`. -/
theorem ex_zero : ex 0 = 1 := by simp [ex]

/-- The value of `e^{iθ}` at `θ = 2π`. -/
theorem ex_two_pi : ex (2 * Real.pi) = 1 := by
  unfold ex
  push_cast
  exact Complex.exp_two_pi_mul_I

/-- The value of `e^{iθ}` at `θ = π`. -/
theorem ex_pi : ex Real.pi = -1 := by
  unfold ex
  exact Complex.exp_pi_mul_I

/-- Powers of `e^{iθ}`. -/
theorem ex_pow (θ : ℝ) (n : ℕ) : ex θ ^ n = ex (n * θ) := by
  unfold ex
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The loop `s ↦ (-√2 e^{2πis}, 0)` in scaled coordinates: a great circle. -/
noncomputable def alphaFun (s : I) : Compl :=
  mk (-rt * ex (2 * Real.pi * s)) 0
    (by rw [map_zero, add_zero, map_mul, Complex.normSq_neg, normSq_rt, normSq_ex]; norm_num)
    (by
      rw [zero_pow two_ne_zero]
      exact pow_ne_zero 3 (mul_ne_zero (neg_ne_zero.2 rt_ne_zero) (ex_ne_zero _)))

/-- The loop `s ↦ (0, -√2 e^{2πis})` in scaled coordinates: the great circle linked with the
first one. -/
noncomputable def betaFun (s : I) : Compl :=
  mk 0 (-rt * ex (2 * Real.pi * s))
    (by rw [map_zero, zero_add, map_mul, Complex.normSq_neg, normSq_rt, normSq_ex]; norm_num)
    (by
      rw [zero_pow three_ne_zero]
      exact (pow_ne_zero 2 (mul_ne_zero (neg_ne_zero.2 rt_ne_zero) (ex_ne_zero _))).symm)


/-- The quarter of a great circle `s ↦ (-√2 sin (πs/2), -√2 cos (πs/2))` in scaled
coordinates, from the base point of the second loop to the base point of the first. -/
noncomputable def gammaFun (s : I) : Compl :=
  mk ((-(Real.sqrt 2 * Real.sin (Real.pi * s / 2)) : ℝ) : ℂ)
    ((-(Real.sqrt 2 * Real.cos (Real.pi * s / 2)) : ℝ) : ℂ)
    (by
      rw [Complex.normSq_ofReal, Complex.normSq_ofReal]
      nlinarith [sqrt_two_mul_self, Real.sin_sq_add_cos_sq (Real.pi * s / 2)])
    (by
      intro h
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h
      have hs : 0 ≤ Real.sin (Real.pi * s / 2) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · have := s.2.1
          positivity
        · have := s.2.2
          nlinarith [Real.pi_pos]
      have h2 := sqrt_two_mul_self
      have h3 := Real.sin_sq_add_cos_sq (Real.pi * s / 2)
      have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have e1 : (-(Real.sqrt 2 * Real.sin (Real.pi * s / 2))) ^ 3 =
          -(2 * Real.sqrt 2 * Real.sin (Real.pi * s / 2) ^ 3) := by
        have : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by nlinarith
        linear_combination (-Real.sin (Real.pi * s / 2) ^ 3) * this
      have e2 : (-(Real.sqrt 2 * Real.cos (Real.pi * s / 2))) ^ 2 =
          2 * Real.cos (Real.pi * s / 2) ^ 2 := by
        linear_combination (Real.cos (Real.pi * s / 2) ^ 2) * h2
      rw [e1, e2] at h
      have h5 : 0 ≤ Real.sqrt 2 * Real.sin (Real.pi * s / 2) ^ 3 := by positivity
      have hc : Real.cos (Real.pi * s / 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (Real.cos (Real.pi * s / 2))]
      have hs3 : Real.sin (Real.pi * s / 2) ^ 3 = 0 := by
        have : Real.sqrt 2 * Real.sin (Real.pi * s / 2) ^ 3 = 0 := by nlinarith
        rcases mul_eq_zero.1 this with h6 | h6
        · exact absurd h6 hr.ne'
        · exact h6
      have hs0 : Real.sin (Real.pi * s / 2) = 0 := by
        exact pow_eq_zero_iff (three_ne_zero) |>.1 hs3
      rw [hs0] at h3
      nlinarith)

/-- The base point of the loop `betaFun`: the point `(0, -√2)` in scaled coordinates. -/
noncomputable def origin : Compl :=
  mk 0 (-rt) (by rw [map_zero, zero_add, Complex.normSq_neg, normSq_rt])
    (by
      rw [zero_pow three_ne_zero]
      exact (pow_ne_zero 2 (neg_ne_zero.2 rt_ne_zero)).symm)

/-- The base point of the loop `alphaFun`: the point `(-√2, 0)` in scaled coordinates. -/
noncomputable def corePoint : Compl :=
  mk (-rt) 0 (by rw [map_zero, add_zero, Complex.normSq_neg, normSq_rt])
    (by
      rw [zero_pow two_ne_zero]
      exact pow_ne_zero 3 (neg_ne_zero.2 rt_ne_zero))

/-- The loop around the second axis, based at `origin`. -/
noncomputable def betaPath : Path origin origin where
  toFun := betaFun
  continuous_toFun := by
    unfold betaFun
    exact continuous_mk continuous_const
      (continuous_const.mul (continuous_ex.comp (continuous_const.mul continuous_subtype_val))) _ _
  source' := by
    unfold betaFun origin
    exact mk_eq_mk rfl (by simp [ex_zero]) _ _ _ _
  target' := by
    unfold betaFun origin
    exact mk_eq_mk rfl (by simp [ex_two_pi]) _ _ _ _

/-- The loop around the first axis, based at `corePoint`. -/
noncomputable def alphaPath : Path corePoint corePoint where
  toFun := alphaFun
  continuous_toFun := by
    unfold alphaFun
    exact continuous_mk
      (continuous_const.mul (continuous_ex.comp (continuous_const.mul continuous_subtype_val)))
      continuous_const _ _
  source' := by
    unfold alphaFun corePoint
    exact mk_eq_mk (by simp [ex_zero]) rfl _ _ _ _
  target' := by
    unfold alphaFun corePoint
    exact mk_eq_mk (by simp [ex_two_pi]) rfl _ _ _ _

/-- The quarter circle from `origin` to `corePoint`. -/
noncomputable def gammaPath : Path origin corePoint where
  toFun := gammaFun
  continuous_toFun := by
    unfold gammaFun
    refine continuous_mk ?_ ?_ _ _
    · have : Continuous fun s : I => Real.pi * (s : ℝ) / 2 := by fun_prop
      fun_prop
    · have : Continuous fun s : I => Real.pi * (s : ℝ) / 2 := by fun_prop
      fun_prop
  source' := by
    unfold gammaFun origin
    exact mk_eq_mk (by simp) (by simp [rt]) _ _ _ _
  target' := by
    unfold gammaFun corePoint
    exact mk_eq_mk (by simp [rt]) (by simp) _ _ _ _


/-! ### Lifts to the space of roots -/

open TrefoilComplement (omega omega_sq_add exp_two_pi_div_three)

/-- The base point of the space of roots: the cube roots `√2`, `√2 ω`, `√2 ω²` of `2√2`. -/
noncomputable def root₀ : ℂ × ℂ := (rt, rt * omega)

/-- The positive real number `c` with `c² = 3√2`. -/
noncomputable def cc : ℝ := Real.sqrt (3 * Real.sqrt 2)

/-- The square of `c` is `3√2`. -/
theorem cc_mul_self : cc * cc = 3 * Real.sqrt 2 :=
  Real.mul_self_sqrt (by positivity)

/-- The number `c` is positive. -/
theorem cc_pos : 0 < cc := Real.sqrt_pos.2 (by
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  positivity)

/-- The point of the space of roots above `corePoint`: the roots `0`, `± i c`. -/
noncomputable def root₁ : ℂ × ℂ := (0, ⟨0, cc⟩)

/-- The square of the root `i c` is `-3√2`. -/
theorem root₁_snd_sq : ((⟨0, cc⟩ : ℂ)) ^ 2 = -(3 * rt) := by
  have h := cc_mul_self
  apply Complex.ext
  · simp [pow_two, rt, h]
  · simp [pow_two, rt]

/-- The loop `betaPath` rotates the three roots. -/
theorem lifts_beta : Lifts coeffMap toCoeff betaPath root₀ (rotate root₀) := by
  have hE : Continuous fun s : I => ex (2 * Real.pi * s / 3) :=
    continuous_ex.comp (by fun_prop)
  refine ⟨⟨fun s => (rt * ex (2 * Real.pi * s / 3), rt * omega * ex (2 * Real.pi * s / 3)),
    by fun_prop⟩, ?_, ?_, fun s => ?_⟩
  · simp [root₀, ex_zero]
  · have h1 : ex (2 * Real.pi * ((1 : I) : ℝ) / 3) = omega := by
      rw [← exp_two_pi_div_three, ex]
      simp
    have := omega_sq_add
    simp only [ContinuousMap.coe_mk, h1, root₀, rotate]
    refine Prod.ext rfl ?_
    simp only
    linear_combination rt * this
  · change coeffMap (rt * ex (2 * Real.pi * s / 3), rt * omega * ex (2 * Real.pi * s / 3)) =
      toCoeff (betaFun s)
    unfold betaFun
    rw [toCoeff_mk]
    have h3 : ex (2 * Real.pi * s / 3) ^ 3 = ex (2 * Real.pi * s) := by
      rw [ex_pow]
      congr 1
      push_cast
      ring
    have hω := omega_sq_add
    have hr := rt_sq
    simp only [coeffMap]
    refine Prod.ext ?_ ?_
    · simp only
      linear_combination (-rt ^ 2 * ex (2 * Real.pi * s / 3) ^ 2) * hω
    · simp only
      rw [← h3]
      linear_combination (rt ^ 3 * ex (2 * Real.pi * s / 3) ^ 3) * hω -
        (rt * ex (2 * Real.pi * s / 3) ^ 3) * hr

/-- The loop `alphaPath` exchanges the two roots `± i c`. -/
theorem lifts_alpha : Lifts coeffMap toCoeff alphaPath root₁ (swapLast root₁) := by
  have hE : Continuous fun s : I => ex (Real.pi * s) := continuous_ex.comp (by fun_prop)
  refine ⟨⟨fun s => (0, (⟨0, cc⟩ : ℂ) * ex (Real.pi * s)), by fun_prop⟩, ?_, ?_, fun s => ?_⟩
  · simp [root₁, ex_zero]
  · simp only [ContinuousMap.coe_mk, root₁, swapLast]
    refine Prod.ext rfl ?_
    simp only
    have : ex (Real.pi * ((1 : I) : ℝ)) = -1 := by
      rw [← ex_pi]
      simp
    rw [this]
    ring
  · change coeffMap (0, (⟨0, cc⟩ : ℂ) * ex (Real.pi * s)) = toCoeff (alphaFun s)
    unfold alphaFun
    rw [toCoeff_mk]
    have h2 : ex (Real.pi * s) ^ 2 = ex (2 * Real.pi * s) := by
      rw [ex_pow]
      congr 1
      push_cast
      ring
    have hsq := root₁_snd_sq
    simp only [coeffMap]
    refine Prod.ext ?_ ?_
    · simp only
      rw [← h2]
      linear_combination (-ex (Real.pi * s) ^ 2) * hsq
    · simp

/-- The base point of the space of roots lies above `origin`. -/
theorem coeffMap_root₀ : coeffMap root₀ = toCoeff origin := by
  have h := lifts_beta
  obtain ⟨Γ, h0, -, hΓ⟩ := h
  have := hΓ 0
  rw [h0] at this
  rw [this, betaPath.source]


/-- The quarter circle carries the roots `√2`, `√2 ω`, `√2 ω²` to the roots `0`, `i c`,
`-i c`. -/
theorem lifts_gamma : Lifts coeffMap toCoeff gammaPath root₀ root₁ := by
  obtain ⟨Γ, h0, hΓ⟩ := exists_lift isCoveringMapOn_coeffMap continuous_toCoeff toCoeff_mem_base
    gammaPath root₀ coeffMap_root₀
  refine ⟨Γ, h0, ?_, hΓ⟩
  have hval : ∀ s : I, coeffMap (Γ s) =
      (((3 * (Real.sqrt 2 * Real.sin (Real.pi * s / 2)) : ℝ) : ℂ),
        ((-(2 * (Real.sqrt 2 * Real.cos (Real.pi * s / 2))) : ℝ) : ℂ)) := by
    intro s
    rw [hΓ s]
    change toCoeff (gammaFun s) = _
    unfold gammaFun
    rw [toCoeff_mk]
    refine Prod.ext ?_ ?_
    · simp only
      push_cast
      ring
    · simp only
      push_cast
      ring
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hreal := real_lift (Γ := Γ) (fun s => by rw [hΓ s]; exact toCoeff_mem_base _)
    (fun s => by rw [hval s]; exact Complex.ofReal_im _)
    (fun s => by rw [hval s]; exact Complex.ofReal_im _)
    (fun s => by
      rw [hval s, Complex.ofReal_re]
      have hs : 0 ≤ Real.sin (Real.pi * s / 2) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · have := s.2.1
          positivity
        · have := s.2.2
          nlinarith [Real.pi_pos]
      positivity)
    (by rw [h0]; simp [root₀, rt])
    (by
      rw [h0]
      simp only [root₀, omega, rt]
      simp)
  obtain ⟨hu, hv⟩ := hreal 1
  have h1 : coeffMap (Γ 1) = (3 * rt, 0) := by
    rw [hval 1]
    refine Prod.ext ?_ ?_
    · simp [rt]
    · simp
  have hfst : (Γ 1).1 = 0 := by
    have hroot := root_fst (Γ 1)
    rw [h1] at hroot
    simp only [add_zero] at hroot
    have hur : (Γ 1).1 = (((Γ 1).1.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hu])
    rw [hur] at hroot ⊢
    have hre : ((Γ 1).1.re) ^ 3 + 3 * Real.sqrt 2 * (Γ 1).1.re = 0 := by
      have : ((((Γ 1).1.re ^ 3 + 3 * Real.sqrt 2 * (Γ 1).1.re : ℝ)) : ℂ) = 0 := by
        push_cast
        unfold rt at hroot
        linear_combination hroot
      exact_mod_cast this
    have : (Γ 1).1.re = 0 := by
      have hfac : (Γ 1).1.re * ((Γ 1).1.re ^ 2 + 3 * Real.sqrt 2) = 0 := by
        linear_combination hre
      rcases mul_eq_zero.1 hfac with h | h
      · exact h
      · nlinarith [sq_nonneg ((Γ 1).1.re)]
    rw [this]
    simp
  have hsnd : (Γ 1).2 = ⟨0, cc⟩ := by
    have hc := congrArg Prod.fst h1
    simp only [coeffMap, hfst] at hc
    have hsq : (Γ 1).2 ^ 2 = -(3 * rt) := by linear_combination -hc
    have hfac : ((Γ 1).2 - ⟨0, cc⟩) * ((Γ 1).2 + ⟨0, cc⟩) = 0 := by
      linear_combination hsq - root₁_snd_sq
    rcases mul_eq_zero.1 hfac with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have : (Γ 1).2 = -⟨0, cc⟩ := by linear_combination h
      rw [this] at hv
      simp at hv
      linarith [cc_pos]
  exact Prod.ext hfst hsnd

/-- The loop that runs along the quarter circle, around the first axis, and back. -/
noncomputable def corePath : Path origin origin := (gammaPath.trans alphaPath).trans gammaPath.symm

/-- The loop `corePath` exchanges two of the three roots. -/
theorem lifts_core : Lifts coeffMap toCoeff corePath root₀ (swapLast root₀) :=
  (lifts_gamma.trans lifts_alpha).trans
    (lifts_gamma.map continuous_swapLast coeffMap_swapLast).symm

/-- The complement of the trefoil curve in the 3-sphere has two loops that do not commute up to
homotopy. -/
theorem not_homotopic_core_beta :
    ¬ (corePath.trans betaPath).Homotopic (betaPath.trans corePath) := by
  refine not_homotopic_of_lifts isCoveringMapOn_coeffMap continuous_toCoeff toCoeff_mem_base
    lifts_core (lifts_beta.map continuous_swapLast coeffMap_swapLast) lifts_beta
    (lifts_core.map continuous_rotate coeffMap_rotate) ?_
  intro h
  have h1 := congrArg Prod.fst h
  simp only [swapLast, rotate, root₀] at h1
  have h2 := congrArg Complex.im h1
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  simp [omega, rt] at h2
  nlinarith [mul_pos hr h3]

/-! ### The trefoil curve is knotted -/

/-- The fundamental group of the complement of the trefoil curve in the 3-sphere is not
commutative. -/
theorem exists_mul_ne_mul_fundamentalGroup_compl_range_curve :
    ∃ (x : ↥(range curve)ᶜ) (p q : FundamentalGroup ↥(range curve)ᶜ x), p * q ≠ q * p := by
  refine ⟨origin, ?_⟩
  by_contra h
  push Not at h
  exact not_homotopic_core_beta (FundamentalGroup.mul_comm_iff_homotopic.1 h _ _)

/-- The fundamental group of the complement of the great circle `Sphere3.greatCircle` of the
3-sphere, the unknot, is commutative. -/
theorem mul_comm_fundamentalGroup_compl_greatCircle (x : ↥(Sphere3.greatCircleᶜ))
    (a b : FundamentalGroup ↥(Sphere3.greatCircleᶜ) x) : a * b = b * a := by
  apply (Sphere3.fundamentalGroupGreatCircleCompl x).injective
  rw [map_mul, map_mul, mul_comm]

/-- No homeomorphism of the 3-sphere onto itself maps the trefoil curve onto the great circle
`Sphere3.greatCircle`, the unknot. -/
theorem not_exists_homeomorph_image_range_curve :
    ¬ ∃ ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ '' range curve = Sphere3.greatCircle := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨x, p, q, hpq⟩ := exists_mul_ne_mul_fundamentalGroup_compl_range_curve
  obtain ⟨e⟩ := nonempty_homeomorph_compl_of_image_eq ψ hψ
  exact hpq (FundamentalGroup.commute_of_homeomorph e
    mul_comm_fundamentalGroup_compl_greatCircle x p q)

/-- The trefoil curve is not ambient isotopic to the great circle `Sphere3.greatCircle` of the
3-sphere, the unknot. -/
theorem not_ambientIsotopic_range_curve_greatCircle :
    ¬ AmbientIsotopic (range curve) Sphere3.greatCircle := by
  rintro ⟨h, -, -, h1⟩
  exact not_exists_homeomorph_image_range_curve ⟨h 1, h1⟩

/-- No homeomorphism of the 3-sphere onto itself maps a subset whose complement has a
non-commutative fundamental group onto the great circle `Sphere3.greatCircle`, the unknot. -/
theorem not_coarseEquivalent_greatCircle_of_mul_ne_mul
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : ∃ (x : ↥Cᶜ) (p q : FundamentalGroup ↥Cᶜ x), p * q ≠ q * p) :
    ¬ CoarseEquivalent C Sphere3.greatCircle := by
  rintro ⟨f, h1⟩
  obtain ⟨x, p, q, hpq⟩ := h
  obtain ⟨e⟩ := nonempty_homeomorph_compl_of_image_eq f h1
  exact hpq (FundamentalGroup.commute_of_homeomorph e
    mul_comm_fundamentalGroup_compl_greatCircle x p q)

/-! ### Explicit descriptions by the complex coordinates -/

/-- The first complex coordinate of a point of `ℝ⁴ = ℂ²` is its scaled coordinate divided by
`√2`. -/
theorem mk_zero_one_eq (x : EuclideanSpace ℝ (Fin 4)) :
    (⟨x 0, x 1⟩ : ℂ) = zOne x / ((Real.sqrt 2 : ℝ) : ℂ) := by
  have := sqrt_two_ne_zero
  apply Complex.ext <;> simp [zOne]

/-- The second complex coordinate of a point of `ℝ⁴ = ℂ²` is its scaled coordinate divided by
`√2`. -/
theorem mk_two_three_eq (x : EuclideanSpace ℝ (Fin 4)) :
    (⟨x 2, x 3⟩ : ℂ) = zTwo x / ((Real.sqrt 2 : ℝ) : ℂ) := by
  have := sqrt_two_ne_zero
  apply Complex.ext <;> simp [zTwo]

/-- The trefoil curve is the set of the points `(z², z³) / √2` of the sphere of `ℂ² = ℝ⁴`, for
`z` on the unit circle. -/
theorem range_curve_eq_setOf :
    range curve = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ z : Circle,
      (⟨x.1 0, x.1 1⟩ : ℂ) = (z : ℂ) ^ 2 / ((Real.sqrt 2 : ℝ) : ℂ) ∧
        (⟨x.1 2, x.1 3⟩ : ℂ) = (z : ℂ) ^ 3 / ((Real.sqrt 2 : ℝ) : ℂ)} := by
  have hr : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 sqrt_two_ne_zero
  ext x
  simp only [mem_range, mem_ofPred_eq, mk_zero_one_eq, mk_two_three_eq, div_left_inj' hr]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, zOne_curve z, zTwo_curve z⟩
  · rintro ⟨z, h1, h2⟩
    refine ⟨z, Subtype.ext ?_⟩
    change pt ((z : ℂ) ^ 2) ((z : ℂ) ^ 3) = x.1
    rw [← h1, ← h2, pt_zOne_zTwo]

/-- The map `pt` is real-linear. -/
theorem pt_smul (c : ℝ) (a b : ℂ) : pt (c * a) (c * b) = c • pt a b := by
  ext i
  fin_cases i <;> simp [pt] <;> ring

/-- The points of the tube by their complex coordinates: the point `tube (s, w)` is the positive
multiple of `(s² (1 + w / 2), s³)` that lies on the sphere. -/
theorem tube_eq_iff (p : Circle × Metric.closedBall (0 : ℂ) 1)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    tube p = x ↔ ∃ c : ℝ, 0 < c ∧
      (⟨x.1 0, x.1 1⟩ : ℂ) = c * ((p.1 : ℂ) ^ 2 * (1 + (p.2 : ℂ) / 2)) ∧
        (⟨x.1 2, x.1 3⟩ : ℂ) = c * (p.1 : ℂ) ^ 3 := by
  have h2 := sqrt_two_ne_zero
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hr : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
  have hpos := norm_tubeFun_pos p
  rw [mk_zero_one_eq, mk_two_three_eq]
  constructor
  · rintro rfl
    refine ⟨‖tubeFun p‖⁻¹ / Real.sqrt 2, div_pos (inv_pos.2 hpos) h2pos, ?_, ?_⟩
    · change zOne (‖tubeFun p‖⁻¹ • tubeFun p) / _ = _
      rw [zOne_smul, zOne_tubeFun]
      push_cast
      field_simp
    · change zTwo (‖tubeFun p‖⁻¹ • tubeFun p) / _ = _
      rw [zTwo_smul, zTwo_tubeFun]
      push_cast
      field_simp
  · rintro ⟨c, hc, h1, h2'⟩
    have e1 : zOne x.1 =
        ((c * Real.sqrt 2 : ℝ) : ℂ) * ((p.1 : ℂ) ^ 2 * (1 + (p.2 : ℂ) / 2)) := by
      rw [div_eq_iff hr] at h1
      rw [h1]
      push_cast
      ring
    have e2 : zTwo x.1 = ((c * Real.sqrt 2 : ℝ) : ℂ) * (p.1 : ℂ) ^ 3 := by
      rw [div_eq_iff hr] at h2'
      rw [h2']
      push_cast
      ring
    have hx : x.1 = (c * Real.sqrt 2) • tubeFun p := by
      rw [← pt_zOne_zTwo x.1, e1, e2, pt_smul]
      rfl
    have hn : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    rw [hx, norm_smul, Real.norm_of_nonneg (by positivity)] at hn
    have hcs : c * Real.sqrt 2 = ‖tubeFun p‖⁻¹ := eq_inv_of_mul_eq_one_left hn
    apply Subtype.ext
    change ‖tubeFun p‖⁻¹ • tubeFun p = x.1
    rw [hx, hcs]

/-- The image under the tube of the closed curve `z ↦ (zⁿ, z / 2)` of the solid torus: the
points of the sphere that are positive multiples of `(z²ⁿ (1 + z / 4), z³ⁿ)`, for `z` on the unit
circle. -/
theorem tube_image_setOf (n : ℤ) :
    tube '' {p | ∃ z : Circle, p.1 = z ^ n ∧ (p.2 : ℂ) = (z : ℂ) / 2} =
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ (z : Circle) (c : ℝ), 0 < c ∧
        (⟨x.1 0, x.1 1⟩ : ℂ) = c * ((z : ℂ) ^ (2 * n) * (1 + (z : ℂ) / 4)) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = c * (z : ℂ) ^ (3 * n)} := by
  have e2 : ∀ z : Circle, (((z ^ n : Circle) : ℂ)) ^ 2 = (z : ℂ) ^ (2 * n) := fun z => by
    rw [Circle.coe_zpow, ← zpow_natCast, ← zpow_mul, mul_comm]
    rfl
  have e3 : ∀ z : Circle, (((z ^ n : Circle) : ℂ)) ^ 3 = (z : ℂ) ^ (3 * n) := fun z => by
    rw [Circle.coe_zpow, ← zpow_natCast, ← zpow_mul, mul_comm]
    rfl
  ext x
  constructor
  · rintro ⟨p, ⟨z, hz1, hz2⟩, rfl⟩
    obtain ⟨c, hc, h1, h2⟩ := (tube_eq_iff p (tube p)).1 rfl
    refine ⟨z, c, hc, ?_, ?_⟩
    · rw [h1, hz1, hz2, e2]
      ring
    · rw [h2, hz1, e3]
  · rintro ⟨z, c, hc, h1, h2⟩
    have hmem : (z : ℂ) / 2 ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_div, Circle.norm_coe]
      norm_num
    refine ⟨(z ^ n, ⟨(z : ℂ) / 2, hmem⟩), ⟨z, rfl, rfl⟩, (tube_eq_iff _ _).2 ⟨c, hc, ?_, ?_⟩⟩
    · rw [h1, e2]
      ring
    · rw [h2, e3]

end Knot.SphereTrefoil
