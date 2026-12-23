/-
Explicit sets, maps and families of homeomorphisms used as examples and counterexamples for
ambient relations between knots.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UnitInterval

/-!
# Witnesses for ambient relations

Explicit objects in Euclidean spaces, which serve as examples and non-examples for relations such
as coarse equivalence, ambient isotopy and smooth ambient isotopy. Everything lives in the
namespace `Knot.AmbientWitness`.

## Round circles and a trefoil in `ℝ³`, as subsets

* `roundCircle a r`: the circle of radius `r` in the plane `z = 0`, centred at `(a, 0, 0)`;
* `trefoil ε`: the curve `((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, ε sin 3t)`;
* `reflectZ`: the reflection of `ℝ³` in the plane `z = 0`;
* connectedness of one circle, and failure of connectedness for two circles far apart.

## A rotation family of `S³` and two great circles

* `rot4 θ`: the rotation of `ℝ⁴` by the angle `θ` in the `(x₀, x₂)`-plane and in the
  `(x₁, x₃)`-plane at once; `sphereRot θ`: the homeomorphism of `S³` that it induces;
* `greatCircle₀₁`, `greatCircle₂₃`: the great circles cut out by `x₂ = x₃ = 0` and by
  `x₀ = x₁ = 0`; the rotation by a quarter turn maps the first onto the second;
* `sphereRotPath`: the path of rotations from the identity to that quarter turn.

## Isotopies of the real line

* `strictMono_of_isotopy_real`: a continuous family of self-homeomorphisms of the real line,
  indexed by `[0, 1]` and starting at the identity, ends at an increasing map;
* `not_image_insert_Icc_of_strictMono`: no increasing homeomorphism of the line maps
  `{0} ∪ [1, 2]` onto its mirror image `{0} ∪ [-2, -1]`.
-/

namespace Knot.AmbientWitness

/-! ### Round circles and a trefoil in `ℝ³` -/

/-- The circle of radius `r` in the plane `z = 0` of `ℝ³`, centred at `(a, 0, 0)`, as a set. -/
def roundCircle (a r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.range fun t : ℝ => !₂[a + r * Real.cos t, r * Real.sin t, 0]

/-- The unit circle centred at the origin, as the image of `t ↦ (cos t, sin t, 0)`. -/
theorem roundCircle_zero_one : roundCircle 0 1 =
    Set.range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)) := by
  simp [roundCircle]

/-- The unit circle centred at `(5, 0, 0)`, as the image of `t ↦ (5 + cos t, sin t, 0)`. -/
theorem roundCircle_five_one : roundCircle 5 1 =
    Set.range fun t : ℝ => (!₂[5 + Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)) := by
  simp [roundCircle]

/-- The image of the curve `((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, ε sin 3t)` in `ℝ³`. For
`ε = 1` this is the trefoil that winds around a standard torus; changing the sign of `ε` reflects
it in the plane `z = 0`. -/
def trefoil (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.range fun t : ℝ => !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
    (2 + Real.cos (3 * t)) * Real.sin (2 * t), ε * Real.sin (3 * t)]

/-- The reflection of `ℝ³` in the plane `z = 0`, as a homeomorphism. -/
def reflectZ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x 0, x 1, -x 2]
  invFun x := !₂[x 0, x 1, -x 2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The reflection in the plane `z = 0` maps the curve `trefoil ε` onto `trefoil (-ε)`. -/
theorem reflectZ_image_trefoil (ε : ℝ) : reflectZ '' trefoil ε = trefoil (-ε) := by
  rw [trefoil, ← Set.range_comp, trefoil]
  congr 1
  funext t
  ext i
  fin_cases i <;> simp [reflectZ]

/-- Scaling the unit circle by `r` and translating it by `(a, 0, 0)` gives `roundCircle a r`. -/
theorem image_roundCircle (a r : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin 3) => r • x + !₂[a, 0, 0]) '' roundCircle 0 1 =
      roundCircle a r := by
  rw [roundCircle, ← Set.range_comp, roundCircle]
  congr 1
  funext t
  ext i
  fin_cases i <;> simp [add_comm]

/-- A round circle is a connected set. -/
theorem isConnected_roundCircle (a r : ℝ) : IsConnected (roundCircle a r) :=
  isConnected_range (by fun_prop)

/-- The point `(1, 0, 0)` lies on the unit circle. -/
theorem mem_roundCircle_zero_one : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ roundCircle 0 1 :=
  ⟨0, by simp⟩

/-- Every point of the unit circle centred at `(5, 0, 0)` has first coordinate at least `4`. -/
theorem four_le_of_mem_roundCircle_five {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ roundCircle 5 1) : 4 ≤ x 0 := by
  obtain ⟨t, rfl⟩ := hx
  have := Real.neg_one_le_cos t
  simp
  linarith

/-- Every point of the unit circle centred at the origin has first coordinate at most `1`. -/
theorem le_one_of_mem_roundCircle_zero {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ roundCircle 0 1) : x 0 ≤ 1 := by
  obtain ⟨t, rfl⟩ := hx
  have := Real.cos_le_one t
  simpa using this

/-- Two unit circles whose centres are `5` apart do not form a connected set. -/
theorem not_isConnected_two_circles : ¬ IsConnected (roundCircle 0 1 ∪ roundCircle 5 1) := by
  intro h
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 := by fun_prop
  have h' := (h.isPreconnected.image _ hc.continuousOn).ordConnected
  have h1 : (1 : ℝ) ∈ (fun x : EuclideanSpace ℝ (Fin 3) => x 0) ''
      (roundCircle 0 1 ∪ roundCircle 5 1) :=
    ⟨!₂[1, 0, 0], Or.inl mem_roundCircle_zero_one, by simp⟩
  have h4 : (4 : ℝ) ∈ (fun x : EuclideanSpace ℝ (Fin 3) => x 0) ''
      (roundCircle 0 1 ∪ roundCircle 5 1) :=
    ⟨!₂[4, 0, 0], Or.inr ⟨Real.pi, by simp; norm_num⟩, by simp⟩
  obtain ⟨x, hx | hx, hx2⟩ := h'.out h1 h4 (⟨by norm_num, by norm_num⟩ : (2 : ℝ) ∈ Set.Icc 1 4)
  · have := le_one_of_mem_roundCircle_zero hx
    simp only at hx2
    linarith
  · have := four_le_of_mem_roundCircle_five hx
    simp only at hx2
    linarith

/-! ### A rotation family of `S³` -/

/-- Simultaneous rotation of `ℝ⁴` by the angle `θ` in the `(x₀, x₂)`- and `(x₁, x₃)`-planes. -/
noncomputable def rot4 (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 2, Real.cos θ * x 1 - Real.sin θ * x 3,
    Real.sin θ * x 0 + Real.cos θ * x 2, Real.sin θ * x 1 + Real.cos θ * x 3]

/-- The rotation `rot4 θ` preserves the Euclidean norm. -/
theorem norm_rot4 (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ‖rot4 θ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [rot4, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Rotating by `θ` and then by `-θ` gives back the point. -/
theorem rot4_neg_rot4 (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : rot4 (-θ) (rot4 θ x) = x := by
  ext i
  fin_cases i
  · simp [rot4]
    linear_combination (x.ofLp 0) * Real.sin_sq_add_cos_sq θ
  · simp [rot4]
    linear_combination (x.ofLp 1) * Real.sin_sq_add_cos_sq θ
  · simp [rot4]
    linear_combination (x.ofLp 2) * Real.sin_sq_add_cos_sq θ
  · simp [rot4]
    linear_combination (x.ofLp 3) * Real.sin_sq_add_cos_sq θ

/-- The rotation by the angle `0` is the identity. -/
theorem rot4_zero (x : EuclideanSpace ℝ (Fin 4)) : rot4 0 x = x := by
  ext i
  fin_cases i <;> simp [rot4]

/-- The rotation `rot4 θ` as a homeomorphism of the unit sphere `S³` of `ℝ⁴`. -/
noncomputable def sphereRot (θ : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun x := ⟨rot4 θ x, by simp [norm_rot4]⟩
  invFun x := ⟨rot4 (-θ) x, by simp [norm_rot4]⟩
  left_inv x := Subtype.ext (rot4_neg_rot4 θ x)
  right_inv x := Subtype.ext (by simpa using rot4_neg_rot4 (-θ) x)
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold rot4
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    unfold rot4
    fun_prop

/-- The rotation of the sphere by the angle `0` is the identity homeomorphism. -/
theorem sphereRot_zero : sphereRot 0 = Homeomorph.refl _ := by
  ext x : 2
  simp [sphereRot, rot4_zero]

/-- The great circle of `S³` in the plane `x₂ = x₃ = 0`. -/
def greatCircle₀₁ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 2 = 0 ∧ x.1 3 = 0}

/-- The great circle of `S³` in the plane `x₀ = x₁ = 0`. -/
def greatCircle₂₃ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 0 = 0 ∧ x.1 1 = 0}

/-- The quarter turn `sphereRot (π / 2)` maps the great circle `x₂ = x₃ = 0` onto the great
circle `x₀ = x₁ = 0`. -/
theorem sphereRot_image_greatCircle :
    sphereRot (Real.pi / 2) '' greatCircle₀₁ = greatCircle₂₃ := by
  ext y
  simp only [Set.mem_image, greatCircle₀₁, greatCircle₂₃]
  constructor
  · rintro ⟨x, ⟨h2, h3⟩, rfl⟩
    simp [sphereRot, rot4, h2, h3]
  · rintro ⟨h0, h1⟩
    refine ⟨(sphereRot (Real.pi / 2)).symm y, ?_, by simp⟩
    simp [sphereRot, rot4, h0, h1]

/-- The rotations of `S³` by the angles `t π / 2`, for `t` in the unit interval: a path of
homeomorphisms from the identity to the quarter turn. -/
noncomputable def sphereRotPath (t : unitInterval) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereRot (t * (Real.pi / 2))

/-- The rotations `sphereRotPath t` depend continuously on the time and the point together. -/
theorem continuous_sphereRotPath : Continuous
    fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      sphereRotPath p.1 p.2 := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun p : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    rot4 (p.1 * (Real.pi / 2)) p.2
  unfold rot4
  fun_prop

/-- The path of rotations starts at the identity. -/
theorem sphereRotPath_zero : sphereRotPath 0 = Homeomorph.refl _ := by
  rw [sphereRotPath, Set.Icc.coe_zero, zero_mul, sphereRot_zero]

/-- The path of rotations ends at a homeomorphism that maps the great circle `x₂ = x₃ = 0` onto
the great circle `x₀ = x₁ = 0`. -/
theorem sphereRotPath_one_image : sphereRotPath 1 '' greatCircle₀₁ = greatCircle₂₃ := by
  rw [sphereRotPath, Set.Icc.coe_one, one_mul, sphereRot_image_greatCircle]

/-! ### Isotopies of the real line -/

/-- A continuous family of self-homeomorphisms of the real line, indexed by `[0, 1]` and starting
at the identity, ends at a strictly increasing map. -/
theorem strictMono_of_isotopy_real (h : unitInterval → ℝ ≃ₜ ℝ)
    (hc : Continuous fun p : unitInterval × ℝ => h p.1 p.2) (h0 : h 0 = Homeomorph.refl ℝ) :
    StrictMono (h 1) := by
  intro x y hxy
  by_contra hlt
  have hcf : Continuous fun t : unitInterval => h t y - h t x := by
    have h1 : Continuous fun t : unitInterval => h t y :=
      hc.comp (by fun_prop : Continuous fun t : unitInterval => (t, y))
    have h2 : Continuous fun t : unitInterval => h t x :=
      hc.comp (by fun_prop : Continuous fun t : unitInterval => (t, x))
    exact h1.sub h2
  have hmem : (0 : ℝ) ∈ Set.Icc (h 1 y - h 1 x) (h 0 y - h 0 x) := by
    constructor
    · linarith [not_lt.1 hlt]
    · simp [h0, hxy.le]
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hcf hmem
  have : h t y = h t x := by simpa [sub_eq_zero] using ht
  exact hxy.ne' ((h t).injective this)

/-- The set `{0} ∪ [1, 2]` of the line, written with inequalities. -/
theorem setOf_eq_insert_Icc :
    {x : ℝ | x = 0 ∨ 1 ≤ x ∧ x ≤ 2} = insert 0 (Set.Icc (1 : ℝ) 2) := by
  ext x
  simp [Set.mem_Icc]

/-- The set `{0} ∪ [-2, -1]` of the line, written with inequalities. -/
theorem setOf_eq_insert_Icc_neg :
    {x : ℝ | x = 0 ∨ -2 ≤ x ∧ x ≤ -1} = insert 0 (Set.Icc (-2 : ℝ) (-1)) := by
  ext x
  simp [Set.mem_Icc]

/-- No strictly increasing continuous bijection of the line maps `{0} ∪ [1, 2]` onto
`{0} ∪ [-2, -1]`. -/
theorem not_image_insert_Icc_of_strictMono (g : ℝ ≃ₜ ℝ) (hmono : StrictMono g) :
    g '' insert 0 (Set.Icc (1 : ℝ) 2) ≠ insert 0 (Set.Icc (-2 : ℝ) (-1)) := by
  intro h1
  have mem : ∀ x ∈ insert 0 (Set.Icc (1 : ℝ) 2), g x ∈ insert 0 (Set.Icc (-2 : ℝ) (-1)) := by
    intro x hx
    rw [← h1]
    exact Set.mem_image_of_mem _ hx
  have hg2 : g 2 ≤ 0 := by
    rcases mem 2 (by simp) with h | h
    · exact h.le
    · linarith [h.2]
  have hg1 : g 1 ≤ -1 := by
    have hlt : g 1 < g 2 := hmono (by norm_num)
    rcases mem 1 (by simp) with h | h
    · linarith
    · exact h.2
  have hg0 : g 0 < -1 := lt_of_lt_of_le (hmono (by norm_num)) hg1
  obtain ⟨x, hx, hx0⟩ : (0 : ℝ) ∈ g '' insert 0 (Set.Icc (1 : ℝ) 2) := by
    rw [h1]
    simp
  rcases hx with rfl | hx
  · linarith
  · obtain ⟨y, hy, hy2⟩ : (-1 / 2 : ℝ) ∈ g '' Set.Icc 1 x :=
      intermediate_value_Icc hx.1 g.continuous.continuousOn ⟨by linarith, by linarith⟩
    have hy' : y ∈ insert 0 (Set.Icc (1 : ℝ) 2) := Or.inr ⟨hy.1, hy.2.trans hx.2⟩
    rcases mem y hy' with h | h
    · linarith
    · linarith [h.2]

end Knot.AmbientWitness
