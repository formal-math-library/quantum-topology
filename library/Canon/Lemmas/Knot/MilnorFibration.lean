/-
The Milnor fibration of the polynomial `Z₁ ^ a - Z₂ ^ b` on the three-sphere.
-/
import Canon.Lemmas.Knot.OpenBook
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# The Milnor fibration of `Z₁ ^ a - Z₂ ^ b` on the three-sphere

The three-sphere is the unit sphere of `ℝ⁴ = ℂ²`, with the complex coordinates `z₁`, `z₂` of
`Knot.OpenBook`; put `Z₁ = √2 z₁` and `Z₂ = √2 z₂`.  For exponents `a` and `b` the polynomial
`f = Z₁ ^ a - Z₂ ^ b` vanishes on the sphere along the torus knot or link of type `(a, b)`, and off
its zero set the direction `f / |f|` is a map to the circle, the Milnor map.  The weighted
rotations `(z₁, z₂) ↦ (e ^ (i b s) z₁, e ^ (i a s) z₂)` preserve the sphere and multiply `f` by
`e ^ (i a b s)`, so the Milnor map is equivariant for a flow; this makes it a locally trivial
fibre bundle over the circle.

* `Knot.Milnor.trivializationOfFlow`, `Knot.Milnor.exists_trivialization_of_equivariant`: a
  continuous map to the circle that is equivariant for a flow is locally trivial, with fibre its own
  fibre;
* `Knot.Milnor.poly`, `Knot.Milnor.zeroSet`, `Knot.Milnor.milnorMap`: the polynomial, its zero
  set in the three-sphere and the Milnor map on the complement;
* `Knot.Milnor.rotate`, `Knot.Milnor.flow`, `Knot.Milnor.milnorMap_flow`: the weighted rotations
  and the equivariance of the Milnor map;
* `Knot.Milnor.exists_trivialization_milnorMap`: the Milnor map is locally trivial;
* `Knot.Milnor.image_milnorMap_fibre`: the fibre over `θ` is the set where `f` is a positive
  multiple of `θ`;
* `Knot.Milnor.closedFibre`: the closed fibre over `θ`, where `f` is a non-negative multiple of
  `θ`: the fibre together with the zero set;
* `Knot.Milnor.closedFibreHomeomorph`, `Knot.Milnor.nonempty_closedFibre_homeomorph`: the weighted
  rotations map closed fibres onto closed fibres, so that all of them are homeomorphic.
-/

noncomputable section

namespace Knot.Milnor

open Knot.OpenBook

/-- The angle from `θ₀` to `θ` on the circle, in `(-π, π]`, divided by `k`: the time after which
a flow that turns the circle at speed `k` has moved `θ₀` to `θ`. -/
def angleFrom (k : ℝ) (θ₀ θ : Circle) : ℝ := Complex.arg ((θ * θ₀⁻¹ : Circle) : ℂ) / k

/-- Turning by `k` times the angle from `θ₀` to `θ` divided by `k` moves `θ₀` to `θ`. -/
theorem exp_mul_angleFrom {k : ℝ} (hk : k ≠ 0) (θ₀ θ : Circle) :
    Circle.exp (k * angleFrom k θ₀ θ) = θ * θ₀⁻¹ := by
  rw [angleFrom, mul_div_cancel₀ _ hk, Circle.exp_arg]

/-- Turning backwards by `k` times the angle from `θ₀` to `θ` divided by `k` moves `θ` to
`θ₀`. -/
theorem exp_mul_neg_angleFrom {k : ℝ} (hk : k ≠ 0) (θ₀ θ : Circle) :
    Circle.exp (k * -angleFrom k θ₀ θ) * θ = θ₀ := by
  rw [mul_neg, Circle.exp_neg, exp_mul_angleFrom hk, mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel, mul_one]

/-- The open arc of the circle around `θ₀` consisting of the points other than the one opposite
to `θ₀`. -/
def arcFrom (θ₀ : Circle) : Set Circle := {θ | ((θ * θ₀⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane}

/-- The arc around `θ₀` is open. -/
theorem isOpen_arcFrom (θ₀ : Circle) : IsOpen (arcFrom θ₀) :=
  Complex.isOpen_slitPlane.preimage (by fun_prop)

/-- The arc around `θ₀` contains `θ₀`. -/
theorem mem_arcFrom_self (θ₀ : Circle) : θ₀ ∈ arcFrom θ₀ := by
  simp [arcFrom]

/-- The angle from `θ₀` is continuous on the arc around `θ₀`. -/
theorem continuousOn_angleFrom (k : ℝ) (θ₀ : Circle) :
    ContinuousOn (angleFrom k θ₀) (arcFrom θ₀) := by
  unfold angleFrom
  refine ContinuousOn.div_const ?_ k
  refine Complex.continuousOn_arg.comp (f := fun θ : Circle => ((θ * θ₀⁻¹ : Circle) : ℂ))
    (Continuous.continuousOn (by fun_prop)) ?_
  intro θ hθ
  exact hθ

section

variable {E : Type*} [TopologicalSpace E] (flow : ℝ → E → E)
  (hflow : Continuous fun q : ℝ × E => flow q.1 q.2) (h0 : ∀ x, flow 0 x = x)
  (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {p : E → Circle} (hp : Continuous p)
  {k : ℝ} (hk : k ≠ 0) (hequi : ∀ s x, p (flow s x) = Circle.exp (k * s) * p x)

include hk hequi

omit [TopologicalSpace E] in
/-- Flowing back for the angle from `θ₀` leads to the fibre over `θ₀`. -/
theorem flow_neg_angleFrom_mem (θ₀ : Circle) (x : E) :
    flow (-angleFrom k θ₀ (p x)) x ∈ p ⁻¹' {θ₀} := by
  rw [Set.mem_preimage, Set.mem_singleton_iff, hequi, exp_mul_neg_angleFrom hk]

omit [TopologicalSpace E] in
/-- Flowing a point over `θ₀` for the angle from `θ₀` to `θ` leads to a point over `θ`. -/
theorem apply_flow_angleFrom {θ₀ : Circle} (θ : Circle) (y : ↥(p ⁻¹' {θ₀})) :
    p (flow (angleFrom k θ₀ θ) y) = θ := by
  have hy : p (y : E) = θ₀ := y.2
  rw [hequi, exp_mul_angleFrom hk, hy, inv_mul_cancel_right]

include hflow h0 hadd hp

/-- A continuous map `p` to the circle that is equivariant for a flow, the flow at time `s`
turning the value of `p` by the angle `k s` with `k ≠ 0`, is trivialised over the arc of the points
not opposite to `θ₀` by flowing back to the fibre over `θ₀`. -/
def trivializationOfFlow (θ₀ : Circle) : Bundle.Trivialization (p ⁻¹' {θ₀}) p where
  toFun x := (p x, ⟨flow (-angleFrom k θ₀ (p x)) x, flow_neg_angleFrom_mem flow hk hequi θ₀ x⟩)
  invFun q := flow (angleFrom k θ₀ q.1) q.2
  source := p ⁻¹' arcFrom θ₀
  target := arcFrom θ₀ ×ˢ Set.univ
  map_source' x hx := ⟨hx, Set.mem_univ _⟩
  map_target' q hq := by
    rw [Set.mem_preimage, apply_flow_angleFrom flow hk hequi]
    exact hq.1
  left_inv' x _ := by
    change flow (angleFrom k θ₀ (p x)) (flow (-angleFrom k θ₀ (p x)) x) = x
    rw [← hadd, add_neg_cancel, h0]
  right_inv' q _ := by
    refine Prod.ext (apply_flow_angleFrom flow hk hequi q.1 q.2) (Subtype.ext ?_)
    change flow (-angleFrom k θ₀ (p (flow (angleFrom k θ₀ q.1) q.2)))
      (flow (angleFrom k θ₀ q.1) q.2) = q.2
    rw [apply_flow_angleFrom flow hk hequi, ← hadd, neg_add_cancel, h0]
  open_source := (isOpen_arcFrom θ₀).preimage hp
  open_target := (isOpen_arcFrom θ₀).prod isOpen_univ
  continuousOn_toFun := by
    refine hp.continuousOn.prodMk ?_
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have h1 : ContinuousOn (fun x => ((-angleFrom k θ₀ (p x), x) : ℝ × E)) (p ⁻¹' arcFrom θ₀) :=
      (((continuousOn_angleFrom k θ₀).comp hp.continuousOn fun x hx => hx).neg).prodMk
        continuousOn_id
    exact hflow.comp_continuousOn h1
  continuousOn_invFun := by
    have h1 : ContinuousOn (fun q : Circle × ↥(p ⁻¹' {θ₀}) =>
        ((angleFrom k θ₀ q.1, (q.2 : E)) : ℝ × E)) (arcFrom θ₀ ×ˢ Set.univ) :=
      ((continuousOn_angleFrom k θ₀).comp continuousOn_fst fun q hq => hq.1).prodMk
        (continuous_subtype_val.comp continuous_snd).continuousOn
    exact hflow.comp_continuousOn h1
  baseSet := arcFrom θ₀
  open_baseSet := isOpen_arcFrom θ₀
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- A continuous map to the circle that is equivariant for a flow which turns the circle is locally
trivial with fibre its own fibre. -/
theorem exists_trivialization_of_equivariant (θ₀ : Circle) :
    ∃ e : Bundle.Trivialization (p ⁻¹' {θ₀}) p, θ₀ ∈ e.baseSet :=
  ⟨trivializationOfFlow flow hflow h0 hadd hp hk hequi θ₀, mem_arcFrom_self θ₀⟩

end

/-- The polynomial `Z₁ ^ a - Z₂ ^ b` in the complex coordinates `Z₁ = √2 z₁`, `Z₂ = √2 z₂` of
`ℝ⁴ = ℂ²`. -/
def poly (a b : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : ℂ := (√2 * z₁ x) ^ a - (√2 * z₂ x) ^ b

/-- The polynomial `Z₁ ^ a - Z₂ ^ b` is continuous. -/
theorem continuous_poly (a b : ℕ) : Continuous (poly a b) :=
  ((continuous_const.mul continuous_z₁).pow a).sub ((continuous_const.mul continuous_z₂).pow b)

/-- The weighted rotation of `ℝ⁴ = ℂ²` by the angle `s`, with weights `(b, a)`: it multiplies the
first complex coordinate by `e ^ (i b s)` and the second by `e ^ (i a s)`. -/
def rotate (a b : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  pt (Circle.exp (b * s) * z₁ x) (Circle.exp (a * s) * z₂ x)

/-- The first complex coordinate of a rotated point. -/
@[simp] theorem z₁_rotate (a b : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    z₁ (rotate a b s x) = Circle.exp (b * s) * z₁ x := z₁_pt _ _

/-- The second complex coordinate of a rotated point. -/
@[simp] theorem z₂_rotate (a b : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    z₂ (rotate a b s x) = Circle.exp (a * s) * z₂ x := z₂_pt _ _

/-- The weighted rotations preserve the norm. -/
theorem norm_rotate (a b : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖rotate a b s x‖ = ‖x‖ := by
  have h : ‖rotate a b s x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, z₁_rotate, z₂_rotate, norm_mul, norm_mul, Circle.norm_coe,
      Circle.norm_coe, one_mul, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The rotation by the angle zero is the identity. -/
@[simp] theorem rotate_zero (a b : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : rotate a b 0 x = x := by
  simp [rotate]

/-- The weighted rotations form a flow. -/
theorem rotate_add (a b : ℕ) (s t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    rotate a b (s + t) x = rotate a b s (rotate a b t x) := by
  simp [rotate, mul_add, Circle.exp_add, mul_assoc]

/-- The weighted rotation by the angle `s` multiplies the polynomial `Z₁ ^ a - Z₂ ^ b` by
`e ^ (i a b s)`. -/
theorem poly_rotate (a b : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    poly a b (rotate a b s x) = Circle.exp (a * b * s) * poly a b x := by
  have h1 : ((Circle.exp (b * s) : Circle) : ℂ) ^ a = Circle.exp (a * b * s) := by
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, mul_assoc]
  have h2 : ((Circle.exp (a * s) : Circle) : ℂ) ^ b = Circle.exp (a * b * s) := by
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, mul_left_comm, mul_assoc]
  rw [poly, poly, z₁_rotate, z₂_rotate, mul_left_comm, mul_pow, h1, mul_left_comm (√2 : ℂ),
    mul_pow _ _ b, h2, mul_sub]

/-- The weighted rotation of a point depends continuously on the angle and the point. -/
theorem continuous_rotate (a b : ℕ) :
    Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 4) => rotate a b q.1 q.2 := by
  unfold rotate
  refine continuous_pt.comp (Continuous.prodMk ?_ ?_)
  · exact (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))).mul
      (continuous_z₁.comp continuous_snd)
  · exact (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))).mul
      (continuous_z₂.comp continuous_snd)

/-- The zero set of the polynomial `Z₁ ^ a - Z₂ ^ b` in the three-sphere. -/
def zeroSet (a b : ℕ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | poly a b (x : EuclideanSpace ℝ (Fin 4)) = 0}

/-- The zero set of the polynomial `Z₁ ^ a - Z₂ ^ b` is closed in the three-sphere. -/
theorem isClosed_zeroSet (a b : ℕ) : IsClosed (zeroSet a b) :=
  isClosed_eq ((continuous_poly a b).comp continuous_subtype_val) continuous_const

/-- The Milnor map of the polynomial `Z₁ ^ a - Z₂ ^ b`: the direction `f / |f|` of its value,
defined on the complement of its zero set in the three-sphere. -/
def milnorMap (a b : ℕ) (x : ↥((zeroSet a b)ᶜ)) : Circle where
  val := poly a b (x : EuclideanSpace ℝ (Fin 4)) / ‖poly a b (x : EuclideanSpace ℝ (Fin 4))‖
  property := mem_sphere_zero_iff_norm.2 <| by
    have h : poly a b (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := x.2
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

/-- The Milnor map as a complex number. -/
theorem coe_milnorMap (a b : ℕ) (x : ↥((zeroSet a b)ᶜ)) :
    (milnorMap a b x : ℂ) =
      poly a b (x : EuclideanSpace ℝ (Fin 4)) / ‖poly a b (x : EuclideanSpace ℝ (Fin 4))‖ := rfl

/-- The Milnor map is continuous. -/
theorem continuous_milnorMap (a b : ℕ) : Continuous (milnorMap a b) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun x : ↥((zeroSet a b)ᶜ) => poly a b (x : EuclideanSpace ℝ (Fin 4)) :=
    (continuous_poly a b).comp (continuous_subtype_val.comp continuous_subtype_val)
  refine h1.div (Complex.continuous_ofReal.comp h1.norm) fun x => ?_
  have h : poly a b (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := x.2
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)

/-- The weighted rotations as a flow on the complement of the zero set of `Z₁ ^ a - Z₂ ^ b` in
the three-sphere. -/
def flow (a b : ℕ) (s : ℝ) (x : ↥((zeroSet a b)ᶜ)) : ↥((zeroSet a b)ᶜ) :=
  ⟨⟨rotate a b s (x : EuclideanSpace ℝ (Fin 4)), mem_sphere_zero_iff_norm.2 <| by
    rw [norm_rotate]
    exact mem_sphere_zero_iff_norm.1 x.1.2⟩, by
    have h : poly a b (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := x.2
    change poly a b (rotate a b s (x : EuclideanSpace ℝ (Fin 4))) ≠ 0
    rw [poly_rotate]
    exact mul_ne_zero (Circle.coe_ne_zero _) h⟩

/-- The underlying point of a point moved by the flow. -/
theorem coe_flow (a b : ℕ) (s : ℝ) (x : ↥((zeroSet a b)ᶜ)) :
    ((flow a b s x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      rotate a b s (x : EuclideanSpace ℝ (Fin 4)) := rfl

/-- The flow depends continuously on the time and the point. -/
theorem continuous_flow (a b : ℕ) :
    Continuous fun q : ℝ × ↥((zeroSet a b)ᶜ) => flow a b q.1 q.2 := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact (continuous_rotate a b).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))

/-- The flow at time zero is the identity. -/
theorem flow_zero (a b : ℕ) (x : ↥((zeroSet a b)ᶜ)) : flow a b 0 x = x :=
  Subtype.ext (Subtype.ext (rotate_zero a b _))

/-- The flow at time `s + t` is the flow at time `t` followed by the flow at time `s`. -/
theorem flow_add (a b : ℕ) (s t : ℝ) (x : ↥((zeroSet a b)ᶜ)) :
    flow a b (s + t) x = flow a b s (flow a b t x) :=
  Subtype.ext (Subtype.ext (rotate_add a b s t _))

/-- The Milnor map is equivariant: the flow at time `s` rotates its value by the angle
`a b s`. -/
theorem milnorMap_flow (a b : ℕ) (s : ℝ) (x : ↥((zeroSet a b)ᶜ)) :
    milnorMap a b (flow a b s x) = Circle.exp (a * b * s) * milnorMap a b x := by
  apply Subtype.ext
  rw [Circle.coe_mul, coe_milnorMap, coe_milnorMap, coe_flow, poly_rotate, norm_mul,
    Circle.norm_coe, one_mul, mul_div_assoc]

/-- The Milnor map of `Z₁ ^ a - Z₂ ^ b` with positive exponents is locally trivial, with fibre
its own fibre. -/
theorem exists_trivialization_milnorMap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (θ : Circle) :
    ∃ e : Bundle.Trivialization (milnorMap a b ⁻¹' {θ}) (milnorMap a b), θ ∈ e.baseSet :=
  exists_trivialization_of_equivariant (flow a b) (continuous_flow a b) (flow_zero a b)
    (flow_add a b) (continuous_milnorMap a b) (k := a * b)
    (mul_ne_zero (Nat.cast_ne_zero.2 ha.ne') (Nat.cast_ne_zero.2 hb.ne')) (milnorMap_flow a b) θ

/-- The fibre of the Milnor map over `θ` consists of the points of the three-sphere where
`Z₁ ^ a - Z₂ ^ b` is a positive multiple of `θ`. -/
theorem image_milnorMap_fibre (a b : ℕ) (θ : Circle) :
    (Subtype.val : ↥((zeroSet a b)ᶜ) → _) '' (milnorMap a b ⁻¹' {θ}) =
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ c : ℝ, 0 < c ∧ poly a b (x : EuclideanSpace ℝ (Fin 4)) = c * θ} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h : poly a b (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 := y.2
    have h1 : (milnorMap a b y : ℂ) = θ := congrArg Subtype.val hy
    refine ⟨‖poly a b (y : EuclideanSpace ℝ (Fin 4))‖, norm_pos_iff.2 h, ?_⟩
    rw [← h1, coe_milnorMap, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]
  · rintro ⟨c, hc, hx⟩
    have h : poly a b (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
      rw [hx]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Circle.coe_ne_zero _)
    refine ⟨⟨x, h⟩, Subtype.ext ?_, rfl⟩
    rw [coe_milnorMap]
    change poly a b (x : EuclideanSpace ℝ (Fin 4)) / ‖poly a b (x : EuclideanSpace ℝ (Fin 4))‖ = θ
    rw [hx, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hc.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hc.ne')]

/-- The closed Milnor fibre over `θ`: the points of the three-sphere where `Z₁ ^ a - Z₂ ^ b` is a
non-negative multiple of `θ`, that is, the fibre of the Milnor map over `θ` together with the
zero set. -/
def closedFibre (a b : ℕ) (θ : Circle) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ∃ c : ℝ, 0 ≤ c ∧ poly a b (x : EuclideanSpace ℝ (Fin 4)) = c * θ}

/-- The closed Milnor fibre contains the zero set. -/
theorem zeroSet_subset_closedFibre (a b : ℕ) (θ : Circle) : zeroSet a b ⊆ closedFibre a b θ :=
  fun x hx => ⟨0, le_rfl, by rw [Complex.ofReal_zero, zero_mul]; exact hx⟩

/-- The closed Milnor fibre over `θ` with the zero set removed is the fibre of the Milnor map
over `θ`. -/
theorem closedFibre_diff_zeroSet (a b : ℕ) (θ : Circle) :
    closedFibre a b θ \ zeroSet a b =
      (Subtype.val : ↥((zeroSet a b)ᶜ) → _) '' (milnorMap a b ⁻¹' {θ}) := by
  rw [image_milnorMap_fibre]
  ext x
  constructor
  · rintro ⟨⟨c, hc, h⟩, hx⟩
    refine ⟨c, lt_of_le_of_ne hc fun h0 => hx ?_, h⟩
    change poly a b (x : EuclideanSpace ℝ (Fin 4)) = 0
    rw [h, ← h0, Complex.ofReal_zero, zero_mul]
  · rintro ⟨c, hc, h⟩
    refine ⟨⟨c, hc.le, h⟩, fun hx => ?_⟩
    have hx' : poly a b (x : EuclideanSpace ℝ (Fin 4)) = 0 := hx
    rw [h, mul_eq_zero, Complex.ofReal_eq_zero] at hx'
    exact hx'.elim hc.ne' (Circle.coe_ne_zero θ)

/-- The weighted rotations preserve the three-sphere. -/
theorem rotate_mem_sphere (a b : ℕ) (s : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    rotate a b s x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  mem_sphere_zero_iff_norm.2 ((norm_rotate a b s x).trans (mem_sphere_zero_iff_norm.1 x.2))

/-- The weighted rotation by the angle `s` maps the closed Milnor fibre over `θ` into the closed
Milnor fibre over `e ^ (i a b s) θ`. -/
theorem rotate_mem_closedFibre {a b : ℕ} {θ θ' : Circle} {s : ℝ}
    (hs : Circle.exp ((a : ℝ) * (b : ℝ) * s) * θ = θ')
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ closedFibre a b θ)
    (hmem : rotate a b s x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (⟨rotate a b s x, hmem⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      closedFibre a b θ' := by
  obtain ⟨c, hc, h⟩ := hx
  refine ⟨c, hc, ?_⟩
  change poly a b (rotate a b s x) = c * θ'
  rw [poly_rotate, h, ← hs, Circle.coe_mul]
  ring

/-- The weighted rotation by the angle `s` as a homeomorphism from the closed Milnor fibre over
`θ` onto the closed Milnor fibre over `θ' = e ^ (i a b s) θ`. -/
def closedFibreHomeomorph {a b : ℕ} {θ θ' : Circle} {s : ℝ}
    (hs : Circle.exp ((a : ℝ) * (b : ℝ) * s) * θ = θ') :
    ↥(closedFibre a b θ) ≃ₜ ↥(closedFibre a b θ') where
  toFun x := ⟨⟨rotate a b s x, rotate_mem_sphere a b s x⟩, rotate_mem_closedFibre hs x.2 _⟩
  invFun y := ⟨⟨rotate a b (-s) y, rotate_mem_sphere a b (-s) y⟩,
    rotate_mem_closedFibre (by
      rw [← hs, ← mul_assoc, ← Circle.exp_add]
      rw [show (a : ℝ) * (b : ℝ) * -s + (a : ℝ) * (b : ℝ) * s = 0 by ring,
        Circle.exp_zero, one_mul]) y.2 _⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change rotate a b (-s) (rotate a b s x) = x
    rw [← rotate_add, neg_add_cancel, rotate_zero]
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    change rotate a b s (rotate a b (-s) y) = y
    rw [← rotate_add, add_neg_cancel, rotate_zero]
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_rotate a b).comp (continuous_const.prodMk
      (continuous_subtype_val.comp continuous_subtype_val))) _) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_rotate a b).comp (continuous_const.prodMk
      (continuous_subtype_val.comp continuous_subtype_val))) _) _

/-- For positive exponents the closed Milnor fibres of `Z₁ ^ a - Z₂ ^ b` over any two points of
the circle are homeomorphic, by a weighted rotation. -/
theorem nonempty_closedFibre_homeomorph {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (θ θ' : Circle) :
    Nonempty (↥(closedFibre a b θ) ≃ₜ ↥(closedFibre a b θ')) := by
  have hab : (a : ℝ) * (b : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 ha.ne') (Nat.cast_ne_zero.2 hb.ne')
  refine ⟨closedFibreHomeomorph (s := Complex.arg ((θ' * θ⁻¹ : Circle) : ℂ) / ((a : ℝ) * b)) ?_⟩
  rw [mul_div_cancel₀ _ hab, Circle.exp_arg, inv_mul_cancel_right]

end Knot.Milnor
