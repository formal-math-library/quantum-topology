import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surgery.UnknotFilling
import Canon.Lemmas.Topology.CliffordSplitting

/-!
# The exterior of the unknot is a solid torus

The exterior `x₂² + x₃² ≥ 1/2` of the standard tube of the great circle of `S³` is the first
solid torus of the Clifford splitting, parametrised by `D² × S¹` through
`Complex.cliffordInner (z, v) = (z / √2, √(1 - |z|² / 2) v)`. On the boundary torus this
parametrisation is `(z, w) ↦ (z, w)/√2`.

* `FurtherProofs.DInvariant.Surgery.Unknot.exteriorHomeo`: the homeomorphism of `D² × S¹` onto the
  exterior.
* `FurtherProofs.DInvariant.Surgery.Unknot.isDehnFilling_exterior_tube_zero_iff`: the Dehn
  fillings of the exterior along the curve `u ↦ (uᵃ, uᵇ)/√2` of its boundary torus are the Dehn
  fillings of the solid torus along the curve `u ↦ (uᵃ, uᵇ)`.
* `FurtherProofs.DInvariant.Surgery.Unknot.tubeMap_eq`: the `k` times twisted tube of the great
  circle is the standard tube with the disc coordinate rotated, `(t, w) ↦ (e^{it}, e^{ikt} w)/√(1 +
  |w|²)`; it has the same open tube, exterior and boundary torus (`openTube_tube`, `exterior_tube`,
  `boundaryTorus_tube`).
* `FurtherProofs.DInvariant.Surgery.Unknot.tube_slope_eq`: the curve `u ↦ T (q arg u, uᵖ)` of the
  `k` times twisted tube `T` is the curve `u ↦ (uᵠ, u^(p + k q))/√2`.
* `FurtherProofs.DInvariant.Surgery.Unknot.isDehnFilling_exterior_tube_iff`: the Dehn fillings of
  the exterior along that curve of the `k` times twisted tube are the Dehn fillings of the solid
  torus along the curve `u ↦ (uᵠ, u^(p + k q))`. -/

open scoped Manifold

open Set Metric Topology

noncomputable section

namespace FurtherProofs.DInvariant.Surgery.Unknot

/-- The squared radius `x₂² + x₃²` of the point `(z / √2, √(1 - |z|² / 2) v)` of the first solid
torus of the Clifford splitting is `1 - |z|² / 2`. -/
lemma radSq_cliffordInner (x : closedBall (0 : ℂ) 1 × Circle) :
    (Complex.cliffordInner x).1 2 ^ 2 + (Complex.cliffordInner x).1 3 ^ 2 =
      1 - ‖(x.1 : ℂ)‖ ^ 2 / 2 := by
  have h : (Complex.cliffordInner x).1 2 ^ 2 + (Complex.cliffordInner x).1 3 ^ 2 =
      ‖((Complex.cliffordRadius x.1 : ℝ) : ℂ) * (x.2 : ℂ)‖ ^ 2 := by
    rw [norm_sq_complex]; rfl
  rw [h, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (Complex.cliffordRadius_pos x.1).le, Complex.cliffordRadius_sq]

/-- The squared radius `x₂² + x₃²` of the point `(√(1 - |z|² / 2) v, z / √2)` of the second
solid torus of the Clifford splitting is `|z|² / 2`. -/
lemma radSq_cliffordOuter (x : closedBall (0 : ℂ) 1 × Circle) :
    (Complex.cliffordOuter x).1 2 ^ 2 + (Complex.cliffordOuter x).1 3 ^ 2 =
      ‖(x.1 : ℂ)‖ ^ 2 / 2 := by
  have h : (Complex.cliffordOuter x).1 2 ^ 2 + (Complex.cliffordOuter x).1 3 ^ 2 =
      ‖(x.1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 := by
    rw [norm_sq_complex]; rfl
  rw [h, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow,
    Real.sq_sqrt zero_le_two]

/-- A point of the closed unit disc of norm at least one has norm one. -/
lemma norm_eq_one_of_sq_ge (z : closedBall (0 : ℂ) 1) (h : 1 ≤ ‖(z : ℂ)‖ ^ 2) :
    ‖(z : ℂ)‖ = 1 := by
  have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have h0 : 0 ≤ ‖(z : ℂ)‖ := norm_nonneg _
  nlinarith

/-- The first solid torus of the Clifford splitting is the exterior `x₂² + x₃² ≥ 1/2` of the
radial tube of the great circle. -/
lemma range_cliffordInner :
    range Complex.cliffordInner =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [mem_ofPred_eq, radSq_cliffordInner]
    linarith [Complex.norm_sq_le_one_of_mem_closedBall x.1]
  · intro hy
    have hy' : 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2 := hy
    have hmem : y ∈ range Complex.cliffordInner ∪ range Complex.cliffordOuter := by
      rw [Complex.range_cliffordInner_union]; exact mem_univ y
    rcases hmem with h | ⟨x, rfl⟩
    · exact h
    · rw [radSq_cliffordOuter] at hy'
      have hx : ‖(x.1 : ℂ)‖ = 1 := norm_eq_one_of_sq_ge x.1 (by linarith)
      have hmem : Complex.cliffordOuter x ∈
          range Complex.cliffordInner ∩ range Complex.cliffordOuter := by
        rw [Complex.range_cliffordInner_inter']
        exact ⟨x, hx, rfl⟩
      exact hmem.1

/-- The boundary torus of the first solid torus of the Clifford splitting is the torus
`x₂² + x₃² = 1/2`. -/
lemma cliffordInner_image_boundary :
    Complex.cliffordInner '' {x | ‖(x.1 : ℂ)‖ = 1} =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | y.1 2 ^ 2 + y.1 3 ^ 2 = 1 / 2} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖(x.1 : ℂ)‖ = 1 := hx
    rw [mem_ofPred_eq, radSq_cliffordInner, hx']
    norm_num
  · intro hy
    have hy' : y.1 2 ^ 2 + y.1 3 ^ 2 = 1 / 2 := hy
    obtain ⟨x, rfl⟩ : y ∈ range Complex.cliffordInner := by
      rw [range_cliffordInner]; exact hy'.ge
    rw [radSq_cliffordInner] at hy'
    exact ⟨x, norm_eq_one_of_sq_ge x.1 (by linarith), rfl⟩

/-- The first solid torus of the Clifford splitting is the exterior of the standard tube of the
great circle. -/
lemma range_cliffordInner_eq_exterior :
    range Complex.cliffordInner = (Knot.SphereTube.tube 0).exterior := by
  rw [range_cliffordInner, exterior_tube_zero]

/-- The exterior of the standard tube of the great circle is a solid torus: the
parametrisation `(z, v) ↦ (z / √2, √(1 - |z|² / 2) v)`, as a homeomorphism of `D² × S¹` onto
the exterior. -/
def exteriorHomeo : closedBall (0 : ℂ) 1 × Circle ≃ₜ (Knot.SphereTube.tube 0).exterior :=
  Complex.isClosedEmbedding_cliffordInner.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_cliffordInner_eq_exterior)

/-- The homeomorphism of the solid torus onto the exterior is the Clifford parametrisation. -/
lemma coe_exteriorHomeo (x : closedBall (0 : ℂ) 1 × Circle) :
    (exteriorHomeo x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Complex.cliffordInner x := rfl

/-- The homeomorphism of the solid torus onto the exterior carries the boundary torus
`∂D² × S¹` onto the boundary torus of the tube. -/
lemma exteriorHomeo_image_boundary (i : Fin 1) :
    exteriorHomeo '' {x | ‖(x.1 : ℂ)‖ = 1} =
      Subtype.val ⁻¹' (Knot.SphereTube.tube 0).boundaryTorus i := by
  ext y
  rw [mem_preimage, boundaryTorus_tube_zero, ← cliffordInner_image_boundary]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, Subtype.ext hxy⟩

/-- On the Clifford torus the Clifford parametrisation is the radial tube:
`(z, w) ↦ (z, w)/√2` for `z`, `w` on the unit circle. -/
lemma cliffordInner_circle (z w : Circle) :
    Complex.cliffordInner (⟨(z : ℂ), mem_closedBall_zero_iff.2 z.norm_coe.le⟩, w) =
      tubeFun z (w : ℂ) := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hh : hyp (w : ℂ) = Real.sqrt 2 := by
    unfold hyp
    rw [nsq_eq_norm_sq, Circle.norm_coe]
    norm_num
  have hr : Complex.cliffordRadius ⟨(z : ℂ), mem_closedBall_zero_iff.2 z.norm_coe.le⟩ =
      1 / Real.sqrt 2 := by
    have h1 : Complex.cliffordRadius ⟨(z : ℂ), mem_closedBall_zero_iff.2 z.norm_coe.le⟩ ^ 2 =
        (1 / Real.sqrt 2) ^ 2 := by
      rw [Complex.cliffordRadius_sq, div_pow, Real.sq_sqrt zero_le_two]
      show 1 - ‖(z : ℂ)‖ ^ 2 / 2 = 1 ^ 2 / 2
      rw [Circle.norm_coe]
      norm_num
    exact (sq_eq_sq₀ (Complex.cliffordRadius_pos _).le (by positivity)).1 h1
  apply Subtype.ext
  ext i
  fin_cases i
  · show ((z : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)).re = (z : ℂ).re / hyp (w : ℂ)
    rw [hh, Complex.div_ofReal_re]
  · show ((z : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)).im = (z : ℂ).im / hyp (w : ℂ)
    rw [hh, Complex.div_ofReal_im]
  · show (((Complex.cliffordRadius ⟨(z : ℂ), mem_closedBall_zero_iff.2 z.norm_coe.le⟩ : ℝ) : ℂ) *
      (w : ℂ)).re = (w : ℂ).re / hyp (w : ℂ)
    rw [hh, hr, Complex.re_ofReal_mul]
    ring
  · show (((Complex.cliffordRadius ⟨(z : ℂ), mem_closedBall_zero_iff.2 z.norm_coe.le⟩ : ℝ) : ℂ) *
      (w : ℂ)).im = (w : ℂ).im / hyp (w : ℂ)
    rw [hh, hr, Complex.im_ofReal_mul]
    ring

/-- On the boundary torus the homeomorphism of the solid torus onto the exterior is the radial
tube: `(z, w) ↦ (z, w)/√2` for `z`, `w` on the unit circle. -/
lemma coe_exteriorHomeo_circle (z w : Circle) :
    (exteriorHomeo (⟨(z : ℂ), mem_closedBall_zero_iff.2 z.norm_coe.le⟩, w) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = tubeFun z (w : ℂ) := by
  rw [coe_exteriorHomeo, cliffordInner_circle]

/-- The Dehn fillings of the exterior of the standard tube of the great circle along the curve
`u ↦ (uᵃ, uᵇ)/√2` of its boundary torus are the Dehn fillings of the solid torus `D² × S¹` along
the curve `u ↦ (uᵃ, uᵇ)` of its boundary torus. -/
theorem isDehnFilling_exterior_tube_zero_iff (a b : ℤ)
    (c : Fin 1 → Circle → (Knot.SphereTube.tube 0).exterior)
    (hc : ∀ i u, (c i u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      tubeFun (u ^ a) ((u ^ b : Circle) : ℂ))
    (W : Type*) [TopologicalSpace W] :
    Manifold3.IsDehnFilling (Knot.SphereTube.tube 0).exterior
        (fun i => Subtype.val ⁻¹' (Knot.SphereTube.tube 0).boundaryTorus i) c W ↔
      Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
        (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ a : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩, u ^ b)) W := by
  have hT : (fun i : Fin 1 => Subtype.val ⁻¹' (Knot.SphereTube.tube 0).boundaryTorus i) =
      fun _ : Fin 1 => exteriorHomeo '' {x | ‖(x.1 : ℂ)‖ = 1} := by
    funext i
    exact (exteriorHomeo_image_boundary i).symm
  have hc' : c = fun _ u => exteriorHomeo (⟨((u ^ a : Circle) : ℂ),
      mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩, u ^ b) := by
    funext i u
    exact Subtype.ext ((hc i u).trans (coe_exteriorHomeo_circle _ _).symm)
  rw [hT, hc']
  constructor
  · intro h
    have h' := Manifold3.IsDehnFilling.of_homeomorph exteriorHomeo.symm h
    have h1 : (fun _ : Fin 1 => exteriorHomeo.symm '' (exteriorHomeo '' {x | ‖(x.1 : ℂ)‖ = 1})) =
        fun _ : Fin 1 => {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} := by
      funext _
      rw [← image_comp]
      simp
    rw [h1] at h'
    simpa using h'
  · intro h
    exact Manifold3.IsDehnFilling.of_homeomorph exteriorHomeo h

/-! ### The twisted tubes of the great circle -/

/-- The `k` times twisted tube of the great circle is the standard tube with the disc coordinate
rotated by `e^{ikt}`. -/
lemma tubeMap_eq_tubeMap_zero (k : ℤ) (p : ℝ × ℂ) :
    Knot.SphereTube.tubeMap k p = Knot.SphereTube.tubeMap 0 (p.1, Knot.SphereTube.twist k p) := by
  have hrho : Knot.SphereTube.rho (p.1, Knot.SphereTube.twist k p) = Knot.SphereTube.rho p := by
    unfold Knot.SphereTube.rho
    rw [Knot.SphereTube.norm_twist]
  have htw : Knot.SphereTube.twist 0 (p.1, Knot.SphereTube.twist k p) =
      Knot.SphereTube.twist k p := by
    simp [Knot.SphereTube.twist]
  apply Subtype.ext
  rw [Knot.SphereTube.coe_tubeMap, Knot.SphereTube.coe_tubeMap]
  unfold Knot.SphereTube.tubeFun
  rw [hrho, htw]

/-- The rotated disc coordinate `e^{ikt} w`, in terms of the point `e^{it}` of the circle. -/
lemma twist_eq (k : ℤ) (t : ℝ) (w : ℂ) :
    Knot.SphereTube.twist k (t, w) = ((Circle.exp t ^ k : Circle) : ℂ) * w := by
  unfold Knot.SphereTube.twist
  rw [← Circle.exp_intCast_mul, Circle.coe_exp]
  push_cast
  rfl

/-- The `k` times twisted tube of the great circle, in terms of the radial tube:
`(t, w) ↦ (e^{it}, e^{ikt} w)/√(1 + |w|²)`. -/
lemma tubeMap_eq (k : ℤ) (t : ℝ) (w : ℂ) :
    Knot.SphereTube.tubeMap k (t, w) =
      tubeFun (Circle.exp t) (((Circle.exp t ^ k : Circle) : ℂ) * w) := by
  rw [tubeMap_eq_tubeMap_zero, tubeMap_zero_eq, twist_eq]

/-- Rotating the disc coordinate back: the standard tube is the `k` times twisted tube with the
disc coordinate rotated by `e^{-ikt}`. -/
lemma tubeMap_zero_eq_tubeMap (k : ℤ) (p : ℝ × ℂ) :
    Knot.SphereTube.tubeMap 0 p = Knot.SphereTube.tubeMap k (p.1, Knot.SphereTube.twist (-k) p) := by
  rw [tubeMap_eq_tubeMap_zero k]
  congr 2
  obtain ⟨t, w⟩ := p
  rw [twist_eq, twist_eq, ← mul_assoc, ← Circle.coe_mul, ← zpow_add]
  simp

/-- The image under the `k` times twisted tube of a set `ℝ × S`, for a set `S` of the plane given
by a condition on the modulus, does not depend on `k`. -/
lemma tubeMap_image_prod (k : ℤ) (P : ℝ → Prop) :
    Knot.SphereTube.tubeMap k '' (univ ×ˢ {w : ℂ | P ‖w‖}) =
      Knot.SphereTube.tubeMap 0 '' (univ ×ˢ {w : ℂ | P ‖w‖}) := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(p.1, Knot.SphereTube.twist k p), ⟨mem_univ _, ?_⟩, (tubeMap_eq_tubeMap_zero k p).symm⟩
    show P ‖Knot.SphereTube.twist k p‖
    rw [Knot.SphereTube.norm_twist]
    exact hp.2
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(p.1, Knot.SphereTube.twist (-k) p), ⟨mem_univ _, ?_⟩,
      (tubeMap_zero_eq_tubeMap k p).symm⟩
    show P ‖Knot.SphereTube.twist (-k) p‖
    rw [Knot.SphereTube.norm_twist]
    exact hp.2

/-- The open tube of the `k` times twisted tube of the great circle is that of the standard
tube. -/
lemma openTube_tube (k : ℤ) :
    (Knot.SphereTube.tube k).openTube = (Knot.SphereTube.tube 0).openTube := by
  have h : ball (0 : ℂ) 1 = {w : ℂ | ‖w‖ < 1} := by
    ext w
    simp
  unfold Knot.Tube.openTube
  rw [h]
  exact iUnion_congr fun _ => tubeMap_image_prod k (· < 1)

/-- The exterior of the `k` times twisted tube of the great circle is that of the standard
tube. -/
lemma exterior_tube (k : ℤ) :
    (Knot.SphereTube.tube k).exterior = (Knot.SphereTube.tube 0).exterior := by
  unfold Knot.Tube.exterior
  rw [openTube_tube]

/-- The boundary torus of the `k` times twisted tube of the great circle is that of the standard
tube. -/
lemma boundaryTorus_tube (k : ℤ) (i : Fin 1) :
    (Knot.SphereTube.tube k).boundaryTorus i = (Knot.SphereTube.tube 0).boundaryTorus i := by
  have h : sphere (0 : ℂ) 1 = {w : ℂ | ‖w‖ = 1} := by
    ext w
    simp
  unfold Knot.Tube.boundaryTorus
  rw [h]
  exact tubeMap_image_prod k (· = 1)

/-- The curve `u ↦ T (q arg u, uᵖ)` on the boundary torus of the `k` times twisted tube `T` of
the great circle is the curve `u ↦ (uᵠ, u^(p + k q))/√2`: it runs `p + k q` times along the
meridian and `q` times along the parallel of the standard tube. -/
lemma tube_slope_eq (k : ℤ) (i : Fin 1) (p q : ℤ) (u : Circle) :
    Knot.SphereTube.tube k i (q * Complex.arg (u : ℂ), ((u ^ p : Circle) : ℂ)) =
      tubeFun (u ^ q) ((u ^ (p + k * q) : Circle) : ℂ) := by
  show Knot.SphereTube.tubeMap k (q * Complex.arg (u : ℂ), ((u ^ p : Circle) : ℂ)) = _
  rw [tubeMap_eq, Circle.exp_intCast_mul, Circle.exp_arg, ← Circle.coe_mul, ← zpow_mul,
    ← zpow_add]
  congr 3
  ring

/-- Two equal subsets of a space are homeomorphic, by a homeomorphism that does not move the
points. -/
lemma exists_homeomorph_of_eq {X : Type*} [TopologicalSpace X] {s t : Set X} (h : s = t) :
    ∃ e : s ≃ₜ t, (∀ x, ((e x : t) : X) = x) ∧ ∀ y, ((e.symm y : s) : X) = y :=
  ⟨Homeomorph.setCongr h, fun _ => rfl, fun _ => rfl⟩

/-- The Dehn fillings of the exterior of the `k` times twisted tube `T` of the great circle along
the curve `u ↦ T (q arg u, uᵖ)` of its boundary torus are the Dehn fillings of the solid torus
`D² × S¹` along the curve `u ↦ (uᵠ, u^(p + k q))` of its boundary torus. -/
theorem isDehnFilling_exterior_tube_iff (k p q : ℤ)
    (c : Fin 1 → Circle → (Knot.SphereTube.tube k).exterior)
    (hc : ∀ i u, (c i u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.SphereTube.tube k i (q * Complex.arg (u : ℂ), ((u ^ p : Circle) : ℂ)))
    (W : Type*) [TopologicalSpace W] :
    Manifold3.IsDehnFilling (Knot.SphereTube.tube k).exterior
        (fun i => Subtype.val ⁻¹' (Knot.SphereTube.tube k).boundaryTorus i) c W ↔
      Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
        (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ q : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩, u ^ (p + k * q))) W := by
  obtain ⟨e, he, hes⟩ : ∃ e : (Knot.SphereTube.tube k).exterior ≃ₜ
      (Knot.SphereTube.tube 0).exterior,
      (∀ x, ((e x : (Knot.SphereTube.tube 0).exterior) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x) ∧
      ∀ y, ((e.symm y : (Knot.SphereTube.tube k).exterior) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y :=
    exists_homeomorph_of_eq (exterior_tube k)
  have hT : (fun i : Fin 1 => e '' (Subtype.val ⁻¹' (Knot.SphereTube.tube k).boundaryTorus i)) =
      fun i => Subtype.val ⁻¹' (Knot.SphereTube.tube 0).boundaryTorus i := by
    funext i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_preimage, he, ← boundaryTorus_tube k]
      exact hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [mem_preimage, hes, boundaryTorus_tube k]
      exact hy
  have hT' : (fun i : Fin 1 =>
      e.symm '' (Subtype.val ⁻¹' (Knot.SphereTube.tube 0).boundaryTorus i)) =
      fun i => Subtype.val ⁻¹' (Knot.SphereTube.tube k).boundaryTorus i := by
    funext i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_preimage, hes, boundaryTorus_tube k]
      exact hx
    · intro hy
      refine ⟨e y, ?_, e.symm_apply_apply y⟩
      rw [mem_preimage, he, ← boundaryTorus_tube k]
      exact hy
  rw [← isDehnFilling_exterior_tube_zero_iff q (p + k * q) (fun i u => e (c i u))
    (fun i u => by rw [he, hc, tube_slope_eq])]
  constructor
  · intro h
    have h' := Manifold3.IsDehnFilling.of_homeomorph e h
    rwa [hT] at h'
  · intro h
    have h' := Manifold3.IsDehnFilling.of_homeomorph e.symm h
    rw [hT'] at h'
    simpa using h'

end FurtherProofs.DInvariant.Surgery.Unknot

end
