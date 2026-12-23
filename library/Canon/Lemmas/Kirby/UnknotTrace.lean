/-
Surgery on the great circle and on the complex Hopf link of the 3-sphere: full twists, the twists
as gluing maps, and the boundary of the trace.
-/
import Canon.Kirby.FullTwist
import Canon.Lemmas.Kirby.FennRourkeWitness
import Canon.Lemmas.Kirby.FullTwist
import Canon.Lemmas.Kirby.FullTwistSphere
import Canon.Lemmas.Kirby.HopfTubeLinking
import Canon.Lemmas.Kirby.HopfTubeWinding
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Kirby.TwistDirection
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.OpensExtend
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Lemmas.Surgery.UnknotSolidTorus
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.DehnSurgery
import Canon.Surface.Torus

/-!
# Surgery on the great circle and on the Hopf link of the 3-sphere: twists, gluing maps, traces

The file has four parts.  The first treats the full twists about the great circle as maps of
the 3-sphere.  The second shows that the twist of the complement of the great circle is a gluing
map exhibiting the 3-sphere as the result of the Dehn surgery with framing `±1`.  The third
identifies the boundary of the trace of surgery on the great circle: the 3-sphere for the
framings `±1` and `S¹ × S²` for the framing `0`.  The fourth does the same for the complex Hopf
link with the framings `k` and `0`, where the boundary of the trace is the 3-sphere.
-/

section

/-!
## Full twists of the 3-sphere

The map `Kirby.fullTwist m` of `ℝ⁴ = ℂ²` keeps the norm, so it restricts to a map
`Kirby.fullTwistSphere m` of the unit sphere into itself.  Off the great circle `z₂ = 0` it is
the twist `(z, w) ↦ (z (w/|w|)^m, w)` of `Manifold3.UnknotSurgery`; hence it is smooth there and
preserves every orientation of the sphere.  On the great circle it is the identity and, for
`m ≠ 0`, it is not continuous.

### Main results

* `Kirby.fullTwist_eq_twistFun`: off the plane `z₂ = 0`, `m` full twists are the twist
  `(z, w) ↦ (z (w/|w|)^m, w)`.
* `Kirby.fullTwistSphere`: `m` full twists as a map of the 3-sphere.
* `Kirby.contMDiffAt_fullTwistSphere`, `Kirby.preservesAt_fullTwistSphere`: off the great circle
  the full twists are smooth and preserve orientation.
-/

open scoped Manifold ContDiff
open Metric

namespace Kirby

open Knot.SphereTube Manifold3.UnknotSurgery

/-- The point of `ℝ⁴` underlying the image of a point of the sphere under `m` full twists. -/
theorem coe_fullTwistSphere (m : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((fullTwistSphere m x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = fullTwist m x := rfl

end Kirby

end

section

/-!
## The twist about the great circle as a gluing map

The twist `(z, w) ↦ (z (w/|w|)^(-n), w)` of the complement of the great circle of the 3-sphere
(`Manifold3.UnknotSurgery.twistMap`) does not change `w`, so it maps the exterior `|w|² ≥ 1/2` of
each standard tube of the great circle onto itself.

For `ε = ±1` let `T` be the `ε` times twisted tube of the great circle, whose parallel has linking
number `ε` with the circle.  The twist with `n = ε` carries the parallel `u ↦ (u, u^ε)/√2` of `T`
to the curve `u ↦ (1, u^ε)/√2`, which bounds a disc in the solid torus of `T`.  So the twist of
the exterior and a parametrisation of that solid torus are gluing maps which exhibit the 3-sphere
as the result of the Dehn surgery with coefficient `0/1`, measured in `T`, on the great circle:
surgery with framing `±1` on an unknot gives the 3-sphere back.

### Main results

* `Manifold3.UnknotSurgery.exteriorTwist`: the twist as a homeomorphism of the exterior of a
  standard tube of the great circle.
* `Manifold3.UnknotSurgery.twistMap_eq_tubeFun`: the twist on the boundary torus.
* `Manifold3.UnknotSurgery.exists_isDehnSurgeryVia_exteriorTwist`: the gluing statement.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Manifold3.UnknotSurgery

open Knot.SphereTube

/-- The exterior of a standard tube of the great circle is the set `x₂² + x₃² ≥ 1/2`. -/
theorem mem_exterior_tube_iff (k : ℤ) (x : S3) :
    x ∈ (tube k).exterior ↔ 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2 := by
  rw [Surgery.Unknot.exterior_tube, Surgery.Unknot.exterior_tube_zero]
  rfl

/-- The boundary torus of a standard tube of the great circle is the set `x₂² + x₃² = 1/2`. -/
theorem mem_boundaryTorus_tube_iff (k : ℤ) (i : Fin 1) (x : S3) :
    x ∈ (tube k).boundaryTorus i ↔ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2 := by
  rw [Surgery.Unknot.boundaryTorus_tube, Surgery.Unknot.boundaryTorus_tube_zero]
  rfl

/-- The exterior of a standard tube of the great circle lies in the complement of the circle. -/
theorem mem_complement_of_mem_exterior_tube (k : ℤ) {x : S3} (hx : x ∈ (tube k).exterior) :
    x ∈ greatCircle.complement := by
  rw [mem_complement_greatCircle]
  intro hw
  have h2 : x.1 2 = 0 := congrArg Complex.re hw
  have h3 : x.1 3 = 0 := congrArg Complex.im hw
  rw [mem_exterior_tube_iff, h2, h3] at hx
  norm_num at hx

/-- A point outside the closed solid torus of a standard tube of the great circle lies in the
complement of the circle. -/
theorem mem_complement_of_notMem_closedTube (k : ℤ) {x : S3} (hx : x ∉ (tube k).closedTube) :
    x ∈ greatCircle.complement :=
  mem_complement_of_mem_exterior_tube k fun h =>
    hx (by rw [Knot.Tube.closedTube_eq]; exact Or.inl h)

/-- The twist does not change the third real coordinate. -/
theorem twistMap_apply_two (n : ℤ) (y : greatCircle.complement) :
    (twistMap n y).1 2 = y.1.1 2 :=
  congrArg Complex.re (wCoord_twistFun n y.1.1)

/-- The twist does not change the fourth real coordinate. -/
theorem twistMap_apply_three (n : ℤ) (y : greatCircle.complement) :
    (twistMap n y).1 3 = y.1.1 3 :=
  congrArg Complex.im (wCoord_twistFun n y.1.1)

/-- The twist maps the exterior of a standard tube of the great circle into itself. -/
theorem twistMap_mem_exterior_tube (k n : ℤ) {x : S3} (hx : x ∈ (tube k).exterior) :
    twistMap n ⟨x, mem_complement_of_mem_exterior_tube k hx⟩ ∈ (tube k).exterior := by
  rw [mem_exterior_tube_iff, twistMap_apply_two, twistMap_apply_three]
  exact (mem_exterior_tube_iff k x).1 hx

/-- The twist `(z, w) ↦ (z (w/|w|)^(-n), w)` as a homeomorphism of the exterior of a standard
tube of the great circle; its inverse is the opposite twist. -/
def exteriorTwist (k n : ℤ) : (tube k).exterior ≃ₜ (tube k).exterior where
  toFun x := ⟨twistMap n ⟨x.1, mem_complement_of_mem_exterior_tube k x.2⟩,
    twistMap_mem_exterior_tube k n x.2⟩
  invFun x := ⟨twistMap (-n) ⟨x.1, mem_complement_of_mem_exterior_tube k x.2⟩,
    twistMap_mem_exterior_tube k (-n) x.2⟩
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun y : greatCircle.complement => (y : S3))
      (twistSelf_twistSelf n ⟨x.1, mem_complement_of_mem_exterior_tube k x.2⟩)
  right_inv x := by
    apply Subtype.ext
    have h := twistSelf_twistSelf (-n) ⟨x.1, mem_complement_of_mem_exterior_tube k x.2⟩
    rw [neg_neg] at h
    exact congrArg (fun y : greatCircle.complement => (y : S3)) h
  continuous_toFun := ((contMDiff_twistMap n).continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun := ((contMDiff_twistMap (-n)).continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- The point of the sphere underlying the image of a point of the exterior under the twist. -/
theorem coe_exteriorTwist (k n : ℤ) (x : (tube k).exterior) :
    ((exteriorTwist k n x : (tube k).exterior) : S3) =
      twistMap n ⟨x.1, mem_complement_of_mem_exterior_tube k x.2⟩ := rfl

/-- The point of the sphere underlying the image of a point of the exterior under the inverse of
the twist. -/
theorem coe_exteriorTwist_symm (k n : ℤ) (x : (tube k).exterior) :
    (((exteriorTwist k n).symm x : (tube k).exterior) : S3) =
      twistMap (-n) ⟨x.1, mem_complement_of_mem_exterior_tube k x.2⟩ := rfl

/-- The twist of the exterior of a standard tube of the great circle maps the boundary torus
onto itself. -/
theorem exteriorTwist_image_boundaryTorus (k n : ℤ) (i : Fin 1) :
    exteriorTwist k n '' (Subtype.val ⁻¹' (tube k).boundaryTorus i) =
      Subtype.val ⁻¹' (tube k).boundaryTorus i := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_preimage, mem_boundaryTorus_tube_iff] at hx ⊢
    rw [coe_exteriorTwist, twistMap_apply_two, twistMap_apply_three]
    exact hx
  · intro hy
    refine ⟨(exteriorTwist k n).symm y, ?_, (exteriorTwist k n).apply_symm_apply y⟩
    rw [mem_preimage, mem_boundaryTorus_tube_iff] at hy ⊢
    rw [coe_exteriorTwist_symm, twistMap_apply_two, twistMap_apply_three]
    exact hy

/-- The twist in the coordinates of the boundary torus: it carries the point `(z, u)/√2`, for
`z` and `u` on the unit circle, to the point `(z u^(-n), u)/√2`. -/
theorem twistMap_eq_tubeFun (n : ℤ) (y : greatCircle.complement) (z u : Circle)
    (hy : (y : S3) = Surgery.Unknot.tubeFun z (u : ℂ)) :
    twistMap n y = Surgery.Unknot.tubeFun (z * u ^ (-n)) (u : ℂ) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t, ht⟩ := Circle.exp_surjective (z * Circle.exp θ ^ (-n))
  have hz : Circle.exp ((n : ℝ) * θ + t) = z := by
    rw [Circle.exp_add, Circle.exp_intCast_mul, ht, mul_comm z, ← mul_assoc, ← zpow_add]
    simp
  have hu : Complex.exp (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I) =
      ((Circle.exp θ : Circle) : ℂ) := by
    rw [Circle.coe_exp]
    simp
  have h1 := twistMap_eq_tubeMap n y t 0 θ (by
    rw [Surgery.Unknot.tubeMap_zero_eq, hz, hu]
    exact hy)
  rw [h1, Surgery.Unknot.tubeMap_zero_eq, ht, hu]

/-- **Surgery with framing `±1` on the great circle gives the 3-sphere.**  For `ε = ±1` let `T`
be the `ε` times twisted tube of the great circle.  The twist `(z, w) ↦ (z (w/|w|)^(-ε), w)` of
the exterior of `T`, together with a parametrisation of the solid torus of `T`, exhibits the
3-sphere as the result of the Dehn surgery on the great circle with coefficient `0/1` measured in
`T`: the meridian of the solid torus is glued onto the parallel of `T`, which the twist carries
to the curve `u ↦ (1, u^ε)/√2`. -/
theorem exists_isDehnSurgeryVia_exteriorTwist {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ g : Fin 1 → closedBall (0 : ℂ) 1 × Circle → S3,
      IsDehnSurgeryVia (tube ε) (fun _ => 0) (fun _ => 1)
        (fun x : (tube ε).exterior => (exteriorTwist ε ε x : S3)) g := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let ρ : Circle ≃ₜ Circle :=
    { toFun := fun u => u ^ ε
      invFun := fun u => u ^ ε
      left_inv := fun u => by
        show (u ^ ε) ^ ε = u
        rw [← zpow_mul, hεε, zpow_one]
      right_inv := fun u => by
        show (u ^ ε) ^ ε = u
        rw [← zpow_mul, hεε, zpow_one]
      continuous_toFun := continuous_zpow ε
      continuous_invFun := continuous_zpow ε }
  obtain ⟨ρ', hρn, hρb⟩ := exists_homeomorph_disc_of_circle ρ
  have h0 := (tube ε).isDehnFillingGluing_solidTorusMap
    (fun i u => ⟨tube ε i (0, (u : ℂ)),
      (tube ε).apply_mem_exterior_iff.2 (by rw [Circle.norm_coe])⟩) (fun i u => rfl)
  have h1 := h0.of_homeomorph (exteriorTwist ε ε).symm
  have hT : (fun i : Fin 1 =>
      (exteriorTwist ε ε).symm '' (Subtype.val ⁻¹' (tube ε).boundaryTorus i)) =
      fun i => Subtype.val ⁻¹' (tube ε).boundaryTorus i := by
    funext i
    rw [Homeomorph.image_symm, Set.preimage_eq_iff_eq_image (exteriorTwist ε ε).bijective]
    exact (exteriorTwist_image_boundaryTorus ε ε i).symm
  rw [hT] at h1
  refine ⟨fun i => (tube ε).solidTorusMap i ∘ ρ'.prodCongr (Homeomorph.refl Circle),
    fun i u => ⟨tubeCurve (tube ε) i 0 1 u, tubeCurve_mem_exterior (tube ε) i 0 1 u⟩,
    fun _ _ => rfl, ?_⟩
  refine h1.comp_homeomorph (fun _ => ρ'.prodCongr (Homeomorph.refl Circle))
    (fun i x => hρn x.1) (fun i u => ?_)
  have hm : (ρ'.prodCongr (Homeomorph.refl Circle)) (solidTorusMeridian u) =
      solidTorusMeridian (u ^ ε) := Prod.ext (hρb u) rfl
  have hl : (tube ε).solidTorusMap i (solidTorusMeridian (u ^ ε)) =
      Surgery.Unknot.tubeFun 1 ((u ^ ε : Circle) : ℂ) := by
    show Knot.SphereTube.tubeMap ε (Complex.arg ((1 : Circle) : ℂ),
      ((u ^ ε : Circle) : ℂ)) = _
    rw [Circle.coe_one, Complex.arg_one, Surgery.Unknot.tubeMap_eq]
    simp
  have hr : (tubeCurve (tube ε) i 0 1 u : S3) =
      Surgery.Unknot.tubeFun u ((u ^ ε : Circle) : ℂ) := by
    show Knot.SphereTube.tubeMap ε (((1 : ℤ) : ℝ) * Complex.arg (u : ℂ),
      ((u ^ (0 : ℤ) : Circle) : ℂ)) = _
    rw [Int.cast_one, one_mul, Surgery.Unknot.tubeMap_eq, Circle.exp_arg]
    simp
  rw [hm, hl]
  show _ = twistMap ε _
  rw [twistMap_eq_tubeFun ε _ u (u ^ ε) hr]
  congr 1
  rw [← zpow_mul, mul_neg, hεε]
  simp

end Manifold3.UnknotSurgery

end

end

section

/-!
## The trace of surgery on the great circle with framing `±1` or `0`

For `ε = ±1` let `T` be the `ε` times twisted tube of the great circle of the 3-sphere; its
parallel has linking number `ε` with the circle.  The boundary of the trace along `T`, the 4-ball
with one 2-handle attached along `T`, is the 3-sphere again.  More precisely there is a
homeomorphism `h` of the sphere onto that boundary such that, for every point `x` of the sphere
outside the open solid torus of `T`, the point `x` of the boundary of the ball corresponds under
`h` to the image of `x` under `-ε` full twists about the great circle
(`Kirby.fullTwistSphere`): the complement of the solid torus is put back twisted.  Outside the
closed solid torus the full twists are smooth and preserve the orientation of the sphere.

For the untwisted tube, whose parallel has linking number `0` with the circle, the boundary of
the trace is `S¹ × S²`: the complement of the great circle is put into `S¹ × S²` by the chart
`x ↦ ((x₂ + i x₃)/ρ, (2x₀ρ, 2x₁ρ, 1 - 2ρ²))`, `ρ = √(x₂² + x₃²)`, which is smooth with bijective
differential, hence preserves or reverses any given orientations, the complement being connected;
in the second case it is followed by the antipodal map of `S²`.

These are the data of surgery presentations of the 3-sphere by the great circle with framing
`±1` and of `S¹ × S²` by the great circle with framing `0`; the attaching map of the handle is
written out, so that the file does not depend on the definition of surgery on a framed link.

### Main results

* `Kirby.Trace.exists_homeomorph_boundary_tube_fullTwistSphere`: the homeomorphism `h` for the
  framings `±1`.
* `Kirby.Trace.exists_homeomorph_sphere_boundary_tube`: the same with the smoothness and the
  orientation of the identification, for the standard orientation of the sphere.
* `Surgery.Unknot.contMDiff_complChart`, `Surgery.Unknot.mfderiv_complChart_bijective`,
  `Surgery.Unknot.complChart_preserves_or_neg`: the chart of the complement of the great circle in
  `S¹ × S²` is smooth, its differential is bijective, and it preserves or reverses orientation.
* `Surgery.Unknot.antipodeSnd_preservesAt_neg`: the antipodal map on the second factor reverses
  every orientation of `S¹ × S²`.
* `Kirby.Trace.exists_homeomorph_circle_prod_sphere_boundary_tube`: for every orientation of
  `S¹ × S²`, the homeomorphism onto the boundary of the trace along the untwisted tube, with the
  smoothness and the orientation of the identification.
-/

open scoped Manifold ContDiff
open Metric Set

namespace Surgery.Unknot

open Knot.SphereTube Manifold3.UnknotSurgery

/-- A point of the complement of the great circle has `x₂² + x₃² > 0`. -/
theorem radSq_pos_of_mem_complement {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ greatCircle.complement) : 0 < x.1 2 ^ 2 + x.1 3 ^ 2 := by
  have h := (mem_complement_greatCircle x).1 hx
  by_contra hc
  apply h
  have h2 : x.1 2 = 0 := by nlinarith [sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
  have h3 : x.1 3 = 0 := by nlinarith [sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
  apply Complex.ext <;> simp [wCoord, h2, h3]

/-- The chart of the complement of the great circle of the 3-sphere in `S¹ × S²`,
`x ↦ ((x₂ + i x₃)/ρ, (2x₀ρ, 2x₁ρ, 1 - 2ρ²))` with `ρ = √(x₂² + x₃²)`, on the complement as an
open subset of the sphere. -/
noncomputable def complChart (x : greatCircle.complement) :
    Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  complEmb ⟨x.1, radSq_pos_of_mem_complement x.2⟩

/-- The radius `ρ = √(x₂² + x₃²)` is a smooth function off the plane `x₂ = x₃ = 0`. -/
theorem contDiffOn_rad : ContDiffOn ℝ ∞ rad {y | 0 < y 2 ^ 2 + y 3 ^ 2} := by
  have hcoord : ∀ i : Fin 4, ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => y i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).contDiff
  intro y hy
  have h : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => y 2 ^ 2 + y 3 ^ 2) y :=
    (((hcoord 2).pow 2).add ((hcoord 3).pow 2)).contDiffAt
  exact (h.sqrt (ne_of_gt hy)).contDiffWithinAt

/-- The chart of the complement of the great circle is smooth. -/
theorem contMDiff_complChart : ContMDiff (𝓡 3) ((𝓡 1).prod (𝓡 2)) ∞ complChart := by
  have hcoord : ∀ i : Fin 4, ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => y i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).contDiff
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun x : greatCircle.complement => ((x : S3) : EuclideanSpace ℝ (Fin 4))) :=
    (contMDiff_coe_sphere (m := ∞)).comp contMDiff_subtype_val
  have hmem : ∀ x : greatCircle.complement, ((x : S3) : EuclideanSpace ℝ (Fin 4)) ∈
      {y : EuclideanSpace ℝ (Fin 4) | 0 < y 2 ^ 2 + y 3 ^ 2} :=
    fun x => radSq_pos_of_mem_complement x.2
  have hne : ∀ y ∈ {y : EuclideanSpace ℝ (Fin 4) | 0 < y 2 ^ 2 + y 3 ^ 2}, rad y ≠ 0 :=
    fun y hy => (rad_pos hy).ne'
  have h1 : ContMDiff (𝓡 3) (𝓡 1) ∞ (fun x : greatCircle.complement => (complChart x).1) := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    have hf : ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin 4) => (⟨y 2 / rad y, y 3 / rad y⟩ : ℂ))
        {y | 0 < y 2 ^ 2 + y 3 ^ 2} := by
      have he : (fun y : EuclideanSpace ℝ (Fin 4) => (⟨y 2 / rad y, y 3 / rad y⟩ : ℂ)) =
          fun y => ((y 2 / rad y : ℝ) : ℂ) + ((y 3 / rad y : ℝ) : ℂ) * Complex.I := by
        funext y
        exact Complex.mk_eq_add_mul_I _ _
      rw [he]
      exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((hcoord 2).contDiffOn.div contDiffOn_rad hne)).add
          ((Complex.ofRealCLM.contDiff.comp_contDiffOn
            ((hcoord 3).contDiffOn.div contDiffOn_rad hne)).mul contDiffOn_const)
    exact (hf.contMDiffOn.comp_contMDiff hι hmem).codRestrict_sphere _
  have h2 : ContMDiff (𝓡 3) (𝓡 2) ∞ (fun x : greatCircle.complement => (complChart x).2) := by
    have hf : ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin 4) =>
          (!₂[2 * y 0 * rad y, 2 * y 1 * rad y, 1 - 2 * rad y ^ 2] : EuclideanSpace ℝ (Fin 3)))
        {y | 0 < y 2 ^ 2 + y 3 ^ 2} := by
      rw [contDiffOn_euclidean]
      intro i
      fin_cases i
      · exact ((contDiffOn_const.mul (hcoord 0).contDiffOn).mul contDiffOn_rad)
      · exact ((contDiffOn_const.mul (hcoord 1).contDiffOn).mul contDiffOn_rad)
      · exact (contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_rad.pow 2)))
    exact (hf.contMDiffOn.comp_contMDiff hι hmem).codRestrict_sphere _
  exact h1.prodMk h2

/-- The inverse of the chart of the complement of the great circle, as a map of `S¹ × S²` into
`ℝ⁴`: `(v, p) ↦ (p₀/(2σ), p₁/(2σ), σ v)` with `σ = √((1 - p₂)/2)`. -/
noncomputable def complInvFun (q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[q.2.1 0 / (2 * sig q.2.1), q.2.1 1 / (2 * sig q.2.1), sig q.2.1 * (q.1 : ℂ).re,
    sig q.2.1 * (q.1 : ℂ).im]

/-- The inverse chart undoes the chart of the complement of the great circle. -/
theorem complInvFun_complChart (x : greatCircle.complement) :
    complInvFun (complChart x) = ((x : S3) : EuclideanSpace ℝ (Fin 4)) :=
  congrArg (fun z : Compl => (z.1.1 : EuclideanSpace ℝ (Fin 4)))
    (complInv_complFun ⟨x.1, radSq_pos_of_mem_complement x.2⟩)

/-- The chart of the complement of the great circle takes its values below the north pole of
the second factor. -/
theorem complChart_height_lt (x : greatCircle.complement) : (complChart x).2.1 2 < 1 :=
  (complFun ⟨x.1, radSq_pos_of_mem_complement x.2⟩).2

/-- The inverse chart is smooth at the points below the north pole of the second factor. -/
theorem contMDiffAt_complInvFun {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hq : q.2.1 2 < 1) :
    ContMDiffAt ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ complInvFun q := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => y i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff
  let F : ℂ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun a =>
    !₂[a.2 0 / (2 * sig a.2), a.2 1 / (2 * sig a.2), sig a.2 * a.1.re, sig a.2 * a.1.im]
  have hsig : ContDiffAt ℝ ∞ (fun a : ℂ × EuclideanSpace ℝ (Fin 3) => sig a.2)
      ((q.1 : ℂ), (q.2 : EuclideanSpace ℝ (Fin 3))) := by
    have h : ContDiffAt ℝ ∞ (fun a : ℂ × EuclideanSpace ℝ (Fin 3) => (1 - a.2 2) / 2)
        ((q.1 : ℂ), (q.2 : EuclideanSpace ℝ (Fin 3))) :=
      ((contDiff_const.sub ((hcoord 2).comp contDiff_snd)).div_const 2).contDiffAt
    exact h.sqrt (div_pos (by linarith) two_pos).ne'
  have hsig0 : 2 * sig (q.2 : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
    (mul_pos two_pos (sig_pos hq)).ne'
  have hre : ContDiff ℝ ∞ (fun a : ℂ × EuclideanSpace ℝ (Fin 3) => a.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ (fun a : ℂ × EuclideanSpace ℝ (Fin 3) => a.1.im) :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have hF : ContDiffAt ℝ ∞ F ((q.1 : ℂ), (q.2 : EuclideanSpace ℝ (Fin 3))) := by
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact (((hcoord 0).comp contDiff_snd).contDiffAt).div
        (contDiffAt_const.mul hsig) hsig0
    · exact (((hcoord 1).comp contDiff_snd).contDiffAt).div
        (contDiffAt_const.mul hsig) hsig0
    · exact hsig.mul hre.contDiffAt
    · exact hsig.mul him.contDiffAt
  have hc1 : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (q.1 : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp contMDiff_fst
  have hc2 : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (q.2 : EuclideanSpace ℝ (Fin 3))) :=
    (contMDiff_coe_sphere (m := ∞)).comp contMDiff_snd
  have hc : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        ((q.1 : ℂ), (q.2 : EuclideanSpace ℝ (Fin 3)))) :=
    hc1.prodMk_space hc2
  have h : ContMDiffAt ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (F ∘ fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        ((q.1 : ℂ), (q.2 : EuclideanSpace ℝ (Fin 3)))) q :=
    hF.contMDiffAt.comp q (hc q)
  exact h

/-- The differential of the chart of the complement of the great circle is bijective at every
point: the chart has a smooth left inverse. -/
theorem mfderiv_complChart_bijective (x : greatCircle.complement) :
    Function.Bijective (mfderiv (𝓡 3) ((𝓡 1).prod (𝓡 2)) complChart x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hκ : MDifferentiableAt (𝓡 3) ((𝓡 1).prod (𝓡 2)) complChart x :=
    (contMDiff_complChart x).mdifferentiableAt (by simp)
  have hΛ : MDifferentiableAt ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) complInvFun
      (complChart x) :=
    (contMDiffAt_complInvFun (complChart_height_lt x)).mdifferentiableAt (by simp)
  have hcomp : complInvFun ∘ complChart =
      (fun y : S3 => (y : EuclideanSpace ℝ (Fin 4))) ∘
        (Subtype.val : greatCircle.complement → S3) :=
    funext complInvFun_complChart
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : greatCircle.complement → S3) x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun y : S3 => (y : EuclideanSpace ℝ (Fin 4))) (x : S3) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have key : ∀ v : EuclideanSpace ℝ (Fin 3),
      mfderiv ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) complInvFun (complChart x)
          (mfderiv (𝓡 3) ((𝓡 1).prod (𝓡 2)) complChart x v) =
        mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (fun y : S3 => (y : EuclideanSpace ℝ (Fin 4))) (x : S3) v := by
    intro v
    have h1 : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (complInvFun ∘ complChart) x v =
        mfderiv ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) complInvFun (complChart x)
          (mfderiv (𝓡 3) ((𝓡 1).prod (𝓡 2)) complChart x v) := by
      rw [mfderiv_comp x hΛ hκ]
      rfl
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((fun y : S3 => (y : EuclideanSpace ℝ (Fin 4))) ∘
          (Subtype.val : greatCircle.complement → S3)) x v =
        mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (fun y : S3 => (y : EuclideanSpace ℝ (Fin 4))) (x : S3) v := by
      rw [mfderiv_comp x hcoe hval, Manifold.mfderiv_opens_subtype_val]
      rfl
    rw [← h1, hcomp, h2]
  have hinj : Function.Injective (mfderiv (𝓡 3) ((𝓡 1).prod (𝓡 2)) complChart x) := by
    intro v w hvw
    apply injective_mvfderiv_subtypeVal_sphere (x : S3)
    have h3 := key v
    rw [hvw, key w] at h3
    exact congrArg (NormedSpace.fromTangentSpace _) h3.symm
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 3) ((𝓡 1).prod (𝓡 2)) complChart x
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))) hfin).1 hinj⟩

/-- For every orientation of the 3-sphere and every orientation of `S¹ × S²`, the chart of the
complement of the great circle preserves the orientations at every point or reverses them at
every point: its differential is bijective and the complement is connected. -/
theorem complChart_preserves_or_neg (o : Manifold.Orientation (𝓡 3) S3)
    (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (o.restrictOpens greatCircle.complement).Preserves o' complChart ∨
      (o.restrictOpens greatCircle.complement).Preserves (-o') complChart := by
  have hconn : ConnectedSpace greatCircle.complement := connectedSpace_complement
  obtain ⟨x₀⟩ := (inferInstance : Nonempty greatCircle.complement)
  have hsm : ContMDiffOn (𝓡 3) ((𝓡 1).prod (𝓡 2)) 1 complChart univ :=
    (contMDiff_complChart.of_le (by simp)).contMDiffOn
  rcases Manifold.Orientation.preservesAt_or_neg (o.restrictOpens greatCircle.complement) o'
    (mfderiv_complChart_bijective x₀) with h | h
  · exact Or.inl fun x => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      isOpen_univ isPreconnected_univ hsm (fun y _ => mfderiv_complChart_bijective y)
      (mem_univ x₀) h (mem_univ x)
  · exact Or.inr fun x => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      isOpen_univ isPreconnected_univ hsm (fun y _ => mfderiv_complChart_bijective y)
      (mem_univ x₀) h (mem_univ x)

/-- The map `(v, p) ↦ (v, -p)` of `S¹ × S²`, the antipodal map on the second factor, as a
homeomorphism. -/
noncomputable def antipodeSnd :
    Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (Homeomorph.refl Circle).prodCongr (Homeomorph.neg (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- The antipodal map on the second factor of `S¹ × S²` is the product of the identity and the
restriction of `-1` to the sphere. -/
theorem coe_antipodeSnd :
    (antipodeSnd : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      Prod.map id (Manifold.sphereEquiv
        (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3)))) := by
  funext q
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [antipodeSnd]

/-- The antipodal map on the second factor of `S¹ × S²` is smooth. -/
theorem contMDiff_antipodeSnd :
    ContMDiff ((𝓡 1).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2)) ∞ antipodeSnd := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [coe_antipodeSnd]
  exact ContMDiff.prodMap contMDiff_id
    ((Manifold.contMDiff_sphereEquiv (n := 2)
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3)))).of_le le_top)

/-- The antipodal map on the second factor reverses every orientation of `S¹ × S²`. -/
theorem antipodeSnd_preservesAt_neg
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    o.PreservesAt (-o) antipodeSnd q := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hdet : LinearMap.det ((LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := by
    have h3 : ((LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearEquiv :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (-1 : ℝ) • LinearMap.id := by
      ext v
      simp
    rw [h3, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    norm_num
  have hA := (Manifold.reverses_sphereEquiv_iff 2
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3)))).2 hdet
  have hAd : MDifferentiableAt (𝓡 2) (𝓡 2)
      (Manifold.sphereEquiv (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3)))) q.2 :=
    ((Manifold.contMDiff_sphereEquiv (n := 2)
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3)))) q.2).mdifferentiableAt
        (by simp)
  have h₀ : (Surface.circleOrientation.prod (Manifold.sphereOrientation 2)).PreservesAt
      (-(Surface.circleOrientation.prod (Manifold.sphereOrientation 2))) antipodeSnd q := by
    have h := Manifold.Orientation.PreservesAt.prodMap (p := q)
      (Manifold.Orientation.preservesAt_id Surface.circleOrientation q.1) (hA q.2)
      mdifferentiableAt_id hAd
    rw [Manifold.Orientation.prod_neg] at h
    rw [coe_antipodeSnd]
    exact h
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  rcases Manifold.Orientation.eq_or_eq_neg o
    (Surface.circleOrientation.prod (Manifold.sphereOrientation 2)) with h | h
  · rw [h]
    exact h₀
  · rw [h]
    exact Manifold.Orientation.preservesAt_neg_neg_iff.2 h₀

end Surgery.Unknot

namespace Kirby

namespace Trace

open Knot.SphereTube Manifold3.UnknotSurgery Surgery.Unknot

/-- For `ε = ±1` the boundary of the trace along the `ε` times twisted tube `T` of the great
circle is the 3-sphere: there is a homeomorphism `h` of the sphere onto it which sends the image
of `x` under `-ε` full twists about the great circle to the class of `x`, for every point `x` of
the sphere outside the open solid torus of `T`. -/
theorem exists_homeomorph_boundary_tube_fullTwistSphere {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
          tube ε i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))),
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∉ (tube ε).openTube →
        (h (fullTwistSphere (-ε) x) :
          Trace (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
            tube ε i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) =
          ball _ ⟨x, sphere_subset_closedBall x.2⟩ := by
  obtain ⟨g, hg⟩ := exists_isDehnSurgeryVia_exteriorTwist hε
  obtain ⟨e, he⟩ := exists_homeomorph_boundary_tube (tube ε) hg
  refine ⟨e, fun x hx => ?_⟩
  have h1 : fullTwistSphere (-ε) x = (exteriorTwist ε ε ⟨x, hx⟩ : S3) := by
    rw [coe_exteriorTwist]
    have h2 := fullTwistSphere_eq_twistMap (-ε) ⟨x, mem_complement_of_mem_exterior_tube ε hx⟩
    rw [neg_neg] at h2
    exact h2
  rw [h1]
  exact he ⟨x, hx⟩

/-- **Surgery with framing `±1` on the great circle gives the 3-sphere.**  For `ε = ±1` let `T`
be the `ε` times twisted tube of the great circle.  There are a homeomorphism `h` of the 3-sphere
onto the boundary of the trace along `T` and a map `g` of the sphere into itself such that `h`
sends `g x` to the class of `x` for every point `x` of the sphere outside the open solid torus of
`T`, and such that, outside the closed solid torus, `g` is smooth and preserves the standard
orientation of the sphere.  The map `g` is `-ε` full twists about the great circle. -/
theorem exists_homeomorph_sphere_boundary_tube {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
          tube ε i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ x, x ∉ (tube ε).openTube →
        (h (g x) : Trace (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
          tube ε i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) =
          ball _ ⟨x, sphere_subset_closedBall x.2⟩) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ g (tube ε).closedTubeᶜ ∧
      ∀ x, x ∉ (tube ε).closedTube →
        (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) g x := by
  obtain ⟨h, hh⟩ := exists_homeomorph_boundary_tube_fullTwistSphere hε
  exact ⟨h, fullTwistSphere (-ε), hh,
    fun x hx => (contMDiffAt_fullTwistSphere (-ε)
      (mem_complement_of_notMem_closedTube ε hx)).contMDiffWithinAt,
    fun x hx => preservesAt_fullTwistSphere (-ε) _ (mem_complement_of_notMem_closedTube ε hx)⟩

/-- **Surgery with framing `0` on the great circle gives `S¹ × S²`**, with any orientation.  Let
`T` be the standard, untwisted tube of the great circle of the 3-sphere; its parallel has linking
number `0` with the circle.  For every orientation `o` of `S¹ × S²` there are a homeomorphism `h`
of `S¹ × S²` onto the boundary of the trace along `T` and a map `g` of the sphere into `S¹ × S²`
such that `h` sends `g x` to the class of `x` for every point `x` of the sphere outside the open
solid torus of `T`, and such that, outside the closed solid torus, `g` is smooth and carries the
standard orientation of the sphere to `o`. -/
theorem exists_homeomorph_circle_prod_sphere_boundary_tube
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ (h : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
        surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
          tube 0 i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∀ x, x ∉ (tube 0).openTube →
        (h (g x) : Trace (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
          tube 0 i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) =
          ball _ ⟨x, sphere_subset_closedBall x.2⟩) ∧
      ContMDiffOn (𝓡 3) ((𝓡 1).prod (𝓡 2)) ∞ g (tube 0).closedTubeᶜ ∧
      ∀ x, x ∉ (tube 0).closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x := by
  classical
  obtain ⟨e, he⟩ := exists_homeomorph_boundary_tube (tube 0) isDehnSurgeryVia_tube_zero
  let g₀ : S3 → Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x =>
    if h : x ∈ greatCircle.complement then complChart ⟨x, h⟩ else complChart baseCompl
  have hg₀ : ∀ y : greatCircle.complement, g₀ y = complChart y := fun y => dif_pos y.2
  have hext : ∀ (x : S3) (hx : x ∉ (tube 0).openTube), g₀ x = extGlue ⟨x, hx⟩ := fun x hx =>
    hg₀ ⟨x, mem_complement_of_mem_exterior_tube 0 hx⟩
  have hsm : ∀ x, x ∉ (tube 0).closedTube → ContMDiffAt (𝓡 3) ((𝓡 1).prod (𝓡 2)) ∞ g₀ x :=
    fun x hx => Manifold.contMDiffAt_of_eq_on_opens contMDiff_complChart hg₀
      ⟨x, mem_complement_of_notMem_closedTube 0 hx⟩
  rcases complChart_preserves_or_neg (Manifold.sphereOrientation 3) o with hp | hp
  · refine ⟨e, g₀, fun x hx => ?_, fun x hx => (hsm x hx).contMDiffWithinAt, fun x hx => ?_⟩
    · rw [hext x hx]
      exact he ⟨x, hx⟩
    · exact Manifold.Orientation.preservesAt_of_eq_on_opens
        ((Manifold.sphereOrientation 3).restrictOpens_preserves _) hp
        (contMDiff_complChart.of_le (by simp)) hg₀
        ⟨x, mem_complement_of_notMem_closedTube 0 hx⟩
  · have hp' : ∀ x, x ∉ (tube 0).closedTube →
        (Manifold.sphereOrientation 3).PreservesAt (-o) g₀ x := fun x hx =>
      Manifold.Orientation.preservesAt_of_eq_on_opens
        ((Manifold.sphereOrientation 3).restrictOpens_preserves _) hp
        (contMDiff_complChart.of_le (by simp)) hg₀
        ⟨x, mem_complement_of_notMem_closedTube 0 hx⟩
    refine ⟨antipodeSnd.symm.trans e, antipodeSnd ∘ g₀, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_⟩
    · rw [Function.comp_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hext x hx]
      exact he ⟨x, hx⟩
    · exact ((contMDiff_antipodeSnd (g₀ x)).comp x (hsm x hx)).contMDiffWithinAt
    · have h1 := antipodeSnd_preservesAt_neg (-o) (g₀ x)
      rw [Manifold.Orientation.neg_neg] at h1
      exact h1.comp (hp' x hx)
        ((contMDiff_antipodeSnd (g₀ x)).mdifferentiableAt (by simp))
        ((hsm x hx).mdifferentiableAt (by simp))

end Trace

end Kirby

end

section

/-!
## Surgery on the complex Hopf link with the framings `k` and `0`

The complex Hopf link consists of the great circles `z₂ = 0` and `z₁ = 0` of the unit sphere of
`ℝ⁴ = ℂ²`.  In the tube `Kirby.hopfTube k` the parallel of the first component has linking number
`k` with it and the parallel of the second component has linking number `0` with it.  The
boundary of the trace along this tube, the 4-ball with two 2-handles attached, is the 3-sphere
again, for every integer `k`.

Off the two circles a point of the sphere is `(r₁ e^{iθ}, r₂ e^{iψ})` with `r₁, r₂ > 0`.  A full
twist about the first circle adds `ψ` to `θ`, and a full twist about the second circle adds `θ`
to `ψ`.  The composition of a full twist backwards about the first circle, a full twist about the
second circle and `k - 1` full twists about the first circle keeps the radii and sends the angles
`(θ, ψ)` to `(k θ - ψ, θ)`.  It maps the exterior of the link onto itself, is smooth there and
preserves the orientation of the sphere.  It carries the parallel `θ ↦ (e^{iθ}, e^{ikθ}) / √2`
of the first component to the meridian `θ ↦ (1, e^{iθ}) / √2` of the first solid torus, and the
parallel of the second component to a meridian of the second solid torus.  So it is a gluing map
which exhibits the sphere as the result of the Dehn surgery with coefficients `0/1` measured in
the tube.

As before, the attaching maps are written out and the file does not depend on the definition of
surgery on a framed link.

### Main results

* `Kirby.hopfTwist`: the composition of full twists about the two components, as a map of the
  3-sphere; `Kirby.hopfTwistFun_torusPoint` gives its action on the angles.
* `Kirby.contMDiffAt_hopfTwist`: off the two circles it is smooth and preserves orientation.
* `Kirby.exists_isDehnSurgeryVia_hopfTwist`: the gluing statement.
* `Kirby.Trace.exists_homeomorph_sphere_boundary_hopfTube`: the homeomorphism of the 3-sphere
  onto the boundary of the trace, with the smoothness and the orientation of the identification.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Kirby

open Knot.SphereTube Manifold3 Manifold3.UnknotSurgery

/-- The modulus `R s / √(1 + s²)` of the image of a point of modulus `s` under the standard
diffeomorphism of `ℂ` onto the disc of radius `R`. -/
def discRadius (R s : ℝ) : ℝ := R * (√(1 + s ^ 2))⁻¹ * s

/-- The modulus of the image of a point other than the centre is positive. -/
theorem discRadius_pos {R s : ℝ} (hR : 0 < R) (hs : 0 < s) : 0 < discRadius R s := by
  unfold discRadius
  positivity

/-- The radii `1 / √(1 + r²)` and `r / √(1 + r²)`, with `r = R s / √(1 + s²)`, of the torus
through a point of a solid torus off its core are positive. -/
theorem torusRadii_pos {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    0 < (√(1 + discRadius R s ^ 2))⁻¹ ∧
      0 < (√(1 + discRadius R s ^ 2))⁻¹ * discRadius R s :=
  ⟨by positivity, mul_pos (by positivity) (discRadius_pos hR hs)⟩

/-- The standard diffeomorphism of `ℂ` onto the disc of radius `R` in polar coordinates: it
keeps the direction of a point and replaces its modulus `s` by `R s / √(1 + s²)`. -/
theorem univBall_polar {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 < s) (φ : ℝ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) R ((s : ℂ) * Complex.exp (φ * Complex.I)) =
      (discRadius R s : ℂ) * Complex.exp (φ * Complex.I) := by
  rw [univBall_zero_apply hR, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, discRadius]
  push_cast
  ring

/-- The `k` times twisted tube of the great circle in polar coordinates. -/
theorem tubeFun_polar (k : ℤ) (t : ℝ) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    tubeFun k (t, (r : ℂ) * Complex.exp (φ * Complex.I)) =
      Knot.torusPoint (√(1 + r ^ 2))⁻¹ ((√(1 + r ^ 2))⁻¹ * r) t (k * t + φ) := by
  have hn : ‖(r : ℂ) * Complex.exp (φ * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  have hrho : rho (t, (r : ℂ) * Complex.exp (φ * Complex.I)) = √(1 + r ^ 2) := by
    unfold rho
    rw [hn]
  have htw : twist k (t, (r : ℂ) * Complex.exp (φ * Complex.I)) =
      (r : ℂ) * Complex.exp (((k * t + φ : ℝ) : ℂ) * Complex.I) := by
    unfold twist
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Knot.euclidean_four_ext_iff, tubeFun_apply_zero, tubeFun_apply_one, tubeFun_apply_two,
    tubeFun_apply_three, hrho, htw]
  simp only [Knot.torusPoint.apply_zero, Knot.torusPoint.apply_one, Knot.torusPoint.apply_two,
    Knot.torusPoint.apply_three, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  refine ⟨trivial, trivial, ?_, ?_⟩ <;> ring

/-- The point of `ℝ⁴` underlying a point of the first solid torus of the tube of the complex Hopf
link, in polar coordinates: with `r = √2 s / √(1 + s²)`, the point with the circle coordinate
`t` and the disc coordinate `s e^{iφ}` is `(e^{it}, r e^{i(kt + φ)}) / √(1 + r²)`. -/
theorem coe_hopfTube_zero_polar (k : ℤ) (t : ℝ) {s : ℝ} (hs : 0 < s) (φ : ℝ) :
    ((hopfTube k 0 (t, (s : ℂ) * Complex.exp (φ * Complex.I)) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      Knot.torusPoint (√(1 + discRadius (√2) s ^ 2))⁻¹
        ((√(1 + discRadius (√2) s ^ 2))⁻¹ * discRadius (√2) s) t (k * t + φ) := by
  change hopfTubeFun k 0 (t, (s : ℂ) * Complex.exp (φ * Complex.I)) = _
  rw [hopfTubeFun_zero]
  simp only
  rw [univBall_polar sqrt_two_pos' hs, tubeFun_polar k t (discRadius_pos sqrt_two_pos' hs)]

/-- The point of `ℝ⁴` underlying a point of the second solid torus of the tube of the complex
Hopf link, in polar coordinates: with `r = s / (2 √(1 + s²))`, the point with the circle
coordinate `t` and the disc coordinate `s e^{iφ}` is `(r e^{iφ}, e^{it}) / √(1 + r²)`. -/
theorem coe_hopfTube_one_polar (k : ℤ) (t : ℝ) {s : ℝ} (hs : 0 < s) (φ : ℝ) :
    ((hopfTube k 1 (t, (s : ℂ) * Complex.exp (φ * Complex.I)) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      Knot.torusPoint ((√(1 + discRadius (1 / 2) s ^ 2))⁻¹ * discRadius (1 / 2) s)
        (√(1 + discRadius (1 / 2) s ^ 2))⁻¹ φ t := by
  change hopfTubeFun k 1 (t, (s : ℂ) * Complex.exp (φ * Complex.I)) = _
  rw [hopfTubeFun_one]
  simp only
  rw [univBall_polar (by norm_num) hs, coTubeFun,
    tubeFun_polar 0 t (discRadius_pos (by norm_num) hs), swapPairs_torusPoint]
  simp

/-- The exchange of the two complex coordinates is an involution. -/
theorem swapPairs_swapPairs (y : EuclideanSpace ℝ (Fin 4)) :
    Manifold.swapPairs (Manifold.swapPairs y) = y := by
  have h := Manifold.swapPairs.symm_apply_apply y
  rwa [Manifold.swapPairs_symm] at h

/-- The composition of `c` full twists about the great circle `z₂ = 0`, then `b` full twists
about the great circle `z₁ = 0`, then `a` full twists about the great circle `z₂ = 0`, as a map
of `ℝ⁴ = ℂ²`.  On a point `(r₁ e^{iθ}, r₂ e^{iψ})` with `r₁, r₂ > 0` it keeps the radii and
applies to the angles `(θ, ψ)` the integral matrix with the rows `(1 + ab, a + c + abc)` and
`(b, 1 + bc)`, of determinant `1`. -/
def hopfTwistFun (a b c : ℤ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  fullTwist a (Manifold.swapPairs (fullTwist b (Manifold.swapPairs (fullTwist c y))))

/-- The opposite twists in the opposite order undo the twists. -/
theorem hopfTwistFun_hopfTwistFun (a b c : ℤ) (y : EuclideanSpace ℝ (Fin 4)) :
    hopfTwistFun (-c) (-b) (-a) (hopfTwistFun a b c y) = y := by
  unfold hopfTwistFun
  rw [fullTwist_fullTwist, neg_add_cancel, fullTwist_zero, swapPairs_swapPairs,
    fullTwist_fullTwist, neg_add_cancel, fullTwist_zero, swapPairs_swapPairs,
    fullTwist_fullTwist, neg_add_cancel, fullTwist_zero]

/-- The twists on the point `(r₁ e^{iθ}, r₂ e^{iψ})` with `r₁, r₂ > 0`: the radii are kept and
the angles `(θ, ψ)` become `((1 + ab) θ + (a + c + abc) ψ, b θ + (1 + bc) ψ)`. -/
theorem hopfTwistFun_torusPoint (a b c : ℤ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (θ ψ : ℝ) :
    hopfTwistFun a b c (Knot.torusPoint r₁ r₂ θ ψ) =
      Knot.torusPoint r₁ r₂ ((1 + a * b) * θ + (a + c + a * b * c) * ψ)
        (b * θ + (1 + b * c) * ψ) := by
  unfold hopfTwistFun
  rw [fullTwist_torusPoint _ _ h₂, swapPairs_torusPoint, fullTwist_torusPoint _ _ h₁,
    swapPairs_torusPoint, fullTwist_torusPoint _ _ h₂]
  congr 1 <;> ring

/-- The twists fix the points of the plane `z₂ = 0`. -/
theorem hopfTwistFun_of_snd_eq_zero (a b c : ℤ) {y : EuclideanSpace ℝ (Fin 4)} (h2 : y 2 = 0)
    (h3 : y 3 = 0) : hopfTwistFun a b c y = y := by
  have hs0 : Manifold.swapPairs y 0 = 0 := by rw [Manifold.swapPairs_apply]; simpa using h2
  have hs1 : Manifold.swapPairs y 1 = 0 := by rw [Manifold.swapPairs_apply]; simpa using h3
  unfold hopfTwistFun
  rw [fullTwist_of_snd_eq_zero _ h2 h3, fullTwist_of_eq_zero _ hs0 hs1, swapPairs_swapPairs,
    fullTwist_of_snd_eq_zero _ h2 h3]

/-- The twists fix the points of the plane `z₁ = 0`. -/
theorem hopfTwistFun_of_fst_eq_zero (a b c : ℤ) {y : EuclideanSpace ℝ (Fin 4)} (h0 : y 0 = 0)
    (h1 : y 1 = 0) : hopfTwistFun a b c y = y := by
  have hs2 : Manifold.swapPairs y 2 = 0 := by rw [Manifold.swapPairs_apply]; simpa using h0
  have hs3 : Manifold.swapPairs y 3 = 0 := by rw [Manifold.swapPairs_apply]; simpa using h1
  unfold hopfTwistFun
  rw [fullTwist_of_eq_zero _ h0 h1, fullTwist_of_snd_eq_zero _ hs2 hs3, swapPairs_swapPairs,
    fullTwist_of_eq_zero _ h0 h1]

/-- The composition of `c` full twists about the first component of the complex Hopf link, `b`
full twists about the second component and `a` full twists about the first component, as a map
of the 3-sphere into itself. -/
def hopfTwist (a b c : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  fullTwistSphere a (swapDiffeomorph (fullTwistSphere b (swapDiffeomorph (fullTwistSphere c x))))

/-- The point of `ℝ⁴` underlying the image of a point of the sphere under the twists. -/
theorem coe_hopfTwist (a b c : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((hopfTwist a b c x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      hopfTwistFun a b c x := rfl

/-- The opposite twists in the opposite order undo the twists of the sphere. -/
theorem hopfTwist_hopfTwist (a b c : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    hopfTwist (-c) (-b) (-a) (hopfTwist a b c x) = x := by
  apply Subtype.ext
  rw [coe_hopfTwist, coe_hopfTwist, hopfTwistFun_hopfTwistFun]

/-- The twists map each solid torus of the tube of the complex Hopf link into itself and keep
the distance to its core: the image of the point with the disc coordinate `w` is a point of the
same solid torus whose disc coordinate has the modulus of `w`. -/
theorem exists_hopfTwist_hopfTube (a b c k : ℤ) (i : Fin 2) (t : ℝ) (w : ℂ) :
    ∃ (t' : ℝ) (w' : ℂ), ‖w'‖ = ‖w‖ ∧
      hopfTwist a b c (hopfTube k i (t, w)) = hopfTube k i (t', w') := by
  by_cases hw : w = 0
  · subst hw
    refine ⟨t, 0, rfl, Subtype.ext ?_⟩
    rw [coe_hopfTwist, (hopfTube k).core i t]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · apply hopfTwistFun_of_snd_eq_zero <;> rw [coe_complexHopf_zero] <;> simp
    · apply hopfTwistFun_of_fst_eq_zero <;> rw [coe_complexHopf_one] <;> simp
  · have hs : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hn : ∀ ψ : ℝ, ‖((‖w‖ : ℝ) : ℂ) * Complex.exp (ψ * Complex.I)‖ = ‖w‖ := fun ψ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
    have key : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → 0 < r₂ → ∀ θ ψ : ℝ, ∃ θ' ψ' : ℝ,
        hopfTwistFun a b c (Knot.torusPoint r₁ r₂ θ ψ) = Knot.torusPoint r₁ r₂ θ' ψ' :=
      fun h₁ h₂ θ ψ => ⟨_, _, hopfTwistFun_torusPoint a b c h₁ h₂ θ ψ⟩
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e1 := coe_hopfTube_zero_polar k t hs (Complex.arg w)
      rw [Complex.norm_mul_exp_arg_mul_I] at e1
      obtain ⟨θ, ψ, e2⟩ := key (torusRadii_pos sqrt_two_pos' hs).1
        (torusRadii_pos sqrt_two_pos' hs).2 t (k * t + Complex.arg w)
      refine ⟨θ, (‖w‖ : ℂ) * Complex.exp (((ψ - k * θ : ℝ) : ℂ) * Complex.I), hn _,
        Subtype.ext ?_⟩
      rw [coe_hopfTwist, e1, e2, coe_hopfTube_zero_polar k θ hs]
      congr 1
      ring
    · have e1 := coe_hopfTube_one_polar k t hs (Complex.arg w)
      rw [Complex.norm_mul_exp_arg_mul_I] at e1
      obtain ⟨θ, ψ, e2⟩ := key
        (torusRadii_pos (show (0 : ℝ) < 1 / 2 by norm_num) hs).2
        (torusRadii_pos (show (0 : ℝ) < 1 / 2 by norm_num) hs).1 (Complex.arg w) t
      refine ⟨ψ, (‖w‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I), hn _, Subtype.ext ?_⟩
      rw [coe_hopfTwist, e1, e2, coe_hopfTube_one_polar k ψ hs]

/-- The twists map the open solid tori of the tube of the complex Hopf link into themselves. -/
theorem hopfTwist_mem_openTube (a b c k : ℤ) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ (hopfTube k).openTube) : hopfTwist a b c x ∈ (hopfTube k).openTube := by
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨t', w', hn, he⟩ := exists_hopfTwist_hopfTube a b c k i t w
  rw [he, Knot.Tube.apply_mem_openTube_iff, hn]
  exact mem_ball_zero_iff.1 hw

/-- The twists map the exterior of the complex Hopf link with respect to its tube into itself. -/
theorem hopfTwist_mem_exterior (a b c k : ℤ) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ (hopfTube k).exterior) : hopfTwist a b c x ∈ (hopfTube k).exterior := by
  intro h
  have h' := hopfTwist_mem_openTube (-c) (-b) (-a) k h
  rw [hopfTwist_hopfTwist] at h'
  exact hx h'

/-- The twists map each boundary torus of the tube of the complex Hopf link into itself. -/
theorem hopfTwist_mem_boundaryTorus (a b c k : ℤ) (i : Fin 2)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ (hopfTube k).boundaryTorus i) :
    hopfTwist a b c x ∈ (hopfTube k).boundaryTorus i := by
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hx
  obtain ⟨t', w', hn, he⟩ := exists_hopfTwist_hopfTube a b c k i t w
  rw [he, Knot.Tube.apply_mem_boundaryTorus_iff, hn]
  exact ⟨rfl, mem_sphere_zero_iff_norm.1 hw⟩

/-- Neither complex coordinate vanishes on the exterior of the complex Hopf link with respect to
its tube. -/
theorem coords_ne_zero_of_mem_exterior_hopfTube (k : ℤ)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ (hopfTube k).exterior) :
    zCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧ wCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  have hr : ∀ i, x ∉ Set.range (complexHopf i) := by
    rintro i ⟨t, rfl⟩
    apply hx
    rw [← (hopfTube k).core i t, Knot.Tube.apply_mem_openTube_iff]
    simp
  constructor
  · intro hz
    apply hr 1
    rw [mem_range_complexHopf_one_iff]
    change (swapSphere x).1 2 = 0 ∧ (swapSphere x).1 3 = 0
    rw [coe_swapSphere]
    exact ⟨congrArg Complex.re hz, congrArg Complex.im hz⟩
  · intro hw
    apply hr 0
    rw [range_complexHopf_zero]
    exact ⟨congrArg Complex.re hw, congrArg Complex.im hw⟩

/-- At a point of the sphere where neither complex coordinate vanishes, the twists are smooth
and preserve the standard orientation of the sphere. -/
theorem contMDiffAt_hopfTwist (a b c : ℤ) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hz : zCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0)
    (hw : wCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (hopfTwist a b c) x ∧
      (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3)
        (hopfTwist a b c) x := by
  have hF : ∀ (m : ℤ) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      zCoord (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 → wCoord (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 →
      (ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fullTwistSphere m) y ∧
        (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3)
          (fullTwistSphere m) y) ∧
      zCoord (fullTwistSphere m y : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧
      wCoord (fullTwistSphere m y : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    intro m y hyz hyw
    have hy : y ∈ greatCircle.complement := (mem_complement_greatCircle y).2 hyw
    refine ⟨⟨contMDiffAt_fullTwistSphere m hy, preservesAt_fullTwistSphere m _ hy⟩, ?_, ?_⟩
    · rw [coe_fullTwistSphere, fullTwist_eq_twistFun m hyw, zCoord_twistFun]
      exact mul_ne_zero hyz (zpow_ne_zero _ (phase_ne_zero hyw))
    · rw [coe_fullTwistSphere, fullTwist_eq_twistFun m hyw, wCoord_twistFun]
      exact hyw
  have hS : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      zCoord (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 → wCoord (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 →
      (ContMDiffAt (𝓡 3) (𝓡 3) ∞ swapDiffeomorph y ∧
        (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3)
          swapDiffeomorph y) ∧
      zCoord (swapDiffeomorph y : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧
      wCoord (swapDiffeomorph y : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    intro y hyz hyw
    refine ⟨⟨swapDiffeomorph.contMDiff.contMDiffAt, preserves_swapDiffeomorph y⟩, ?_, ?_⟩
    · change zCoord (Manifold.swapPairs (y : EuclideanSpace ℝ (Fin 4))) ≠ 0
      rw [zCoord_swapPairs]
      exact hyw
    · change wCoord (Manifold.swapPairs (y : EuclideanSpace ℝ (Fin 4))) ≠ 0
      rw [wCoord_swapPairs]
      exact hyz
  have hC : ∀ {f g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
      (ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (f y) ∧
        (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) g (f y)) →
      (ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y ∧
        (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) f y) →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (g ∘ f) y ∧
        (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) (g ∘ f) y :=
    fun hg hf => ⟨hg.1.comp _ hf.1, hg.2.comp hf.2 (hg.1.mdifferentiableAt (by simp))
      (hf.1.mdifferentiableAt (by simp))⟩
  obtain ⟨h1, hz1, hw1⟩ := hF c x hz hw
  obtain ⟨h2, hz2, hw2⟩ := hS _ hz1 hw1
  obtain ⟨h3, hz3, hw3⟩ := hF b _ hz2 hw2
  obtain ⟨h4, hz4, hw4⟩ := hS _ hz3 hw3
  obtain ⟨h5, -, -⟩ := hF a _ hz4 hw4
  have k2 := hC (f := fullTwistSphere c) (g := ⇑swapDiffeomorph) h2 h1
  have k3 := hC (f := ⇑swapDiffeomorph ∘ fullTwistSphere c) (g := fullTwistSphere b) h3 k2
  have k4 := hC (f := fullTwistSphere b ∘ ⇑swapDiffeomorph ∘ fullTwistSphere c)
    (g := ⇑swapDiffeomorph) h4 k3
  exact hC (f := ⇑swapDiffeomorph ∘ fullTwistSphere b ∘ ⇑swapDiffeomorph ∘ fullTwistSphere c)
    (g := fullTwistSphere a) h5 k4

/-- The twists are continuous on the exterior of the complex Hopf link with respect to its
tube. -/
theorem continuous_hopfTwist_exterior (a b c k : ℤ) :
    Continuous fun x : (hopfTube k).exterior => hopfTwist a b c x.1 :=
  continuous_iff_continuousAt.2 fun x =>
    (contMDiffAt_hopfTwist a b c (coords_ne_zero_of_mem_exterior_hopfTube k x.2).1
      (coords_ne_zero_of_mem_exterior_hopfTube k x.2).2).1.continuousAt.comp
        continuous_subtype_val.continuousAt

/-- The twists as a homeomorphism of the exterior of the complex Hopf link with respect to its
tube; the inverse consists of the opposite twists in the opposite order. -/
def hopfExteriorTwist (a b c k : ℤ) : (hopfTube k).exterior ≃ₜ (hopfTube k).exterior where
  toFun x := ⟨hopfTwist a b c x.1, hopfTwist_mem_exterior a b c k x.2⟩
  invFun x := ⟨hopfTwist (-c) (-b) (-a) x.1, hopfTwist_mem_exterior (-c) (-b) (-a) k x.2⟩
  left_inv x := Subtype.ext (hopfTwist_hopfTwist a b c x.1)
  right_inv x := Subtype.ext (by
    have h := hopfTwist_hopfTwist (-c) (-b) (-a) x.1
    rwa [neg_neg, neg_neg, neg_neg] at h)
  continuous_toFun := (continuous_hopfTwist_exterior a b c k).subtype_mk _
  continuous_invFun := (continuous_hopfTwist_exterior (-c) (-b) (-a) k).subtype_mk _

/-- The twists of the exterior map each boundary torus onto itself. -/
theorem hopfExteriorTwist_image_boundaryTorus (a b c k : ℤ) (i : Fin 2) :
    hopfExteriorTwist a b c k '' (Subtype.val ⁻¹' (hopfTube k).boundaryTorus i) =
      Subtype.val ⁻¹' (hopfTube k).boundaryTorus i := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hopfTwist_mem_boundaryTorus a b c k i hx
  · intro hy
    exact ⟨(hopfExteriorTwist a b c k).symm y,
      hopfTwist_mem_boundaryTorus (-c) (-b) (-a) k i hy,
      (hopfExteriorTwist a b c k).apply_symm_apply y⟩

/-- The twists with `(a, b, c) = (k - 1, 1, -1)` carry the parallel of the first component of the
complex Hopf link, with respect to its tube, to a meridian of the first solid torus. -/
theorem hopfTwist_hopfTube_zero (k : ℤ) (θ : ℝ) :
    hopfTwist (k - 1) 1 (-1) (hopfTube k 0 (θ, 1)) =
      hopfTube k 0 (0, Complex.exp (θ * Complex.I)) := by
  apply Subtype.ext
  have e1 := coe_hopfTube_zero_polar k θ one_pos 0
  have e2 := coe_hopfTube_zero_polar k 0 one_pos θ
  simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    one_mul] at e1 e2
  rw [coe_hopfTwist, e1, e2, hopfTwistFun_torusPoint _ _ _ (torusRadii_pos sqrt_two_pos' one_pos).1
    (torusRadii_pos sqrt_two_pos' one_pos).2]
  congr 1 <;> push_cast <;> ring

/-- The twists with `(a, b, c) = (k - 1, 1, -1)` carry the parallel of the second component of
the complex Hopf link, with respect to its tube, to a meridian of the second solid torus, run
through backwards. -/
theorem hopfTwist_hopfTube_one (k : ℤ) (θ : ℝ) :
    hopfTwist (k - 1) 1 (-1) (hopfTube k 1 (θ, 1)) =
      hopfTube k 1 (0, Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
  apply Subtype.ext
  have e1 := coe_hopfTube_one_polar k θ one_pos 0
  have e2 := coe_hopfTube_one_polar k 0 one_pos (-θ)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    one_mul] at e1 e2
  rw [coe_hopfTwist, e1, e2, hopfTwistFun_torusPoint _ _ _
    (torusRadii_pos (show (0 : ℝ) < 1 / 2 by norm_num) one_pos).2
    (torusRadii_pos (show (0 : ℝ) < 1 / 2 by norm_num) one_pos).1]
  congr 1 <;> push_cast <;> ring

/-- **Surgery on the complex Hopf link with the framings `k` and `0` gives the 3-sphere.**  Let
`T` be the tube `hopfTube k` of the complex Hopf link: the parallel of the first component has
linking number `k` with it, and the parallel of the second component has linking number `0` with
it.  The twists `hopfTwist (k - 1) 1 (-1)` of the exterior, together with parametrisations of the
two solid tori of `T`, exhibit the 3-sphere as the result of the Dehn surgery on the link with
coefficients `0/1` measured in `T`: the twists carry the parallels to meridians. -/
theorem exists_isDehnSurgeryVia_hopfTwist (k : ℤ) :
    ∃ g : Fin 2 → closedBall (0 : ℂ) 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsDehnSurgeryVia (hopfTube k) (fun _ => 0) (fun _ => 1)
        (fun x : (hopfTube k).exterior => hopfTwist (k - 1) 1 (-1) x.1) g := by
  obtain ⟨ρ', hρn, hρb⟩ := exists_homeomorph_disc_of_circle (Homeomorph.inv Circle)
  have h0 := (hopfTube k).isDehnFillingGluing_solidTorusMap
    (fun i u => ⟨hopfTube k i (0, (u : ℂ)),
      (hopfTube k).apply_mem_exterior_iff.2 (by rw [Circle.norm_coe])⟩) (fun i u => rfl)
  have h1 := h0.of_homeomorph (hopfExteriorTwist (k - 1) 1 (-1) k).symm
  have hT : (fun i : Fin 2 => (hopfExteriorTwist (k - 1) 1 (-1) k).symm ''
      (Subtype.val ⁻¹' (hopfTube k).boundaryTorus i)) =
      fun i => Subtype.val ⁻¹' (hopfTube k).boundaryTorus i := by
    funext i
    rw [Homeomorph.image_symm,
      Set.preimage_eq_iff_eq_image (hopfExteriorTwist (k - 1) 1 (-1) k).bijective]
    exact (hopfExteriorTwist_image_boundaryTorus (k - 1) 1 (-1) k i).symm
  rw [hT] at h1
  let σ : Fin 2 → closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    ![Homeomorph.refl _, ρ'.prodCongr (Homeomorph.refl Circle)]
  refine ⟨fun i => (hopfTube k).solidTorusMap i ∘ σ i,
    fun i u => ⟨tubeCurve (hopfTube k) i 0 1 u, tubeCurve_mem_exterior (hopfTube k) i 0 1 u⟩,
    fun _ _ => rfl, ?_⟩
  refine h1.comp_homeomorph σ (Fin.forall_fin_two.2 ⟨fun x => rfl, fun x => hρn x.1⟩)
    (Fin.forall_fin_two.2 ⟨fun u => ?_, fun u => ?_⟩)
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    show hopfTube k 0 (Complex.arg ((1 : Circle) : ℂ), ((Circle.exp θ : Circle) : ℂ)) =
      hopfTwist (k - 1) 1 (-1) (hopfTube k 0 (((1 : ℤ) : ℝ) * Complex.arg (Circle.exp θ : ℂ),
        ((Circle.exp θ ^ (0 : ℤ) : Circle) : ℂ)))
    rw [Int.cast_one, one_mul, zpow_zero, Circle.coe_one, Complex.arg_one,
      (hopfTube k).apply_arg_exp, hopfTwist_hopfTube_zero, Circle.coe_exp]
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have hm : σ 1 (solidTorusMeridian (Circle.exp θ)) =
        solidTorusMeridian (Circle.exp θ)⁻¹ := Prod.ext (hρb _) rfl
    show (hopfTube k).solidTorusMap 1 (σ 1 (solidTorusMeridian (Circle.exp θ))) =
      hopfTwist (k - 1) 1 (-1) (hopfTube k 1 (((1 : ℤ) : ℝ) * Complex.arg (Circle.exp θ : ℂ),
        ((Circle.exp θ ^ (0 : ℤ) : Circle) : ℂ)))
    rw [hm, Int.cast_one, one_mul, zpow_zero, Circle.coe_one, (hopfTube k).apply_arg_exp,
      hopfTwist_hopfTube_one, ← Circle.exp_neg, ← Circle.coe_exp]
    show hopfTube k 1 (Complex.arg ((1 : Circle) : ℂ), ((Circle.exp (-θ) : Circle) : ℂ)) = _
    rw [Circle.coe_one, Complex.arg_one]

namespace Trace

/-- **Surgery on the complex Hopf link with the framings `k` and `0` gives the 3-sphere.**  Let
`T` be the tube `hopfTube k` of the complex Hopf link, whose parallels have the linking numbers
`k` and `0` with their components.  There are a homeomorphism `h` of the 3-sphere onto the
boundary of the trace along `T` and a map `g` of the sphere into itself such that `h` sends `g x`
to the class of `x` for every point `x` of the sphere outside the open solid tori of `T`, and
such that, outside the closed solid tori, `g` is smooth and preserves the standard orientation of
the sphere.  The map `g` consists of a full twist backwards about the first component, a full
twist about the second component and `k - 1` full twists about the first component. -/
theorem exists_homeomorph_sphere_boundary_hopfTube (k : ℤ) :
    ∃ (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        surgeredSphere (fun (i : Fin 2) (p : Circle × closedBall (0 : ℂ) 1) =>
          hopfTube k i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ x, x ∉ (hopfTube k).openTube →
        (h (g x) : Trace (fun (i : Fin 2) (p : Circle × closedBall (0 : ℂ) 1) =>
          hopfTube k i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) =
          ball _ ⟨x, sphere_subset_closedBall x.2⟩) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ g (hopfTube k).closedTubeᶜ ∧
      ∀ x, x ∉ (hopfTube k).closedTube →
        (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) g x := by
  obtain ⟨g, hg⟩ := exists_isDehnSurgeryVia_hopfTwist k
  obtain ⟨e, he⟩ := exists_homeomorph_boundary_tube (hopfTube k) hg
  have hgen : ∀ x, x ∉ (hopfTube k).closedTube →
      zCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧ wCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
    fun x hx => coords_ne_zero_of_mem_exterior_hopfTube k fun h =>
      hx (by rw [Knot.Tube.closedTube_eq]; exact Or.inl h)
  exact ⟨e, hopfTwist (k - 1) 1 (-1), fun x hx => he ⟨x, hx⟩,
    fun x hx => (contMDiffAt_hopfTwist _ _ _ (hgen x hx).1 (hgen x hx).2).1.contMDiffWithinAt,
    fun x hx => (contMDiffAt_hopfTwist _ _ _ (hgen x hx).1 (hgen x hx).2).2⟩

end Trace

end Kirby

end

end
