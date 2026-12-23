/-
Surgery on one component of the complex Hopf link: the other component becomes a circle fibre of
`S¹ × S²`.
-/
import Canon.Lemmas.DehnSurgery.ConjugateTube
import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Lemmas.Kirby.HopfTubeWinding
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.SolidTorusWinding
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Manifold.Orientation.Pullback

/-!
# Surgery on one component of the complex Hopf link

The first solid torus of the tube `Kirby.hopfTube 0` of the complex Hopf link is the untwisted
solid torus around the great circle `t ↦ (e^{it}, 0)`, up to a reparametrization of the disc which
fixes the boundary circle.  Surgery along it gives `S¹ × S²`: the complement of the great circle
is identified with the complement of a circle fibre by the chart
`Surgery.Unknot.complChart`, and this chart sends the second solid torus of the tube, around the
component `t ↦ (0, e^{it})` of the Hopf link, to the product of the circle and a disc around the
south pole of the 2-sphere: a product tube around a circle fibre.

## Main results

* `Manifold3.IsDehnSurgeryVia.of_exterior_eq`: gluing maps of a Dehn surgery only depend on the
  exterior, the boundary tori and the curves of the given slopes of the tube.
* `Kirby.Trace.exists_homeomorph_circle_prod_sphere_boundary_of_eq_hopfTube`: the boundary of the
  trace along the first solid torus of `hopfTube 0` is `S¹ × S²`.
* `Kirby.exists_tube_of_chart`: a smooth injective immersion of the complement of the great
  circle carries a tube off the great circle to a tube of a link.
* `Kirby.complChart_hopfTube_one`: the chart sends the second solid torus of the Hopf tube to
  the product of the circle and a disc of the 2-sphere.
* `Kirby.exists_surgery_circle_prod_sphere_of_tube`: for every oriented 3-manifold `(M, o)`
  diffeomorphic to `S¹ × S²`, surgery along the first solid torus of `hopfTube 0` gives `(M, o)`,
  and a tube off the great circle is carried to a tube of `M` by the chart.
* `Kirby.exists_surgery_circle_prod_sphere_hopfTube`: in particular the second solid torus of
  `hopfTube 0` becomes a product tube around a circle fibre.
-/

open scoped Manifold ContDiff
open Metric Set Knot.SphereTube

noncomputable section

namespace Kirby

/-- The square of the modulus of a point under the standard diffeomorphism of `ℂ` onto the disc
of radius `√2`. -/
theorem norm_univBall_sqrt_two_sq (w : ℂ) :
    ‖OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w‖ ^ 2 = 2 * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
  have hpos : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  rw [univBall_zero_apply (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), mul_pow, mul_pow, inv_pow, Real.sq_sqrt hpos.le,
    Real.sq_sqrt (by norm_num)]
  field_simp

/-- The standard diffeomorphism of `ℂ` onto the disc of radius `√2` carries the open unit disc
onto itself. -/
theorem image_univBall_sqrt_two_ball :
    OpenPartialHomeomorph.univBall (0 : ℂ) (√2) '' ball 0 1 = ball 0 1 := by
  have key : ∀ w : ℂ, ‖OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w‖ < 1 ↔ ‖w‖ < 1 := by
    intro w
    have hpos : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
    have h := norm_univBall_sqrt_two_sq w
    have h0 := norm_nonneg (OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w)
    have h1 := norm_nonneg w
    have e : ‖OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w‖ ^ 2 < 1 ↔ ‖w‖ ^ 2 < 1 := by
      rw [h, div_lt_one hpos]
      constructor <;> intro h' <;> linarith
    constructor
    · intro h'
      have := e.1 (by nlinarith)
      nlinarith
    · intro h'
      have := e.2 (by nlinarith)
      nlinarith
  ext z
  simp only [mem_image, mem_ball_zero_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (key w).2 hw
  · intro hz
    have hr : (0 : ℝ) < √2 := by positivity
    have h1 : (1 : ℝ) ≤ √2 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hmem : z ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) (√2)).target := by
      rw [OpenPartialHomeomorph.univBall_target _ hr, mem_ball_zero_iff]
      linarith
    refine ⟨(OpenPartialHomeomorph.univBall (0 : ℂ) (√2)).symm z, ?_,
      (OpenPartialHomeomorph.univBall (0 : ℂ) (√2)).right_inv hmem⟩
    rw [← key, (OpenPartialHomeomorph.univBall (0 : ℂ) (√2)).right_inv hmem]
    exact hz

open Manifold3.UnknotSurgery Surgery.Unknot

variable {K₀ : Knot.Link (𝓡 3) S3 1}

/-- A point of the first solid torus of the tube `hopfTube k` is the point of the `k` times
twisted tube of the great circle whose disc coordinate is the image under the standard
diffeomorphism of `ℂ` onto the disc of radius `√2`. -/
theorem hopfTube_zero_apply (k : ℤ) (t : ℝ) (w : ℂ) :
    hopfTube k 0 (t, w) = tube k 0 (t, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w) :=
  Subtype.ext (hopfTubeFun_zero k (t, w))

/-- A tube of a knot whose solid torus is the first solid torus of `hopfTube k` has the same
open solid torus as the `k` times twisted tube of the great circle. -/
theorem openTube_eq_of_eq_hopfTube (k : ℤ) (T₀ : Knot.Tube K₀)
    (hT₀ : ∀ p, T₀ 0 p = hopfTube k 0 p) : T₀.openTube = (tube k).openTube := by
  unfold Knot.Tube.openTube
  have hU : ∀ f : Fin 1 → Set S3, ⋃ i, f i = f 0 := fun f => by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  rw [hU, hU]
  ext x
  constructor
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨(t, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [← image_univBall_sqrt_two_ball]
      exact mem_image_of_mem _ hw
    · rw [← hopfTube_zero_apply]
      exact (hT₀ _).symm
  · rintro ⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩
    rw [← image_univBall_sqrt_two_ball] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    refine ⟨(t, w), ⟨mem_univ _, hw⟩, ?_⟩
    rw [← hopfTube_zero_apply]
    exact hT₀ _

/-- A tube of a knot whose solid torus is the first solid torus of `hopfTube k` has the same
boundary torus as the `k` times twisted tube of the great circle. -/
theorem boundaryTorus_eq_of_eq_hopfTube (k : ℤ) (T₀ : Knot.Tube K₀)
    (hT₀ : ∀ p, T₀ 0 p = hopfTube k 0 p) (i : Fin 1) :
    T₀.boundaryTorus i = (tube k).boundaryTorus i := by
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  unfold Knot.Tube.boundaryTorus
  refine image_congr ?_
  rintro ⟨t, w⟩ ⟨-, hw⟩
  rw [hT₀, hopfTube_zero_apply_of_norm_eq_one k t (mem_sphere_zero_iff_norm.1 hw)]
  rfl

/-- A tube of a knot whose solid torus is the first solid torus of `hopfTube k` has the same
closed solid torus as the `k` times twisted tube of the great circle. -/
theorem closedTube_eq_of_eq_hopfTube (k : ℤ) (T₀ : Knot.Tube K₀)
    (hT₀ : ∀ p, T₀ 0 p = hopfTube k 0 p) : T₀.closedTube = (tube k).closedTube := by
  rw [Knot.Tube.closedTube_eq, Knot.Tube.closedTube_eq, openTube_eq_of_eq_hopfTube k T₀ hT₀]
  congr 1
  exact iUnion_congr fun i => boundaryTorus_eq_of_eq_hopfTube k T₀ hT₀ i

/-- **Surgery along the untwisted solid torus of the Hopf tube gives `S¹ × S²`.**  Let `T₀` be a
tube of a knot whose solid torus is the first solid torus of `hopfTube 0`.  Some homeomorphism of
`S¹ × S²` onto the boundary of the trace along `T₀` sends the image under the chart `complChart`
of a point of the sphere outside the open solid torus to the class of the point. -/
theorem Trace.exists_homeomorph_circle_prod_sphere_boundary_of_eq_hopfTube (T₀ : Knot.Tube K₀)
    (hT₀ : ∀ p, T₀ 0 p = hopfTube 0 0 p) :
    ∃ e : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
        Trace.surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
          T₀ i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))),
      ∀ (x : S3) (_ : x ∉ T₀.openTube) (hc : x ∈ greatCircle.complement),
        (e (complChart ⟨x, hc⟩) :
          Trace (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
            T₀ i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) =
          Trace.ball _ ⟨x, sphere_subset_closedBall x.2⟩ := by
  have hext : T₀.exterior = (tube 0).exterior := by
    unfold Knot.Tube.exterior
    rw [openTube_eq_of_eq_hopfTube 0 T₀ hT₀]
  have hcurve : ∀ (i : Fin 1) (u : Circle),
      Manifold3.tubeCurve T₀ i ((fun _ => 0 : Fin 1 → ℤ) i) ((fun _ => 1 : Fin 1 → ℤ) i) u =
        Manifold3.tubeCurve (tube 0) i ((fun _ => 0 : Fin 1 → ℤ) i)
          ((fun _ => 1 : Fin 1 → ℤ) i) u := by
    intro i u
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    unfold Manifold3.tubeCurve
    rw [hT₀, hopfTube_zero_apply_of_norm_eq_one 0 _ (by simp)]
    rfl
  have h := isDehnSurgeryVia_tube_zero.of_exterior_eq hext
    (boundaryTorus_eq_of_eq_hopfTube 0 T₀ hT₀) hcurve
  obtain ⟨e, he⟩ := Trace.exists_homeomorph_boundary_tube T₀ h
  exact ⟨e, fun x hx hc => he ⟨x, hx⟩⟩

/-- The second solid torus of the tube `hopfTube k`, as a tube of the second component of the
complex Hopf link, a knot. -/
def coHopfTube (k : ℤ) :
    Knot.Tube (complexHopf.sublink
      ⟨fun _ : Fin 1 => (1 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩) where
  toFun _ := hopfTube k 1
  contMDiff' _ := (hopfTube k).contMDiff 1
  periodic' _ := (hopfTube k).periodic 1
  mfderiv_injective' _ := (hopfTube k).mfderiv_injective 1
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, ((hopfTube k).injective h).2⟩
  core' _ := (hopfTube k).core 1

/-- The second solid torus of the tube `hopfTube k` lies in the complement of the great circle. -/
theorem hopfTube_one_mem_complement (k : ℤ) (p : ℝ × ℂ) :
    hopfTube k 1 p ∈ greatCircle.complement := by
  rw [mem_complement_greatCircle]
  change wCoord (hopfTubeFun k 1 p) ≠ 0
  rw [hopfTubeFun_one, ← norm_ne_zero_iff, norm_wCoord_coTubeFun]
  exact (inv_pos.2 (rho_pos _)).ne'

/-- **Transport of a tube off the great circle.**  A smooth injective immersion `f` of the
complement of the great circle into a 3-manifold `M` carries a tube `T₁` of a link of the sphere,
all of whose points lie in that complement, to a tube of a link of `M`; the map `g` extends `f`
to the sphere. -/
theorem exists_tube_of_chart {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] {m : ℕ}
    {K₁ : Knot.Link (𝓡 3) S3 m}
    (T₁ : Knot.Tube K₁) (hT₁ : ∀ i p, T₁ i p ∈ greatCircle.complement)
    (f : greatCircle.complement → M)
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    ∃ (g : S3 → M) (K : Knot.Link (𝓡 3) M m) (TK : Knot.Tube K),
      (∀ y : greatCircle.complement, g y = f y) ∧ ∀ i p, g (T₁ i p) = TK i p := by
  classical
  refine ⟨fun x => if h : x ∈ greatCircle.complement then f ⟨x, h⟩ else f baseCompl, _,
    (T₁.restrict greatCircle.complement
      (fun i t => by
        rw [← T₁.core]
        exact hT₁ i _)
      hT₁).map f hf hinj hd,
    fun y => dif_pos y.2, fun i p => ?_⟩
  exact dif_pos (hT₁ i p)

/-- The four real coordinates of a point of the tube of the second great circle. -/
theorem coTubeFun_apply (p : ℝ × ℂ) :
    coTubeFun p 0 = (rho p)⁻¹ * p.2.re ∧ coTubeFun p 1 = (rho p)⁻¹ * p.2.im ∧
      coTubeFun p 2 = (rho p)⁻¹ * Real.cos p.1 ∧ coTubeFun p 3 = (rho p)⁻¹ * Real.sin p.1 := by
  have hz := zCoord_coTubeFun p
  have hw := wCoord_coTubeFun p
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg Complex.re hz
    rw [Complex.re_ofReal_mul] at h
    exact h
  · have h := congrArg Complex.im hz
    rw [Complex.im_ofReal_mul] at h
    exact h
  · have h := congrArg Complex.re hw
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
    exact h
  · have h := congrArg Complex.im hw
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h
    exact h

/-- The radius `√(x₂² + x₃²)` of a point of the tube of the second great circle. -/
theorem rad_coTubeFun (p : ℝ × ℂ) : rad (coTubeFun p) = (rho p)⁻¹ := by
  obtain ⟨-, -, c2, c3⟩ := coTubeFun_apply p
  have h : coTubeFun p 2 ^ 2 + coTubeFun p 3 ^ 2 = ((rho p)⁻¹) ^ 2 := by
    rw [c2, c3]
    linear_combination ((rho p)⁻¹) ^ 2 * Real.cos_sq_add_sin_sq p.1
  unfold rad
  rw [h, Real.sqrt_sq (inv_pos.2 (rho_pos p)).le]

/-- **The second solid torus of the Hopf tube is a product in `S¹ × S²`.**  The chart of the
complement of the great circle sends its point with the circle coordinate `t` and the disc
coordinate `w` to `(e^{it}, ψ w)`, where the point `ψ w` of the 2-sphere, the image of the point
with the circle coordinate `0`, does not depend on `t`. -/
theorem complChart_hopfTube_one (k : ℤ) (t : ℝ) (w : ℂ)
    (h : hopfTube k 1 (t, w) ∈ greatCircle.complement)
    (h0 : hopfTube k 1 (0, w) ∈ greatCircle.complement) :
    complChart ⟨hopfTube k 1 (t, w), h⟩ =
      (Circle.exp t, (complChart ⟨hopfTube k 1 (0, w), h0⟩).2) := by
  have hx : ((hopfTube k 1 (t, w) : S3) : EuclideanSpace ℝ (Fin 4)) =
      coTubeFun (t, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) w) := hopfTubeFun_one k (t, w)
  have hx0 : ((hopfTube k 1 (0, w) : S3) : EuclideanSpace ℝ (Fin 4)) =
      coTubeFun (0, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) w) := hopfTubeFun_one k (0, w)
  have hρ : rho (t, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) w) =
      rho (0, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) w) := rfl
  obtain ⟨c0, c1, c2, c3⟩ := coTubeFun_apply (t, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) w)
  obtain ⟨d0, d1, -, -⟩ := coTubeFun_apply (0, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) w)
  have hr := rad_coTubeFun (t, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) w)
  have hr0 := rad_coTubeFun (0, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) w)
  have hpos := rho_pos (t, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) w)
  refine Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) (Subtype.ext ?_)
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    change ((hopfTube k 1 (t, w) : S3) : EuclideanSpace ℝ (Fin 4)) 2 /
      rad ((hopfTube k 1 (t, w) : S3) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hx, hr, c2]
    field_simp
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    change ((hopfTube k 1 (t, w) : S3) : EuclideanSpace ℝ (Fin 4)) 3 /
      rad ((hopfTube k 1 (t, w) : S3) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hx, hr, c3]
    field_simp
  · change !₂[2 * ((hopfTube k 1 (t, w) : S3) : EuclideanSpace ℝ (Fin 4)) 0 *
          rad ((hopfTube k 1 (t, w) : S3) : EuclideanSpace ℝ (Fin 4)),
        2 * ((hopfTube k 1 (t, w) : S3) : EuclideanSpace ℝ (Fin 4)) 1 *
          rad ((hopfTube k 1 (t, w) : S3) : EuclideanSpace ℝ (Fin 4)),
        1 - 2 * rad ((hopfTube k 1 (t, w) : S3) : EuclideanSpace ℝ (Fin 4)) ^ 2] =
      !₂[2 * ((hopfTube k 1 (0, w) : S3) : EuclideanSpace ℝ (Fin 4)) 0 *
          rad ((hopfTube k 1 (0, w) : S3) : EuclideanSpace ℝ (Fin 4)),
        2 * ((hopfTube k 1 (0, w) : S3) : EuclideanSpace ℝ (Fin 4)) 1 *
          rad ((hopfTube k 1 (0, w) : S3) : EuclideanSpace ℝ (Fin 4)),
        1 - 2 * rad ((hopfTube k 1 (0, w) : S3) : EuclideanSpace ℝ (Fin 4)) ^ 2]
    rw [hx, hx0, hr, hr0, c0, c1, d0, d1, hρ]

/-- **Surgery along the untwisted solid torus of the Hopf tube gives `S¹ × S²`, tubes off the
great circle being carried by the chart.**  Let `T₀` be a tube of a knot whose solid torus is the
first, untwisted solid torus of `hopfTube 0`, let `T₁` be a tube of a link of the sphere all of
whose points lie off the great circle, and let `(M, o)` be an oriented 3-manifold with a
diffeomorphism `φ` onto `S¹ × S²`.  There are a map `g` of the sphere into `M`, a link `K` of `M`
with a tube `TK`, and a map `τ` of the 2-sphere, the identity or the antipodal map, such that:
some homeomorphism `h` of `M` onto the boundary of the trace along `T₀` sends `g x` to the class
of `x` for every point `x` outside the open solid torus, `g` is smooth outside the closed solid
torus and carries there the standard orientation of the sphere to `o`; `g` carries the tube `T₁`
to the tube `TK`, parametrizations included; and `φ` carries a point of `TK` to the image of the
corresponding point of `T₁` under the chart `complChart` followed by `τ` on the second factor. -/
theorem exists_surgery_circle_prod_sphere_of_tube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (T₀ : Knot.Tube K₀) (hT₀ : ∀ p, T₀ 0 p = hopfTube 0 0 p)
    {m : ℕ} {K₁ : Knot.Link (𝓡 3) S3 m} (T₁ : Knot.Tube K₁)
    (hT₁ : ∀ i p, T₁ i p ∈ greatCircle.complement)
    (o : Manifold.Orientation (𝓡 3) M)
    (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (g : S3 → M) (K : Knot.Link (𝓡 3) M m) (TK : Knot.Tube K)
      (τ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∃ h : M ≃ₜ Trace.surgeredSphere
          (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
            T₀ i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))),
        (∀ x, x ∉ T₀.openTube →
          (h (g x) : Trace (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
            T₀ i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) =
            Trace.ball _ ⟨x, sphere_subset_closedBall x.2⟩) ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ g T₀.closedTubeᶜ ∧
        ∀ x, x ∉ T₀.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x) ∧
      (∀ i p, g (T₁ i p) = TK i p) ∧ ((∀ v, τ v = v) ∨ ∀ v, τ v = -v) ∧
      ∀ i p, φ (TK i p) =
        ((complChart ⟨T₁ i p, hT₁ i p⟩).1, τ (complChart ⟨T₁ i p, hT₁ i p⟩).2) := by
  classical
  have : T2Space M := φ.toHomeomorph.symm.t2Space
  obtain ⟨e, he⟩ := Trace.exists_homeomorph_circle_prod_sphere_boundary_of_eq_hopfTube T₀ hT₀
  have hφb : ∀ q, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 3) φ.symm q) := fun q =>
    (φ.symm.isLocalDiffeomorph q).bijective_mfderiv (by simp)
  have hφ1 : ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 3) 1 φ.symm := φ.symm.contMDiff.of_le (by simp)
  set o' : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := o.comap φ.symm hφ1 hφb with ho'
  have hφo : o'.Preserves o φ.symm := Manifold.Orientation.preserves_comap o φ.symm hφ1 hφb
  -- a self-homeomorphism `σ` of `S¹ × S²`, acting on the second factor, after which the chart
  -- preserves orientation
  obtain ⟨σ, hσsm, hσp, τ, hτ, hστ⟩ : ∃ σ : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ContMDiff ((𝓡 1).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2)) ∞ σ ∧
      ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement).Preserves o'
        (σ ∘ complChart) ∧
      ∃ τ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((∀ v, τ v = v) ∨ ∀ v, τ v = -v) ∧ ∀ q, σ q = (q.1, τ q.2) := by
    rcases complChart_preserves_or_neg (Manifold.sphereOrientation 3) o' with hp | hp
    · exact ⟨Homeomorph.refl _, contMDiff_id, hp, id, Or.inl fun v => rfl, fun q => rfl⟩
    · refine ⟨antipodeSnd, contMDiff_antipodeSnd, fun x => ?_, fun v => -v,
        Or.inr fun v => rfl, fun q => rfl⟩
      have h1 := antipodeSnd_preservesAt_neg (-o') (complChart x)
      rw [Manifold.Orientation.neg_neg] at h1
      exact h1.comp (hp x)
        ((contMDiff_antipodeSnd (complChart x)).mdifferentiableAt (by simp))
        ((contMDiff_complChart x).mdifferentiableAt (by simp))
  -- the chart of the complement of the great circle in `M`
  have hσd : ∀ x : greatCircle.complement,
      MDifferentiableAt (𝓡 3) ((𝓡 1).prod (𝓡 2)) (σ ∘ complChart) x := fun x =>
    ((hσsm (complChart x)).comp x (contMDiff_complChart x)).mdifferentiableAt (by simp)
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : greatCircle.complement =>
      φ.symm (σ (complChart x))) := φ.symm.contMDiff.comp (hσsm.comp contMDiff_complChart)
  have hfo : ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement).Preserves o
      (fun x : greatCircle.complement => φ.symm (σ (complChart x))) := fun x =>
    (hφo _).comp (hσp x) ((φ.symm.contMDiff _).mdifferentiableAt (by simp)) (hσd x)
  have hinj : Function.Injective (fun x : greatCircle.complement =>
      φ.symm (σ (complChart x))) := by
    intro x y hxy
    have h1 : complChart x = complChart y := σ.injective (φ.symm.injective hxy)
    apply Subtype.ext
    apply Subtype.ext
    rw [← complInvFun_complChart x, ← complInvFun_complChart y, h1]
  have hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3)
      (fun x : greatCircle.complement => φ.symm (σ (complChart x))) x) := by
    intro x a b hab
    obtain ⟨A, hA, -⟩ := hfo x
    apply A.injective
    rw [hA, hA]
    exact hab
  obtain ⟨g, K, TK, hg, hTK⟩ := exists_tube_of_chart T₁ hT₁ _ hf hinj hd
  have hopen : T₀.openTube = (tube 0).openTube := openTube_eq_of_eq_hopfTube 0 T₀ hT₀
  have hclosed : T₀.closedTube = (tube 0).closedTube := closedTube_eq_of_eq_hopfTube 0 T₀ hT₀
  have hc1 : ∀ x, x ∉ T₀.openTube → x ∈ greatCircle.complement := fun x hx =>
    mem_complement_of_mem_exterior_tube 0 fun h => hx (hopen ▸ h)
  have hc2 : ∀ x, x ∉ T₀.closedTube → x ∈ greatCircle.complement := fun x hx =>
    mem_complement_of_notMem_closedTube 0 fun h => hx (hclosed ▸ h)
  refine ⟨g, K, TK, τ,
    ⟨φ.toHomeomorph.trans (σ.symm.trans e), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    hTK, hτ, fun i p => ?_⟩
  · have h1 : g x = φ.symm (σ (complChart ⟨x, hc1 x hx⟩)) := hg ⟨x, hc1 x hx⟩
    rw [h1]
    simp only [Homeomorph.trans_apply, Diffeomorph.coe_toHomeomorph, Diffeomorph.apply_symm_apply,
      Homeomorph.symm_apply_apply]
    exact he x hx (hc1 x hx)
  · exact (Manifold.contMDiffAt_of_eq_on_opens hf hg ⟨x, hc2 x hx⟩).contMDiffWithinAt
  · exact Manifold.Orientation.preservesAt_of_eq_on_opens
      ((Manifold.sphereOrientation 3).restrictOpens_preserves _) hfo (hf.of_le (by simp)) hg
      ⟨x, hc2 x hx⟩
  · rw [← hTK, hg ⟨_, hT₁ i p⟩, Diffeomorph.apply_symm_apply, hστ]

/-- **Surgery on one component of the Hopf link gives `S¹ × S²`, the other solid torus becoming
a product.**  Let `T₀` be a tube of a knot whose solid torus is the first, untwisted solid torus
of `hopfTube 0`, and let `(M, o)` be an oriented 3-manifold with a diffeomorphism `φ` onto
`S¹ × S²`.  There are a map `g` of the sphere into `M`, a knot `K` of `M` with a tube `TK`, and a
map `ψ` of the plane into the 2-sphere such that: some homeomorphism `h` of `M` onto the boundary
of the trace along `T₀` sends `g x` to the class of `x` for every point `x` outside the open
solid torus, `g` is smooth outside the closed solid torus and carries there the standard
orientation of the sphere to `o`; `g` carries the second solid torus of `hopfTube 0` to the tube
`TK`, parametrizations included; and `φ` carries the point of `TK` with the circle coordinate `t`
and the disc coordinate `w` to `(e^{it}, ψ w)`.  So `TK` is a product tube around the circle
fibre over `ψ 0`. -/
theorem exists_surgery_circle_prod_sphere_hopfTube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (T₀ : Knot.Tube K₀) (hT₀ : ∀ p, T₀ 0 p = hopfTube 0 0 p)
    (o : Manifold.Orientation (𝓡 3) M)
    (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (g : S3 → M) (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
      (ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∃ h : M ≃ₜ Trace.surgeredSphere
          (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
            T₀ i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))),
        (∀ x, x ∉ T₀.openTube →
          (h (g x) : Trace (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
            T₀ i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) =
            Trace.ball _ ⟨x, sphere_subset_closedBall x.2⟩) ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ g T₀.closedTubeᶜ ∧
        ∀ x, x ∉ T₀.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x) ∧
      (∀ p, g (hopfTube 0 1 p) = TK 0 p) ∧
      ∀ (t : ℝ) (w : ℂ), φ (TK 0 (t, w)) = (Circle.exp t, ψ w) := by
  obtain ⟨g, K, TK, τ, hsurg, hTK, -, hφ⟩ := exists_surgery_circle_prod_sphere_of_tube T₀ hT₀
    (coHopfTube 0) (fun _ p => hopfTube_one_mem_complement 0 p) o φ
  refine ⟨g, K, TK,
    fun w => τ (complChart ⟨hopfTube 0 1 (0, w), hopfTube_one_mem_complement 0 _⟩).2,
    hsurg, hTK 0, fun t w => ?_⟩
  rw [hφ 0 (t, w)]
  exact congrArg (fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (q.1, τ q.2))
    (complChart_hopfTube_one 0 t w _ (hopfTube_one_mem_complement 0 _))

end Kirby
