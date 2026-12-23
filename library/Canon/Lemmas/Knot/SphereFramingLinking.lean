/-
Framings of tubes in the 3-sphere and linking numbers: the class of the parallel of a tube in the
homology of the complement of its component is the linking number of the component with the
parallel.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Kirby.HopfTubeWinding
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.MeridianPairDefs
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Knot.TubeCone
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Real.Sign
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Framing and linking number in the 3-sphere

Let `T` be a tube of a link `L` in the 3-sphere and `i` a component.  In the abelianised
fundamental group of the complement of the component, the class of the parallel of the tube is
a power of the class of the meridian, and the exponent is, up to the orientation sign of the
tube, the linking number of the component with the parallel; the sign is the linking number of
the component with the meridian:

* `Knot.Tube.exists_sign_frameDet_sphereLinkingNumber`: there is a sign `ε`, equal to `1`
  exactly when the frame of the tube is positively oriented, such that the linking number of the
  two components of `T.meridianPair i` is `ε` and the class of the parallel is the `k`-th power
  of the class of the meridian if and only if the linking number of the two components of
  `T.corePair i` is `ε k`;
* `Knot.Tube.sphereLinkingNumber_meridianPair_of_frameDet_pos`, `..._of_frameDet_neg`,
  `Knot.Tube.sphereLinkingNumber_meridianPair_eq_one_iff`: the meridian links the component
  `1` or `-1` times, according to the orientation of the frame of the tube;
* `Knot.Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair`: a tube preserves
  the standard orientation of the sphere if and only if all its meridians have linking number
  `1` with their components;
* `Knot.Tube.abelianization_eq_meridian_zpow_iff_of_frameDet_pos`, `..._of_frameDet_neg`,
  `Knot.Tube.abelianization_parallel_eq_meridian_zpow_sphereLinkingNumber`: for a positively
  oriented tube the class of the parallel is the class of the meridian raised to the linking
  number of the component with the parallel;
* `Knot.Tube.abelianization_parallel_eq_one_iff`: for every tube, the parallel is
  null-homologous in the complement of the component if and only if this linking number
  vanishes.

The proof carries the question to `ℝ³`, where the homology class of a loop in the complement of
a knot is read off from Gauss linking integrals:

* `FundamentalGroup.abelianization_of_eq_zpow_iff_of_map_bijective`: relations between classes
  of loops pass through maps that induce bijections of fundamental groups;
* `Knot.det3_fderiv_stereoProj_comp`: the stereographic projection turns the frame determinant
  of a map into the 3-sphere into the determinant of the three derivatives of its projection,
  up to a positive factor;
* `Knot.Tube.exists_rotation_stereoProj_chart`: after a rotation of the sphere, the
  stereographic projection of a solid torus of the tube is a solid torus of `ℝ³` with the same
  core, parallel, meridian and orientation.

The loops are arbitrary loops that run through prescribed points, and nothing here depends on
the definition of framings of tubes, so that the results can be used to test it.
-/

open scoped Manifold ContDiff unitInterval EuclideanSpace
open Metric

noncomputable section

namespace FundamentalGroup

/-- A relation between the classes of two loops in the abelianised fundamental group passes
through a continuous map that induces a bijection of fundamental groups: if the loops `p'`, `q'`
are the images of the loops `p`, `q`, then the class of `p'` is the `k`-th power of the class of
`q'` if and only if the class of `p` is the `k`-th power of the class of `q`. -/
theorem abelianization_of_eq_zpow_iff_of_map_bijective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x : X} (hf : Function.Bijective (map f x))
    (p q : Path x x) {y : Y} (p' q' : Path y y) (hp : ∀ s, p' s = f (p s))
    (hq : ∀ s, q' s = f (q s)) (k : ℤ) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p')) =
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk q')) ^ k ↔
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p)) =
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk q)) ^ k := by
  have hy : y = f x := by
    have h := hp 0
    rwa [p'.source, p.source] at h
  subst hy
  have hp' : p' = p.map f.continuous := Path.ext (funext hp)
  have hq' : q' = q.map f.continuous := Path.ext (funext hq)
  subst hp' hq'
  let e : FundamentalGroup X x ≃* FundamentalGroup Y (f x) := MulEquiv.ofBijective (map f x) hf
  have he : ∀ r : Path x x, fromPath (Path.Homotopic.Quotient.mk (r.map f.continuous)) =
      e (fromPath (Path.Homotopic.Quotient.mk r)) := fun r => rfl
  rw [he, he]
  have hmap : ∀ a : FundamentalGroup X x, Abelianization.of (e a) =
      e.abelianizationCongr (Abelianization.of a) := fun a => rfl
  rw [hmap, hmap, ← map_zpow]
  exact e.abelianizationCongr.injective.eq_iff

end FundamentalGroup

namespace Knot

/-- The stereographic projection of a smooth map into `ℝ⁴` that avoids the hyperplane `y₃ = 1`
is smooth. -/
theorem contDiff_stereoProj_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → EuclideanSpace ℝ (Fin 4)} (hG : ContDiff ℝ ∞ G) (h3 : ∀ p, G p 3 ≠ 1) :
    ContDiff ℝ ∞ fun p => stereoProj (G p) :=
  contDiffOn_univ.1 (contDiffOn_stereoProj.comp hG.contDiffOn fun p _ => h3 p)

/-- The stereographic projection of a smooth map into the unit sphere of `ℝ⁴` that misses the
pole has injective derivative wherever the map has. -/
theorem injective_fderiv_stereoProj_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → EuclideanSpace ℝ (Fin 4)} (hG : ContDiff ℝ ∞ G) (hnorm : ∀ p, ‖G p‖ = 1)
    (h3 : ∀ p, G p 3 ≠ 1) {p : E} (hd : Function.Injective (fderiv ℝ G p)) :
    Function.Injective (fderiv ℝ (fun p => stereoProj (G p)) p) := by
  have hF : DifferentiableAt ℝ (fun p => stereoProj (G p)) p :=
    (contDiff_stereoProj_comp hG h3).differentiable (by simp) p
  have hι : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin 3) => (stereoInv x : EuclideanSpace ℝ (Fin 4)))
      (stereoProj (G p)) := contDiff_coe_stereoInv.differentiable (by simp) _
  have hG' : G = (fun x : EuclideanSpace ℝ (Fin 3) => (stereoInv x : EuclideanSpace ℝ (Fin 4))) ∘
      fun p => stereoProj (G p) := by
    funext q
    exact (stereoInv_stereoProj (hnorm q) (h3 q)).symm
  have hc := fderiv_comp p hι hF
  rw [← hG'] at hc
  rw [hc] at hd
  exact Function.Injective.of_comp hd

/-- The derivative of the stereographic projection, in coordinates. -/
theorem coords3_fderiv_stereoProj {y : EuclideanSpace ℝ (Fin 4)} (hy : y 3 ≠ 1)
    (v : EuclideanSpace ℝ (Fin 4)) :
    coords3 (fderiv ℝ stereoProj y v) =
      ((v 0 * (1 - y 3) + y 0 * v 3) / (1 - y 3) ^ 2,
        (v 1 * (1 - y 3) + y 1 * v 3) / (1 - y 3) ^ 2,
        (v 2 * (1 - y 3) + y 2 * v 3) / (1 - y 3) ^ 2) := by
  have hd : (1 : ℝ) - y 3 ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hσ : HasFDerivAt stereoProj (fderiv ℝ stereoProj y) (y + (0 : ℝ) • v) := by
    simpa using (differentiableAt_stereoProj hy).hasFDerivAt
  have h0 : HasDerivAt (fun t : ℝ => stereoProj (y + t • v)) (fderiv ℝ stereoProj y v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => y + t • v) (0 : ℝ) hσ hline
  have h1 : HasDerivAt (fun t : ℝ => coords3 (stereoProj (y + t • v)))
      (coords3 (fderiv ℝ stereoProj y v)) 0 :=
    coords3.hasFDerivAt.comp_hasDerivAt 0 h0
  have hfun : (fun t : ℝ => coords3 (stereoProj (y + t • v))) = fun t : ℝ =>
      ((y 0 + t * v 0) / (1 - (y 3 + t * v 3)), (y 1 + t * v 1) / (1 - (y 3 + t * v 3)),
        (y 2 + t * v 2) / (1 - (y 3 + t * v 3))) := by
    funext t
    simp [coords3_apply, stereoProj, div_eq_inv_mul]
  have hnum : ∀ j : Fin 4, HasDerivAt (fun t : ℝ => y j + t * v j) (v j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (y j)
  have hden : HasDerivAt (fun t : ℝ => 1 - (y 3 + t * v 3)) (-(v 3)) 0 := by
    simpa using (hnum 3).const_sub 1
  have hq : ∀ j : Fin 4, HasDerivAt (fun t : ℝ => (y j + t * v j) / (1 - (y 3 + t * v 3)))
      ((v j * (1 - y 3) + y j * v 3) / (1 - y 3) ^ 2) 0 := fun j => by
    have h := (hnum j).div hden (by simpa using hd)
    have e : (v j * (1 - (y 3 + 0 * v 3)) - (y j + 0 * v j) * -v 3) / (1 - (y 3 + 0 * v 3)) ^ 2 =
        (v j * (1 - y 3) + y j * v 3) / (1 - y 3) ^ 2 := by simp
    rw [e] at h
    exact h
  rw [hfun] at h1
  exact h1.unique (((hq 0).prodMk ((hq 1).prodMk (hq 2))))

/-- A polynomial identity: the determinant of the images of three tangent vectors of the unit
sphere of `ℝ⁴` under the derivative of the stereographic projection, with denominators cleared, in
terms of the determinant of the position vector and the three tangent vectors. -/
theorem det3_stereo_aux (y0 y1 y2 y3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ)
    (h0 : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 = 1)
    (ha : y0 * a0 + y1 * a1 + y2 * a2 + y3 * a3 = 0)
    (hb : y0 * b0 + y1 * b1 + y2 * b2 + y3 * b3 = 0)
    (hc : y0 * c0 + y1 * c1 + y2 * c2 + y3 * c3 = 0) :
    GaussLinking.det3 (a0 * (1 - y3) + y0 * a3, a1 * (1 - y3) + y1 * a3, a2 * (1 - y3) + y2 * a3)
      (b0 * (1 - y3) + y0 * b3, b1 * (1 - y3) + y1 * b3, b2 * (1 - y3) + y2 * b3)
      (c0 * (1 - y3) + y0 * c3, c1 * (1 - y3) + y1 * c3, c2 * (1 - y3) + y2 * c3) =
    (1 - y3) ^ 3 * (y0 * (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1)
          + a3 * (b1 * c2 - b2 * c1))
        - y1 * (a0 * (b2 * c3 - b3 * c2) - a2 * (b0 * c3 - b3 * c0)
          + a3 * (b0 * c2 - b2 * c0))
        + y2 * (a0 * (b1 * c3 - b3 * c1) - a1 * (b0 * c3 - b3 * c0)
          + a3 * (b0 * c1 - b1 * c0))
        - y3 * (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0)
          + a2 * (b0 * c1 - b1 * c0))) := by
  simp only [GaussLinking.det3]
  linear_combination (-((1 - y3) ^ 2) * (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0)
      + a2 * (b0 * c1 - b1 * c0))) * h0
    + (1 - y3) ^ 2 * (y0 * (b1 * c2 - b2 * c1) - y1 * (b0 * c2 - b2 * c0)
      + y2 * (b0 * c1 - b1 * c0)) * ha
    + (1 - y3) ^ 2 * (a0 * (y1 * c2 - y2 * c1) - a1 * (y0 * c2 - y2 * c0)
      + a2 * (y0 * c1 - y1 * c0)) * hb
    + (1 - y3) ^ 2 * (a0 * (b1 * y2 - b2 * y1) - a1 * (b0 * y2 - b2 * y0)
      + a2 * (b0 * y1 - b1 * y0)) * hc


/-- The derivative of a differentiable map into the unit sphere of `ℝ⁴` is orthogonal to the
position vector, in coordinates. -/
theorem sum_mul_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → EuclideanSpace ℝ (Fin 4)} {p : E} (hG : DifferentiableAt ℝ G p)
    (hnorm : ∀ q, ‖G q‖ = 1) (v : E) :
    G p 0 * fderiv ℝ G p v 0 + G p 1 * fderiv ℝ G p v 1 + G p 2 * fderiv ℝ G p v 2 +
      G p 3 * fderiv ℝ G p v 3 = 0 := by
  have h1 : (fun q => inner ℝ (G q) (G q)) = fun _ => (1 : ℝ) := by
    funext q
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have h2 := fderiv_inner_apply ℝ hG hG v
  rw [h1, fderiv_const_apply, real_inner_comm] at h2
  simp only [zero_apply] at h2
  have h3 : inner ℝ (G p) (fderiv ℝ G p v) = 0 := by
    rw [real_inner_comm]
    linarith
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h3
  simp only [dotProduct, Fin.sum_univ_four, star_trivial] at h3
  linarith

/-- **The frame of the stereographic image of a solid torus.**  For a smooth map `G` of `ℝ × ℂ`
into the unit sphere of `ℝ⁴` that misses the pole, the determinant of the three derivatives of the
stereographic projection of `G` in the directions `(1, 0)`, `(0, 1)` and `(0, i)` is the
determinant of the position vector and the three derivatives of `G`, divided by the cube of
`1 - G₃`. -/
theorem det3_fderiv_stereoProj_comp {G : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hG : ContDiff ℝ ∞ G) (hnorm : ∀ q, ‖G q‖ = 1) (h3 : ∀ q, G q 3 ≠ 1) (p : ℝ × ℂ) :
    GaussLinking.det3 (coords3 (fderiv ℝ (fun q => stereoProj (G q)) p (1, 0)))
      (coords3 (fderiv ℝ (fun q => stereoProj (G q)) p (0, 1)))
      (coords3 (fderiv ℝ (fun q => stereoProj (G q)) p (0, Complex.I))) =
      Tube.frameDet G p / (1 - G p 3) ^ 3 := by
  have hGd : DifferentiableAt ℝ G p := hG.differentiable (by simp) p
  have hchain : ∀ v, fderiv ℝ (fun q => stereoProj (G q)) p v =
      fderiv ℝ stereoProj (G p) (fderiv ℝ G p v) := by
    intro v
    have h := fderiv_comp p (differentiableAt_stereoProj (h3 p)) hGd
    have h' : fderiv ℝ (fun q => stereoProj (G q)) p =
        (fderiv ℝ stereoProj (G p)).comp (fderiv ℝ G p) := h
    rw [h']
    rfl
  have hy : G p 0 ^ 2 + G p 1 ^ 2 + G p 2 ^ 2 + G p 3 ^ 2 = 1 := by
    rw [← norm_sq_eq_sum_four, hnorm, one_pow]
  have ha := sum_mul_fderiv_eq_zero hGd hnorm (1, 0)
  have hb := sum_mul_fderiv_eq_zero hGd hnorm (0, 1)
  have hc := sum_mul_fderiv_eq_zero hGd hnorm (0, Complex.I)
  have hβ := det3_stereo_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hy ha hb hc
  have hd : (1 : ℝ) - G p 3 ≠ 0 := sub_ne_zero.2 (Ne.symm (h3 p))
  rw [hchain, hchain, hchain, coords3_fderiv_stereoProj (h3 p), coords3_fderiv_stereoProj (h3 p),
    coords3_fderiv_stereoProj (h3 p), Tube.frameDet, Tube.det_rows,
    eq_div_iff (pow_ne_zero 3 hd)]
  simp only [GaussLinking.det3] at hβ ⊢
  field_simp
  linear_combination hβ

/-- The determinant of four vectors of `ℝ⁴` vanishes if and only if the determinant of their
images under a linear automorphism does. -/
theorem det_rows_map_eq_zero_iff
    (B : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (v : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    (Matrix.of fun a b : Fin 4 => (B (v a)) b).det = 0 ↔
      (Matrix.of fun a b : Fin 4 => (v a) b).det = 0 := by
  have key : ∀ (w : Fin 4 → EuclideanSpace ℝ (Fin 4)) (c : Fin 4 → ℝ),
      Matrix.vecMul c (Matrix.of fun a b : Fin 4 => (w a) b) = 0 ↔ ∑ a, c a • w a = 0 := by
    intro w c
    constructor
    · intro h
      ext b
      have hb := congrFun h b
      simpa [Matrix.vecMul, dotProduct] using hb
    · intro h
      funext b
      have hb := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x b) h
      simpa [Matrix.vecMul, dotProduct] using hb
  have hB : ∀ c : Fin 4 → ℝ, ∑ a, c a • B (v a) = 0 ↔ ∑ a, c a • v a = 0 := by
    intro c
    have e : ∑ a, c a • B (v a) = B (∑ a, c a • v a) := by
      rw [map_sum]
      simp only [map_smul]
    rw [e, B.map_eq_zero_iff]
  rw [← Matrix.exists_vecMul_eq_zero_iff, ← Matrix.exists_vecMul_eq_zero_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, (key v c).2 ((hB c).1 ((key (fun a => B (v a)) c).1 h))⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, (key (fun a => B (v a)) c).2 ((hB c).2 ((key v c).1 h))⟩

/-- Along a continuous path of linear isometries of `ℝ⁴` that starts at the identity, the
determinant of the images of four vectors keeps its sign. -/
theorem det_rows_map_pos_iff {R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hR0 : R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)))
    (hRs : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2)
    (v : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    0 < (Matrix.of fun a b : Fin 4 => (R 1 (v a)) b).det ↔
      0 < (Matrix.of fun a b : Fin 4 => (v a) b).det := by
  set f : ℝ → ℝ := fun s => (Matrix.of fun a b : Fin 4 => (R s (v a)) b).det with hf
  have hfc : Continuous f := by
    refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
    exact (EuclideanSpace.proj b).continuous.comp
      (hRs.comp (continuous_id.prodMk continuous_const))
  have hf0 : f 0 = (Matrix.of fun a b : Fin 4 => (v a) b).det := by
    simp only [hf, hR0]
    rfl
  have hzero : ∀ s, f s = 0 ↔ (Matrix.of fun a b : Fin 4 => (v a) b).det = 0 := fun s =>
    det_rows_map_eq_zero_iff (R s).toLinearEquiv v
  rw [← hf0]
  show 0 < f 1 ↔ 0 < f 0
  constructor
  · intro h1
    by_contra h0
    have h0' : f 0 ≤ 0 := not_lt.1 h0
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le_one' ℝ) hfc.continuousOn
      (⟨h0', h1.le⟩ : (0 : ℝ) ∈ Set.Icc (f 0) (f 1))
    have : f 1 = 0 := (hzero 1).2 ((hzero s).1 hs)
    linarith
  · intro h0
    by_contra h1
    have h1' : f 1 ≤ 0 := not_lt.1 h1
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hfc.continuousOn
      (⟨h1', h0.le⟩ : (0 : ℝ) ∈ Set.Icc (f 1) (f 0))
    have : f 0 = 0 := (hzero 0).2 ((hzero s).1 hs)
    linarith

/-- The derivative at the origin of the standard diffeomorphism of `ℂ` onto the disc of radius
`r` is the multiplication by `r`. -/
theorem hasFDerivAt_univBall_zero {r : ℝ} (hr : 0 < r) :
    HasFDerivAt (OpenPartialHomeomorph.univBall (0 : ℂ) r) (r • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hfun : (OpenPartialHomeomorph.univBall (0 : ℂ) r : ℂ → ℂ) =
      fun w => (r * (√(1 + ‖w‖ ^ 2))⁻¹) • w := by
    funext w
    rw [Kirby.univBall_zero_apply hr, Complex.real_smul]
  have hpos : ∀ w : ℂ, (0 : ℝ) < 1 + ‖w‖ ^ 2 := fun w => by positivity
  have hc : DifferentiableAt ℝ (fun w : ℂ => r * (√(1 + ‖w‖ ^ 2))⁻¹) 0 := by
    have h1 : DifferentiableAt ℝ (fun w : ℂ => 1 + ‖w‖ ^ 2) 0 :=
      (differentiableAt_const _).add ((contDiff_norm_sq ℝ (n := 1)).differentiable (by norm_num) 0)
    exact ((h1.sqrt (hpos 0).ne').inv (Real.sqrt_pos.2 (hpos 0)).ne').const_mul r
  have h := hc.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))
  rw [hfun]
  have e : (r * (√(1 + ‖(0 : ℂ)‖ ^ 2))⁻¹) • ContinuousLinearMap.id ℝ ℂ +
      (fderiv ℝ (fun w : ℂ => r * (√(1 + ‖w‖ ^ 2))⁻¹) 0).smulRight (id (0 : ℂ)) =
      r • ContinuousLinearMap.id ℝ ℂ := by
    ext
    simp
  rw [← e]
  exact h

namespace Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Multiplying the last two of four vectors of `ℝ⁴` by a number multiplies their determinant by
its square. -/
theorem det_rows_smul_smul (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 4)) (c : ℝ) :
    (Matrix.of fun (a b : Fin 4) => (![v₀, v₁, c • v₂, c • v₃] a) b).det =
      c * c * (Matrix.of fun (a b : Fin 4) => (![v₀, v₁, v₂, v₃] a) b).det := by
  rw [det_rows, det_rows]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- **A stereographic chart of a solid torus of a tube in the 3-sphere.**  For a tube `T` of a
link in the 3-sphere and a component `i`, there are a smooth path `R` of rotations of `ℝ⁴`
starting at the identity and a smooth map `F : ℝ × ℂ → ℝ³`, periodic in the first variable,
otherwise injective and with injective derivative at the origin, such that the rotated link
`R 1 ∘ L` misses the pole of the stereographic projection and the inverse stereographic projection
carries `F (t, w)` to the rotated point `R 1 (T i (t, w))` of the solid torus whenever `w = 0` or
`‖w‖ = 1`: the core and the boundary torus of `F` are those of the rotated tube. -/
theorem exists_rotation_stereoProj_chart (T : Tube L) (i : Fin n) :
    ∃ (R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)),
      R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)) ∧
      (ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2) ∧
      (∀ j t, L.rotate (R 1) j t ≠ spherePole) ∧
      ContDiff ℝ ∞ F ∧ (∀ t w, F (t + 2 * Real.pi, w) = F (t, w)) ∧
      (∀ s t w w', F (s, w) = F (t, w') → w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      Function.Injective (fderiv ℝ F (0, 0)) ∧
      (0 < GaussLinking.det3 (coords3 (fderiv ℝ F (0, 0) (1, 0)))
          (coords3 (fderiv ℝ F (0, 0) (0, 1))) (coords3 (fderiv ℝ F (0, 0) (0, Complex.I))) ↔
        0 < frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0)) ∧
      ∀ t w, (w = 0 ∨ ‖w‖ = 1) →
        (stereoInv (F (t, w)) : EuclideanSpace ℝ (Fin 4)) = R 1 (T i (t, w)) := by
  -- a point of the solid torus far from the core and not antipodal to the pole
  obtain ⟨c, hc3, hcN⟩ : ∃ c : ℂ, 3 ≤ ‖c‖ ∧ (T i (0, c) : EuclideanSpace ℝ (Fin 4)) ≠
      -(spherePole : EuclideanSpace ℝ (Fin 4)) := by
    by_cases h : (T i (0, 3) : EuclideanSpace ℝ (Fin 4)) =
        -(spherePole : EuclideanSpace ℝ (Fin 4))
    · refine ⟨4, by norm_num, fun h' => ?_⟩
      have h34 := (T.injective (Subtype.ext (h.trans h'.symm))).2.1
      norm_num at h34
    · exact ⟨3, by norm_num, h⟩
  obtain ⟨R, hR0, hR1, hRs, -, -⟩ := InnerProductGeometry.exists_rotation_path
    (N := (spherePole : EuclideanSpace ℝ (Fin 4))) (p := (T i (0, c) : EuclideanSpace ℝ (Fin 4)))
    (by simp) (by simp) hcN
  have hr : (0 : ℝ) < √2 := by positivity
  -- the rotated solid torus, with the disc of radius `√2` reparametrized by the plane
  set G₀ : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun p => R 1 (T i p) with hG₀def
  have hG₀ : ContDiff ℝ ∞ G₀ := (R 1).contDiff.comp (T.contDiff_coe i)
  set G : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) :=
    fun q => G₀ (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) q.2) with hGdef
  have hG : ContDiff ℝ ∞ G := Kirby.contDiff_comp_univBall hG₀ (√2)
  have hnorm : ∀ q, ‖G q‖ = 1 := fun q => by
    simp only [hGdef, hG₀def, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
  have hmiss : ∀ (t : ℝ) (w : ℂ), ‖w‖ < 3 →
      R 1 (T i (t, w)) ≠ (spherePole : EuclideanSpace ℝ (Fin 4)) := by
    intro t w hw h
    rw [← hR1] at h
    have h' := (T.injective (Subtype.ext ((R 1).injective h))).2.1
    rw [h'] at hw
    linarith
  have h3 : ∀ q, G q 3 ≠ 1 := by
    intro q
    have hq : ‖OpenPartialHomeomorph.univBall (0 : ℂ) (√2) q.2‖ < 3 :=
      (Kirby.norm_univBall_lt hr q.2).trans (by
        have : √2 < √9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have h9 : √9 = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith)
    have hne := hmiss q.1 _ hq
    have hy : (⟨G q, by simp [hnorm q]⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠
        spherePole := fun h => hne (congrArg Subtype.val h)
    exact apply_three_ne_one_of_ne_spherePole hy
  refine ⟨R, fun q => stereoProj (G q), hR0, hRs, ?_, contDiff_stereoProj_comp hG h3, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- the rotated link misses the pole
    intro j t h
    have h' : R 1 (L j t) = (spherePole : EuclideanSpace ℝ (Fin 4)) := by
      rw [← Link.coe_rotate_apply, h]
    rw [← T.core j t, ← hR1] at h'
    have h'' := (T.injective (Subtype.ext ((R 1).injective h'))).2.1
    rw [← h''] at hc3
    norm_num at hc3
  · -- periodicity
    intro t w
    simp only [hGdef, hG₀def, T.periodic]
  · -- injectivity
    intro s t w w' h
    have h0 : stereoProj (G (s, w)) = stereoProj (G (t, w')) := h
    have h1 : G (s, w) = G (t, w') := by
      rw [← stereoInv_stereoProj (hnorm (s, w)) (h3 (s, w)),
        ← stereoInv_stereoProj (hnorm (t, w')) (h3 (t, w')), h0]
    have h2 := T.injective (Subtype.ext ((R 1).injective h1))
    exact ⟨ThinTube.injective_univBall h2.2.1, h2.2.2⟩
  · -- the derivative at the origin
    refine injective_fderiv_stereoProj_comp hG hnorm h3 ?_
    refine Kirby.fderiv_comp_univBall_injective hG₀ hr (0, 0) ?_
    have hcomp : fderiv ℝ G₀ ((0 : ℝ), OpenPartialHomeomorph.univBall (0 : ℂ) (√2) 0) =
        ((R 1 : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :
          EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
          (fderiv ℝ (fun p => (T i p : EuclideanSpace ℝ (Fin 4)))
            ((0 : ℝ), OpenPartialHomeomorph.univBall (0 : ℂ) (√2) 0)) :=
      ((R 1 : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)).hasFDerivAt.comp _
        (((T.contDiff_coe i).differentiable (by simp)) _).hasFDerivAt).fderiv
    rw [hcomp]
    exact (R 1).injective.comp (T.fderiv_coe_injective i _)
  · -- the orientation of the frame
    rw [det3_fderiv_stereoProj_comp hG hnorm h3 (0, 0)]
    have hψ0 : OpenPartialHomeomorph.univBall (0 : ℂ) (√2) 0 = 0 :=
      OpenPartialHomeomorph.univBall_apply_zero _ _
    have hlt : G (0, 0) 3 < 1 := by
      have h1 := norm_sq_eq_sum_four (G (0, 0))
      rw [hnorm, one_pow] at h1
      have h4 : G (0, 0) 3 ≤ 1 := by
        nlinarith [sq_nonneg (G (0, 0) 0), sq_nonneg (G (0, 0) 1), sq_nonneg (G (0, 0) 2),
          sq_nonneg (G (0, 0) 3 - 1)]
      exact lt_of_le_of_ne h4 (h3 (0, 0))
    rw [div_pos_iff_of_pos_right (pow_pos (sub_pos.2 hlt) 3)]
    -- the frame of the rotated and reparametrized solid torus at the origin
    set D₀ := fderiv ℝ (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0) with hD₀
    have hGd : ∀ (a : ℝ) (w : ℂ), fderiv ℝ G (0, 0) (a, w) = R 1 (D₀ (a, (√2 : ℝ) • w)) := by
      intro a w
      have hin : HasFDerivAt
          (fun q : ℝ × ℂ => (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) q.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            (((√2 : ℝ) • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
          (0, 0) :=
        hasFDerivAt_fst.prodMk ((hasFDerivAt_univBall_zero hr).comp (0, 0) hasFDerivAt_snd)
      have hout : HasFDerivAt G₀
          (((R 1 : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :
            EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp D₀)
          ((0 : ℝ), OpenPartialHomeomorph.univBall (0 : ℂ) (√2) (0 : ℂ)) := by
        rw [hψ0]
        exact (R 1 : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)).hasFDerivAt.comp _
          (((T.contDiff_coe i).differentiable (by simp)) _).hasFDerivAt
      have h := (HasFDerivAt.comp (g := G₀)
        (f := fun q : ℝ × ℂ => (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) q.2)) (0, 0)
        hout hin).fderiv
      have h' : fderiv ℝ G (0, 0) =
          (((R 1 : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :
            EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp D₀).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            (((√2 : ℝ) • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) := h
      rw [h']
      rfl
    have hG00 : G (0, 0) = R 1 (T i (0, 0)) := by simp only [hGdef, hG₀def, hψ0]
    have hsm : ∀ w : ℂ, D₀ (0, (√2 : ℝ) • w) = (√2 : ℝ) • D₀ (0, w) := by
      intro w
      rw [← map_smul]
      simp
    have e₁ : fderiv ℝ G (0, 0) (1, 0) = R 1 (D₀ (1, 0)) := by
      rw [hGd, smul_zero]
    have e₂ : fderiv ℝ G (0, 0) (0, 1) = (√2 : ℝ) • R 1 (D₀ (0, 1)) := by
      rw [hGd, hsm, map_smul]
    have e₃ : fderiv ℝ G (0, 0) (0, Complex.I) = (√2 : ℝ) • R 1 (D₀ (0, Complex.I)) := by
      rw [hGd, hsm, map_smul]
    have hfr : frameDet G (0, 0) = 2 * (Matrix.of fun a b : Fin 4 =>
        (R 1 (![(T i (0, 0) : EuclideanSpace ℝ (Fin 4)), D₀ (1, 0), D₀ (0, 1),
          D₀ (0, Complex.I)] a)) b).det := by
      unfold frameDet
      rw [e₁, e₂, e₃, hG00, det_rows_smul_smul, Real.mul_self_sqrt (by norm_num)]
      congr 2
      funext a b
      fin_cases a <;> rfl
    rw [hfr, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2),
      det_rows_map_pos_iff hR0 hRs.continuous]
    rfl
  · -- the core and the boundary torus
    intro t w hw
    have hψ : OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w = w := by
      rcases hw with rfl | hw
      · exact OpenPartialHomeomorph.univBall_apply_zero _ _
      · exact Kirby.univBall_sqrt_two_of_norm_eq_one hw
    have h := stereoInv_stereoProj (hnorm (t, w)) (h3 (t, w))
    have hGt : G (t, w) = R 1 (T i (t, w)) := by simp only [hGdef, hG₀def, hψ]
    exact h.trans hGt

open FundamentalGroup in
/-- **Framing, meridian and linking number in the 3-sphere.**  Let `T` be a tube of a link in the
3-sphere and `i` a component.  There is a sign `ε`, equal to `1` exactly when the frame of the
tube at the point of parameter `0` of the component is positively oriented and to `-1`
otherwise, such that:

* the linking number of the component with the meridian `θ ↦ T i (0, e^{iθ})` of the tube, the
  linking number of the two components of `T.meridianPair i`, is `ε`;
* for every parallel `l` of the tube, a loop with `l s = T i (2πs, 1)`, every meridian `μ`, a
  loop with `μ s = T i (0, e^{2πis})`, and every integer `k`: in the abelianised fundamental
  group of the complement of the component, the class of `l` is the `k`-th power of the class
  of `μ` if and only if the linking number of the component with the parallel `t ↦ T i (t, 1)`
  of the tube, the linking number of the two components of `T.corePair i`, is `ε k`.

The tube is rotated until a point far from the core sits at the pole of the stereographic
projection (`Knot.Tube.exists_rotation_stereoProj_chart`); the projection carries the relation to
the complement of a knot of `ℝ³`, where the classes are detected by the Gauss linking integral
and the meridian links the core once (`Knot.linkingIntegral_core_meridian`). -/
theorem exists_sign_frameDet_sphereLinkingNumber (T : Tube L) (i : Fin n) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (ε = 1 ↔ 0 < frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0)) ∧
      (T.meridianPair i).sphereLinkingNumber 0 1 = ε ∧
      ∀ {b : ↥(Set.range (L i))ᶜ} (l μ : Path b b),
      (∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (2 * Real.pi * s, 1)) →
      (∀ s : I, (μ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T i (0, Complex.exp (2 * Real.pi * s * Complex.I))) →
      ∀ k : ℤ, Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l)) =
          Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ k ↔
        (T.corePair i).sphereLinkingNumber 0 1 = ε * k := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨R, F, hR0, hRs, hpole, hF, hper, hinj, hd, hsign, hFT⟩ :=
    T.exists_rotation_stereoProj_chart i
  -- the core, the parallel and the meridian of the chart
  have hFσ : ∀ t w, (w = 0 ∨ ‖w‖ = 1) →
      F (t, w) = stereoProj (R 1 (T i (t, w) : EuclideanSpace ℝ (Fin 4))) := by
    intro t w hw
    rw [← hFT t w hw, stereoProj_stereoInv]
  have hD := det3_fderiv_ne_zero hd
  set D : ℝ := GaussLinking.det3 (coords3 (fderiv ℝ F (0, 0) (1, 0)))
    (coords3 (fderiv ℝ F (0, 0) (0, 1))) (coords3 (fderiv ℝ F (0, 0) (0, Complex.I))) with hDdef
  have hmer := linkingIntegral_core_meridian (hF.of_le ENat.LEInfty.out) hper hinj hD
  -- the rotated link and the rotated pair of the component and its parallel come from `ℝ³`
  obtain ⟨k₁, hk₁, hk₁σ⟩ := Link.exists_toSphere_eq (L.rotate (R 1)) hpole
  have hk₁F : ∀ t, k₁ i t = F (t, 0) := by
    intro t
    rw [hk₁σ, hFσ t 0 (Or.inl rfl), Link.coe_rotate_apply, T.core]
  have hcp : ∀ j t, (T.corePair i).rotate (R 1) j t ≠ spherePole := by
    intro j t h
    have hj : (((j : ℕ) : ℂ) = 0 ∨ ‖((j : ℕ) : ℂ)‖ = 1) := by
      fin_cases j
      · left; simp
      · right; simp
    have h' : (stereoInv (F (t, ((j : ℕ) : ℂ))) : EuclideanSpace ℝ (Fin 4)) =
        (spherePole : EuclideanSpace ℝ (Fin 4)) := by
      rw [hFT t _ hj, ← h]
      rfl
    exact stereoInv_ne_spherePole _ (Subtype.ext h')
  obtain ⟨k₂, hk₂, hk₂σ⟩ := Link.exists_toSphere_eq ((T.corePair i).rotate (R 1)) hcp
  have hk₂0 : k₂ 0 = fun t => F (t, 0) := by
    funext t
    rw [hk₂σ, hFσ t 0 (Or.inl rfl), Link.coe_rotate_apply, corePair_zero, T.core]
  have hk₂1 : k₂ 1 = fun t => F (t, 1) := by
    funext t
    rw [hk₂σ, hFσ t 1 (Or.inr (by simp)), Link.coe_rotate_apply, corePair_one]
    rfl
  have hsLN : (T.corePair i).sphereLinkingNumber 0 1 =
      round (linkingIntegral (fun t => F (t, 0)) (fun t => F (t, 1)) / (4 * Real.pi)) := by
    have hiso : (T.corePair i).IsotopicB k₂.toSphere := by
      rw [hk₂]
      exact Link.isotopic_rotate_of_path (T.corePair i) hR0 hRs
    rw [Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso,
      Link.linkingNumber_of_ne _ (by decide : (0 : Fin 2) ≠ 1), hk₂0, hk₂1]
  -- the sign
  obtain ⟨ε, hε, hεD, hεpos⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε : ℝ) = Real.sign D ∧
      (ε = 1 ↔ 0 < D) := by
    rcases lt_or_gt_of_ne hD with h | h
    · refine ⟨-1, Or.inr rfl, by rw [Real.sign_of_neg h]; norm_num, ?_⟩
      constructor
      · intro h'
        norm_num at h'
      · intro h'
        linarith
    · exact ⟨1, Or.inl rfl, by rw [Real.sign_of_pos h]; norm_num, by simp [h]⟩
  -- the meridian links the component `ε` times
  have hmp : ∀ j t, (T.meridianPair i).rotate (R 1) j t ≠ spherePole := by
    intro j t h
    have hj : ∃ (t' : ℝ) (w : ℂ), (w = 0 ∨ ‖w‖ = 1) ∧ T.meridianPair i j t = T i (t', w) := by
      fin_cases j
      · exact ⟨t, 0, Or.inl rfl, (T.core i t).symm⟩
      · exact ⟨0, Complex.exp (t * Complex.I), Or.inr (Complex.norm_exp_ofReal_mul_I t), rfl⟩
    obtain ⟨t', w, hw, hjw⟩ := hj
    have h' : (stereoInv (F (t', w)) : EuclideanSpace ℝ (Fin 4)) =
        (spherePole : EuclideanSpace ℝ (Fin 4)) := by
      rw [hFT t' w hw, ← h, Link.coe_rotate_apply, hjw]
    exact stereoInv_ne_spherePole _ (Subtype.ext h')
  obtain ⟨k₃, hk₃, hk₃σ⟩ := Link.exists_toSphere_eq ((T.meridianPair i).rotate (R 1)) hmp
  have hk₃0 : k₃ 0 = fun t => F (t, 0) := by
    funext t
    rw [hk₃σ, hFσ t 0 (Or.inl rfl), Link.coe_rotate_apply, meridianPair_zero, T.core]
  have hk₃1 : k₃ 1 = fun θ : ℝ => F (0, Complex.exp (θ * Complex.I)) := by
    funext θ
    rw [hk₃σ, hFσ 0 _ (Or.inr (Complex.norm_exp_ofReal_mul_I θ)), Link.coe_rotate_apply,
      meridianPair_one]
  have hmLN : (T.meridianPair i).sphereLinkingNumber 0 1 = ε := by
    have hiso : (T.meridianPair i).IsotopicB k₃.toSphere := by
      rw [hk₃]
      exact Link.isotopic_rotate_of_path (T.meridianPair i) hR0 hRs
    rw [Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso,
      Link.linkingNumber_of_ne _ (by decide : (0 : Fin 2) ≠ 1), hk₃0, hk₃1, hmer, ← hεD,
      mul_div_cancel_left₀ _ (by positivity : (4 * Real.pi : ℝ) ≠ 0), round_intCast]
  refine ⟨ε, hε, hεpos.trans hsign, hmLN, ?_⟩
  intro b l μ hl hμ
  -- the rotation, from the complement of the component to the complement of the image of `k₁ i`
  let g : ↥(Set.range (L i))ᶜ ≃ₜ ↥(Set.range (k₁.toSphere i))ᶜ :=
    (L.rotateCompl (R 1) i).trans (Homeomorph.setCongr (by rw [hk₁]))
  have hg : ∀ x : ↥(Set.range (L i))ᶜ,
      (((g x : ↥(Set.range (k₁.toSphere i))ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = R 1 (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    fun x => rfl
  -- the loops of `ℝ³`
  have hmem : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → F (t, w) ∈ (Set.range (k₁ i))ᶜ := by
    rintro t w hw ⟨s, hs⟩
    rw [hk₁F] at hs
    exact hw (hinj _ _ _ _ hs).1.symm
  let b₃ : ↥(Set.range (k₁ i))ᶜ := ⟨F (0, 1), hmem 0 1 one_ne_zero⟩
  let l₃ : Path b₃ b₃ :=
    { toFun := fun s => ⟨F (2 * Real.pi * s, 1), hmem _ 1 one_ne_zero⟩
      continuous_toFun := Continuous.subtype_mk (hF.continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [b₃]
      target' := by
        apply Subtype.ext
        have h := hper 0 1
        simpa [b₃] using h }
  let μ₃ : Path b₃ b₃ :=
    { toFun := fun s => ⟨F (0, Complex.exp (2 * Real.pi * s * Complex.I)),
        hmem _ _ (Complex.exp_ne_zero _)⟩
      continuous_toFun := Continuous.subtype_mk (hF.continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [b₃]
      target' := by
        apply Subtype.ext
        simp [b₃, Complex.exp_two_pi_mul_I] }
  -- the relation passes from the sphere to `ℝ³`
  have key : ∀ m : ℤ, Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l)) =
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ m ↔
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l₃)) =
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ₃)) ^ m := by
    intro m
    have e₁ := abelianization_of_eq_zpow_iff_of_map_bijective (g : C(_, _))
      (map_homeomorph_bijective g b) l μ (l.map g.continuous) (μ.map g.continuous)
      (fun _ => rfl) (fun _ => rfl) m
    have e₂ := abelianization_of_eq_zpow_iff_of_map_bijective (k₁.stereoCompl i)
      (k₁.map_stereoCompl_bijective i b₃) l₃ μ₃ (l.map g.continuous) (μ.map g.continuous)
      (fun s => Subtype.ext (Subtype.ext (by
        rw [Path.map_coe, Function.comp_apply, hg, hl s]
        exact (hFT _ 1 (Or.inr (by simp))).symm)))
      (fun s => Subtype.ext (Subtype.ext (by
        rw [Path.map_coe, Function.comp_apply, hg, hμ s]
        exact (hFT _ _ (Or.inr (by
          rw [show (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _))).symm))) m
    exact e₁.symm.trans e₂
  -- in `ℝ³` the relation is read off from the Gauss linking integrals
  have hk₁fun : k₁ i = fun t => F (t, 0) := funext hk₁F
  have hF1 : ContDiff ℝ 1 F := hF.of_le ENat.LEInfty.out
  have hpar : ContDiff ℝ 1 fun t : ℝ => F (t, 1) :=
    hF1.comp (contDiff_id.prodMk contDiff_const)
  have hmerc : ContDiff ℝ 1 fun θ : ℝ => F (0, Complex.exp (θ * Complex.I)) :=
    hF1.comp (contDiff_const.prodMk
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))
  have fwd : ∀ m : ℤ, Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l)) =
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ m →
      (T.corePair i).sphereLinkingNumber 0 1 = ε * m := by
    intro m hm
    have h := linkingIntegral_eq_zsmul_of_abelianization_eq
      ((k₁.contDiff i).of_le ENat.LEInfty.out) (k₁.periodic i) hpar hmerc
      (fun u t h => hmem t 1 one_ne_zero ⟨u, h⟩)
      (fun u t h => hmem 0 _ (Complex.exp_ne_zero _) ⟨u, h⟩) l₃ μ₃ (fun _ => rfl)
      (fun s => by
        show F (0, Complex.exp (2 * Real.pi * s * Complex.I)) =
          F (0, Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
        push_cast
        rfl) ((key m).1 hm)
    rw [hk₁fun, hmer, ← hεD] at h
    rw [hsLN, h]
    have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
    have e : (m : ℝ) * (4 * Real.pi * (ε : ℝ)) / (4 * Real.pi) = ((ε * m : ℤ) : ℝ) := by
      push_cast
      field_simp
    rw [e, round_intCast]
  intro k
  refine ⟨fwd k, fun h => ?_⟩
  obtain ⟨m, hm⟩ := T.exists_abelianization_eq_meridian_zpow i μ hμ
    (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l)))
  have h' := fwd m hm
  rw [h] at h'
  have hmk : k = m := by
    rcases hε with rfl | rfl
    · simpa using h'
    · simpa using h'
  rw [hmk]
  exact hm

open FundamentalGroup in
/-- **Framing and linking number in the 3-sphere.**  Let `T` be a tube of a link in the 3-sphere
and `i` a component.  There is a sign `ε`, equal to `1` or `-1`, such that for every parallel `l`
of the tube, a loop with `l s = T i (2πs, 1)`, every meridian `μ`, a loop with
`μ s = T i (0, e^{2πis})`, and every integer `k`: in the abelianised fundamental group of the
complement of the component, the class of `l` is the `k`-th power of the class of `μ` if and
only if the linking number of the component with the parallel `t ↦ T i (t, 1)` of the tube, the
linking number of the two components of `T.corePair i`, is `ε k`. -/
theorem exists_sign_abelianization_eq_meridian_zpow_iff (T : Tube L) (i : Fin n) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ {b : ↥(Set.range (L i))ᶜ} (l μ : Path b b),
      (∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (2 * Real.pi * s, 1)) →
      (∀ s : I, (μ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T i (0, Complex.exp (2 * Real.pi * s * Complex.I))) →
      ∀ k : ℤ, Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l)) =
          Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ k ↔
        (T.corePair i).sphereLinkingNumber 0 1 = ε * k := by
  obtain ⟨ε, hε, -, -, h⟩ := T.exists_sign_frameDet_sphereLinkingNumber i
  exact ⟨ε, hε, h⟩

open FundamentalGroup in
/-- **A parallel is null-homologous if and only if it does not link the component.**  For a tube
of a link in the 3-sphere, the class of a parallel of the `i`-th component, a loop `l` with
`l s = T i (2πs, 1)`, is trivial in the abelianised fundamental group of the complement of the
component if and only if the linking number of the component with the parallel of the tube
vanishes. -/
theorem abelianization_parallel_eq_one_iff (T : Tube L) (i : Fin n)
    {b : ↥(Set.range (L i))ᶜ} (l : Path b b)
    (hl : ∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (2 * Real.pi * s, 1)) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l)) = 1 ↔
      (T.corePair i).sphereLinkingNumber 0 1 = 0 := by
  obtain ⟨ε, -, h⟩ := T.exists_sign_abelianization_eq_meridian_zpow_iff i
  have hb : (b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (0, 1) := by
    have h0 := hl 0
    rw [l.source] at h0
    simpa using h0
  have h' := h l (T.framingLoop i hb 0 1) hl (T.framingLoop_zero_one_apply i hb) 0
  rw [zpow_zero, mul_zero] at h'
  exact h'

/-- **The meridian of a positively framed tube links its component once.**  For a tube of a link
in the 3-sphere whose frame at the point of parameter `0` of the `i`-th component is positively
oriented, the linking number of the component with the meridian `θ ↦ T i (0, e^{iθ})` is `1`. -/
theorem sphereLinkingNumber_meridianPair_of_frameDet_pos (T : Tube L) (i : Fin n)
    (h : 0 < frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0)) :
    (T.meridianPair i).sphereLinkingNumber 0 1 = 1 := by
  obtain ⟨ε, -, hε, hm, -⟩ := T.exists_sign_frameDet_sphereLinkingNumber i
  rw [hm]
  exact hε.2 h

/-- **The meridian of a negatively framed tube links its component `-1` times.**  For a tube of
a link in the 3-sphere whose frame at the point of parameter `0` of the `i`-th component is
negatively oriented, the linking number of the component with the meridian `θ ↦ T i (0, e^{iθ})`
is `-1`. -/
theorem sphereLinkingNumber_meridianPair_of_frameDet_neg (T : Tube L) (i : Fin n)
    (h : frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0) < 0) :
    (T.meridianPair i).sphereLinkingNumber 0 1 = -1 := by
  obtain ⟨ε, hε, hε', hm, -⟩ := T.exists_sign_frameDet_sphereLinkingNumber i
  rw [hm]
  rcases hε with rfl | rfl
  · exact absurd (hε'.1 rfl) (not_lt.2 h.le)
  · rfl

/-- The linking number of a component of a link in the 3-sphere with the meridian of a tube is
`1` exactly when the frame of the tube at the point of parameter `0` of the component is
positively oriented. -/
theorem sphereLinkingNumber_meridianPair_eq_one_iff (T : Tube L) (i : Fin n) :
    (T.meridianPair i).sphereLinkingNumber 0 1 = 1 ↔
      0 < frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0) := by
  obtain ⟨ε, -, hε, hm, -⟩ := T.exists_sign_frameDet_sphereLinkingNumber i
  rw [hm]
  exact hε

/-- **Orientation of a tube through linking numbers.**  A tube of a link in the 3-sphere
preserves the standard orientation if and only if each component has linking number `1` with the
meridian `θ ↦ T i (0, e^{iθ})` of the tube around it. -/
theorem preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair (T : Tube L) :
    T.PreservesOrientation (Manifold.sphereOrientation 3) ↔
      ∀ i, (T.meridianPair i).sphereLinkingNumber 0 1 = 1 := by
  constructor
  · intro h i
    exact (T.sphereLinkingNumber_meridianPair_eq_one_iff i).2
      ((preservesOrientation_sphere_iff T).1 h i (0, 0))
  · intro h
    rw [preservesOrientation_sphere_iff_forall_exists]
    exact fun i => ⟨(0, 0), (T.sphereLinkingNumber_meridianPair_eq_one_iff i).1 (h i)⟩

open FundamentalGroup in
/-- **The framing of an oriented tube is the linking number with its parallel.**  Let `T` be a
tube of a link in the 3-sphere whose frame at the point of parameter `0` of the `i`-th component
is positively oriented, for instance a tube that preserves the standard orientation.  For every
parallel `l` of the tube, a loop with `l s = T i (2πs, 1)`, every meridian `μ`, a loop with
`μ s = T i (0, e^{2πis})`, and every integer `k`: the class of `l` in the abelianised
fundamental group of the complement of the component is the `k`-th power of the class of `μ`
if and only if the linking number of the component with the parallel `t ↦ T i (t, 1)` is `k`. -/
theorem abelianization_eq_meridian_zpow_iff_of_frameDet_pos (T : Tube L) (i : Fin n)
    (h : 0 < frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0))
    {b : ↥(Set.range (L i))ᶜ} (l μ : Path b b)
    (hl : ∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (2 * Real.pi * s, 1))
    (hμ : ∀ s : I, (μ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I))) (k : ℤ) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l)) =
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ k ↔
      (T.corePair i).sphereLinkingNumber 0 1 = k := by
  obtain ⟨ε, -, hε, -, hk⟩ := T.exists_sign_frameDet_sphereLinkingNumber i
  have h1 : ε = 1 := hε.2 h
  rw [hk l μ hl hμ k, h1, one_mul]

open FundamentalGroup in
/-- **The framing of a reversed tube is minus the linking number with its parallel.**  Let `T` be
a tube of a link in the 3-sphere whose frame at the point of parameter `0` of the `i`-th
component is negatively oriented.  For every parallel `l` of the tube, a loop with
`l s = T i (2πs, 1)`, every meridian `μ`, a loop with `μ s = T i (0, e^{2πis})`, and every
integer `k`: the class of `l` in the abelianised fundamental group of the complement of the
component is the `k`-th power of the class of `μ` if and only if the linking number of the
component with the parallel `t ↦ T i (t, 1)` is `-k`. -/
theorem abelianization_eq_meridian_zpow_iff_of_frameDet_neg (T : Tube L) (i : Fin n)
    (h : frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0) < 0)
    {b : ↥(Set.range (L i))ᶜ} (l μ : Path b b)
    (hl : ∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (2 * Real.pi * s, 1))
    (hμ : ∀ s : I, (μ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I))) (k : ℤ) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l)) =
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ k ↔
      (T.corePair i).sphereLinkingNumber 0 1 = -k := by
  obtain ⟨ε, hε, hε', -, hk⟩ := T.exists_sign_frameDet_sphereLinkingNumber i
  have h1 : ε = -1 := by
    rcases hε with rfl | rfl
    · exact absurd (hε'.1 rfl) (not_lt.2 h.le)
    · rfl
  rw [hk l μ hl hμ k, h1, neg_one_mul]

open FundamentalGroup in
/-- **The parallel of an oriented tube is the meridian to the power the linking number.**  For a
tube of a link in the 3-sphere whose frame at the point of parameter `0` of the `i`-th component
is positively oriented, the class of a parallel `l`, a loop with `l s = T i (2πs, 1)`, in the
abelianised fundamental group of the complement of the component is the class of a meridian
`μ`, a loop with `μ s = T i (0, e^{2πis})`, raised to the linking number of the component with
the parallel `t ↦ T i (t, 1)`. -/
theorem abelianization_parallel_eq_meridian_zpow_sphereLinkingNumber (T : Tube L) (i : Fin n)
    (h : 0 < frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0))
    {b : ↥(Set.range (L i))ᶜ} (l μ : Path b b)
    (hl : ∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (2 * Real.pi * s, 1))
    (hμ : ∀ s : I, (μ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I))) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l)) =
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^
        (T.corePair i).sphereLinkingNumber 0 1 :=
  (T.abelianization_eq_meridian_zpow_iff_of_frameDet_pos i h l μ hl hμ _).2 rfl

end Tube

end Knot
