/-
The chart of space spanned by two curves that cross one above the other.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Picture

/-!
# The chart of space spanned by two crossing curves

Let `F` and `G` be two curves of space whose vertical projections cross, `F` above `G`, and span a
chart of the plane.  There is a chart of space that carries the lines parallel to the first axis
upwards into vertical lines and the two arcs of the picture of a crossing to `F` and to `G`.

## Main definitions and results

* `FurtherProofs.SingularCube.spanChart`: the chart.
* `FurtherProofs.SingularCube.isOrientedBall_spanChart`: it is an oriented coordinate ball.
* `FurtherProofs.SingularCube.spanChart_upper`, `FurtherProofs.SingularCube.spanChart_lower`:
  it carries the arcs to the curves.
-/

open Set Diagram
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- The chart spanned by the curves `F` above and `G` below. -/
def spanChart (F G : ℝ → EuclideanSpace ℝ (Fin 3)) (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  F ((q 1 + q 2) / 2) + G ((q 2 - q 1) / 2) - (1 / 2 : ℝ) • (F 0 + G 0) +
    (a * (q 0 - pictureHeight ((q 1 + q 2) / 2) + pictureHeight ((q 2 - q 1) / 2))) •
      EuclideanSpace.single 2 1

variable {F G : ℝ → EuclideanSpace ℝ (Fin 3)} {a : ℝ}

/-- The chart carries the lines parallel to the first axis into vertical lines. -/
theorem spanChart_add (q : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    spanChart F G a (q + h • EuclideanSpace.single 0 1) =
      spanChart F G a q + (a * h) • EuclideanSpace.single 2 1 := by
  simp only [spanChart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp
  module

/-- The chart carries the upper arc to `F`. -/
theorem spanChart_upper (h : F 0 - G 0 = (2 * a * pictureHeight 0) • EuclideanSpace.single 2 1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q 1 = q 2) :
    spanChart F G a q =
      F (q 2) + (a * (q 0 - pictureHeight (q 2))) • EuclideanSpace.single 2 1 := by
  have e1 : (q 1 + q 2) / 2 = q 2 := by rw [hq]; ring
  have e2 : (q 2 - q 1) / 2 = 0 := by rw [hq]; ring
  rw [spanChart, e1, e2, show F 0 = G 0 + (F 0 - G 0) by abel, h]
  module

/-- The chart carries the lower arc to `G`. -/
theorem spanChart_lower (h : F 0 - G 0 = (2 * a * pictureHeight 0) • EuclideanSpace.single 2 1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q 1 = -q 2) :
    spanChart F G a q =
      G (q 2) + (a * (q 0 + pictureHeight (q 2))) • EuclideanSpace.single 2 1 := by
  have e1 : (q 1 + q 2) / 2 = 0 := by rw [hq]; ring
  have e2 : (q 2 - q 1) / 2 = q 2 := by rw [hq]; ring
  rw [spanChart, e1, e2, show F 0 = G 0 + (F 0 - G 0) by abel, h]
  module

/-- The chart is smooth. -/
theorem contDiff_spanChart (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (spanChart F G a) := by
  have hk : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    fun i => contDiff_euclidean.1 contDiff_id i
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => (q 1 + q 2) / 2 :=
    ((hk 1).add (hk 2)).div_const 2
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => (q 2 - q 1) / 2 :=
    ((hk 2).sub (hk 1)).div_const 2
  exact (((hF.comp h1).add (hG.comp h2)).sub contDiff_const).add ((contDiff_const.mul (((hk 0).sub
    (contDiff_pictureHeight.comp h1)).add (contDiff_pictureHeight.comp h2))).smul contDiff_const)

/-- The differential of the chart. -/
theorem fderiv_spanChart (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (spanChart F G a) q v =
      ((v 1 + v 2) / 2) • deriv F ((q 1 + q 2) / 2) +
        ((v 2 - v 1) / 2) • deriv G ((q 2 - q 1) / 2) +
        (a * (v 0 - (v 1 + v 2) / 2 * deriv pictureHeight ((q 1 + q 2) / 2) +
          (v 2 - v 1) / 2 * deriv pictureHeight ((q 2 - q 1) / 2))) •
          EuclideanSpace.single 2 1 := by
  have hl : HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h0 := ((contDiff_spanChart (a := a) hF hG).differentiable (by simp)
    (q + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hl
  rw [zero_smul, add_zero] at h0
  refine h0.unique ?_
  have h1 : HasDerivAt (fun r : ℝ => ((q + r • v) 1 + (q + r • v) 2) / 2) ((v 1 + v 2) / 2) 0 := by
    have e : (fun r : ℝ => ((q + r • v) 1 + (q + r • v) 2) / 2) =
        fun r => (q 1 + q 2) / 2 + r * ((v 1 + v 2) / 2) := by
      funext r
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((v 1 + v 2) / 2)).const_add ((q 1 + q 2) / 2)
  have h2 : HasDerivAt (fun r : ℝ => ((q + r • v) 2 - (q + r • v) 1) / 2) ((v 2 - v 1) / 2) 0 := by
    have e : (fun r : ℝ => ((q + r • v) 2 - (q + r • v) 1) / 2) =
        fun r => (q 2 - q 1) / 2 + r * ((v 2 - v 1) / 2) := by
      funext r
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((v 2 - v 1) / 2)).const_add ((q 2 - q 1) / 2)
  have h3 : HasDerivAt (fun r : ℝ => (q + r • v) 0) (v 0) 0 := by
    have e : (fun r : ℝ => (q + r • v) 0) = fun r => q 0 + r * v 0 := by
      funext r
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (q 0)
  have e1 : ((q + (0 : ℝ) • v) 1 + (q + (0 : ℝ) • v) 2) / 2 = (q 1 + q 2) / 2 := by simp
  have e2 : ((q + (0 : ℝ) • v) 2 - (q + (0 : ℝ) • v) 1) / 2 = (q 2 - q 1) / 2 := by simp
  have d1 : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X}, ContDiff ℝ ∞ f →
      HasDerivAt (fun r : ℝ => f (((q + r • v) 1 + (q + r • v) 2) / 2))
        (((v 1 + v 2) / 2) • deriv f ((q 1 + q 2) / 2)) 0 := fun {X} _ _ {f} hf => by
    have := (hf.differentiable (by simp) _).hasDerivAt.scomp (0 : ℝ) h1
    rwa [e1] at this
  have d2 : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X}, ContDiff ℝ ∞ f →
      HasDerivAt (fun r : ℝ => f (((q + r • v) 2 - (q + r • v) 1) / 2))
        (((v 2 - v 1) / 2) • deriv f ((q 2 - q 1) / 2)) 0 := fun {X} _ _ {f} hf => by
    have := (hf.differentiable (by simp) _).hasDerivAt.scomp (0 : ℝ) h2
    rwa [e2] at this
  exact (((d1 hF).add (d2 hG)).sub_const _).add ((((h3.sub (d1 contDiff_pictureHeight)).add
    (d2 contDiff_pictureHeight)).const_mul a).smul_const _)

/-- The vertical projection of the chart. -/
theorem vertProj_spanChart (q : EuclideanSpace ℝ (Fin 3)) : vertProj (spanChart F G a q) =
    vertProj (F ((q 1 + q 2) / 2)) + vertProj (G ((q 2 - q 1) / 2)) -
      (1 / 2 : ℝ) • (vertProj (F 0) + vertProj (G 0)) := by
  have h0 : vertProjL (EuclideanSpace.single 2 1) = 0 := by
    ext k
    fin_cases k <;> simp [vertProjL_apply, vertProj]
  simp only [← vertProjL_apply, spanChart, map_add, map_sub, map_smul, h0, smul_zero, add_zero]

/-- The chart is one-to-one if the projections of the curves span a chart of the plane. -/
theorem injective_spanChart (ha : a ≠ 0) (hinj : ∀ u w u' w', vertProj (F u) + vertProj (G w) =
      vertProj (F u') + vertProj (G w') → u = u' ∧ w = w') :
    Function.Injective (spanChart F G a) := by
  intro p q h
  have h1 := congrArg vertProj h
  rw [vertProj_spanChart, vertProj_spanChart, sub_left_inj] at h1
  obtain ⟨h2, h3⟩ := hinj _ _ _ _ h1
  have h4 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp only [spanChart, h2, h3, PiLp.add_apply, PiLp.smul_apply, add_right_inj, smul_eq_mul] at h4
  have h5 : p 0 = q 0 := by simpa [ha] using h4
  ext k
  fin_cases k
  · exact h5
  · change p 1 = q 1
    linarith
  · change p 2 = q 2
    linarith

/-- **The chart is an oriented coordinate ball.** -/
theorem isOrientedBall_spanChart (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (ha : 0 < a)
    (hdet : ∀ u w, 0 < planeDet (vertProj (deriv F u)) (vertProj (deriv G w)))
    (hinj : ∀ u w u' w', vertProj (F u) + vertProj (G w) =
      vertProj (F u') + vertProj (G w') → u = u' ∧ w = w') :
    Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) (spanChart F G a) := by
  refine ⟨(contDiff_spanChart hF hG).contMDiff, fun q => ?_,
    (injective_spanChart ha.ne' hinj).injOn⟩
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, fderiv_spanChart hF hG]
  have h := mul_pos ha (hdet ((q 1 + q 2) / 2) ((q 2 - q 1) / 2))
  simp [planeDet, vertProj] at h ⊢
  nlinarith

end FurtherProofs.SingularCube
