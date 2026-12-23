/-
The ball over the disc, as a rounded product.
-/
import Canon.Lemmas.FurtherTheory.PointStateSpace.BallTangle
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Skein.StripGraph

/-!
# The ball without points

The closed unit ball of space is the product of the unit disc and an interval with its edges
rounded, `{(x, t) | t² ≤ 1 - ‖x‖²}`.  A disc in the plane retracts onto a single vertex, the graph
of a surface of genus zero without coloured points.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.Ball.dot c`: a single vertex at the point `c` of the plane.
* `FurtherTheorems.GraphLikeBasis.Ball.present B`: the embedding of the ball.
-/

open scoped Manifold ContDiff
open BordismB WRT Set FurtherTheory.BallTangle

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.Ball

/-- A single vertex in the plane, the disc of radius `1/2` about the point `c`. -/
def dot (c : EuclideanSpace ℝ (Fin 2)) : Skein.StripGraph (EuclideanSpace ℝ (Fin 2)) 1 0 where
  ends e := e.elim0
  disc _ := Metric.closedBall c (1 / 2)
  strip e := e.elim0
  valence_le := by decide
  disc_homeomorph _ := by
    refine ⟨((Homeomorph.subRight c).trans
      (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero)).subtype fun x => ?_⟩
    rw [mem_closedBall_iff_norm, mem_closedBall_zero_iff, Homeomorph.trans_apply,
      Homeomorph.smulOfNeZero_apply, Homeomorph.subRight_apply, norm_smul, Real.norm_two]
    constructor <;> intro h <;> linarith
  disjoint_disc v w h := absurd (Subsingleton.elim v w) h
  contMDiffOn_strip e := e.elim0
  mfderivWithin_strip_injective e := e.elim0
  strip_injective e := e.elim0
  strip_inter_disc e := e.elim0

/-- The surface of the single vertex is its disc. -/
theorem pointSurface_dot (c : EuclideanSpace ℝ (Fin 2)) :
    (dot c).pointSurface = Metric.closedBall c (1 / 2) := by
  ext x
  constructor
  · rintro (hx | hx)
    · simp only [mem_iUnion] at hx
      obtain ⟨v, -, hx⟩ := hx
      exact hx
    · obtain ⟨e, -⟩ := mem_iUnion.1 hx
      exact e.elim0
  · intro hx
    refine Or.inl (mem_iUnion₂.2 ⟨0, ?_, hx⟩)
    rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun h _ => h.1.elim0)]
    exact zero_ne_one

/-- The embedding of the ball in the thickened plane as a ball of radius `r`: the first two
coordinates and the height. -/
def present (B : CGP.UnitBall.Model) (r : ℝ) (w : B.W.carrier) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (!₂[(r • Skein.ofCoords3 (B.ι w)) 0, (r • Skein.ofCoords3 (B.ι w)) 1],
    (r • Skein.ofCoords3 (B.ι w)) 2)

/-- The ball with boundary the sphere. -/
abbrev ball (B : CGP.UnitBall.Model) :
    ExtendedBordismB ExtendedSurface.empty SpherePoints.sphereSurface :=
  ⟨B.W, 0⟩

/-- The square of the distance from the axis and the square of the height. -/
theorem norm_sq_present (B : CGP.UnitBall.Model) (r : ℝ) (w : B.W.carrier) :
    ‖(present B r w).1‖ ^ 2 + (present B r w).2 ^ 2 = r ^ 2 * sqNorm (B.ι w) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [present, sqNorm, Skein.ofCoords3_apply, mul_pow]
  ring

/-- The image lies in the ball. -/
theorem norm_sq_present_le (B : CGP.UnitBall.Model) (r : ℝ) (w : B.W.carrier) :
    ‖(present B r w).1‖ ^ 2 + (present B r w).2 ^ 2 ≤ r ^ 2 := by
  rw [norm_sq_present]
  have h := mem_range_self (f := B.ι) w
  rw [B.isSpaceModel.2.2.1] at h
  exact mul_le_of_le_one_right (sq_nonneg r) h

variable {r : ℝ}

/-- Every point of the ball is an image. -/
theorem exists_present_eq (B : CGP.UnitBall.Model) (hr : 0 < r)
    {q : EuclideanSpace ℝ (Fin 2) × ℝ} (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2) :
    ∃ w, present B r w = q := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs] at hq
  refine ⟨B.σ (r⁻¹ * q.1 0, r⁻¹ * q.1 1, r⁻¹ * q.2), ?_⟩
  rw [present, B.ι_σ (p := (r⁻¹ * q.1 0, r⁻¹ * q.1 1, r⁻¹ * q.2)) (by
    simp only [mul_pow, inv_pow, ← mul_add]
    rw [inv_mul_le_one₀ (by positivity)]
    exact hq)]
  refine Prod.ext ?_ (by simp [Skein.ofCoords3_apply, hr.ne'])
  ext i
  fin_cases i <;> simp [Skein.ofCoords3_apply, hr.ne']

/-- The boundary of the ball lies over the sphere. -/
theorem mem_boundary_iff_present (B : CGP.UnitBall.Model) (hr : 0 < r) (w : B.W.carrier) :
    w ∈ (𝓡∂ (2 + 1)).boundary B.W.carrier ↔
      ‖(present B r w).1‖ ^ 2 + (present B r w).2 ^ 2 = r ^ 2 := by
  rw [norm_sq_present, mul_eq_left₀ (by positivity)]
  exact mem_boundary_iff B w

/-- The points inside the ball are images of points off the boundary. -/
theorem exists_present_eq_of_lt (B : CGP.UnitBall.Model) (hr : 0 < r)
    {q : EuclideanSpace ℝ (Fin 2) × ℝ} (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 < r ^ 2) :
    ∃ w ∉ (𝓡∂ (2 + 1)).boundary B.W.carrier, present B r w = q := by
  obtain ⟨w, rfl⟩ := exists_present_eq B hr hq.le
  exact ⟨w, fun h => hq.ne ((mem_boundary_iff_present B hr w).1 h), rfl⟩

/-- The ball is the product of a disc and an interval with its edges rounded. -/
theorem range_present (B : CGP.UnitBall.Model) (hr : 0 < r) :
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ ∧
      range (present B r) = {q | q.2 ^ 2 ≤ ρ q.1} ∧ (∀ c, IsCompact {x | c ≤ ρ x}) ∧
        ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0 := by
  refine ⟨fun x => r ^ 2 - ‖x‖ ^ 2, (contDiff_const.sub (contDiff_norm_sq ℝ)).contMDiff, ?_,
    fun c => ?_, fun x hx h => ?_⟩
  · ext q
    constructor
    · rintro ⟨w, rfl⟩
      show (present B r w).2 ^ 2 ≤ r ^ 2 - ‖(present B r w).1‖ ^ 2
      linarith [norm_sq_present_le B r w]
    · intro h
      have h' : q.2 ^ 2 ≤ r ^ 2 - ‖q.1‖ ^ 2 := h
      exact exists_present_eq B hr (by linarith)
  · refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      (r ^ 2 + 1 + |c|)).of_isClosed_subset (isClosed_le continuous_const (by fun_prop))
      fun x hx => ?_
    have hx : c ≤ r ^ 2 - ‖x‖ ^ 2 := hx
    rw [mem_closedBall_zero_iff]
    nlinarith [neg_abs_le c, norm_nonneg x, abs_nonneg c, sq_nonneg r]
  · rw [mfderiv_eq_fderiv] at h
    have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => r ^ 2 - ‖y‖ ^ 2) x x = 0 :=
      DFunLike.congr_fun h x
    rw [fderiv_const_sub, fderiv_norm_sq_apply] at h1
    simp at h1
    simp [h1] at hx
    exact hr.ne' hx

/-- The embedding is smooth. -/
theorem contMDiff_present (B : CGP.UnitBall.Model) (r : ℝ) :
    ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (present B r) :=
  Skein.contMDiff_splitEuclidean.comp (((contDiff_const_smul r).contMDiff).comp
    (Skein.ofCoords3.contMDiff.comp B.isSpaceModel.1))

/-- The embedding is injective. -/
theorem injective_present (B : CGP.UnitBall.Model) (hr : 0 < r) :
    Function.Injective (present B r) :=
  Skein.injective_splitEuclidean.comp ((smul_right_injective _ hr.ne').comp
    ((Function.LeftInverse.injective Skein.coords3_ofCoords3).comp B.isSpaceModel.2.1))

/-- The embedding preserves the orientations. -/
theorem preserves_present (B : CGP.UnitBall.Model) (hr : 0 < r) : B.W.orientation.Preserves
    (Skein.thickenedOrientation (Manifold.Orientation.euclidean 2)) (present B r) := fun w => by
  let M : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  have hM := Manifold.Orientation.euclidean_preserves_of_det_pos M (by
    rw [show (M.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = r • LinearMap.id from rfl,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity)
  have hι := B.isSpaceModel.1.mdifferentiableAt (by simp) (x := w)
  have hc := (Skein.ofCoords3.contMDiff (n := 1)).mdifferentiableAt one_ne_zero (x := B.ι w)
  have hd := (M.contDiff (n := 1)).contMDiff.mdifferentiableAt one_ne_zero
    (x := Skein.ofCoords3 (B.ι w))
  have h := (hM _).comp ((RibbonGraphB.preserves_ofCoords3 _).comp (B.isSpaceModel.2.2.2 w) hc hι)
    hd (hc.comp w hι)
  exact (Skein.preserves_splitEuclidean _).comp h
    (Skein.contMDiff_splitEuclidean.mdifferentiableAt (by simp)) (hd.comp w (hc.comp w hι))

end FurtherTheorems.GraphLikeBasis.Ball
