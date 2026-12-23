/-
The outside of the unit ball in polar coordinates over the cube.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Ball
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Inversion
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The outside of the ball in polar coordinates

The height of a point of the cube gives the distance to the centre of the unit ball, and its
position in the square the direction, by the inverse of the stereographic projection.  In a model of
the ball read backwards this embedding is a product near the bottom face, so that every drawing in
the cube with the two ends of the diameter below is a ribbon graph in the outer ball.

## Main definitions

* `FurtherTheory.FRSCorrelator.polarMap`: the coordinates.
* `FurtherTheory.FRSCorrelator.outerPoints c`: the ends of the diameter on the bottom face.
* `FurtherTheory.FRSCorrelator.outerGraph M c Λ`: the graph of a drawing.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Manifold
open DefectTQFT.ArcBall
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSCorrelator

/-- One plus the square of the position in the plane. -/
def polarWeight (p : ℝ × ℝ × ℝ) : ℝ := 1 + (p.1 - 1 / 2) ^ 2 + (4 * p.2.1 - 2) ^ 2

/-- The direction, of length the weight. -/
def polarRay (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * (4 * p.2.1 - 2), 2 * (p.1 - 1 / 2), (p.1 - 1 / 2) ^ 2 + (4 * p.2.1 - 2) ^ 2 - 1)

/-- The point in the direction of the position, at distance the inverse of one minus the height. -/
def polarMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - p.2.2) * polarWeight p)⁻¹ • polarRay p

theorem polarWeight_pos (p : ℝ × ℝ × ℝ) : 0 < polarWeight p := by
  unfold polarWeight
  positivity

theorem radSq_polarRay (p : ℝ × ℝ × ℝ) : radSq (polarRay p) = polarWeight p ^ 2 := by
  simp only [radSq, polarRay, polarWeight]
  ring

theorem radSq_smul (a : ℝ) (v : ℝ × ℝ × ℝ) : radSq (a • v) = a ^ 2 * radSq v := by
  simp only [radSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem radSq_polarMap (p : ℝ × ℝ × ℝ) : radSq (polarMap p) = ((1 - p.2.2) ^ 2)⁻¹ := by
  rw [polarMap, radSq_smul, radSq_polarRay, inv_pow, mul_pow, mul_inv, inv_mul_cancel_right₀
    (pow_ne_zero 2 (polarWeight_pos p).ne')]

theorem one_lt_radSq_polarMap {p : ℝ × ℝ × ℝ} (h : p.2.2 ∈ Ioo (0 : ℝ) 1) :
    1 < radSq (polarMap p) := by
  rw [radSq_polarMap]
  exact (one_lt_inv₀ (pow_pos (by linarith [h.2]) 2)).2 (by nlinarith [h.1, h.2])

theorem invert_polarMap {p : ℝ × ℝ × ℝ} (h : p.2.2 < 1) :
    invert (polarMap p) = ((1 - p.2.2) * (polarWeight p)⁻¹) • polarRay p := by
  have h1 : 1 - p.2.2 ≠ 0 := by linarith
  rw [invert, radSq_polarMap, inv_inv, polarMap, smul_smul]
  congr 1
  field_simp

theorem contDiffAt_polarMap {p : ℝ × ℝ × ℝ} (h : p.2.2 < 1) : ContDiffAt ℝ ∞ polarMap p := by
  have h1 : (1 - p.2.2) * polarWeight p ≠ 0 :=
    mul_ne_zero (by linarith) (polarWeight_pos p).ne'
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (1 - p.2.2) * polarWeight p := by
    unfold polarWeight
    fun_prop
  have h3 : ContDiff ℝ ∞ polarRay := by
    unfold polarRay
    fun_prop
  exact (h2.contDiffAt.inv h1).smul h3.contDiffAt

theorem injOn_polarMap : InjOn polarMap {p | p.2.2 < 1} := by
  intro p hp q hq h
  have hp1 : 0 < 1 - p.2.2 := by linarith [show p.2.2 < 1 from hp]
  have hq1 : 0 < 1 - q.2.2 := by linarith [show q.2.2 < 1 from hq]
  have hz : p.2.2 = q.2.2 := by
    have h2 := congrArg radSq h
    rw [radSq_polarMap, radSq_polarMap, inv_inj, sq_eq_sq₀ hp1.le hq1.le] at h2
    linarith
  have hr : (polarWeight p)⁻¹ • polarRay p = (polarWeight q)⁻¹ • polarRay q := by
    have h3 := congrArg ((1 - p.2.2) • ·) h
    simp only [polarMap, smul_smul, mul_inv] at h3
    rwa [mul_inv_cancel_left₀ hp1.ne', hz, mul_inv_cancel_left₀ hq1.ne'] at h3
  have hpw := polarWeight_pos p
  have hqw := polarWeight_pos q
  have hw : polarWeight p = polarWeight q := by
    have h4 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hr
    have e : ∀ x : ℝ × ℝ × ℝ, (polarRay x).2.2 = polarWeight x - 2 := fun x => by
      simp only [polarRay, polarWeight]
      ring
    simp only [Prod.smul_snd, smul_eq_mul, e] at h4
    field_simp at h4
    linarith
  rw [hw] at hr
  have hr' := smul_right_injective _ (inv_ne_zero hqw.ne') hr
  simp only [polarRay, Prod.mk.injEq] at hr'
  exact Prod.ext (by linarith [hr'.2.1]) (Prod.ext (by linarith [hr'.1]) hz)

/-- The slope of the weight in a direction. -/
def polarSlope (p w : ℝ × ℝ × ℝ) : ℝ :=
  2 * (p.1 - 1 / 2) * w.1 + 8 * (4 * p.2.1 - 2) * w.2.1

theorem fderiv_polarMap {p : ℝ × ℝ × ℝ} (h : p.2.2 < 1) (w : ℝ × ℝ × ℝ) :
    fderiv ℝ polarMap p w =
      ((1 - p.2.2) * polarWeight p)⁻¹ • ((8 * w.2.1, 2 * w.1, polarSlope p w) : ℝ × ℝ × ℝ) -
        (((1 - p.2.2) * polarSlope p w - w.2.2 * polarWeight p) *
          (((1 - p.2.2) * polarWeight p) ^ 2)⁻¹) • polarRay p := by
  rw [← ((contDiffAt_polarMap h).differentiableAt (by simp)).lineDeriv_eq_fderiv]
  have e : ∀ a x y : ℝ, HasDerivAt (fun t : ℝ => (a * (x + t * y)) ^ 2) (2 * (a ^ 2 * x * y)) 0 :=
    fun a x y => by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x).const_mul a).fun_pow 2
      simp at this
      exact this.congr_deriv (by ring)
  have hx := ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add (p.1 - 1 / 2)
  have hy := (((hasDerivAt_id (0 : ℝ)).mul_const w.2.1).const_add (p.2.1 - 1 / 2)).const_mul 4
  have hz := ((hasDerivAt_id (0 : ℝ)).mul_const w.2.2).const_sub (1 - p.2.2)
  have hW : HasDerivAt (fun t : ℝ => polarWeight (p + t • w)) (polarSlope p w) 0 := by
    have h1 := ((e 1 (p.1 - 1 / 2) w.1).const_add 1).fun_add (e 4 (p.2.1 - 1 / 2) w.2.1)
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp only [polarSlope]
      ring
    · simp only [polarWeight, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
  have hR : HasDerivAt (fun t : ℝ => polarRay (p + t • w))
      ((8 * w.2.1, 2 * w.1, polarSlope p w) : ℝ × ℝ × ℝ) 0 := by
    have h1 := (hy.const_mul 2).prodMk ((hx.const_mul 2).prodMk (hW.sub_const 2))
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp
      ring
    · simp only [polarRay, polarWeight, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, id, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
  have h0 : p + (0 : ℝ) • w = p := by simp
  have hB : HasDerivAt (fun t : ℝ => (1 - (p + t • w).2.2) * polarWeight (p + t • w))
      ((1 - p.2.2) * polarSlope p w - w.2.2 * polarWeight p) 0 := by
    have h1 := hz.fun_mul hW
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp only [h0, id]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, id]
      ring
  have hne : (1 - (p + (0 : ℝ) • w).2.2) * polarWeight (p + (0 : ℝ) • w) ≠ 0 := by
    rw [h0]
    exact mul_ne_zero (by linarith) (polarWeight_pos p).ne'
  refine ((hB.fun_inv hne).fun_smul hR).deriv.trans ?_
  simp only [h0]
  rw [neg_div, neg_smul, ← sub_eq_add_neg, div_eq_mul_inv]

theorem det3_fderiv_polarMap {p : ℝ × ℝ × ℝ} (h : p.2.2 < 1) :
    0 < det3 (fderiv ℝ polarMap p (1, 0, 0)) (fderiv ℝ polarMap p (0, 1, 0))
      (fderiv ℝ polarMap p (0, 0, 1)) := by
  rw [fderiv_polarMap h, fderiv_polarMap h, fderiv_polarMap h]
  have h1 : 0 < 1 - p.2.2 := by linarith
  have hW := polarWeight_pos p
  have e : det3 (((1 - p.2.2) * polarWeight p)⁻¹ •
        ((8 * (0 : ℝ), 2 * (1 : ℝ), polarSlope p (1, 0, 0)) : ℝ × ℝ × ℝ) -
        (((1 - p.2.2) * polarSlope p (1, 0, 0) - 0 * polarWeight p) *
          (((1 - p.2.2) * polarWeight p) ^ 2)⁻¹) • polarRay p)
      (((1 - p.2.2) * polarWeight p)⁻¹ •
        ((8 * (1 : ℝ), 2 * (0 : ℝ), polarSlope p (0, 1, 0)) : ℝ × ℝ × ℝ) -
        (((1 - p.2.2) * polarSlope p (0, 1, 0) - 0 * polarWeight p) *
          (((1 - p.2.2) * polarWeight p) ^ 2)⁻¹) • polarRay p)
      (((1 - p.2.2) * polarWeight p)⁻¹ •
        ((8 * (0 : ℝ), 2 * (0 : ℝ), polarSlope p (0, 0, 1)) : ℝ × ℝ × ℝ) -
        (((1 - p.2.2) * polarSlope p (0, 0, 1) - 1 * polarWeight p) *
          (((1 - p.2.2) * polarWeight p) ^ 2)⁻¹) • polarRay p) =
      16 * ((1 - p.2.2) ^ 4 * polarWeight p ^ 2)⁻¹ := by
    simp only [polarSlope, polarRay, det3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    field_simp
    simp only [polarWeight]
    ring
  rw [e]
  positivity

/-! ### The ends on the sphere -/

/-- The direction of a position. -/
def sphereDirection (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (polarWeight (q.1, q.2, 0))⁻¹ •
    !₂[2 * (4 * q.2 - 2), 2 * (q.1 - 1 / 2), polarWeight (q.1, q.2, 0) - 2]

theorem sphereDirection_eq {x y W : ℝ} (h : polarWeight (x, y, 0) = W) :
    sphereDirection (x, y) = W⁻¹ • !₂[2 * (4 * y - 2), 2 * (x - 1 / 2), W - 2] := by
  rw [← h, sphereDirection]

theorem sphereDirection_mem (q : ℝ × ℝ) :
    sphereDirection q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h := polarWeight_pos (q.1, q.2, 0)
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [sphereDirection, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  simp only [polarWeight]
  ring

theorem contDiff_sphereDirection : ContDiff ℝ ∞ sphereDirection := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => polarWeight (q.1, q.2, 0) := by
    unfold polarWeight
    fun_prop
  refine (h.inv fun q => (polarWeight_pos _).ne').smul (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · exact (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * (4 * q.2 - 2))
  · exact (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * (q.1 - 1 / 2))
  · exact (h.sub contDiff_const : ContDiff ℝ ∞ fun q : ℝ × ℝ => polarWeight (q.1, q.2, 0) - 2)

/-- The point of the sphere in the direction of a position. -/
def spherePoint (q : ℝ × ℝ) : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨sphereDirection q, sphereDirection_mem q⟩

theorem mdifferentiable_spherePoint : MDifferentiable 𝓘(ℝ, ℝ × ℝ) (𝓡 2) spherePoint := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (contDiff_sphereDirection.contMDiff.codRestrict_sphere sphereDirection_mem).mdifferentiable
    (by simp)

theorem fderiv_sphereDirection {ε : ℝ} (hε : ε ^ 2 = 1) :
    fderiv ℝ sphereDirection (1 / 2, 1 / 2 + ε / 4) (1, 0) =
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  rw [← (contDiff_sphereDirection.differentiable (by simp) _).lineDeriv_eq_fderiv]
  have h2 : HasDerivAt (fun t : ℝ => 2 + t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add 2
  have h1 : HasDerivAt (fun t : ℝ => (2 + t ^ 2)⁻¹) 0 0 := by
    simpa using h2.fun_inv (by norm_num)
  have h3 := h1.fun_smul (CGP.UnitBall.Model.hasDerivAt_vec3 (hasDerivAt_const (0 : ℝ) (2 * ε))
    ((hasDerivAt_id (0 : ℝ)).const_mul 2) (h2.sub_const 2))
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).deriv.trans ?_
  · have e : ((1 / 2, 1 / 2 + ε / 4) : ℝ × ℝ) + t • ((1, 0) : ℝ × ℝ) =
        (1 / 2 + t, 1 / 2 + ε / 4) := by simp
    rw [e, sphereDirection_eq (W := 2 + t ^ 2) (by simp only [polarWeight]; linear_combination hε)]
    congr 2
    simp only [id, add_sub_cancel_left]
    ring_nf
  · ext i
    fin_cases i <;> simp

variable {C : Type u}

/-- The end of the diameter on the bottom face. -/
def outerEnd (c : Fin 2 → C) (r : Fin 2) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((1 / 2, 1 / 2 + ribbonSign r / 4), (1, 0), c r, false)

/-- The two ends of the diameter on the bottom face. -/
def outerPoints (c : Fin 2 → C) : Boundary C where
  pts := range (outerEnd c)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨r, rfl⟩
    simp only [outerEnd, openSquare, mem_prod, mem_Ioo]
    rcases ribbonSign_cases r with h | h <;> rw [h] <;> norm_num
  framing_ne_zero := by
    rintro _ ⟨r, rfl⟩
    simp [outerEnd]
  position_injective := by
    rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ h
    simp only [outerEnd, Prod.mk.injEq, true_and] at h
    obtain rfl : r = r' := by
      fin_cases r <;> fin_cases r' <;> simp [ribbonSign] at h ⊢ <;> norm_num at h
    rfl

variable (M : CGP.UnitBall.Model)

/-- The points of positive height below the top face. -/
def slab : Set (ℝ × ℝ × ℝ) := {p | p.2.2 ∈ Ioo (0 : ℝ) 1}

theorem isOpen_slab : IsOpen slab := isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)

/-- The embedding of the slab into the outer ball. -/
def outerChart (p : ℝ × ℝ × ℝ) : M.W.reverse.carrier := outerPoint M (polarMap p)

theorem contMDiffOn_outerChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (outerChart M) slab :=
  (contMDiffOn_outerPoint M).comp
    (contMDiffOn_iff_contDiffOn.2 fun _ hp => (contDiffAt_polarMap hp.2).contDiffWithinAt)
    fun _ hp => one_lt_radSq_polarMap hp

theorem injOn_outerChart : InjOn (outerChart M) slab := fun p hp q hq h =>
  injOn_polarMap (show p.2.2 < 1 from hp.2) (show q.2.2 < 1 from hq.2)
    (outerPoint_injOn M (one_lt_radSq_polarMap hp).le (one_lt_radSq_polarMap hq).le h)

theorem preservesAt_outerChart {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      M.W.reverse.orientation (outerChart M) p :=
  Manifold.Orientation.PreservesAt.comp (preservesAt_outerPoint M (one_lt_radSq_polarMap hp))
    (preservesAt_space_of_det3_pos (det3_fderiv_polarMap hp.2))
    (mdifferentiableAt_outerPoint M (one_lt_radSq_polarMap hp))
    ((contDiffAt_polarMap hp.2).differentiableAt (by simp)).mdifferentiableAt

/-- Near the bottom face the embedding is a product with the collar. -/
theorem isProductEnd_outerEnd (c : Fin 2 → C) (r : Fin 2) :
    IsProductEnd M.W.reverse.inCollar slab (outerChart M) false (outerEnd c r) (endMark c r) := by
  have hr : ribbonSign r ^ 2 = 1 := by rcases ribbonSign_cases r with h | h <;> rw [h] <;> norm_num
  have hpt : spherePoint (1 / 2, 1 / 2 + ribbonSign r / 4) = endPoint r := by
    refine Subtype.ext ?_
    refine (sphereDirection_eq (W := 2) (by simp only [polarWeight]; linear_combination hr)).trans ?_
    rw [coe_endPoint]
    ext i
    fin_cases i <;> simp
    ring
  refine ⟨rfl, rfl, spherePoint, id, univ, 1 / 8, isOpen_univ, mem_univ _, by norm_num,
    continuousOn_id, fun u hu => ⟨hu.1, hu.2.trans (by norm_num)⟩, ?_, hpt, ?_, ?_⟩
  · simpa [level] using tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))
  · have key := CGP.UnitBall.Model.spaceVector_mfderiv
      (mdifferentiable_spherePoint (1 / 2, 1 / 2 + ribbonSign r / 4)) (1, 0)
    refine CGP.spaceVector_injective (endPoint r) (Eq.trans ?_ (CGP.spaceVector_sphereTangent _ _
      (CGP.inner_single_one (endPoint_one r))).symm)
    rw [← fderiv_sphereDirection hr]
    rw [hpt] at key
    exact key
  · rintro q - u hu
    have hp : ((q.1, q.2, u) : ℝ × ℝ × ℝ) ∈ slab := ⟨hu.1, hu.2.trans (by norm_num)⟩
    refine ⟨hp, ?_⟩
    have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu.1.le
    have hι := M.ι_outCollar (Manifold.halfLineMk u) (by rw [hcoord]; exact hu.2) (spherePoint q)
    refine Eq.trans (congrArg M.σ ?_) (M.σ_ι (M.W.outCollar (Manifold.halfLineMk u, spherePoint q)))
    rw [hι, hcoord]
    refine (invert_polarMap hp.2).trans ?_
    have e : polarWeight (q.1, q.2, u) = polarWeight (q.1, q.2, 0) := rfl
    simp only [polarRay, spherePoint, sphereDirection, e, PiLp.smul_apply, smul_eq_mul,
      Prod.smul_mk, Prod.mk.injEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨by ring, by ring, ?_⟩
    simp only [polarWeight]
    ring

/-! ### Drawings as graphs -/

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph in the outer ball of a drawing with the ends of the diameter below. -/
def outerGraph (c : Fin 2 → C) (Λ : Diagram (outerPoints c) Boundary.empty) :
    CobordismGraph (S := arcSphere c) (S' := (DecoratedSurface.empty : DecoratedSurface C))
      M.W.reverse where
  bottom := outerPoints c
  top := Boundary.empty
  diagram := Λ
  nhd := slab
  chart _ := outerChart M
  isOpen_nhd := isOpen_slab
  support_subset_nhd _ hp := hp.2.2
  contMDiffOn_chart _ := contMDiffOn_outerChart M
  injOn_chart _ := injOn_outerChart M
  preservesAt_chart _ _ hp := preservesAt_outerChart M hp
  bottom_end := by
    rintro _ ⟨r, rfl⟩
    exact ⟨endMark c r, mem_range_self r, ⟨(0, 0, 1 / 2), by norm_num [slab]⟩,
      isProductEnd_outerEnd M c r⟩
  marks_bottom := by
    rintro _ ⟨r, rfl⟩
    exact ⟨outerEnd c r, mem_range_self r, ⟨(0, 0, 1 / 2), by norm_num [slab]⟩,
      isProductEnd_outerEnd M c r⟩
  top_end a ha := (notMem_empty a ha).elim
  marks_top p := isEmptyElim p.pt

end FurtherTheory.FRSCorrelator

end
