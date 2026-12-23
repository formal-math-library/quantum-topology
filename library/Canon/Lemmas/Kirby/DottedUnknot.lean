/-
The unknot with framing `0` and no dot presents the 4-sphere.
-/
import Canon.Lemmas.Kirby.DottedCircleChart
import Canon.Lemmas.Kirby.DottedEmpty
import Canon.Lemmas.Kirby.UnknotTrace

/-!
# The unknot with framing `0` presents the 4-sphere

The 4-ball with a 2-handle attached along the great circle `{w = 0}` of the 3-sphere with
framing `0` is `S² × D²`; its boundary is `S² × S¹`, and closing it up with a copy of `S¹ × D³`,
a 3-handle and a 4-handle, gives the 4-sphere.

In the coordinates `(z, w)` of `ℝ⁴ = ℂ²` the standard tube of the great circle is
`(a, b) ↦ (a, b) / √(1 + |b|²)`, `|a| = 1`, `|b| ≤ 1`.  The same formula for `|a| ≤ 1` maps the
handle `D² × D²` bijectively onto the part `|w|² ≤ 1/2` of the closed unit ball
(`Kirby.DottedUnknot.handleFun`).  So the trace maps into the 4-sphere, the double of the 4-ball:
the ball onto one hemisphere of a pair `Kirby.IsHemispherePair` and the handle onto the part
`|w|² ≤ 1/2` of the other (`Kirby.DottedUnknot.traceMap`), both by local diffeomorphisms.  The
rest of the other hemisphere is the image of
the hollow ball `|w| ≥ √(1/2)`, a copy of `S¹ × D³`, and the two pieces meet in their boundaries.
A boost of the sphere followed by the stretching of the plane of `w` and the opposite boost is a
flow that carries this rest into its interior.

## Main results

* `Kirby.DottedUnknot.handleFun_injective`, `Kirby.DottedUnknot.exists_handleFun_eq`: the handle
  coordinates are a bijection of the handle onto the part `|w|² ≤ 1/2` of the ball.
* `Kirby.DottedUnknot.traceMap_injective`, `Kirby.DottedUnknot.continuous_traceMap`: the trace is
  embedded in the 4-sphere.
* `Kirby.isDottedPresentation_sphere_of_greatCircle`,
  `Kirby.isDottedPresentation_sphere_of_greatCircle_of_orientation`: the great circle with
  framing `0` and no dot presents the 4-sphere, with each of its orientations.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Kirby.DottedUnknot

open DottedCircle (norm_sq_eq norm_secondCoord_sq mem_hollowBall_iff mem_hollowSphere_iff
  contDiff_coord)

/-- The point `(a, b) / √(1 + |b|²)` of `ℝ⁴ = ℂ²`: the standard tube of the great circle,
extended to the whole handle `D² × D²`. -/
def handleFun (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  (√(1 + ‖q.2‖ ^ 2))⁻¹ • !₂[q.1.re, q.1.im, q.2.re, q.2.im]

/-- The normalising factor `√(1 + |b|²)` is positive. -/
theorem sqrt_one_add_pos (b : ℂ) : 0 < √(1 + ‖b‖ ^ 2) := Real.sqrt_pos.2 (by positivity)

/-- The square of the normalising factor. -/
theorem sq_sqrt_one_add (b : ℂ) : √(1 + ‖b‖ ^ 2) ^ 2 = 1 + ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)

/-- On the attaching region the handle coordinates are the standard tube of the great
circle. -/
theorem handleFun_eq_tubeFun (a : Circle) (b : ℂ) :
    handleFun ((a : ℂ), b) = Knot.SphereTube.tubeFun 0 (Complex.arg (a : ℂ), b) := by
  have ha : ‖(a : ℂ)‖ = 1 := a.norm_coe
  have h0 : (a : ℂ) ≠ 0 := fun h => by simp [h] at ha
  have htw : Knot.SphereTube.twist 0 (Complex.arg (a : ℂ), b) = b := by
    simp [Knot.SphereTube.twist]
  unfold handleFun Knot.SphereTube.tubeFun
  rw [htw, Complex.cos_arg h0, Complex.sin_arg, ha]
  simp [Knot.SphereTube.rho]

/-- The coordinates of a point in handle coordinates. -/
theorem handleFun_apply (q : ℂ × ℂ) :
    handleFun q 0 = (√(1 + ‖q.2‖ ^ 2))⁻¹ * q.1.re ∧
      handleFun q 1 = (√(1 + ‖q.2‖ ^ 2))⁻¹ * q.1.im ∧
      handleFun q 2 = (√(1 + ‖q.2‖ ^ 2))⁻¹ * q.2.re ∧
      handleFun q 3 = (√(1 + ‖q.2‖ ^ 2))⁻¹ * q.2.im := by
  simp [handleFun]

/-- The square of the modulus of a complex number in terms of its real and imaginary parts. -/
theorem re_sq_add_im_sq (b : ℂ) : b.re ^ 2 + b.im ^ 2 = ‖b‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The second complex coordinate of a point in handle coordinates has the square modulus
`|b|² / (1 + |b|²)`. -/
theorem norm_secondCoord_handleFun_sq (q : ℂ × ℂ) :
    ‖secondCoord (handleFun q)‖ ^ 2 = ‖q.2‖ ^ 2 / (1 + ‖q.2‖ ^ 2) := by
  obtain ⟨-, -, h2, h3⟩ := handleFun_apply q
  have h : ((√(1 + ‖q.2‖ ^ 2))⁻¹ * q.2.re) ^ 2 + ((√(1 + ‖q.2‖ ^ 2))⁻¹ * q.2.im) ^ 2 =
      (√(1 + ‖q.2‖ ^ 2) ^ 2)⁻¹ * (q.2.re ^ 2 + q.2.im ^ 2) := by ring
  rw [norm_secondCoord_sq, h2, h3, h, sq_sqrt_one_add, re_sq_add_im_sq, div_eq_inv_mul]

/-- The square of the norm of a point in handle coordinates is
`(|a|² + |b|²) / (1 + |b|²)`. -/
theorem norm_handleFun_sq (q : ℂ × ℂ) :
    ‖handleFun q‖ ^ 2 = (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) / (1 + ‖q.2‖ ^ 2) := by
  obtain ⟨h0, h1, -, -⟩ := handleFun_apply q
  have h : ((√(1 + ‖q.2‖ ^ 2))⁻¹ * q.1.re) ^ 2 + ((√(1 + ‖q.2‖ ^ 2))⁻¹ * q.1.im) ^ 2 =
      (√(1 + ‖q.2‖ ^ 2) ^ 2)⁻¹ * (q.1.re ^ 2 + q.1.im ^ 2) := by ring
  rw [norm_sq_eq, norm_secondCoord_handleFun_sq, h0, h1, h, sq_sqrt_one_add, re_sq_add_im_sq]
  ring

/-- Handle coordinates of a point of the handle `D² × D²` lie in the closed unit ball. -/
theorem norm_handleFun_le {q : ℂ × ℂ} (ha : ‖q.1‖ ≤ 1) : ‖handleFun q‖ ≤ 1 := by
  have h : ‖handleFun q‖ ^ 2 ≤ 1 := by
    rw [norm_handleFun_sq, div_le_one (by positivity)]
    nlinarith [norm_nonneg q.1]
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h

/-- A point in handle coordinates has norm `1` exactly on the attaching region `|a| = 1`. -/
theorem norm_handleFun_eq_one_iff (q : ℂ × ℂ) : ‖handleFun q‖ = 1 ↔ ‖q.1‖ = 1 := by
  have hp : (0 : ℝ) < 1 + ‖q.2‖ ^ 2 := by positivity
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg (handleFun q)) two_ne_zero, norm_handleFun_sq,
    div_eq_one_iff_eq hp.ne', ← pow_eq_one_iff_of_nonneg (norm_nonneg q.1) two_ne_zero]
  constructor <;> intro h <;> linarith

/-- The second complex coordinate of a point in handle coordinates has square modulus at most
`1/2` exactly when `|b| ≤ 1`. -/
theorem norm_secondCoord_handleFun_sq_le_iff (q : ℂ × ℂ) :
    ‖secondCoord (handleFun q)‖ ^ 2 ≤ 1 / 2 ↔ ‖q.2‖ ≤ 1 := by
  have hp : (0 : ℝ) < 1 + ‖q.2‖ ^ 2 := by positivity
  rw [norm_secondCoord_handleFun_sq, div_le_iff₀ hp, ← sq_le_one_iff₀ (norm_nonneg q.2)]
  constructor <;> intro h <;> linarith

/-- The second complex coordinate of a point in handle coordinates has square modulus `1/2`
exactly when `|b| = 1`. -/
theorem norm_secondCoord_handleFun_sq_eq_iff (q : ℂ × ℂ) :
    ‖secondCoord (handleFun q)‖ ^ 2 = 1 / 2 ↔ ‖q.2‖ = 1 := by
  have hp : (0 : ℝ) < 1 + ‖q.2‖ ^ 2 := by positivity
  rw [norm_secondCoord_handleFun_sq, div_eq_iff hp.ne',
    ← pow_eq_one_iff_of_nonneg (norm_nonneg q.2) two_ne_zero]
  constructor <;> intro h <;> linarith

/-- Handle coordinates are injective. -/
theorem handleFun_injective : Function.Injective handleFun := by
  intro q q' h
  have hn : ‖q.2‖ ^ 2 = ‖q'.2‖ ^ 2 := by
    have h1 := norm_secondCoord_handleFun_sq q
    rw [h, norm_secondCoord_handleFun_sq] at h1
    have hp : (0 : ℝ) < 1 + ‖q.2‖ ^ 2 := by positivity
    have hp' : (0 : ℝ) < 1 + ‖q'.2‖ ^ 2 := by positivity
    rw [div_eq_div_iff hp'.ne' hp.ne'] at h1
    linarith
  have hs : √(1 + ‖q.2‖ ^ 2) = √(1 + ‖q'.2‖ ^ 2) := by rw [hn]
  have hpos := sqrt_one_add_pos q'.2
  have hc : ∀ i : Fin 4, handleFun q i = handleFun q' i := fun i => by rw [h]
  obtain ⟨h0, h1, h2, h3⟩ := handleFun_apply q
  obtain ⟨h0', h1', h2', h3'⟩ := handleFun_apply q'
  have e0 := hc 0
  have e1 := hc 1
  have e2 := hc 2
  have e3 := hc 3
  rw [h0, h0', hs] at e0
  rw [h1, h1', hs] at e1
  rw [h2, h2', hs] at e2
  rw [h3, h3', hs] at e3
  have hinv : (√(1 + ‖q'.2‖ ^ 2))⁻¹ ≠ 0 := inv_ne_zero hpos.ne'
  exact Prod.ext (Complex.ext (mul_left_cancel₀ hinv e0) (mul_left_cancel₀ hinv e1))
    (Complex.ext (mul_left_cancel₀ hinv e2) (mul_left_cancel₀ hinv e3))

/-- Every point of the closed unit ball whose second complex coordinate has square modulus at
most `1/2` has handle coordinates `(a, b)` with `|a| ≤ 1` and `|b| ≤ 1`. -/
theorem exists_handleFun_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1)
    (hw : ‖secondCoord p‖ ^ 2 ≤ 1 / 2) :
    ∃ q : ℂ × ℂ, ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 ∧ handleFun q = p := by
  have hw' := hw
  rw [norm_secondCoord_sq] at hw'
  have hr : 0 < 1 - (p 2 ^ 2 + p 3 ^ 2) := by linarith
  set r : ℝ := √(1 - (p 2 ^ 2 + p 3 ^ 2)) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.2 hr
  have hr2 : r ^ 2 = 1 - (p 2 ^ 2 + p 3 ^ 2) := Real.sq_sqrt hr.le
  have hn := norm_sq_eq p
  rw [norm_secondCoord_sq] at hn
  have hn1 : ‖p‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg p)).2 hp
  have hb2 : ‖(⟨r⁻¹ * p 2, r⁻¹ * p 3⟩ : ℂ)‖ ^ 2 = (r ^ 2)⁻¹ * (p 2 ^ 2 + p 3 ^ 2) := by
    rw [← re_sq_add_im_sq]
    ring
  have hs : √(1 + ‖(⟨r⁻¹ * p 2, r⁻¹ * p 3⟩ : ℂ)‖ ^ 2) = r⁻¹ := by
    rw [hb2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (inv_pos.2 hr0).le, hr2]
    field_simp
    rw [hr2]
    ring
  refine ⟨(⟨r⁻¹ * p 0, r⁻¹ * p 1⟩, ⟨r⁻¹ * p 2, r⁻¹ * p 3⟩), ?_, ?_, ?_⟩
  · have h1 : ‖(⟨r⁻¹ * p 0, r⁻¹ * p 1⟩ : ℂ)‖ ^ 2 = (r ^ 2)⁻¹ * (p 0 ^ 2 + p 1 ^ 2) := by
      rw [← re_sq_add_im_sq]
      ring
    rw [← sq_le_one_iff₀ (norm_nonneg _), h1, hr2, inv_mul_le_iff₀ hr]
    linarith
  · rw [← sq_le_one_iff₀ (norm_nonneg _), hb2, hr2, inv_mul_le_iff₀ hr]
    linarith
  · ext i
    obtain ⟨h0, h1, h2, h3⟩ := handleFun_apply (⟨r⁻¹ * p 0, r⁻¹ * p 1⟩, ⟨r⁻¹ * p 2, r⁻¹ * p 3⟩)
    fin_cases i
    · rw [Fin.zero_eta, h0, hs, inv_inv, mul_inv_cancel_left₀ hr0.ne']
    · change handleFun _ 1 = p 1
      rw [h1, hs, inv_inv, mul_inv_cancel_left₀ hr0.ne']
    · change handleFun _ 2 = p 2
      rw [h2, hs, inv_inv, mul_inv_cancel_left₀ hr0.ne']
    · change handleFun _ 3 = p 3
      rw [h3, hs, inv_inv, mul_inv_cancel_left₀ hr0.ne']

/-- Handle coordinates are continuous. -/
theorem continuous_handleFun : Continuous handleFun := by
  unfold handleFun
  refine Continuous.smul
    (Continuous.inv₀ (by fun_prop) fun q : ℂ × ℂ => (sqrt_one_add_pos q.2).ne') ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp continuous_fst
  · exact Complex.continuous_im.comp continuous_fst
  · exact Complex.continuous_re.comp continuous_snd
  · exact Complex.continuous_im.comp continuous_snd

/-- The attaching map of the handle along the standard tube of the great circle. -/
def att (j : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  attachingMap (Knot.SphereTube.tube 0) j p

/-- The attaching map in handle coordinates. -/
theorem coe_att (j : Fin 1) (a : Circle) (b : closedBall (0 : ℂ) 1) :
    ((att j (a, b) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      handleFun ((a : ℂ), (b : ℂ)) :=
  (handleFun_eq_tubeFun a b).symm

/-- The attaching map is injective. -/
theorem att_injective (i j : Fin 1) (p q : Circle × closedBall (0 : ℂ) 1)
    (h : att i p = att j q) : i = j ∧ p = q :=
  Trace.tube_arg_injective (Knot.SphereTube.tube 0) i j p q h

/-- The exterior of the attaching map: the points of the 3-sphere with `x₂² + x₃² ≥ 1/2`. -/
theorem mem_exterior_att_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ Trace.exterior att ↔ 1 / 2 ≤ ‖secondCoord x‖ ^ 2 := by
  have h : Trace.exterior att = (Knot.SphereTube.tube 0).exterior :=
    Trace.exterior_tube_arg (Knot.SphereTube.tube 0)
  rw [h, Manifold3.UnknotSurgery.mem_exterior_tube_iff, norm_secondCoord_sq]

/-- The point of the closed unit ball with the handle coordinates `(a, b)`. -/
def handlePoint (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨handleFun ((q.1 : ℂ), (q.2 : ℂ)),
    mem_closedBall_zero_iff.2 (norm_handleFun_le (mem_closedBall_zero_iff.1 q.1.2))⟩

/-- The point with given handle coordinates depends continuously on them. -/
theorem continuous_handlePoint : Continuous handlePoint :=
  Continuous.subtype_mk (continuous_handleFun.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) _

/-- Distinct points of the handle have distinct handle coordinates. -/
theorem handlePoint_injective : Function.Injective handlePoint := fun q q' h => by
  have h1 := handleFun_injective (congrArg Subtype.val h)
  exact Prod.ext (Subtype.ext (Prod.mk.inj h1).1) (Subtype.ext (Prod.mk.inj h1).2)

variable {i₁ i₂ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
  (h : IsHemispherePair i₁ i₂)

/-- The map of the disjoint union of the ball and the handle into the 4-sphere: the ball goes
onto the first hemisphere, and the handle into the second one by its handle coordinates. -/
def preMap (i₁ i₂ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
      Fin 1 × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
  Sum.elim (i₁ ∘ Subtype.val)
    (fun q : Fin 1 × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 => i₂ (handlePoint q.2).1) x

include h in
/-- The map of the disjoint union is continuous. -/
theorem continuous_preMap : Continuous (preMap i₁ i₂) :=
  Continuous.sumElim (h.fst.contMDiff.continuous.comp continuous_subtype_val)
    (h.snd.contMDiff.continuous.comp
      (continuous_subtype_val.comp (continuous_handlePoint.comp continuous_snd)))

include h in
/-- Points glued in the trace have the same image in the 4-sphere. -/
theorem preMap_eq_of_rel {x y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
    Fin 1 × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1} (hxy : traceRel att x y) :
    preMap i₁ i₂ x = preMap i₁ i₂ y := by
  obtain ⟨i, a, b, rfl, rfl⟩ := hxy
  change i₁ (att i (a, b) : EuclideanSpace ℝ (Fin 4)) = i₂ (handleFun ((a : ℂ), (b : ℂ)))
  rw [coe_att]
  exact h.eqOn (mem_sphere_zero_iff_norm.2 ((norm_handleFun_eq_one_iff _).2 a.norm_coe))

/-- The map of the trace of the great circle with framing `0` into the 4-sphere: the ball goes
onto the first hemisphere, and the handle into the second one by its handle coordinates. -/
def traceMap (x : Trace att) : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
  Quot.lift (preMap i₁ i₂) (fun _ _ hxy => preMap_eq_of_rel h hxy) x

/-- The image of a point of the ball. -/
theorem traceMap_ball (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    traceMap h (Trace.ball att p) = i₁ p := rfl

/-- The image of a point of the handle. -/
theorem traceMap_handle (i : Fin 1) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    traceMap h (Trace.handle att i q) = i₂ (handlePoint q) := rfl

/-- The map of the trace is continuous. -/
theorem continuous_traceMap : Continuous (traceMap h) :=
  (Trace.isQuotientMap_mk att).continuous_iff.2 (continuous_preMap h)

/-- The map of the trace is injective. -/
theorem traceMap_injective : Function.Injective (traceMap h) := by
  intro x y he
  have hle : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖(p : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 := fun p => mem_closedBall_zero_iff.1 p.2
  rcases Trace.exists_ball_or_handle att x with ⟨p, rfl⟩ | ⟨i, q, rfl⟩ <;>
    rcases Trace.exists_ball_or_handle att y with ⟨p', rfl⟩ | ⟨j, q', rfl⟩
  · rw [traceMap_ball, traceMap_ball] at he
    rw [Subtype.ext (h.fst_injective he)]
  · rw [traceMap_ball, traceMap_handle, h.eq_iff (hle _) (hle _)] at he
    obtain ⟨hp, hn⟩ := he
    obtain rfl := Subtype.ext hp
    have ha : ‖((q'.1 : ℂ))‖ = 1 := (norm_handleFun_eq_one_iff _).1 hn
    exact (Trace.ball_eq_handle_iff_exists att).2
      ⟨ha, (coe_att j ⟨q'.1, mem_sphere_zero_iff_norm.2 ha⟩ q'.2).symm⟩
  · rw [traceMap_ball, traceMap_handle] at he
    obtain ⟨hp, hn⟩ := (h.eq_iff (hle _) (hle _)).1 he.symm
    obtain rfl := Subtype.ext hp
    have ha : ‖((q.1 : ℂ))‖ = 1 := (norm_handleFun_eq_one_iff _).1 hn
    exact ((Trace.ball_eq_handle_iff_exists att).2
      ⟨ha, (coe_att i ⟨q.1, mem_sphere_zero_iff_norm.2 ha⟩ q.2).symm⟩).symm
  · rw [traceMap_handle, traceMap_handle] at he
    rw [handlePoint_injective (Subtype.ext (h.snd_injective he)), Subsingleton.elim i j]

/-- A point of the ball lies in the boundary of the trace exactly when it lies on the unit
sphere, outside the open tube. -/
theorem ball_mem_boundary_iff (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Trace.ball att p ∈ Trace.surgeredSphere att ↔
      ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 ∧
        1 / 2 ≤ ‖secondCoord (p : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
  constructor
  · intro h
    have hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
      by_contra hne
      exact Trace.ball_notMem_boundary_of_norm_lt att
        (lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2) hne) h
    exact ⟨hp, (mem_exterior_att_iff ⟨p, mem_sphere_zero_iff_norm.2 hp⟩).1
      ((Trace.ball_mem_boundary_iff att att_injective ⟨p, mem_sphere_zero_iff_norm.2 hp⟩).1 h)⟩
  · rintro ⟨hp, hw⟩
    exact (Trace.ball_mem_boundary_iff att att_injective ⟨p, mem_sphere_zero_iff_norm.2 hp⟩).2
      ((mem_exterior_att_iff ⟨p, mem_sphere_zero_iff_norm.2 hp⟩).2 hw)

/-- A real number is at least `√(1/2)` exactly when its square is at least `1/2`, if it is not
negative. -/
theorem sqrt_half_le_iff {r : ℝ} (hr : 0 ≤ r) : √(1 / 2) ≤ r ↔ 1 / 2 ≤ r ^ 2 :=
  Real.sqrt_le_left hr

/-- If the image of a point of the trace lies in the second hemisphere over a point of the
hollow ball `|w| ≥ √(1/2)`, then the point of the trace lies in its boundary and the point of
the hollow ball in its boundary. -/
theorem mem_boundary_of_traceMap_eq {x : Trace att}
    {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowBall {0} √(1 / 2))
    (he : traceMap h x = i₂ p) :
    x ∈ Trace.surgeredSphere att ∧
      (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowSphere {0} √(1 / 2) := by
  have hw : 1 / 2 ≤ ‖secondCoord (p : EuclideanSpace ℝ (Fin 4))‖ ^ 2 :=
    (sqrt_half_le_iff (norm_nonneg _)).1 ((mem_hollowBall_iff _).1 hp).2
  rcases Trace.exists_ball_or_handle att x with ⟨p₀, rfl⟩ | ⟨i, q, rfl⟩
  · rw [traceMap_ball,
      h.eq_iff (mem_closedBall_zero_iff.1 p₀.2) (mem_closedBall_zero_iff.1 p.2)] at he
    obtain ⟨hp₀, hn⟩ := he
    obtain rfl := Subtype.ext hp₀
    exact ⟨(ball_mem_boundary_iff p₀).2 ⟨hn, hw⟩, (mem_hollowSphere_iff _).2 ⟨hp, Or.inl hn⟩⟩
  · rw [traceMap_handle] at he
    have h1 := Subtype.ext (h.snd_injective he)
    subst h1
    have h2 : ‖secondCoord (handleFun ((q.1 : ℂ), (q.2 : ℂ)))‖ ^ 2 = 1 / 2 :=
      le_antisymm ((norm_secondCoord_handleFun_sq_le_iff _).2 (mem_closedBall_zero_iff.1 q.2.2))
        hw
    refine ⟨(Trace.handle_mem_boundary_iff att att_injective).2
      ((norm_secondCoord_handleFun_sq_eq_iff _).1 h2), (mem_hollowSphere_iff _).2 ⟨hp, Or.inr ?_⟩⟩
    change ‖secondCoord (handleFun ((q.1 : ℂ), (q.2 : ℂ)))‖ = √(1 / 2)
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]

/-- The image of a point of the boundary of the trace lies in the second hemisphere over a
point of the hollow ball `|w| ≥ √(1/2)`. -/
theorem exists_traceMap_eq_of_mem_boundary {x : Trace att} (hx : x ∈ Trace.surgeredSphere att) :
    ∃ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowBall {0} √(1 / 2) ∧ traceMap h x = i₂ p := by
  rcases Trace.exists_ball_or_handle att x with ⟨p₀, rfl⟩ | ⟨i, q, rfl⟩
  · obtain ⟨hn, hw⟩ := (ball_mem_boundary_iff p₀).1 hx
    exact ⟨p₀, (mem_hollowBall_iff _).2 ⟨hn.le, (sqrt_half_le_iff (norm_nonneg _)).2 hw⟩,
      h.eqOn (mem_sphere_zero_iff_norm.2 hn)⟩
  · have hb : ‖((q.2 : ℂ))‖ = 1 := (Trace.handle_mem_boundary_iff att att_injective).1 hx
    refine ⟨handlePoint q, (mem_hollowBall_iff _).2 ⟨mem_closedBall_zero_iff.1 (handlePoint q).2,
      (sqrt_half_le_iff (norm_nonneg _)).2 ?_⟩, rfl⟩
    exact ((norm_secondCoord_handleFun_sq_eq_iff ((q.1 : ℂ), (q.2 : ℂ))).2 hb).ge

/-- Every point of the second hemisphere over a point of the closed ball with `|w|² ≤ 1/2` is
the image of a point of the handle. -/
theorem exists_traceMap_eq_of_le {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hw : ‖secondCoord (p : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ≤ 1 / 2) :
    ∃ x : Trace att, traceMap h x = i₂ p := by
  obtain ⟨q, ha, hb, hq⟩ := exists_handleFun_eq (mem_closedBall_zero_iff.1 p.2) hw
  refine ⟨Trace.handle att 0 (⟨q.1, mem_closedBall_zero_iff.2 ha⟩,
    ⟨q.2, mem_closedBall_zero_iff.2 hb⟩), ?_⟩
  rw [traceMap_handle]
  exact congrArg i₂ hq

/-- Every point of the second hemisphere over a point of the boundary of the hollow ball
`|w| ≥ √(1/2)` is the image of a point of the trace. -/
theorem exists_traceMap_eq_of_mem_hollowSphere
    {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowSphere {0} √(1 / 2)) :
    ∃ x : Trace att, traceMap h x = i₂ p := by
  rcases ((mem_hollowSphere_iff _).1 hp).2 with hn | hw
  · exact ⟨Trace.ball att p, h.eqOn (mem_sphere_zero_iff_norm.2 hn)⟩
  · refine exists_traceMap_eq_of_le h ?_
    rw [hw, Real.sq_sqrt (by norm_num)]

/-- Handle coordinates are smooth. -/
theorem contDiff_handleFun : ContDiff ℝ ∞ handleFun := by
  unfold handleFun
  refine ContDiff.smul (ContDiff.inv ?_ fun q : ℂ × ℂ => (sqrt_one_add_pos q.2).ne') ?_
  · refine ContDiff.sqrt ?_ fun q : ℂ × ℂ => ?_
    · exact contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)
    · positivity
  · rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Complex.reCLM.contDiff.comp contDiff_fst
    · exact Complex.imCLM.contDiff.comp contDiff_fst
    · exact Complex.reCLM.contDiff.comp contDiff_snd
    · exact Complex.imCLM.contDiff.comp contDiff_snd

/-- The second complex coordinate of a point in handle coordinates has modulus less than
`1`. -/
theorem handleFun_sq_add_sq_lt (q : ℂ × ℂ) : handleFun q 2 ^ 2 + handleFun q 3 ^ 2 < 1 := by
  rw [← norm_secondCoord_sq, norm_secondCoord_handleFun_sq, div_lt_one (by positivity)]
  linarith

/-- The inverse of the handle coordinates: the point `p = (z, w)` of `ℝ⁴ = ℂ²` with `|w| < 1`
goes to `(z, w) / √(1 - |w|²)`. -/
def handleInv (p : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  ((√(1 - (p 2 ^ 2 + p 3 ^ 2)))⁻¹ • Complex.equivRealProdCLM.symm (p 0, p 1),
    (√(1 - (p 2 ^ 2 + p 3 ^ 2)))⁻¹ • Complex.equivRealProdCLM.symm (p 2, p 3))

/-- The inverse undoes the handle coordinates. -/
theorem handleInv_handleFun (q : ℂ × ℂ) : handleInv (handleFun q) = q := by
  obtain ⟨h0, h1, h2, h3⟩ := handleFun_apply q
  have hs := sqrt_one_add_pos q.2
  have hr : 1 - (handleFun q 2 ^ 2 + handleFun q 3 ^ 2) = ((√(1 + ‖q.2‖ ^ 2))⁻¹) ^ 2 := by
    rw [← norm_secondCoord_sq, norm_secondCoord_handleFun_sq, inv_pow, sq_sqrt_one_add]
    have hp : (0 : ℝ) < 1 + ‖q.2‖ ^ 2 := by positivity
    field_simp
    ring
  have hsqrt : √(1 - (handleFun q 2 ^ 2 + handleFun q 3 ^ 2)) = (√(1 + ‖q.2‖ ^ 2))⁻¹ := by
    rw [hr, Real.sqrt_sq (inv_pos.2 hs).le]
  unfold handleInv
  rw [hsqrt, inv_inv, h0, h1, h2, h3]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [Complex.equivRealProdCLM_symm_apply, mul_inv_cancel_left₀ hs.ne']

/-- The inverse of the handle coordinates is smooth at the points with `|w| < 1`. -/
theorem contDiffAt_handleInv {p : EuclideanSpace ℝ (Fin 4)} (hp : p 2 ^ 2 + p 3 ^ 2 < 1) :
    ContDiffAt ℝ ∞ handleInv p := by
  have hpos : 0 < 1 - (p 2 ^ 2 + p 3 ^ 2) := by linarith
  have h1 : ContDiffAt ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 4) => 1 - (p 2 ^ 2 + p 3 ^ 2)) p :=
    (contDiff_const.sub (((contDiff_coord 2).pow 2).add ((contDiff_coord 3).pow 2))).contDiffAt
  have hs : ContDiffAt ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 4) => (√(1 - (p 2 ^ 2 + p 3 ^ 2)))⁻¹) p :=
    (h1.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne'
  have hc : ∀ i j : Fin 4, ContDiffAt ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 4) => Complex.equivRealProdCLM.symm (p i, p j)) p :=
    fun i j => ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.comp
      ((contDiff_coord i).prodMk (contDiff_coord j))).contDiffAt
  exact (hs.smul (hc 0 1)).prodMk (hs.smul (hc 2 3))

/-- The differential of the handle coordinates is bijective: they have a smooth left inverse
and the dimensions agree. -/
theorem bijective_mfderiv_handleFun (q : ℂ × ℂ) :
    Function.Bijective
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (handleFun : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) q) := by
  refine Manifold.bijective_mfderiv_of_leftInverse (g := handleInv)
    (contDiff_handleFun.contMDiff.mdifferentiableAt (by simp))
    ((contDiffAt_handleInv (handleFun_sq_add_sq_lt q)).contMDiffAt.mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall handleInv_handleFun) ?_
  rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]

/-- The inequalities that cut the rest of the second hemisphere out of the sphere, after a boost
against the axis, are strict after a positive time of the stretching of the plane of `w`: here
`E > 1` is the factor of the stretching, `r` the norm before normalising, `s` the component along
the axis and `q` the square of the component in the plane. -/
theorem stretch_strict {s q E r : ℝ} (h1 : 0 ≤ 25 * s + 7) (h2 : 8 * (1 + s) ^ 2 ≤ 9 * q)
    (h3 : s ^ 2 + q ≤ 1) (hE : 1 < E) (hr0 : 0 < r) (hr : r ^ 2 = 1 + (E ^ 2 - 1) * q) :
    0 < 25 * (s / r) + 7 ∧ 8 * (1 + s / r) ^ 2 < 9 * (E ^ 2 * q / r ^ 2) := by
  have hs : (18 : ℝ) / 25 ≤ 1 + s := by linarith
  have hq : 0 < q := by nlinarith
  have hs17 : 17 * s ≤ 1 := by nlinarith
  have hE2 : 0 < E ^ 2 - 1 := by nlinarith
  have hr1 : 1 < r := by nlinarith [mul_pos hE2 hq]
  refine ⟨?_, ?_⟩
  · rw [← mul_div_assoc, div_add' _ _ _ hr0.ne']
    exact div_pos (by nlinarith) hr0
  · rw [show 1 + s / r = (r + s) / r by field_simp, div_pow, ← mul_div_assoc, ← mul_div_assoc]
    refine div_lt_div_of_pos_right ?_ (pow_pos hr0 2)
    have key : 16 * s * (r - 1) < (E ^ 2 - 1) * q := by
      nlinarith [mul_pos hE2 hq, mul_nonneg (sub_nonneg.2 hr1.le) (sub_nonneg.2 hr1.le)]
    nlinarith

/-- The component along `u` and the square of the component in the plane of `u₂` and `u₃`. -/
def axisPlane (u u₂ u₃ : EuclideanSpace ℝ (Fin 5))
    (y : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) : ℝ × ℝ :=
  (inner ℝ u (y : EuclideanSpace ℝ (Fin 5)),
    Manifold.planeSq u₂ u₃ (y : EuclideanSpace ℝ (Fin 5)))

include h in
/-- In the coordinates of the sphere the rest of the second hemisphere is cut out by two
inequalities. -/
theorem image_snd_hollowBall {u : EuclideanSpace ℝ (Fin 5)}
    {L : EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 5)} (hu : ‖u‖ = 1)
    (hL : ∀ x, inner ℝ u (L x) = 0)
    (hi : ∀ x, (i₁ x : EuclideanSpace ℝ (Fin 5)) =
        (‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • L x + (‖x‖ ^ 2 - 1) • u) ∧
      (i₂ x : EuclideanSpace ℝ (Fin 5)) =
        (‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • L x + (1 - ‖x‖ ^ 2) • u)) :
    i₂ '' hollowBall {0} √(1 / 2) = {y |
      0 ≤ (axisPlane u (L (EuclideanSpace.single 2 1)) (L (EuclideanSpace.single 3 1)) y).1 ∧
      (1 + (axisPlane u (L (EuclideanSpace.single 2 1)) (L (EuclideanSpace.single 3 1)) y).1) ^ 2 ≤
        2 * (axisPlane u (L (EuclideanSpace.single 2 1)) (L (EuclideanSpace.single 3 1)) y).2} := by
  set P := axisPlane u (L (EuclideanSpace.single 2 1)) (L (EuclideanSpace.single 3 1))
  have hiff : ∀ x, 0 ≤ (P (i₂ x)).1 ∧ (1 + (P (i₂ x)).1) ^ 2 ≤ 2 * (P (i₂ x)).2 ↔
      x ∈ hollowBall {0} √(1 / 2) := fun x => by
    obtain ⟨e, ej⟩ := IsHemispherePair.inner_snd hu hL (hi x).2
    have hd : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
    have hP : P (i₂ x) = ((1 - ‖x‖ ^ 2) / (‖x‖ ^ 2 + 1),
        4 * ‖secondCoord x‖ ^ 2 / (‖x‖ ^ 2 + 1) ^ 2) := by
      simp only [P, axisPlane, Manifold.planeSq, e, ej, norm_secondCoord_sq]
      congr 1
      rw [div_pow, div_pow, ← add_div]
      ring
    rw [hP, mem_hollowBall_iff, sqrt_half_le_iff (norm_nonneg _), le_div_iff₀ hd, zero_mul,
      sub_nonneg, sq_le_one_iff₀ (norm_nonneg x)]
    refine and_congr_right fun _ => ?_
    rw [show 1 + (1 - ‖x‖ ^ 2) / (‖x‖ ^ 2 + 1) = 2 / (‖x‖ ^ 2 + 1) by field_simp; ring,
      div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (pow_pos hd 2)]
    constructor <;> intro h' <;> linarith
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hiff x).2 hx
  · obtain ⟨x, -, rfl⟩ := (h.image_snd_closedBall hu hL hi).symm.subset
      (show y ∈ {z : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 |
        0 ≤ inner ℝ u (z : EuclideanSpace ℝ (Fin 5))} from hy.1)
    exact mem_image_of_mem i₂ ((hiff x).1 hy)

/-- A boost moves the two inequalities to the ones on which the stretching is strictly
inwards. -/
theorem boosted_iff {u u₂ u₃ : EuclideanSpace ℝ (Fin 5)} (hu : ‖u‖ = 1)
    (hu₂ : inner ℝ u₂ u = 0) (hu₃ : inner ℝ u₃ u = 0)
    (hab : (25 / 24 : ℝ) ^ 2 - (-7 / 24) ^ 2 = 1) (hb : (0 : ℝ) < 25 / 24)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    (0 ≤ (axisPlane u u₂ u₃ y).1 ↔
      0 ≤ 25 * (axisPlane u u₂ u₃ (Manifold.sphereBoost hu hab hb y)).1 + 7) ∧
    (0 < (axisPlane u u₂ u₃ y).1 ↔
      0 < 25 * (axisPlane u u₂ u₃ (Manifold.sphereBoost hu hab hb y)).1 + 7) ∧
    ((1 + (axisPlane u u₂ u₃ y).1) ^ 2 ≤ 2 * (axisPlane u u₂ u₃ y).2 ↔
      8 * (1 + (axisPlane u u₂ u₃ (Manifold.sphereBoost hu hab hb y)).1) ^ 2 ≤
        9 * (axisPlane u u₂ u₃ (Manifold.sphereBoost hu hab hb y)).2) ∧
    ((1 + (axisPlane u u₂ u₃ y).1) ^ 2 < 2 * (axisPlane u u₂ u₃ y).2 ↔
      8 * (1 + (axisPlane u u₂ u₃ (Manifold.sphereBoost hu hab hb y)).1) ^ 2 <
        9 * (axisPlane u u₂ u₃ (Manifold.sphereBoost hu hab hb y)).2) := by
  have hD := Manifold.boost_denom_pos hu hab hb y
  simp only [axisPlane, Manifold.planeSq, Manifold.inner_sphereBoost,
    Manifold.inner_sphereBoost_of_orthogonal hu hab hb hu₂,
    Manifold.inner_sphereBoost_of_orthogonal hu hab hb hu₃]
  set s := inner ℝ u (y : EuclideanSpace ℝ (Fin 5))
  set p := inner ℝ u₂ (y : EuclideanSpace ℝ (Fin 5))
  set p' := inner ℝ u₃ (y : EuclideanSpace ℝ (Fin 5))
  set D := 25 / 24 + -7 / 24 * s with hDdef
  have a1 : 25 * ((-7 / 24 + 25 / 24 * s) / D) + 7 = 24 * s / D := by
    rw [← mul_div_assoc, div_add' _ _ _ hD.ne', hDdef]
    congr 1
    ring
  have a2 : 9 * ((p / D) ^ 2 + (p' / D) ^ 2) - 8 * (1 + (-7 / 24 + 25 / 24 * s) / D) ^ 2 =
      9 / 2 * (2 * (p ^ 2 + p' ^ 2) - (1 + s) ^ 2) / D ^ 2 := by
    rw [one_add_div hD.ne', div_pow, div_pow, div_pow, ← add_div, ← mul_div_assoc, ← mul_div_assoc,
      ← sub_div, hDdef]
    congr 1
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a1, le_div_iff₀ hD]; constructor <;> intro <;> linarith
  · rw [a1, lt_div_iff₀ hD]; constructor <;> intro <;> linarith
  · rw [← sub_nonneg, ← @sub_nonneg _ _ _ _ (9 * ((p / D) ^ 2 + (p' / D) ^ 2)), a2,
      le_div_iff₀ (pow_pos hD 2)]
    constructor <;> intro <;> linarith
  · rw [← sub_pos, ← @sub_pos _ _ _ _ (9 * ((p / D) ^ 2 + (p' / D) ^ 2)), a2,
      lt_div_iff₀ (pow_pos hD 2)]
    constructor <;> intro <;> linarith

include h in
/-- The rest of the second hemisphere is a smooth copy of the hollow ball: a boost moves the
equator away from the centre, and there the stretching of the plane of `w` is strictly inwards. -/
theorem isSmoothCopy_snd_hollowBall :
    IsSmoothCopy (𝓡 4) (i₂ '' hollowBall {0} √(1 / 2)) (hollowBall {0} √(1 / 2)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨u, L, hu, hL, hi⟩ := h.axis
  have himage := image_snd_hollowBall h hu hL hi
  set u₂ := L (EuclideanSpace.single 2 1)
  set u₃ := L (EuclideanSpace.single 3 1)
  have hn₂ : ‖u₂‖ = 1 := by simp [u₂]
  have hn₃ : ‖u₃‖ = 1 := by simp [u₃]
  have h₂₃ : inner ℝ u₂ u₃ = 0 := by
    simp [u₂, u₃, L.inner_map_map, EuclideanSpace.inner_single_left]
  have hu₂ : inner ℝ u₂ u = 0 := by rw [real_inner_comm]; exact hL _
  have hu₃ : inner ℝ u₃ u = 0 := by rw [real_inner_comm]; exact hL _
  have hab : (25 / 24 : ℝ) ^ 2 - (7 / 24) ^ 2 = 1 := by norm_num
  have hab' : (25 / 24 : ℝ) ^ 2 - (-7 / 24) ^ 2 = 1 := by norm_num
  have hb : (0 : ℝ) < 25 / 24 := by norm_num
  have hBB' : ∀ y, Manifold.sphereBoost hu hab hb (Manifold.sphereBoost hu hab' hb y) = y ∧
      Manifold.sphereBoost hu hab' hb (Manifold.sphereBoost hu hab hb y) = y := fun y =>
    ⟨Manifold.sphereBoost_sphereBoost_of_neg hu hab hb hab' (by norm_num) y,
      Manifold.sphereBoost_sphereBoost_of_neg hu hab' hb hab (by norm_num) y⟩
  refine IsSmoothCopy.of_image
    (θ := fun t y => Manifold.sphereBoost hu hab hb
      (Manifold.sphereStretch hn₂ hn₃ h₂₃ t (Manifold.sphereBoost hu hab' hb y)))
    (fun p _ => h.snd.contMDiff.contMDiffAt)
    (fun p _ => (h.snd p).bijective_mfderiv (by simp)) h.snd_injective.injOn
    ((Manifold.contMDiff_sphereBoost_apply hu hab hb).comp
      ((Manifold.contMDiff_sphereStretch hn₂ hn₃ h₂₃).comp
        (contMDiff_fst.prodMk
          ((Manifold.contMDiff_sphereBoost_apply hu hab' hb).comp contMDiff_snd))))
    (fun y => by rw [Manifold.sphereStretch_zero, (hBB' y).1])
    (fun s t y => by rw [Manifold.sphereStretch_add, (hBB' _).2]) fun t ht => ?_
  rw [himage]
  have hPc : Continuous (axisPlane u u₂ u₃) := by
    unfold axisPlane Manifold.planeSq
    fun_prop
  set U : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    {y | 0 < (axisPlane u u₂ u₃ y).1} ∩
      {y | (1 + (axisPlane u u₂ u₃ y).1) ^ 2 < 2 * (axisPlane u u₂ u₃ y).2}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const hPc.fst).inter (isOpen_lt ((continuous_const.add hPc.fst).pow 2) (continuous_const.mul hPc.snd))
  intro y hy
  refine interior_maximal (t := U) (fun z hz => show _ ∧ _ from ⟨le_of_lt hz.1, le_of_lt hz.2⟩)
    hUo ?_
  show 0 < (axisPlane u u₂ u₃ _).1 ∧ (1 + (axisPlane u u₂ u₃ _).1) ^ 2 < _
  obtain ⟨c1, -, c2, -⟩ := boosted_iff hu hu₂ hu₃ hab' hb y
  obtain ⟨-, c3, -, c4⟩ := boosted_iff hu hu₂ hu₃ hab' hb (Manifold.sphereBoost hu hab hb
    (Manifold.sphereStretch hn₂ hn₃ h₂₃ t (Manifold.sphereBoost hu hab' hb y)))
  rw [mem_ofPred_eq, c1, c2] at hy
  rw [c3, c4, (hBB' _).2]
  set z := Manifold.sphereBoost hu hab' hb y
  obtain ⟨e1, -, -⟩ := Manifold.inner_sphereStretch hn₂ hn₃ h₂₃ t z
  have hrpos := Manifold.stretch_radicand_pos hn₂ hn₃ h₂₃ t z
  have hres := stretch_strict hy.1 hy.2
    (Manifold.sq_inner_add_planeSq_le_one hn₂ hn₃ h₂₃ hu hu₂ hu₃ z) (Real.one_lt_exp_iff.2 ht)
    (Real.sqrt_pos.2 hrpos) (Real.sq_sqrt hrpos.le)
  simp only [axisPlane] at hres ⊢
  rw [e1 u (hL _) (hL _), Manifold.planeSq_sphereStretch]
  rwa [Real.sq_sqrt hrpos.le] at hres

include h in
/-- The maps of the presentation of the 4-sphere by the great circle with framing `0`: the
trace is mapped onto the first hemisphere and the part `|w|² ≤ 1/2` of the second one, and
the hollow ball `|w| ≥ √(1/2)`, a copy of `S¹ × D³`, onto the rest of the second hemisphere. -/
theorem exists_maps {o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)}
    (hpres : ∀ p, (Manifold.Orientation.euclidean 4).PreservesAt o i₁ p) :
    ∃ (φ : Trace.hollow att ∅ 1 → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (ψ : hollowBall {0} √(1 / 2) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (g : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (η : Fin 1 → ℂ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
      Topology.IsClosedEmbedding φ ∧ Topology.IsClosedEmbedding ψ ∧
      range φ ∪ range ψ = univ ∧
      range φ ∩ range ψ = φ '' {x | (x : Trace att) ∈ Trace.hollowBoundary att ∅ 1} ∧
      range φ ∩ range ψ =
        ψ '' {p | (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowSphere {0} √(1 / 2)} ∧
      (∀ (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (x : Trace.hollow att ∅ 1),
        (x : Trace att) = Trace.ball att p → g p = φ x) ∧
      (∀ p ∈ hollowBall ∅ 1, ContMDiffAt (𝓡 4) (𝓡 4) ∞ g p) ∧
      (∀ p ∈ hollowBall ∅ 1, (Manifold.Orientation.euclidean 4).PreservesAt o g p) ∧
      (∀ (j : Fin 1) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1)
        (x : Trace.hollow att ∅ 1),
        (x : Trace att) = Trace.handle att j q → η j ((q.1 : ℂ), (q.2 : ℂ)) = φ x) ∧
      (∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (η j) q) ∧
      (∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        Function.Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (η j) q)) ∧
      IsSmoothCopy (𝓡 4) (range ψ) (hollowBall {0} √(1 / 2)) := by
  have hhollow : Trace.hollow att ∅ 1 = univ := by
    refine eq_univ_of_forall fun x p _ => ?_
    rw [DottedSphere.hollowBall_empty]
    exact p.2
  have hmem : ∀ x : Trace att, x ∈ Trace.hollow att ∅ 1 := fun x => hhollow ▸ mem_univ x
  have hbdry : Trace.hollowBoundary att ∅ 1 = Trace.surgeredSphere att := by
    unfold Trace.hollowBoundary
    rw [hhollow, univ_inter]
    simp
  have hcX : CompactSpace ↥(Trace.hollow att ∅ 1) :=
    isCompact_iff_compactSpace.1 (hhollow ▸ isCompact_univ)
  have hcY : CompactSpace ↥(hollowBall {0} √(1 / 2)) :=
    isCompact_iff_compactSpace.1 (isCompact_hollowBall _ _)
  let φ : Trace.hollow att ∅ 1 → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
    fun x => traceMap h x.1
  let ψ : hollowBall {0} √(1 / 2) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := fun p => i₂ p
  have hφc : Continuous φ := (continuous_traceMap h).comp continuous_subtype_val
  have hφi : Function.Injective φ := fun x y he => Subtype.ext (traceMap_injective h he)
  have hψc : Continuous ψ := h.snd.contMDiff.continuous.comp continuous_subtype_val
  have hψi : Function.Injective ψ := fun p q he => Subtype.ext (h.snd_injective he)
  have hcb : ∀ p : hollowBall {0} √(1 / 2),
      (p : EuclideanSpace ℝ (Fin 4)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => mem_closedBall_zero_iff.2 p.2.1
  refine ⟨φ, ψ, i₁, fun _ q => i₂ (handleFun q), hφc.isClosedEmbedding hφi,
    hψc.isClosedEmbedding hψi, ?_, ?_, ?_, ?_, fun p _ => h.fst.contMDiff.contMDiffAt,
    fun p _ => hpres p, ?_, fun _ q _ =>
      h.snd.contMDiff.contMDiffAt.comp q contDiff_handleFun.contMDiff.contMDiffAt,
    fun _ q _ => ?_, ?_⟩
  · refine eq_univ_of_forall fun y => ?_
    rcases h.union.symm ▸ mem_univ y with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact Or.inl ⟨⟨Trace.ball att ⟨p, hp⟩, hmem _⟩, rfl⟩
    · rcases le_total (‖secondCoord p‖ ^ 2) (1 / 2) with hw | hw
      · obtain ⟨x, hx⟩ := exists_traceMap_eq_of_le h (p := ⟨p, hp⟩) hw
        exact Or.inl ⟨⟨x, hmem x⟩, hx⟩
      · exact Or.inr ⟨⟨p, (mem_hollowBall_iff _).2 ⟨mem_closedBall_zero_iff.1 hp,
          (sqrt_half_le_iff (norm_nonneg _)).2 hw⟩⟩, rfl⟩
  · ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨p, hp⟩⟩
      refine ⟨x, ?_, rfl⟩
      rw [mem_ofPred_eq, hbdry]
      exact (mem_boundary_of_traceMap_eq h (p := ⟨p.1, hcb p⟩) p.2 hp.symm).1
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ofPred_eq, hbdry] at hx
      obtain ⟨p, hp, he⟩ := exists_traceMap_eq_of_mem_boundary h hx
      exact ⟨⟨x, rfl⟩, ⟨⟨p, hp⟩, he.symm⟩⟩
  · ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨p, hp⟩⟩
      exact ⟨p, (mem_boundary_of_traceMap_eq h (p := ⟨p.1, hcb p⟩) p.2 hp.symm).2, hp⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, hx⟩ := exists_traceMap_eq_of_mem_hollowSphere h (p := ⟨p.1, hcb p⟩) hp
      exact ⟨⟨⟨x, hmem x⟩, hx⟩, ⟨p, rfl⟩⟩
  · intro p x hx
    change i₁ p = traceMap h x.1
    rw [hx, traceMap_ball]
  · intro j q x hx
    change i₂ (handlePoint q : EuclideanSpace ℝ (Fin 4)) = traceMap h x.1
    rw [hx, traceMap_handle]
  · rw [show (fun q => i₂ (handleFun q)) = i₂ ∘ handleFun from rfl,
      mfderiv_comp q (h.snd.contMDiff.mdifferentiableAt (by simp))
        (contDiff_handleFun.contMDiff.mdifferentiableAt (by simp))]
    exact ((h.snd (handleFun q)).bijective_mfderiv (by simp)).comp
      (bijective_mfderiv_handleFun q)
  · rw [show range ψ = i₂ '' hollowBall {0} √(1 / 2) from (image_eq_range i₂ _).symm]
    exact isSmoothCopy_snd_hollowBall h

end Kirby.DottedUnknot

namespace Kirby

open DottedUnknot

/-- **The unknot with framing `0` presents the 4-sphere**, with each of its orientations: the
great circle of the 3-sphere with framing `0` and no dot presents the 4-sphere.  The 4-ball with
a 2-handle attached along the standard tube of the circle is `S² × D²`, mapped onto one
hemisphere and the part `|w|² ≤ 1/2` of the other, and the 3-handle and the 4-handle form a
copy of `S¹ × D³`, the hollow ball `|w| ≥ √(1/2)`, mapped onto the rest. -/
theorem isDottedPresentation_sphere_of_greatCircle_of_orientation
    (o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :
    IsDottedPresentation (⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) ∅
      (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o := by
  have hε0 : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hε : √(1 / 2 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have hS : (fun _ : Fin 1 => (0 : ℂ)) '' (∅ : Set (Fin 1)) = ∅ := image_empty _
  have hdot0 : IsDotConfiguration (∅ : Set ℂ) 1 :=
    ⟨finite_empty, one_pos, fun _ h => (notMem_empty _ h).elim,
      fun _ h => (notMem_empty _ h).elim⟩
  have hdot : IsDotConfiguration ({0} : Set ℂ) √(1 / 2) := by
    refine ⟨finite_singleton 0, hε0, ?_, ?_⟩
    · rintro a rfl
      rw [norm_zero, zero_add]
      exact hε
    · rintro a rfl b rfl hab
      exact (hab rfl).elim
  refine IsDottedPresentation.of_closed ⟨Knot.SphereTube.tube 0, fun _ => 0, 1, 1,
    Function.Embedding.refl _, {0}, √(1 / 2), hS ▸ hdot0, hdot, ?_,
    fun i hi => (notMem_empty _ hi).elim, fun i _ => ?_, ?_⟩
  · rw [compl_empty, Function.Embedding.coe_refl, range_id]
  · rw [Fin.fin_one_eq_zero i]
    exact Knot.SphereTube.sphereLinkingNumber_corePair_tube 0
  · rw [hS]
    obtain ⟨i₁, i₂, h, hpres⟩ := exists_isHemispherePair o
    exact exists_maps h hpres

/-- **The unknot with framing `0` presents the 4-sphere.**  The great circle of the 3-sphere
with framing `0` and no dot presents the 4-sphere with its standard orientation. -/
theorem isDottedPresentation_sphere_of_greatCircle :
    IsDottedPresentation (⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) ∅
      (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4) :=
  isDottedPresentation_sphere_of_greatCircle_of_orientation _

end Kirby
