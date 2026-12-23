import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.LinkClass
import Canon.Lemmas.Links2.Proofs.SurgeryTrace.Pieces
import Canon.RozanskyWitten.Proofs.FramingDefect.Signature.TraceBall

/-!
# The trace of surgery: the filling of the proofs and the official space

The proofs fill the result of surgery on a framed link by an open 4-manifold, the trace: four-space
extended by open handles, with the result of the surgery times the line as end. The official trace
is a compact space, the closed 4-ball with handles glued to its boundary sphere along the closed
tubes of the link.

The part of the filling up to a fixed height of its end is homeomorphic to the official trace. Over
a point of the sphere the ball reaches up to this height, except over a tube, where it stops at the
handle. The handle consists of the points `(X, Y)` of `ℂ × ℂ` with `|X|² ≤ 1 / 2` up to that height.

## Main statements

* `Published2.Links.SurgeryTrace.exists_homeomorph_traceFilling`: the comparison for given tubes.
* `Published2.Links.SurgeryTrace.exists_framedLink_eq_tubes`: official framed links for given tubes.
* `Published2.Links.SurgeryTrace.exists_homeomorph_trace`: the comparison for the traces of a framed
  link.
-/

open scoped Manifold ContDiff
open Set Function Metric Topology Filter
open BordismPresentation.Signature BordismPresentation.Signature.HandleCobordism
open ConjectureProofs.FramingDefect
open Canon (coreCircle IsFramedSurgeryGluing SphereThree toSphereThree)
open Canon.RokhlinTrace (handleTube handleUntube handleTarget)
open Canon.Link.IsOpenTubeFamily (sphereTube)
open Schoenflies (sphereRetraction)

noncomputable section

namespace Published2.Links.SurgeryTrace

variable {N' : BordismB.ClosedOrientedManifold 3} {L : Canon.SpatialFramedLink}
  {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {σ : Fin L.numComponents → Circle × ℂ → N'.carrier} {φ : SphereThree → N'.carrier}
  (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
    N'.toOther.orientation (sphereTube T) σ φ)

/-- The height up to which the ball reaches over a point of the sphere: `3 / 2` off the closed unit
tubes, and `2 |w|² - 1 / 2` at the distance `|w| ≤ 1` from the core in a tube. -/
def rimHeight (T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (y : SphereThree) : ℝ :=
  4 / max (tubeWeight (L := L.toLink) T y) 1 - 5 / 2

/-- The ball reaches at most to the height `3 / 2`. -/
theorem rimHeight_le (y : SphereThree) : rimHeight T y ≤ 3 / 2 := by
  have h : 4 / max (tubeWeight (L := L.toLink) T y) 1 ≤ 4 :=
    div_le_self zero_le_four (le_max_right _ _)
  unfold rimHeight
  linarith

/-- The height of the rim is continuous. -/
theorem continuous_rimHeight (hT : L.toLink.IsOpenTubeFamily T) : Continuous (rimHeight T) :=
  (continuous_const.div ((continuous_tubeWeight hT).max continuous_const) fun _ =>
    (zero_lt_one.trans_le (le_max_right _ _)).ne').sub continuous_const

/-- In a tube the ball reaches at most to the handle. -/
theorem rimHeight_sphereTube_le (hT : L.toLink.IsOpenTubeFamily T) (i : Fin L.numComponents)
    (p : Circle × ℂ) : rimHeight T (sphereTube T i p) ≤ 2 * ‖p.2‖ ^ 2 - 1 / 2 := by
  have h : 4 / max (tubeWeight (L := L.toLink) T (sphereTube T i p)) 1 ≤ 4 / coreWeight ‖p.2‖ := by
    rw [tubeWeight_sphereTube hT]
    exact div_le_div_of_nonneg_left zero_le_four (coreWeight_pos _) (le_max_left _ _)
  have h2 : 4 / coreWeight ‖p.2‖ = 2 * (1 + ‖p.2‖ ^ 2) := by
    rw [coreWeight]
    field_simp
    norm_num
  unfold rimHeight
  linarith

/-- In a closed unit tube the ball reaches to the handle. -/
theorem rimHeight_sphereTube (hT : L.toLink.IsOpenTubeFamily T) (i : Fin L.numComponents)
    {p : Circle × ℂ} (hp : ‖p.2‖ ≤ 1) :
    rimHeight T (sphereTube T i p) = 2 * ‖p.2‖ ^ 2 - 1 / 2 := by
  have h : 1 ≤ coreWeight ‖p.2‖ := by
    rw [coreWeight, one_le_div (by positivity)]
    nlinarith [norm_nonneg p.2]
  rw [rimHeight, tubeWeight_sphereTube hT, max_eq_left h, coreWeight]
  field_simp
  ring

/-- Over a height below `3 / 2` where the ball does not reach there is a closed unit tube. -/
theorem exists_tube_of_rimHeight_lt (hT : L.toLink.IsOpenTubeFamily T) {y : SphereThree}
    (h : rimHeight T y < 3 / 2) : ∃ i p, sphereTube T i p = y ∧ ‖p.2‖ ≤ 1 := by
  have h1 : 1 < tubeWeight (L := L.toLink) T y := by
    by_contra hle
    rw [rimHeight, max_eq_right (not_lt.1 hle)] at h
    norm_num at h
  rcases tubeWeight_cases hT y with h0 | ⟨i, p, hp, he⟩
  · rw [h0] at h1
    norm_num at h1
  · refine ⟨i, p, hp, ?_⟩
    rw [he, coreWeight, one_lt_div (by positivity)] at h1
    nlinarith [norm_nonneg p.2]

/-! ### The ball -/

/-- The time and the point of the sphere over which a point of the ball goes. -/
def ballPlace (T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ × SphereThree :=
  (rimHeight T (sphereRetraction 3 x) + Real.log ‖x‖, sphereRetraction 3 x)

open Classical in
/-- The point of the filling at a point of the closed ball. -/
def ballMap (x : EuclideanSpace ℝ (Fin 4)) : (Filling.traceFilling g).carrier :=
  if x = 0 then traceInl g 0 else traceInr g (level g (ballPlace T x))

/-- The map of the ball off the origin. -/
theorem ballMap_of_ne {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    ballMap g x = traceInr g (level g (ballPlace T x)) :=
  if_neg hx

/-- The map of the ball at the origin. -/
theorem ballMap_zero : ballMap g 0 = traceInl g 0 :=
  if_pos rfl

/-- The points of the ball go into the domain of the levels. -/
theorem ballPlace_mem (hT : L.toLink.IsOpenTubeFamily T) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ ≤ 1) : ballPlace T x ∈ levelDomain g := by
  by_cases hy : sphereRetraction 3 x ∈ ⋃ i, coreCircle (sphereTube T i)
  · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hy
    have h := rimHeight_sphereTube_le hT i (z, 0)
    rw [show sphereTube T i (z, 0) = sphereRetraction 3 x from hz] at h
    refine .inl ?_
    have h1 : Real.log ‖x‖ ≤ 0 := Real.log_nonpos (norm_nonneg x) hx
    norm_num at h
    exact (show rimHeight T (sphereRetraction 3 x) + Real.log ‖x‖ < 0 by linarith)
  · exact .inr hy

/-- Near the origin the map is a multiple of the inclusion of four-space. -/
theorem ballMap_eq_of_norm_le {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ Real.exp (-5 / 2)) :
    ballMap g x = traceInl g (Real.exp (rimHeight T (sphereRetraction 3 x)) • x) := by
  by_cases h0 : x = 0
  · rw [h0, ballMap_zero, smul_zero]
  · have hr : 0 < ‖x‖ := norm_pos_iff.2 h0
    have h1 : Real.log ‖x‖ ≤ -5 / 2 := (Real.log_le_iff_le_exp hr).2 hx
    have h2 := rimHeight_le (T := T) (sphereRetraction 3 x)
    refine (ballMap_of_ne g h0).trans ((traceInr_level g (u := (ballPlace T x).1) ?_ _).trans
      (congrArg (traceInl g) ?_))
    · exact (show rimHeight T (sphereRetraction 3 x) + Real.log ‖x‖ ≤ -1 by linarith)
    · change Real.exp (rimHeight T (sphereRetraction 3 x) + Real.log ‖x‖) •
        (sphereRetraction 3 x : EuclideanSpace ℝ (Fin 4)) = _
      rw [Real.exp_add, Real.exp_log hr, Schoenflies.coe_sphereRetraction h0, smul_smul,
        mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]

/-- The map of the ball is continuous. -/
theorem continuousOn_ballMap (hT : L.toLink.IsOpenTubeFamily T) :
    ContinuousOn (ballMap g) (closedBall 0 1) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h0 : x = 0
  · subst h0
    have hlim : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 4) =>
        Real.exp (rimHeight T (sphereRetraction 3 y)) • y) 0 := by
      rw [ContinuousAt, smul_zero]
      refine squeeze_zero_norm (a := fun y => Real.exp (3 / 2) * ‖y‖) (fun y => ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (rimHeight_le _)) (norm_nonneg y)
      · have h := (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 4))).const_mul
          (Real.exp (3 / 2))
        rwa [norm_zero, mul_zero] at h
    refine ContinuousAt.congr ((continuous_traceInl g).continuousAt.comp hlim) ?_
    filter_upwards [closedBall_mem_nhds 0 (Real.exp_pos (-5 / 2))] with y hy
    exact (ballMap_eq_of_norm_le g (mem_closedBall_zero_iff.1 hy)).symm
  · have hret : ContinuousAt (sphereRetraction 3) x :=
      (Schoenflies.contMDiffAt_sphereRetraction h0).continuousAt
    have hlev : ContinuousAt (ballPlace T) x :=
      (((continuous_rimHeight hT).continuousAt.comp hret).add
        (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 h0))).prodMk hret
    refine ContinuousAt.congr (f := fun y => traceInr g (level g (ballPlace T y))) ?_
      (eventually_ne_nhds h0 |>.mono fun y hy => (ballMap_of_ne g hy).symm)
    exact (continuous_traceInr g).continuousAt.comp (ContinuousAt.comp (g := level g)
      (f := ballPlace T) (x := x) (isLocalDiffeomorphAt_level g
        (ballPlace_mem g hT (mem_closedBall_zero_iff.1 hx))).contMDiffAt.continuousAt hlev)

/-- The map of the ball is injective. -/
theorem injOn_ballMap (hT : L.toLink.IsOpenTubeFamily T) :
    InjOn (ballMap g) (closedBall 0 1) := by
  intro x hx x' hx' h
  by_cases h0 : x = 0 <;> by_cases h0' : x' = 0
  · rw [h0, h0']
  · rw [h0, ballMap_of_ne g h0', ballMap_zero] at h
    exact absurd h (traceInl_zero_ne g _)
  · rw [h0', ballMap_of_ne g h0, ballMap_zero] at h
    exact absurd h.symm (traceInl_zero_ne g _)
  · rw [ballMap_of_ne g h0, ballMap_of_ne g h0'] at h
    obtain ⟨hu, hy⟩ := Prod.mk.inj (injOn_level g
      (ballPlace_mem g hT (mem_closedBall_zero_iff.1 hx))
      (ballPlace_mem g hT (mem_closedBall_zero_iff.1 hx')) (injective_traceInr g h))
    rw [hy, add_right_inj] at hu
    have hr : ‖x‖ = ‖x'‖ := Real.log_injOn_pos (norm_pos_iff.2 h0) (norm_pos_iff.2 h0') hu
    have he := congrArg Subtype.val hy
    rw [Schoenflies.coe_sphereRetraction h0, Schoenflies.coe_sphereRetraction h0', hr] at he
    exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 h0')) he

/-- A point of the levels not above the rim comes from the ball. -/
theorem level_mem_image_ballMap {t : ℝ} {y : SphereThree} (h : t ≤ rimHeight T y) :
    traceInr g (level g (t, y)) ∈ ballMap g '' closedBall 0 1 := by
  set r := Real.exp (t - rimHeight T y)
  have hr : 0 < r := Real.exp_pos _
  have hy : ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  have hn : ‖r • (y : EuclideanSpace ℝ (Fin 4))‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hy, mul_one]
  refine ⟨r • (y : EuclideanSpace ℝ (Fin 4)), ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, hn]
    exact Real.exp_le_one_iff.2 (by linarith)
  · have h0 : r • (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 := norm_pos_iff.1 (hr.trans_eq hn.symm)
    rw [ballMap_of_ne g h0, ballPlace, hn, Schoenflies.sphereRetraction_smul hr,
      Schoenflies.sphereRetraction_coe, Real.log_exp, add_sub_cancel]
    rfl

/-! ### The handles -/

/-- The coordinates in the filling of a point of a handle. -/
def handlePlace (p : ℂ × ℂ) : ℂ × ℂ :=
  (((√2)⁻¹ : ℝ) * p.1, (√((3 + ‖p.1‖ ^ 2) / 2) : ℝ) * p.2)

/-- The squared norm of the first coordinate. -/
theorem sq_norm_handlePlace_fst (p : ℂ × ℂ) : ‖(handlePlace p).1‖ ^ 2 = ‖p.1‖ ^ 2 / 2 := by
  simp only [handlePlace, norm_mul, Complex.norm_real, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt zero_le_two]
  ring

/-- The squared norm of the second coordinate. -/
theorem sq_norm_handlePlace_snd (p : ℂ × ℂ) :
    ‖(handlePlace p).2‖ ^ 2 = (3 + ‖p.1‖ ^ 2) / 2 * ‖p.2‖ ^ 2 := by
  simp only [handlePlace, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (show 0 ≤ (3 + ‖p.1‖ ^ 2) / 2 by positivity)]

/-- The change of coordinates is continuous. -/
theorem continuous_handlePlace : Continuous handlePlace := by
  unfold handlePlace
  fun_prop

/-- The change of coordinates is injective. -/
theorem handlePlace_injective : Injective handlePlace := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h1' : p.1 = q.1 := mul_left_cancel₀ (by simp) h1
  rw [h1'] at h2
  exact Prod.ext h1' (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
    (Real.sqrt_pos.2 (by positivity)).ne') h2)

/-- A pair of complex numbers of small height whose first part is small lies in the handle. -/
theorem exists_handlePlace_eq {q : ℂ × ℂ} (h1 : ‖q.1‖ ^ 2 ≤ 1 / 2)
    (h2 : ‖q.2‖ ^ 2 - ‖q.1‖ ^ 2 ≤ 3 / 2) :
    ∃ p : ℂ × ℂ, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 ∧ handlePlace p = q := by
  set a : ℂ := (√2 : ℝ) * q.1 with ha
  have hs : (√((3 + ‖a‖ ^ 2) / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have he : handlePlace (a, (√((3 + ‖a‖ ^ 2) / 2) : ℂ)⁻¹ * q.2) = q := by
    refine Prod.ext ?_ (mul_inv_cancel_left₀ hs _)
    simp only [handlePlace, ha, Complex.ofReal_inv]
    exact inv_mul_cancel_left₀ (by simp) _
  have h3 := sq_norm_handlePlace_fst (a, (√((3 + ‖a‖ ^ 2) / 2) : ℂ)⁻¹ * q.2)
  have h4 := sq_norm_handlePlace_snd (a, (√((3 + ‖a‖ ^ 2) / 2) : ℂ)⁻¹ * q.2)
  rw [he] at h3 h4
  set b := (√((3 + ‖a‖ ^ 2) / 2) : ℂ)⁻¹ * q.2
  simp only at h3 h4
  refine ⟨(a, b), ?_, ?_, he⟩
  · exact (sq_le_one_iff₀ (norm_nonneg _)).1 (show ‖a‖ ^ 2 ≤ 1 by linarith)
  · refine (sq_le_one_iff₀ (norm_nonneg _)).1 (show ‖b‖ ^ 2 ≤ 1 from ?_)
    have h5 : (3 + ‖a‖ ^ 2) / 2 * ‖b‖ ^ 2 ≤ (3 + ‖a‖ ^ 2) / 2 * 1 := by linarith
    exact le_of_mul_le_mul_left h5 (by positivity)

/-- The point of the filling at a point of a handle. -/
def handleMap (i : Fin L.numComponents) (p : ℂ × ℂ) : (Filling.traceFilling g).carrier :=
  traceInr g (handle g i (handlePlace p))

/-- The maps of the handles are continuous. -/
theorem continuous_handleMap (i : Fin L.numComponents) : Continuous (handleMap g i) :=
  (continuous_traceInr g).comp
    ((isLocalDiffeomorph_handle g i).contMDiff.continuous.comp continuous_handlePlace)

/-- The handles are embedded and disjoint. -/
theorem handleMap_eq_iff {i j : Fin L.numComponents} {p q : ℂ × ℂ} :
    handleMap g i p = handleMap g j q ↔ i = j ∧ p = q :=
  (injective_traceInr g).eq_iff.trans
    ((handle_eq_iff g).trans (and_congr_right fun _ => handlePlace_injective.eq_iff))

/-- On the circle the handle is attached to the ball along the unit tube. -/
theorem handleMap_circle (hT : L.toLink.IsOpenTubeFamily T) (i : Fin L.numComponents) (z : Circle)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : handleMap g i (z, w) = ballMap g (sphereTube T i (z, w)) := by
  have h1 : handleTube (handlePlace (z, w)) = ((z, w), 2 * ‖w‖ ^ 2 - 1 / 2) := by
    have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact Canon.circleDir_mul (inv_pos.2 (Real.sqrt_pos.2 two_pos)) z
    · have h2 : √((3 + 1 ^ 2) / 2) = √2 := by norm_num
      simp only [handleTube, handlePlace, norm_mul, hz, h2, Complex.norm_real, norm_inv, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Complex.ofReal_inv]
      exact inv_mul_cancel_left₀ (by simp) w
    · simp only [handleTube, sq_norm_handlePlace_fst, sq_norm_handlePlace_snd, hz]
      ring
  have h2 : (handlePlace (z, w)).1 ≠ 0 := fun h => by
    have h' := sq_norm_handlePlace_fst (z, w)
    rw [h, norm_zero, Circle.norm_coe] at h'
    norm_num at h'
  have hy : ‖(sphereTube T i (z, w) : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (sphereTube T i (z, w)).2
  refine (congrArg (traceInr g) (handle_eq_level g i h2)).trans ?_
  rw [h1, ballMap_of_ne g (norm_pos_iff.1 (one_pos.trans_eq hy.symm)), ballPlace, hy,
    Real.log_one, add_zero, Schoenflies.sphereRetraction_coe, rimHeight_sphereTube hT i hw]
  rfl

/-- The inner part of a handle does not meet the ball. -/
theorem handleMap_notMem (hT : L.toLink.IsOpenTubeFamily T) (i : Fin L.numComponents) {p : ℂ × ℂ}
    (hp : ‖p.1‖ < 1) : handleMap g i p ∉ ballMap g '' closedBall 0 1 := by
  rintro ⟨x, hx, he⟩
  by_cases h0 : x = 0
  · rw [h0, ballMap_zero] at he
    exact traceInl_zero_ne g _ he
  rw [ballMap_of_ne g h0] at he
  set q := handlePlace p with hq
  have hm := ballPlace_mem g hT (mem_closedBall_zero_iff.1 hx)
  obtain ⟨h1, h2⟩ := Prod.mk.inj ((level_eq_handle_iff g hm).1 (injective_traceInr g he)).2
  have h3 := rimHeight_sphereTube_le hT i (handleTube q).1
  rw [← h2] at h3
  have h4 : ‖(handleTube q).1.2‖ ^ 2 = ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 := by
    simp [handleTube, mul_pow]
  have h5 : (handleTube q).2 = ‖q.2‖ ^ 2 - ‖q.1‖ ^ 2 := rfl
  have h6 : ‖q.1‖ ^ 2 < 1 / 2 := by
    rw [hq, sq_norm_handlePlace_fst]
    nlinarith [norm_nonneg p.1]
  have h7 : Real.log ‖x‖ ≤ 0 := Real.log_nonpos (norm_nonneg x) (mem_closedBall_zero_iff.1 hx)
  rw [h4] at h3
  rw [h5] at h1
  nlinarith [sq_nonneg ‖q.2‖]

/-! ### The part of the filling below a height -/

/-- The part of the trace up to the height `3 / 2` is covered by the ball and the handles. -/
theorem mem_image_ballMap_or (hT : L.toLink.IsOpenTubeFamily T)
    {x : (Filling.traceFilling g).carrier} (hx : ∀ w, traceInr g w = x → height g w ≤ 3 / 2) :
    x ∈ ballMap g '' closedBall 0 1 ∨
      ∃ i, ∃ p : ℂ × ℂ, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 ∧ handleMap g i p = x := by
  have key : ∀ w, traceInr g w = x → x ∈ ballMap g '' closedBall 0 1 ∨
      ∃ i, ∃ p : ℂ × ℂ, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 ∧ handleMap g i p = x := by
    rintro w rfl
    have hw := hx w rfl
    obtain ⟨⟨t, y⟩, hq, rfl⟩ | ⟨i, v, rfl⟩ := exists_level_or_cocore g w
    · rw [height_level g hq] at hw
      rcases le_or_gt t (rimHeight T y) with h | h
      · exact .inl (level_mem_image_ballMap g h)
      obtain ⟨i, p, rfl, hp⟩ := exists_tube_of_rimHeight_lt hT (h.trans_le hw)
      rw [rimHeight_sphereTube hT i hp] at h
      have ht : (p, t) ∈ handleTarget := by
        refine hq.symm.imp_left fun hy h0 => hy (mem_iUnion.2 ⟨i, p.1, ?_⟩)
        rw [← h0]
      set q := handleUntube (p, t) with hq'
      have hqt : handleTube q = (p, t) := Canon.RokhlinTrace.handleTube_handleUntube ht
      have hq0 : q.1 ≠ 0 := by
        have h1 := Canon.RokhlinTrace.coreRadius_handleTube q
        rw [hqt] at h1
        exact norm_pos_iff.1 (h1 ▸ Canon.RokhlinTrace.coreRadius_pos ht)
      have h1 : ‖p.2‖ ^ 2 = ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 := by
        rw [show p.2 = (‖q.1‖ : ℂ) * q.2 from (congrArg (fun r => r.1.2) hqt).symm]
        simp [mul_pow]
      have h2 : ‖q.2‖ ^ 2 - ‖q.1‖ ^ 2 = t := congrArg Prod.snd hqt
      obtain ⟨r, hr1, hr2, hr⟩ := exists_handlePlace_eq (q := q)
        (by by_contra hlt; nlinarith [sq_nonneg ‖q.2‖]) (h2.trans_le hw)
      refine .inr ⟨i, r, hr1, hr2, congrArg (traceInr g) ?_⟩
      rw [hr]
      refine (handle_eq_level g i hq0).trans ?_
      rw [hqt]
    · obtain ⟨p, h1, h2, h3⟩ := exists_handlePlace_eq (q := (0, v)) (by simp)
        ((height_handle g i (0, v)).symm.trans_le hw)
      exact .inr ⟨i, p, h1, h2, congrArg (fun q => traceInr g (handle g i q)) h3⟩
  have key' : ∀ y : EuclideanSpace ℝ (Fin 4), traceInl g y = x → x ∈ ballMap g '' closedBall 0 1 ∨
      ∃ i, ∃ p : ℂ × ℂ, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 ∧ handleMap g i p = x := by
    intro y hy
    by_cases h0 : y = 0
    · exact .inl ⟨0, mem_closedBall_self zero_le_one, (ballMap_zero g).trans (h0 ▸ hy)⟩
    · refine key ((handleCobordism g).inMap (Real.log ‖y‖, sphereRetraction 3 y))
        ((Filling.ball.inr_inMap (handleCobordism g) _).trans
          (Eq.trans (congrArg (traceInl g) ?_) hy))
      refine (Filling.ball_endMap _ _).trans ?_
      rw [Real.exp_log (norm_pos_iff.2 h0)]
      exact (congrArg _ (Schoenflies.coe_sphereRetraction h0)).trans
        (smul_inv_smul₀ (norm_ne_zero_iff.2 h0) y)
  obtain ⟨y | w, hy⟩ := (Filling.ball.extendGluing (handleCobordism g)).surjective_proj x
  · exact key' y hy
  · exact key w hy

/-- The points of a filling up to a height of its end. -/
abbrev LowPart (A : Filling N') (a : ℝ) : Type := {x : A.carrier // x ∉ A.endMap '' {p | a < p.1}}

/-- For the trace the heights of the end are those of the handles and levels. -/
theorem notMem_image_endMap_iff {a : ℝ} (ha : 1 ≤ a) {x : (Filling.traceFilling g).carrier} :
    x ∉ (Filling.traceFilling g).endMap '' {p | a < p.1} ↔
      ∀ w, traceInr g w = x → height g w ≤ a := by
  constructor
  · rintro hx w rfl
    by_contra hw
    rw [not_le] at hw
    obtain ⟨y, hy⟩ := exists_topPoint g (by linarith : 0 < height g w)
    refine hx ⟨(height g w, y), hw, congrArg (traceInr g) ?_⟩
    change topPoint g (endProfile (height g w), y) = w
    rw [isEndProfile_endProfile.eq_self _ (ha.trans hw.le), hy]
  · rintro h ⟨p, hp, rfl⟩
    have h1 := h (outPoint g p) rfl
    have h2 : height g (outPoint g p) = endProfile p.1 :=
      height_topPoint g (q := (endProfile p.1, p.2)) (isEndProfile_endProfile.pos _)
    rw [h2, isEndProfile_endProfile.eq_self _ (ha.trans (le_of_lt hp))] at h1
    exact absurd hp (not_lt.2 h1)

/-- The ball lies below the height `3 / 2` of the end. -/
theorem ballMap_notMem (hT : L.toLink.IsOpenTubeFamily T) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ballMap g x ∉ (Filling.traceFilling g).endMap '' {p | 3 / 2 < p.1} := by
  refine (notMem_image_endMap_iff g (by norm_num)).2 fun w hw => ?_
  by_cases h0 : x = 0
  · rw [h0, ballMap_zero] at hw
    exact absurd hw.symm (traceInl_zero_ne g w)
  · rw [ballMap_of_ne g h0] at hw
    have h1 := mem_closedBall_zero_iff.1 hx
    rw [injective_traceInr g hw, height_level g (ballPlace_mem g hT h1)]
    have h2 := rimHeight_le (T := T) (sphereRetraction 3 x)
    have h3 : Real.log ‖x‖ ≤ 0 := Real.log_nonpos (norm_nonneg x) h1
    exact (show rimHeight T (sphereRetraction 3 x) + Real.log ‖x‖ ≤ 3 / 2 by linarith)

/-- The handles lie below the height `3 / 2` of the end. -/
theorem handleMap_notMem_end (i : Fin L.numComponents) {p : ℂ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    handleMap g i p ∉ (Filling.traceFilling g).endMap '' {p | 3 / 2 < p.1} := by
  refine (notMem_image_endMap_iff g (by norm_num)).2 fun w hw => ?_
  rw [injective_traceInr g hw]
  refine (height_handle g i _).trans_le ?_
  rw [sq_norm_handlePlace_fst, sq_norm_handlePlace_snd]
  have h : ‖p.2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hp
  nlinarith [sq_nonneg ‖p.1‖]

/-! ### The comparison -/

/-- The coordinates of a point of three-space. -/
def coords (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ := (x 0, x 1, x 2)

/-- On the boundary of the half-space the inversion is the map into the sphere that the proofs
use. -/
theorem invert_coords (x : EuclideanSpace ℝ (Fin 3)) : invert (coords x, 0) = toSphereThree x := by
  have h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1 ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [invert, sqDist, coords, toSphereThree, Canon.sqLength, SphereThree.mk']
  field_simp
  ring

/-- The lower part of the trace of a surgery is the official trace of each framed link with the same
closed unit tubes. -/
theorem exists_homeomorph_traceFilling (hT : L.toLink.IsOpenTubeFamily T)
    (F : FramedLink (ℝ × ℝ × ℝ)) (ν : Fin L.numComponents ≃ F.ι)
    (e : closedBall (0 : ℂ) 1 ≃ₜ unitInterval × unitInterval)
    (hF : ∀ i z (w : closedBall (0 : ℂ) 1), F.tubularNbhd.toFun (ν i) (z, e w) =
      coords (Canon.Link.onSolidTorus (T i) (z, w))) :
    Nonempty (F.Trace ≃ₜ LowPart (Filling.traceFilling g) (3 / 2)) := by
  have hn (p : closedBall (0 : ℂ) 1 × unitInterval × unitInterval) :
      ‖(e.symm p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (e.symm p.2).2
  refine (exists_homeomorph_of_pieces F (K := LowPart (Filling.traceFilling g) (3 / 2))
    (β := fun b => ⟨ballMap g b, ballMap_notMem g hT b.2⟩)
    (η := fun k p => ⟨handleMap g (ν.symm k) (p.1, e.symm p.2), handleMap_notMem_end g _ (hn p)⟩)
    ((continuousOn_iff_continuous_domRestrict.1 (continuousOn_ballMap g hT)).subtype_mk _)
    (fun k => ((continuous_handleMap g _).comp (by fun_prop)).subtype_mk _)
    (fun b c h => Subtype.ext (injOn_ballMap g hT b.2 c.2 (congrArg Subtype.val h)))
    (fun k l p q h => ?_) (fun k z q => Subtype.ext ?_) (fun k w q hw => ?_)
    fun y => ?_).nonempty
  · obtain ⟨h1, h2⟩ := (handleMap_eq_iff g).1 (congrArg Subtype.val h)
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact ⟨ν.symm.injective h1, Prod.ext (Subtype.ext h3) (e.symm.injective (Subtype.ext h4))⟩
  · have h := hF (ν.symm k) z (e.symm q)
    rw [Equiv.apply_symm_apply, Homeomorph.apply_symm_apply] at h
    refine (handleMap_circle g hT _ z (hn (0, q))).trans (congrArg (ballMap g) ?_)
    rw [h]
    exact (invert_coords _).symm
  · rintro ⟨b, hb⟩
    exact handleMap_notMem g hT _ hw ⟨b, b.2, congrArg Subtype.val hb⟩
  · obtain ⟨b, hb, he⟩ | ⟨i, p, h1, h2, he⟩ := mem_image_ballMap_or g hT
      ((notMem_image_endMap_iff g (by norm_num)).1 y.2)
    · exact .inl ⟨⟨b, hb⟩, Subtype.ext he⟩
    · refine .inr ⟨ν i, (⟨p.1, mem_closedBall_zero_iff.2 h1⟩,
        e ⟨p.2, mem_closedBall_zero_iff.2 h2⟩), Subtype.ext ?_⟩
      simp only [Equiv.symm_apply_apply, Homeomorph.symm_apply_apply]
      exact he

/-- A homeomorphism of the plane turns the unit square into the closed unit disc. -/
theorem exists_square_homeomorph : ∃ (H : ℂ ≃ₜ ℂ)
    (e : closedBall (0 : ℂ) 1 ≃ₜ unitInterval × unitInterval), ∀ w, H ⟨(e w).1, (e w).2⟩ = w := by
  have hc : IsClosed (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) := isClosed_Icc.reProdIm isClosed_Icc
  obtain ⟨H, -, hH, -⟩ := exists_homeomorph_image_eq (s := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1)
    (t := closedBall (0 : ℂ) 1) (((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm))
    (by
      rw [Complex.interior_reProdIm, interior_Icc]
      exact ⟨⟨1 / 2, 1 / 2⟩, by norm_num [Complex.mem_reProdIm]⟩)
    ((NormedSpace.isVonNBounded_iff ℝ).2
      ((isBounded_Icc (0 : ℝ) 1).reProdIm (isBounded_Icc (0 : ℝ) 1)))
    (convex_closedBall _ _)
    (by
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨0, mem_ball_self one_pos⟩)
    ((NormedSpace.isVonNBounded_iff ℝ).2 isBounded_closedBall)
  rw [hc.closure_eq, isClosed_closedBall.closure_eq] at hH
  let f : unitInterval × unitInterval → closedBall (0 : ℂ) 1 := fun q =>
    ⟨H ⟨q.1, q.2⟩, hH.subset ⟨_, ⟨q.1.2, q.2.2⟩, rfl⟩⟩
  have hf : Continuous f := (H.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun q : unitInterval × unitInterval => ((q.1 : ℝ), (q.2 : ℝ))))
      ).subtype_mk _
  have hbij : Bijective f := by
    refine ⟨fun p q h => ?_, fun w => ?_⟩
    · have h := H.injective (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext (congrArg Complex.re h)) (Subtype.ext (congrArg Complex.im h))
    · obtain ⟨z, hz, he⟩ := hH.symm.subset w.2
      exact ⟨(⟨z.re, hz.1⟩, ⟨z.im, hz.2⟩), Subtype.ext he⟩
  refine ⟨H, (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf).symm,
    fun w => ?_⟩
  exact congrArg Subtype.val ((Equiv.ofBijective f hbij).apply_symm_apply w)

/-- Disjoint open tubes in three-space contain an official framed link whose handle tubes are the
closed unit tubes, by a homeomorphism `e` of the closed disc with the square. -/
theorem exists_framedLink_eq_tubes (hT : L.toLink.IsOpenTubeFamily T) :
    ∃ (F : FramedLink (ℝ × ℝ × ℝ)) (ν : Fin L.numComponents ≃ F.ι)
      (e : closedBall (0 : ℂ) 1 ≃ₜ unitInterval × unitInterval),
      ∀ i z (w : closedBall (0 : ℂ) 1), F.tubularNbhd.toFun (ν i) (z, e w) =
        coords (Canon.Link.onSolidTorus (T i) (z, w)) := by
  obtain ⟨H, e, he⟩ := exists_square_homeomorph
  let m (x : Circle × unitInterval × unitInterval) : Circle × ℂ :=
    (x.1, H ⟨2 * x.2.1 - 1 / 2, 2 * x.2.2 - 1 / 2⟩)
  have hm : Continuous m := continuous_fst.prodMk (H.continuous.comp
    (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun x : Circle × unitInterval × unitInterval =>
        ((2 * x.2.1 - 1 / 2 : ℝ), (2 * x.2.2 - 1 / 2 : ℝ)))))
  have hcoords : Continuous coords := by
    unfold coords
    fun_prop
  refine ⟨⟨Fin L.numComponents, fun i => ⟨fun x => coords (Canon.Link.onSolidTorus (T i) (m x)),
    hcoords.comp ((Canon.Link.continuous_onSolidTorus (hT.periodic i) (hT.smooth i).continuous).comp
      hm)⟩, ?_⟩, .refl _, e, fun i z w => ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain ⟨h0, h12⟩ := Prod.mk.inj (show coords _ = coords _ from h)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h12
    have h3 : Canon.Link.onSolidTorus (T i) (m x) = Canon.Link.onSolidTorus (T j) (m y) := by
      ext k
      fin_cases k
      exacts [h0, h1, h2]
    obtain ⟨rfl, h4⟩ := Canon.Link.IsOpenTubeFamily.sphereTube_eq hT (congrArg toSphereThree h3)
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    obtain ⟨h7, h8⟩ := Complex.mk.inj (H.injective h6)
    exact Prod.ext rfl (Prod.ext h5 (Prod.ext (Subtype.ext (by linarith))
      (Subtype.ext (by linarith))))
  · have hb (s : unitInterval) : 2 * (FramedLink.band s : ℝ) - 1 / 2 = s := by
      simp only [FramedLink.band]
      ring
    exact congrArg coords (congrArg (Canon.Link.onSolidTorus (T i))
      (Prod.ext rfl ((congrArg H (Complex.ext (hb _) (hb _))).trans (he w))))

/-- **Traces agree.** Let a filling be a trace of a framed link in the sense of the proofs. Then its
part up to the height `3 / 2` of the end is homeomorphic to the official trace of an official framed
link, whose handles are attached along closed unit tubes with the given framings. -/
theorem exists_homeomorph_trace {A : Filling N'} (h : IsTraceOf L A) :
    ∃ (T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (F : FramedLink (ℝ × ℝ × ℝ))
      (ν : Fin L.numComponents ≃ F.ι) (e : closedBall (0 : ℂ) 1 ≃ₜ unitInterval × unitInterval),
      L.toLink.HasTubeFramings T L.framingNumber ∧
      (∀ i z (w : closedBall (0 : ℂ) 1), F.tubularNbhd.toFun (ν i) (z, e w) =
        coords (Canon.Link.onSolidTorus (T i) (z, w))) ∧
      Nonempty (F.Trace ≃ₜ LowPart A (3 / 2)) := by
  obtain ⟨T, s, ψ, g, hT, rfl⟩ := h
  obtain ⟨F, ν, e, hF⟩ := exists_framedLink_eq_tubes hT.1
  exact ⟨T, F, ν, e, hT, hF, exists_homeomorph_traceFilling g hT.1 F ν e hF⟩

end Published2.Links.SurgeryTrace
