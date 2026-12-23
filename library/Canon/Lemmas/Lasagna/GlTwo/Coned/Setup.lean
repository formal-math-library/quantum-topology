/-
The map of space-time that reads a diagram through a frame and twists.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Collars
import Canon.Lemmas.Lasagna.GlTwo.Coned.Spin

/-!
# From space-time to the region of a diagram

A setup for a frame and twists consists of a width of collars and of radii round the places over
the centres.  The view, straightened there in the coordinates of the balls after the spun twists,
then collapsed, is a map of space-time less the places into the region of the diagram that is
smooth and transverse to the surface.

## Main definitions and results

* `Lasagna.GlTwo.ConeSetup F Tw`, `Lasagna.GlTwo.exists_coneSetup`: setups and their existence.
* `ConeSetup.coneMap`: the map, with `ConeSetup.coneMap_of_near`, `ConeSetup.coneMap_of_far`.
* `ConeSetup.surjective_coneMap`: transversality.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace BallFrame

variable (F : BallFrame P D)

/-- The point seen at a vector from a place. -/
def seen (i : ι) (x : P × E4) : P × E4 :=
  (x.1, F.view.toFun (x.1, F.place i x.1 + spaceTime x.2))

/-- The view round a place in the coordinates of the ball. -/
def chartMap (i : ι) (x : P × E4) : E4 := F.coordInv i (F.seen i x)

/-- Where that is defined and lies in the open unit ball. -/
def chartDom (i : ι) : Set (P × E4) :=
  {x | F.seen i x ∈ (F.chart i).target ∧ ‖F.coordInv i (F.seen i x)‖ < 1}

theorem contDiff_seen (i : ι) : ContDiff ℝ ∞ (F.seen i) :=
  contDiff_fst.prodMk (F.view.contDiff'.comp (contDiff_fst.prodMk
    (((F.contDiff_placeOf i).comp contDiff_fst).add (spaceTime.contDiff.comp contDiff_snd))))

theorem seen_zero (i : ι) (p : P) : F.seen i (p, 0) = (p, F.middle i p) := by
  rw [seen, map_zero, add_zero, (F.place_spec i p).2]

theorem mem_source_zero (i : ι) (p : P) : (p, (0 : E4)) ∈ (F.chart i).source :=
  F.mem_source' i p 0 (by simp)

theorem chartMap_zero (i : ι) (p : P) : F.chartMap i (p, 0) = 0 := by
  rw [chartMap, seen_zero]
  exact F.coordInv_coord i (F.mem_source_zero i p)

theorem isOpen_chartDom (i : ι) : IsOpen (F.chartDom i) := by
  have h : IsOpen ((F.chart i).target ∩ (fun x => ‖F.coordInv i x‖) ⁻¹' Iio 1) :=
    ContinuousOn.isOpen_inter_preimage (fun x hx =>
      (F.contDiffAt_coordInv i hx).continuousAt.norm.continuousWithinAt)
      (F.chart i).open_target isOpen_Iio
  exact h.preimage (F.contDiff_seen i).continuous

theorem mem_chartDom_zero (i : ι) (p : P) : (p, (0 : E4)) ∈ F.chartDom i := by
  refine ⟨?_, ?_⟩
  · rw [seen_zero]
    exact F.mem_target i (F.mem_source_zero i p)
  · show ‖F.chartMap i (p, 0)‖ < 1
    rw [F.chartMap_zero, norm_zero]
    exact one_pos

theorem contDiffOn_chartMap (i : ι) : ContDiffOn ℝ ∞ (F.chartMap i) (F.chartDom i) := fun x hx =>
  ((F.contDiffAt_coordInv i hx.1).comp x (F.contDiff_seen i).contDiffAt).contDiffWithinAt

/-- The linear part at a place is the cone's. -/
theorem linearPart_chartMap (i : ι) (p : P) :
    linearPart (F.chartMap i) p = F.coneMapLinear i p := by
  have hN := F.view.hasFDerivAt p (F.place i p)
  have hs : HasFDerivAt (fun x : E4 => F.place i p + spaceTime x)
      (spaceTime : E4 →L[ℝ] R3 × ℝ) 0 := spaceTime.hasFDerivAt.const_add _
  have h1 := HasFDerivAt.comp (g := fun z => F.view.toFun (p, z)) (0 : E4)
    (show HasFDerivAt (fun z => F.view.toFun (p, z))
      (fderiv ℝ (fun z => F.view.toFun (p, z)) (F.place i p))
      (F.place i p + spaceTime 0) by simpa using hN) hs
  have hf := F.hasFDerivAt_coordInv i (p := p) (y := F.middle i p)
    (F.mem_target i (F.mem_source_zero i p))
  have h2 := HasFDerivAt.comp (g := fun y => F.coordInv i (p, y)) (0 : E4)
    (show HasFDerivAt (fun y => F.coordInv i (p, y))
      (fderiv ℝ (fun y => F.coordInv i (p, y)) (F.middle i p))
      (F.view.toFun (p, F.place i p + spaceTime 0)) by
        simpa [(F.place_spec i p).2] using hf) h1
  have h3 : HasFDerivAt (fun x => F.chartMap i (p, x)) (linearPart (F.chartMap i) p) 0 :=
    HasFDerivAt.comp (g := F.chartMap i) (0 : E4)
      (((F.contDiffOn_chartMap i).contDiffAt ((F.isOpen_chartDom i).mem_nhds
        (F.mem_chartDom_zero i p))).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p 0)
  exact h3.unique h2

theorem injective_linearPart (i : ι) (p : P) : Injective (linearPart (F.chartMap i) p) := by
  rw [F.linearPart_chartMap, ← F.coneLinear_coe]
  exact (F.coneLinear i p).injective

end BallFrame

/-- A vector that leaves the sphere of a ball leaves it in the coordinates too. -/
theorem BallFrame.inner_coordInv_ball (F : BallFrame P D) (i : ι) (p : P) {u b a : E4}
    (hu : ‖u‖ = 1) (hb : ‖b‖ = 1) (hub : (D.ball i).toFun b = F.coord i (p, u))
    (hne : ⟪b, a⟫ ≠ 0) :
    ⟪u, fderiv ℝ (fun x => F.coordInv i (p, x)) ((D.ball i).toFun b)
      (fderiv ℝ (D.ball i).toFun b a)⟫ ≠ 0 := by
  obtain ⟨U, V, f, hU, hUc, -, -, hbs, -, hfb, -, hdf, -⟩ := exists_ballInverse (D.ball i)
  have hsrc := F.mem_source' i p u hu.le
  have hy : (p, (D.ball i).toFun b) ∈ (F.chart i).target := hub ▸ F.mem_target i hsrc
  have hbU : b ∈ U := hUc (mem_closedBall_zero_iff.2 hb.le)
  have hdb : HasFDerivAt (D.ball i).toFun (fderiv ℝ (D.ball i).toFun b) b :=
    ((hbs.contDiffAt (hU.mem_nhds hbU)).differentiableAt (by simp)).hasFDerivAt
  have hg := (F.hasFDerivAt_coordInv i hy).comp b hdb
  set dg := (fderiv ℝ (fun x => F.coordInv i (p, x)) ((D.ball i).toFun b)).comp
    (fderiv ℝ (D.ball i).toFun b)
  have hgb : F.coordInv i (p, (D.ball i).toFun b) = u := by rw [hub, F.coordInv_coord i hsrc]
  have horth : ∀ v, ⟪b, v⟫ = 0 → ⟪u, dg v⟫ = 0 := fun v hv => by
    set γ : ℝ → E4 := fun t => ‖b + t • v‖⁻¹ • (b + t • v)
    have hb0 : b ≠ 0 := fun h => by simp [h] at hb
    have hline : HasDerivAt (fun t : ℝ => b + t • v) v 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)).const_add b
    have hN : HasFDerivAt (fun x : E4 => ‖x‖⁻¹ • x) _ b :=
      ((hasDerivAt_inv (norm_ne_zero_iff.2 hb0)).comp_hasFDerivAt b
        (hasFDerivAt_norm_of_ne hb0)).smul (hasFDerivAt_id b)
    have hγ : HasDerivAt γ v 0 := (hN.comp_hasDerivAt_of_eq 0 hline (by simp)).congr_deriv (by
      simp [hv, hb])
    have hγ0 : γ 0 = b := by simp [γ, hb]
    have hcomp := hg.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
    have hev : ∀ᶠ t : ℝ in 𝓝 0, b + t • v ≠ 0 :=
      hline.continuousAt.eventually_ne (by simpa using hb0)
    have hone : ∀ᶠ t : ℝ in 𝓝 0, ‖F.coordInv i (p, (D.ball i).toFun (γ t))‖ ^ 2 = 1 :=
      hev.mono fun t ht => by
        have hγt : ‖γ t‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ht)]
        set u' := (F.sphereCoord i p).symm ⟨γ t, mem_sphere_zero_iff_norm.2 hγt⟩
        have he : F.coord i (p, (u' : E4)) = (D.ball i).toFun (γ t) := by
          refine (F.chart_sphere' i p u').trans ?_
          simp [u', Ball.sphereMap]
        have hu' := mem_sphere_zero_iff_norm.1 u'.2
        rw [← he, F.coordInv_coord i (F.mem_source' i p _ hu'.le), hu', one_pow]
    have h0 := hcomp.norm_sq.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hone)
    simp only [comp_apply, hγ0, hgb] at h0
    simpa [dg] using h0
  intro h0
  have hall : ∀ v, ⟪u, dg v⟫ = 0 := fun v => by
    have h1 := horth (v - (⟪b, v⟫ / ⟪b, a⟫) • a) (by
      rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hne, sub_self])
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right] at h1
    simp only [dg, ContinuousLinearMap.comp_apply] at h1 ⊢
    rwa [h0, mul_zero, sub_zero] at h1
  have hdbs : Surjective (fderiv ℝ (D.ball i).toFun b) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (D.ball i).toFun b).toLinearMap) rfl).1
        fun v w h => by
          have h' := congrArg (fderiv ℝ f ((D.ball i).toFun b)) h
          simpa [hdf b hbU] using h'
  obtain ⟨v, hv⟩ := hdbs (fderiv ℝ (fun x => F.coord i (p, x)) u u)
  have h1 := hall v
  simp only [dg, ContinuousLinearMap.comp_apply, hv, hub, F.fderiv_coordInv_coord i hsrc] at h1
  rw [real_inner_self_eq_norm_sq, hu] at h1
  norm_num at h1

/-- A width of collars and radii of straightening for a frame and twists. -/
structure ConeSetup (F : BallFrame P D) (Tw : ι → Twist P) where
  /-- The width. -/
  width : P → ℝ
  /-- It serves. -/
  isWidth' : IsCollarWidth F width
  /-- The radii. -/
  radius : ι → P → ℝ
  /-- They serve to straighten. -/
  isRadius' : ∀ i, IsStraightRadius (F.chartMap i) (F.chartDom i) (radius i)

/-- **Setups exist.** -/
theorem exists_coneSetup [FiniteDimensional ℝ P] (F : BallFrame P D) (Tw : ι → Twist P) :
    Nonempty (ConeSetup F Tw) := by
  obtain ⟨w, hw⟩ := exists_collarWidth F
  choose ρ hρ using fun i => exists_straightRadius (F.isOpen_chartDom i) (F.mem_chartDom_zero i)
    (F.contDiffOn_chartMap i) (F.chartMap_zero i) (F.injective_linearPart i)
  exact ⟨⟨w, hw, ρ, hρ⟩⟩

namespace ConeSetup

variable {F : BallFrame P D} {Tw : ι → Twist P} (X : ConeSetup F Tw)

/-- The vector from a place to a point of space-time. -/
def offset (F : BallFrame P D) (i : ι) (q : P × (R3 × ℝ)) : E4 :=
  spaceTime.symm (q.2 - F.place i q.1)

/-- The straightened view after the spun twist. -/
def straightMap (i : ι) (q : P × (R3 × ℝ)) : E4 :=
  straight (F.chartMap i) (X.radius i) (q.1, spin (Tw i) (X.radius i) (q.1, offset F i q))

/-- The point is near the place over the centre of a ball. -/
def IsNear (i : ι) (q : P × (R3 × ℝ)) : Prop := ‖offset F i q‖ < X.radius i q.1

/-- The points that are no places over centres. -/
def IsOff (F : BallFrame P D) (q : P × (R3 × ℝ)) : Prop := ∀ i, q.2 ≠ F.place i q.1

theorem place_add_offset (i : ι) (q : P × (R3 × ℝ)) :
    F.place i q.1 + spaceTime (offset F i q) = q.2 := by
  simp [offset]

theorem offset_ne_zero {i : ι} {q : P × (R3 × ℝ)} (h : q.2 ≠ F.place i q.1) :
    offset F i q ≠ 0 := fun e => h (by simpa [offset, sub_eq_zero] using e)

theorem contDiff_offset (i : ι) : ContDiff ℝ ∞ (offset F i) :=
  spaceTime.symm.contDiff.comp (contDiff_snd.sub ((F.contDiff_placeOf i).comp contDiff_fst))

theorem isOpen_isNear (i : ι) : IsOpen {q | X.IsNear i q} :=
  isOpen_lt (contDiff_offset i).continuous.norm
    ((X.isRadius' i).contDiff.continuous.comp continuous_fst)

/-- Near a place the view is deep inside the coordinates of the ball. -/
theorem view_of_near {i : ι} {q : P × (R3 × ℝ)} (h : X.IsNear i q) :
    (q.1, F.view.toFun q) ∈ collarDom F X.width i ∧
      ‖F.coordInv i (q.1, F.view.toFun q)‖ < 1 / 4 ∧
      F.coordInv i (q.1, F.view.toFun q) = F.chartMap i (q.1, offset F i q) := by
  have e : F.seen i (q.1, offset F i q) = (q.1, F.view.toFun q) := by
    rw [BallFrame.seen, place_add_offset]
  have h1 := ((X.isRadius' i).mem q.1 (offset F i q) h.le).1
  have h2 := ((X.isRadius' i).small q.1 (offset F i q) h.le).1
  rw [e] at h1
  rw [BallFrame.chartMap, e] at h2 ⊢
  exact ⟨⟨h1, by linarith [X.isWidth'.pos q.1]⟩, h2, rfl⟩

theorem eq_of_isNear {i j : ι} {q : P × (R3 × ℝ)} (hi : X.IsNear i q) (hj : X.IsNear j q) :
    i = j :=
  X.isWidth'.eq_of_mem (X.view_of_near hi).1 (X.view_of_near hj).1

theorem norm_straightMap_lt {i : ι} {q : P × (R3 × ℝ)} (h : X.IsNear i q) :
    ‖X.straightMap i q‖ < 1 / 4 :=
  (X.isRadius' i).norm_straight_lt (by rw [norm_spin]; exact h.le)

theorem straightMap_ne_zero {i : ι} {q : P × (R3 × ℝ)} (h : X.IsNear i q)
    (hq : q.2 ≠ F.place i q.1) : X.straightMap i q ≠ 0 :=
  (X.isRadius' i).straight_ne_zero (F.isOpen_chartDom i) (F.contDiffOn_chartMap i)
    (by rw [norm_spin]; exact h.le) (spin_ne_zero _ _ (offset_ne_zero hq))
    (F.chartMap_zero i q.1)

theorem straightMap_coord_mem {i : ι} {q : P × (R3 × ℝ)} (h : X.IsNear i q) :
    (q.1, F.coord i (q.1, X.straightMap i q)) ∈ collarDom F X.width i :=
  X.isWidth'.coord_mem (by linarith [X.norm_straightMap_lt h, X.isWidth'.pos q.1])

theorem straightMap_mem_source {i : ι} {q : P × (R3 × ℝ)} (h : X.IsNear i q) :
    (q.1, X.straightMap i q) ∈ (F.chart i).source :=
  F.mem_source' i q.1 _ (by linarith [X.norm_straightMap_lt h])

open Classical in
/-- The view, straightened after the twists near the places. -/
def bent (q : P × (R3 × ℝ)) : E4 :=
  if h : ∃ i, X.IsNear i q then F.coord h.choose (q.1, X.straightMap h.choose q)
  else F.view.toFun q

theorem bent_of_near {i : ι} {q : P × (R3 × ℝ)} (h : X.IsNear i q) :
    X.bent q = F.coord i (q.1, X.straightMap i q) := by
  have h' : ∃ j, X.IsNear j q := ⟨i, h⟩
  rw [bent, dif_pos h']
  obtain rfl := X.eq_of_isNear h'.choose_spec h
  rfl

/-- Away from the inner parts of the balls round the places the view is not bent. -/
theorem bent_of_far {q : P × (R3 × ℝ)}
    (h : ∀ i, 3 * X.radius i q.1 ≤ 4 * ‖offset F i q‖) : X.bent q = F.view.toFun q := by
  by_cases h' : ∃ i, X.IsNear i q
  · obtain ⟨i, hi⟩ := h'
    obtain ⟨hm, -, he⟩ := X.view_of_near hi
    have hs : X.straightMap i q = F.chartMap i (q.1, offset F i q) := by
      rw [straightMap, spin_of_ge ((X.isRadius' i).pos q.1) (h i)]
      exact (X.isRadius' i).straight_of_ge (h i)
    rw [X.bent_of_near hi, hs, ← he, F.coord_coordInv i hm.1]
  · exact dif_neg h'

/-- **The map into the region.** -/
def coneMap (q : P × (R3 × ℝ)) : E4 := collapse F X.width (q.1, X.bent q)

/-- Near a place it is the direction of the straightened view. -/
theorem coneMap_of_near {i : ι} {q : P × (R3 × ℝ)} (h : X.IsNear i q) :
    X.coneMap q = F.coord i (q.1, ‖X.straightMap i q‖⁻¹ • X.straightMap i q) := by
  rw [coneMap, X.bent_of_near h, X.isWidth'.collapse_eq (X.straightMap_coord_mem h),
    F.coordInv_coord i (X.straightMap_mem_source h),
    radialPush_of_le (X.isWidth'.pos q.1) (by linarith [X.norm_straightMap_lt h])]

/-- Away from the places it is the collapsed view. -/
theorem coneMap_of_far {q : P × (R3 × ℝ)} (h : ∀ i, ¬ X.IsNear i q) :
    X.coneMap q = collapse F X.width (q.1, F.view.toFun q) := by
  rw [coneMap, bent, dif_neg (not_exists.2 h)]

theorem bent_ne_middle {q : P × (R3 × ℝ)} (hq : IsOff F q) (j : ι) :
    X.bent q ≠ F.middle j q.1 := by
  intro he
  by_cases h : ∃ i, X.IsNear i q
  · obtain ⟨i, hi⟩ := h
    rw [X.bent_of_near hi] at he
    obtain rfl := X.isWidth'.eq_of_mem (X.straightMap_coord_mem hi)
      (he ▸ X.isWidth'.coord_zero_mem j q.1)
    have he' := congrArg (fun y => F.coordInv i (q.1, y)) he
    simp only [F.coordInv_coord i (X.straightMap_mem_source hi), BallFrame.middle,
      F.coordInv_coord i (F.mem_source_zero i q.1)] at he'
    exact X.straightMap_ne_zero hi (hq i) he'
  · rw [bent, dif_neg h] at he
    refine hq j ?_
    have hlt : q.2.2 < 0 := (F.view.norm_lt_one_iff q.1 q.2).1 (by
      show ‖F.view.toFun q‖ < 1
      rw [he]
      exact F.norm_middle_lt j q.1)
    rw [BallFrame.place, ← he]
    exact (F.view.place_apply' q.1 q.2 hlt).symm

theorem norm_bent_le (q : P × (R3 × ℝ)) : ‖X.bent q‖ ≤ 1 := by
  by_cases h : ∃ i, X.IsNear i q
  · obtain ⟨i, hi⟩ := h
    rw [X.bent_of_near hi]
    exact (X.isWidth'.norm_lt (X.straightMap_coord_mem hi)).le
  · rw [bent, dif_neg h]
    exact F.view.norm_le_one q.1 q.2

theorem coneMap_mem {q : P × (R3 × ℝ)} (hq : IsOff F q) : X.coneMap q ∈ diagramRegion D :=
  X.isWidth'.collapse_mem (X.norm_bent_le q) (X.bent_ne_middle hq)

theorem contDiffAt_straightMap {i : ι} {q : P × (R3 × ℝ)} (h : X.IsNear i q)
    (hq : q.2 ≠ F.place i q.1) : ContDiffAt ℝ ∞ (X.straightMap i) q :=
  ((X.isRadius' i).contDiffAt_straight (F.isOpen_chartDom i) (F.contDiffOn_chartMap i)
    (p := q.1) (v := spin (Tw i) (X.radius i) (q.1, offset F i q))
    (by rw [norm_spin]; exact h) (F.mem_chartDom_zero i)).comp q
      (f := fun x => (x.1, spin (Tw i) (X.radius i) (x.1, offset F i x)))
      (contDiffAt_fst.prodMk ((contDiffAt_spin (X.isRadius' i).contDiff (X.isRadius' i).pos
        (offset_ne_zero hq)).comp q (f := fun x => (x.1, offset F i x))
          (contDiffAt_fst.prodMk (contDiff_offset i).contDiffAt)))

theorem eventually_far {q : P × (R3 × ℝ)} (h : ∀ i, ¬ X.IsNear i q) :
    ∀ᶠ x in 𝓝 q, ∀ i, 3 * X.radius i x.1 ≤ 4 * ‖offset F i x‖ := by
  refine eventually_all.2 fun i => ?_
  refine ((continuous_const.mul ((X.isRadius' i).contDiff.continuous.comp
    continuous_fst)).continuousAt.eventually_lt (continuous_const.mul
      (contDiff_offset i).continuous.norm).continuousAt ?_).mono fun x hx => le_of_lt hx
  show 3 * X.radius i q.1 < 4 * ‖offset F i q‖
  linarith [not_lt.1 (h i), (X.isRadius' i).pos q.1]

theorem contDiffAt_bent {q : P × (R3 × ℝ)} (hq : IsOff F q) : ContDiffAt ℝ ∞ X.bent q := by
  by_cases h : ∃ i, X.IsNear i q
  · obtain ⟨i, hi⟩ := h
    exact ((F.contDiffAt_coord i (X.straightMap_mem_source hi)).comp q
      (f := fun x : P × (R3 × ℝ) => (x.1, X.straightMap i x))
        (contDiffAt_fst.prodMk (X.contDiffAt_straightMap hi (hq i)))).congr_of_eventuallyEq
        (eventually_of_mem ((X.isOpen_isNear i).mem_nhds hi) fun x hx => X.bent_of_near hx)
  · exact F.view.contDiff'.contDiffAt.congr_of_eventuallyEq
      ((X.eventually_far (not_exists.1 h)).mono fun x hx => X.bent_of_far hx)

theorem contDiffAt_coneMap {q : P × (R3 × ℝ)} (hq : IsOff F q) :
    ContDiffAt ℝ ∞ X.coneMap q :=
  (X.isWidth'.contDiffAt_collapse (X.bent_ne_middle hq)).comp q
    (contDiffAt_fst.prodMk (X.contDiffAt_bent hq))

/-- Near a place the differential reaches the tangent space of the sphere of the ball. -/
theorem exists_fderiv_near {i : ι} {p : P} {z : R3 × ℝ} (h : X.IsNear i (p, z))
    (hz : z ≠ F.place i p) {w : E4}
    (hw : ⟪‖X.straightMap i (p, z)‖⁻¹ • X.straightMap i (p, z),
      fderiv ℝ (fun x => F.coordInv i (p, x)) (X.coneMap (p, z)) w⟫ = 0) :
    ∃ v, fderiv ℝ (fun u => X.coneMap (p, u)) z v = w := by
  set y := X.straightMap i (p, z)
  have hy : y ≠ 0 := X.straightMap_ne_zero h hz
  set η := fderiv ℝ (fun x => F.coordInv i (p, x)) (X.coneMap (p, z)) w
  rw [real_inner_smul_left, mul_eq_zero] at hw
  have hyη : ⟪y, η⟫ = 0 := hw.resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hy))
  set v₀ := spin (Tw i) (X.radius i) (p, offset F i (p, z))
  have hv₀ : ‖v₀‖ < X.radius i p := by rw [norm_spin]; exact h
  obtain ⟨a, c, hac⟩ := (X.isRadius' i).exists_decomp (F.isOpen_chartDom i)
    (F.contDiffOn_chartMap i) hv₀ (spin_ne_zero _ _ (offset_ne_zero (q := (p, z)) hz))
    (F.chartMap_zero i p) (‖y‖ • η)
  obtain ⟨b, hb⟩ := (bijective_fderiv_spin (T := Tw i) (X.isRadius' i).contDiff
    (X.isRadius' i).pos (p := p) (offset_ne_zero (q := (p, z)) hz)).2 a
  have hS : HasFDerivAt (fun v => straight (F.chartMap i) (X.radius i) (p, v))
      (fderiv ℝ (fun v => straight (F.chartMap i) (X.radius i) (p, v)) v₀) v₀ :=
    (((((X.isRadius' i).contDiffAt_straight (F.isOpen_chartDom i) (F.contDiffOn_chartMap i)
      hv₀ (F.mem_chartDom_zero i))).differentiableAt (by simp)).comp
      (f := fun v => (p, v)) _ ((differentiableAt_const p).prodMk differentiableAt_id)).hasFDerivAt
  have hT : HasFDerivAt (fun v => spin (Tw i) (X.radius i) (p, v))
      (fderiv ℝ (fun v => spin (Tw i) (X.radius i) (p, v)) (offset F i (p, z)))
      (offset F i (p, z)) :=
    (((contDiffAt_spin (X.isRadius' i).contDiff (X.isRadius' i).pos
      (offset_ne_zero (q := (p, z)) hz)).differentiableAt (by simp)).comp
      (f := fun v => (p, v)) _ ((differentiableAt_const p).prodMk differentiableAt_id)).hasFDerivAt
  have hN : HasFDerivAt (fun x : E4 => ‖x‖⁻¹ • x)
      (fderiv ℝ (fun x : E4 => ‖x‖⁻¹ • x) y) y :=
    (((differentiableAt_id.norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul
      differentiableAt_id).hasFDerivAt
  have hu : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have hd := ((F.hasFDerivAt_coord i (F.mem_source' i p _ hu)).comp
    (f := fun x : E4 => ‖x‖⁻¹ • x) y hN).comp
    (f := fun u => X.straightMap i (p, u)) z
      (hS.comp (f := fun u : R3 × ℝ => spin (Tw i) (X.radius i) (p, offset F i (p, u))) z
        (hT.comp (f := fun u : R3 × ℝ => offset F i (p, u)) z
          (spaceTime.symm.hasFDerivAt.comp (f := fun u : R3 × ℝ => u - F.place i p) z
            ((hasFDerivAt_id z).sub_const _))))
  refine ⟨spaceTime b, ?_⟩
  rw [(hd.congr_of_eventuallyEq (f₁ := fun u => X.coneMap (p, u))
    (eventually_of_mem (((X.isOpen_isNear i).preimage
      (continuous_const.prodMk continuous_id)).mem_nhds h)
      fun u hu => X.coneMap_of_near hu)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  erw [hb]
  -- the direction map kills the ray and scales what is orthogonal to it
  have hdir : ∀ e, fderiv ℝ (fun x : E4 => ‖x‖⁻¹ • x) y e =
      ‖y‖⁻¹ • (e - (⟪y, e⟫ / ‖y‖ ^ 2) • y) := fun e => by
    have hd' : HasFDerivAt (fun x : E4 => ‖x‖⁻¹ • x) _ y :=
      ((hasDerivAt_inv (norm_ne_zero_iff.2 hy)).comp_hasFDerivAt y
        (hasFDerivAt_norm_of_ne hy)).smul (hasFDerivAt_id y)
    rw [hd'.fderiv]
    simp [smul_sub, smul_smul]
    module
  have hη : fderiv ℝ (fun x : E4 => ‖x‖⁻¹ • x) y
      (fderiv ℝ (fun v => straight (F.chartMap i) (X.radius i) (p, v)) v₀ a) = η := by
    have e1 := congrArg (fderiv ℝ (fun x : E4 => ‖x‖⁻¹ • x) y) hac
    have hkill : fderiv ℝ (fun x : E4 => ‖x‖⁻¹ • x) y y = 0 := by
      rw [hdir, real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))]
      simp
    rw [map_add, map_smul, map_smul] at e1
    erw [hkill, smul_zero, add_zero] at e1
    rw [hdir η, hyη] at e1
    simpa [smul_smul, norm_ne_zero_iff.2 hy] using e1
  erw [hη]
  have hm := F.mem_target i (F.mem_source' i p _ hu)
  have h2 := F.fderiv_coord_coordInv i hm w
  rw [F.coordInv_coord i (F.mem_source' i p _ hu)] at h2
  simp only [η]
  rw [X.coneMap_of_near h]
  exact h2

/-- **The differential is as large as the image allows.** -/
theorem exists_fderiv_coneMap {p : P} {z : R3 × ℝ} (hq : IsOff F (p, z)) {w : E4}
    (ho : ‖X.coneMap (p, z)‖ = 1 → ⟪X.coneMap (p, z), w⟫ = 0)
    (hi : ∀ i u, ‖u‖ = 1 → X.coneMap (p, z) = F.coord i (p, u) →
      ⟪u, fderiv ℝ (fun x => F.coordInv i (p, x)) (X.coneMap (p, z)) w⟫ = 0) :
    ∃ v, fderiv ℝ (fun u => X.coneMap (p, u)) z v = w := by
  by_cases h : ∃ i, X.IsNear i (p, z)
  · obtain ⟨i, h⟩ := h
    refine X.exists_fderiv_near h (hq i) (hi i _ ?_ (X.coneMap_of_near h))
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (X.straightMap_ne_zero h (hq i)))]
  · have hev : (fun u => X.coneMap (p, u)) =ᶠ[𝓝 z]
        fun u => collapse F X.width (p, F.view.toFun (p, u)) :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually
        (X.eventually_far (not_exists.1 h))).mono fun u hu => by
          show collapse F X.width (p, X.bent (p, u)) = _
          rw [X.bent_of_far (q := (p, u)) hu]
    have hN := F.view.hasFDerivAt p z
    have hne : ∀ j, F.view.toFun (p, z) ≠ F.middle j p :=
      (dif_neg h : X.bent (p, z) = F.view.toFun (p, z)) ▸ X.bent_ne_middle hq
    have hQ : X.coneMap (p, z) = collapse F X.width (p, F.view.toFun (p, z)) :=
      X.coneMap_of_far (not_exists.1 h)
    rw [hev.fderiv_eq]
    rcases lt_or_ge z.2 0 with ht | ht
    · obtain ⟨v, hv⟩ := X.isWidth'.exists_fderiv_collapse hne (v := w) (by
        intro i u hu he
        have := hi i u hu (hQ.trans he)
        rwa [hQ] at this)
      obtain ⟨a, ha⟩ := (F.view.bijective' p z ht).2 v
      refine ⟨a, ?_⟩
      rw [((((X.isWidth'.contDiffAt_collapse hne).differentiableAt (by simp)).comp
        (f := fun y => (p, y)) _ ((differentiableAt_const p).prodMk
          differentiableAt_id)).hasFDerivAt.comp (f := fun u => F.view.toFun (p, u)) z hN).fderiv
          (f := fun u => collapse F X.width (p, F.view.toFun (p, u)))]
      show fderiv ℝ (fun y => collapse F X.width (p, y)) (F.view.toFun (p, z))
        (fderiv ℝ (fun u => F.view.toFun (p, u)) z a) = w
      rw [ha, hv]
    · have hy := F.view.norm_eq_one p ht
      have hy' : (p, F.view.toFun (p, z)) ∉ innerCollar F X.width := fun hmem => by
        obtain ⟨i, hi, -⟩ := mem_iUnion.1 hmem
        exact (X.isWidth'.norm_lt hi).ne hy
      rw [X.isWidth'.collapse_of_far hy'] at hQ
      rw [hQ] at ho
      obtain ⟨a, ha⟩ := F.view.exists_horizontal p ht (ho hy)
      refine ⟨(a, 0), ?_⟩
      rw [Filter.EventuallyEq.fderiv_eq (f := fun u => F.view.toFun (p, u))
        (eventually_of_mem ((continuousAt_const.prodMk hN.continuousAt).preimage_mem_nhds
          (X.isWidth'.isClosed_innerCollar.isOpen_compl.mem_nhds hy'))
            fun u hu => X.isWidth'.collapse_of_far (x := (p, F.view.toFun (p, u))) hu)]
      exact ha

/-- **The map is transverse to the surface.** -/
theorem surjective_coneMap {p : P} {z : R3 × ℝ} (hq : IsOff F (p, z)) {U : Set E4}
    {e : E4 → ℝ × ℝ} (he : IsSurfaceEquation D.surface (diagramRegion D) U e)
    (hU : X.coneMap (p, z) ∈ U) (hS : X.coneMap (p, z) ∈ D.surface.carrier) :
    Surjective fun v => fderiv ℝ e (X.coneMap (p, z))
      (fderiv ℝ (fun u => X.coneMap (p, u)) z v) := by
  intro y
  set x := X.coneMap (p, z)
  have hin : ∀ i u, ‖u‖ = 1 → x = F.coord i (p, u) → ‖x‖ < 1 := fun i u hu hx =>
    hx ▸ (X.isWidth'.mem i p u (by linarith [X.isWidth'.pos p])).2
  suffices h : ∃ w, fderiv ℝ e x w = y ∧ (‖x‖ = 1 → ⟪x, w⟫ = 0) ∧
      ∀ i u, ‖u‖ = 1 → x = F.coord i (p, u) →
        ⟪u, fderiv ℝ (fun x => F.coordInv i (p, x)) x w⟫ = 0 by
    obtain ⟨w, hwy, ho, hi⟩ := h
    obtain ⟨v, hv⟩ := X.exists_fderiv_coneMap hq ho hi
    exact ⟨v, by simp [hv, hwy]⟩
  by_cases h1 : ‖x‖ = 1
  · obtain ⟨f, hf, hfx, hne⟩ := exists_frame_outer D hS h1
    obtain ⟨w, hw, hwy⟩ := he.exists_preimage_mem_ker (ℓ := innerSL ℝ x) hf (hfx ▸ hS)
      (hfx ▸ hU) (by rwa [innerSL_apply_apply]) y
    rw [hfx] at hwy
    exact ⟨w, hwy, fun _ => hw, fun i u hu hx => absurd h1 (hin i u hu hx).ne⟩
  · by_cases h2 : ∃ i u, ‖u‖ = 1 ∧ x = F.coord i (p, u)
    · obtain ⟨i, u, hu, hx⟩ := h2
      set b : E4 := (F.sphereCoord i p ⟨u, mem_sphere_zero_iff_norm.2 hu⟩ : E4)
      have hb : ‖b‖ = 1 := mem_sphere_zero_iff_norm.1 (F.sphereCoord i p _).2
      have hxb : x = (D.ball i).toFun b :=
        hx.trans (F.chart_sphere' i p ⟨u, mem_sphere_zero_iff_norm.2 hu⟩)
      obtain ⟨f, hf, hfx, a, hne, hfa⟩ := exists_frame_inner D hb (hxb ▸ hS)
      rw [← hxb] at hfx
      have hℓ := F.inner_coordInv_ball i p hu hb (hxb.symm.trans hx) hne
      rw [← hxb, ← hfa] at hℓ
      obtain ⟨w, hw, hwy⟩ := he.exists_preimage_mem_ker
        (ℓ := (innerSL ℝ u).comp (fderiv ℝ (fun x => F.coordInv i (p, x)) x)) hf (hfx ▸ hS)
        (hfx ▸ hU) (by rwa [ContinuousLinearMap.comp_apply, innerSL_apply_apply]) y
      rw [hfx] at hwy
      refine ⟨w, hwy, fun h => absurd h h1, fun j v hv hxv => ?_⟩
      obtain rfl : i = j := by_contra fun hne => X.isWidth'.apart i j p u v hne
        (by linarith [X.isWidth'.pos p]) (by linarith [X.isWidth'.pos p]) (hx.symm.trans hxv)
      have huv := congrArg (fun z => F.coordInv i (p, z)) (hxv.symm.trans hx)
      simp only [F.coordInv_coord i (F.mem_source' i p v hv.le),
        F.coordInv_coord i (F.mem_source' i p u hu.le)] at huv
      subst huv
      exact hw
    · obtain ⟨w, hwy⟩ := he.surjective x hU hS y
      exact ⟨w, hwy, fun h => absurd h h1, fun i u hu hx => absurd ⟨i, u, hu, hx⟩ h2⟩

end ConeSetup

end Lasagna.GlTwo

end
