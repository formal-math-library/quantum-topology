/-
Ribbons in the middle plane of the unit ball.
-/
import Canon.DefectTQFT.Proofs.FRS.DrawingFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutFigures
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.BallColumn
import Canon.Lemmas.FurtherNotions.SurfaceGluing.HookDrawing
import Canon.Lemmas.RibbonGraph.Replace

/-!
# Ribbons in the middle plane of the ball

Two drawings of two bands, continued in a column of the ball and then along its axis, are compared
with the axis itself and with its image under the bending.

## Main definitions

* `FurtherNotions.SurfaceGluing.ray b`: half of the axis.
* `FurtherNotions.SurfaceGluing.flatRibbon I γ X`: a ribbon in the plane `y = 0`.

## Main results

* `FurtherNotions.SurfaceGluing.prong_ribbons`: both bands on one coupon run along the axis.
* `FurtherNotions.SurfaceGluing.hook_ribbons`: the cup with a coupon on its leg is the bent axis.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter DefectTQFT.FRS DefectTQFT.RT
open DGGPR.Spanning (column columnSlab columnSlab_subset_column shift)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

/-- Half of the axis of the ball. -/
def ray (b : Bool) (r : ℝ) : ℝ × ℝ × ℝ :=
  (0, 0, side b * r)

theorem hasDerivAt_ray (b : Bool) (r : ℝ) : HasDerivAt (ray b) (0, 0, side b) r := by
  have h : HasDerivAt (fun r : ℝ => side b * r) (side b) r := by
    simpa using (hasDerivAt_id r).const_mul (side b)
  exact (hasDerivAt_const r _).prodMk ((hasDerivAt_const r _).prodMk h)

theorem differentiable_ray (b : Bool) : Differentiable ℝ (ray b) := fun r =>
  (hasDerivAt_ray b r).differentiableAt

variable {C : Type u} [Category.{v} C]

/-- The ribbon along a curve in the plane `y = 0`, framed by the direction of `y`. -/
def flatRibbon (I : Set ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (X : C) : Figure C :=
  curveFigureOn I γ (fun _ => (0, 1, 0)) 1 X

/-- The ribbon depends on the curve only up to a change of parameter. -/
theorem flatRibbon_change {I : Set ℝ} {γ g : ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ s ∈ I, ∃ m > 0, HasDerivAt φ m s) (hg : Differentiable ℝ g)
    (h : ∀ s ∈ I, γ =ᶠ[𝓝 s] g ∘ φ) (X : C) : flatRibbon I γ X = flatRibbon (φ '' I) g X :=
  LatticeConjectures.Skein.curveFigureOn_eq_of_change rfl X fun s hs => by
    obtain ⟨m, hm, hd⟩ := hφ s hs
    refine ⟨(h s hs).eq_of_nhds, ⟨m, by simpa using hm, ?_⟩, 1, one_pos, (one_smul _ _).symm⟩
    rw [(h s hs).deriv_eq]
    exact ((hg (φ s)).hasDerivAt.scomp s hd).deriv

/-- The points of the ribbons along the axis. -/
theorem mem_rays {J : Set ℝ} {c : Bool → C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (⨆ b, flatRibbon J (ray b) (c b)).1 ↔ ∃ b : Bool, ∃ r ∈ J, ∃ a > (0 : ℝ), ∃ d > (0 : ℝ),
      ∃ x : ℝ, z.1 = (0, 0, side b * r) ∧ z.2.2.2 = c b ∧ z.2.1 = (0, 0, a * side b) ∧
        z.2.2.1 = (0, d, x) := by
  simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion]
  refine exists_congr fun b => exists_congr fun r => and_congr_right fun _ => ?_
  have hs : side b * side b = 1 := by cases b <;> norm_num [side]
  rw [(hasDerivAt_ray b r).deriv]
  constructor
  · rintro ⟨a, ha, d, hd, x, rfl⟩
    exact ⟨a, ha, d, hd, x * side b, rfl, rfl, by simp, by simp⟩
  · obtain ⟨p, τ, n, X⟩ := z
    rintro ⟨a, ha, d, hd, x, rfl, rfl, rfl, rfl⟩
    refine ⟨a, ha, d, hd, x * side b, Prod.ext rfl (Prod.ext (by simp) (Prod.ext ?_ rfl))⟩
    simp [mul_assoc, hs]

/-- Two consecutive parts of the axis. -/
theorem rays_union (I J : Set ℝ) (c : Bool → C) :
    (⨆ b, flatRibbon (I ∪ J) (ray b) (c b)) =
      (⨆ b, flatRibbon I (ray b) (c b)) ⊔ ⨆ b, flatRibbon J (ray b) (c b) := by
  simp only [flatRibbon, curveFigureOn_union, iSup_sup_eq]

/-- A ribbon in the middle plane of the column becomes one in the plane `y = 0`. -/
theorem map_columnTurn {I : Set ℝ} {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    (h1 : ∀ s ∈ I, (γ s).1 = 1 / 2) (h0 : ∀ s ∈ I, -1 < (γ s).2.2) (X : C) :
    (curveFigureOn I γ (fun _ => (1, 0, 0)) 1 X).map columnTurn =
      flatRibbon I (columnTurn ∘ γ) X := by
  rw [curveFigureOn_map (contDiff_columnTurn.differentiable (by simp)) hγ]
  refine LatticeConjectures.Skein.curveFigureOn_eq_of_change (image_id I) X fun s hs =>
    ⟨rfl, ⟨1, by norm_num, (one_smul _ _).symm⟩, columnRadius (γ s).2.2 / 2, ?_, ?_⟩
  · have := h0 s hs
    simp only [columnRadius]
    linarith
  · have h2 : γ s = (1 / 2, (γ s).2.1, (γ s).2.2) := Prod.ext (h1 s hs) rfl
    rw [h2, fderiv_columnTurn_mid]
    simp

/-- Over its feet the column runs along the axis. -/
theorem columnTurn_foot (t : ℝ) : columnTurn (1 / 2, feet 0, t) = ray false (columnRadius t) ∧
    columnTurn (1 / 2, feet 1, t) = ray true (columnRadius t) := by
  have h0 : π * (5 * feet 0 - 1) / 3 = 0 := by norm_num [feet]
  have h1 : π * (5 * feet 1 - 1) / 3 = π := by norm_num [feet]
  rw [columnTurn_mid, columnTurn_mid, h0, h1]
  simp [ray, side]

theorem hasDerivAt_columnRadius (t : ℝ) : HasDerivAt columnRadius (1 / 8) t := by
  have h := (((hasDerivAt_id t).const_mul 4).const_add 5).div_const 32
  exact (h : HasDerivAt columnRadius _ t).congr_deriv (by norm_num)

/-- The continued bands. -/
theorem map_feet (U U' : C) : (⨆ i, curveFigureOn (Ico 1 2) (fun t => (1 / 2, feet i, t))
      (fun _ => (1, 0, 0)) 1 (![U, U'] i)).map columnTurn =
    ⨆ b : Bool, flatRibbon (Ico (9 / 32) (13 / 32)) (ray b) (if b then U' else U) := by
  have himg : columnRadius '' Ico 1 2 = Ico (9 / 32) (13 / 32) := by
    rw [ContinuousOn.image_Ico_of_strictMonoOn (by norm_num)
      (fun t _ => (hasDerivAt_columnRadius t).continuousAt.continuousWithinAt)
      fun s _ t _ h => by simp only [columnRadius]; linarith]
    norm_num [columnRadius]
  have key : ∀ (i : Fin 2) (b : Bool) (X : C),
      (∀ t, columnTurn (1 / 2, feet i, t) = ray b (columnRadius t)) →
      (curveFigureOn (Ico 1 2) (fun t => (1 / 2, feet i, t)) (fun _ => (1, 0, 0)) 1 X).map
        columnTurn = flatRibbon (Ico (9 / 32) (13 / 32)) (ray b) X := fun i b X h => by
    rw [map_columnTurn (by fun_prop) (fun _ _ => rfl) (fun t ht => by
      show -1 < t; linarith [ht.1]), ← himg]
    exact flatRibbon_change (fun t _ => ⟨_, by norm_num, hasDerivAt_columnRadius t⟩)
      (differentiable_ray b) (fun t _ => Eventually.of_forall h) X
  rw [Figure.map_iSup, iSup_fin_two, iSup_bool_eq, sup_comm]
  exact congrArg₂ _ (key 1 true U' fun t => (columnTurn_foot t).2)
    (key 0 false U fun t => (columnTurn_foot t).1)

variable [MonoidalCategory C] [RightRigidCategory C] {U U' : C}

/-- The ribbons of a flat drawing with two ends on the top face, in the column. -/
theorem drawingColumn_fst {D : Diagram Boundary.empty (feetEnds U U')} (hD : D.IsFlat) :
    (drawingColumn Boundary.empty (feetEnds U U') D.figure).1 =
      ((⨆ r, curveFigureOn (Icc 0 1) (D.strand r) (fun _ => (1, 0, 0)) 1 (D.colouring.ribbon r)) ⊔
        ⨆ i, curveFigureOn (Ico 1 2) (fun t => (1 / 2, feet i, t)) (fun _ => (1, 0, 0)) 1
          (![U, U'] i)).1 := by
  have hsh : ∀ p, fderiv ℝ (shift 1) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun p => by
    have h : shift 1 = fun p => p + (0, 0, 1) := funext fun p => by simp [shift, Prod.ext_iff]
    rw [h, fderiv_add_const, fderiv_fun_id]
  have hder : ∀ x y t : ℝ, deriv (fun t => (x, y, t)) t = (0, 0, 1) := fun x y t =>
    ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))).deriv
  ext z
  simp only [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, mem_union, mem_iUnion]
  constructor
  · rintro ⟨(⟨z', ⟨a, ha, -⟩, -⟩ | ⟨r, s, hs, a, ha, b, hb, c, rfl⟩) |
      ⟨_, ⟨_, ⟨i, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩, hz⟩
    · exact ha.elim
    · refine Or.inl ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      rw [hD.dir, hD.framing]
      rfl
    · refine Or.inr ⟨i, t + 1, ⟨by linarith [ht.1], hz.2.2⟩, x, hx, y, hy, w, ?_⟩
      simp [hder, hsh, shift, outward]
  · rintro (⟨r, s, hs, a, ha, b, hb, c, rfl⟩ | ⟨i, t, ht, x, hx, y, hy, w, rfl⟩)
    · have h := D.strand_mem_closedCube r hs
      refine ⟨Or.inl (Or.inr ⟨r, s, hs, a, ha, b, hb, c, ?_⟩), h.1, by linarith [h.2.1],
        by linarith [h.2.2]⟩
      rw [hD.dir, hD.framing]
      rfl
    · have h := feet_mem i
      refine ⟨Or.inr ⟨((1 / 2, feet i, t - 1), (0, 0, x * outward true), (y * 1, y * 0, w),
        ![U, U'] i), ⟨_, ⟨i, rfl⟩, t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x, hx, y, hy, w,
          rfl⟩, ?_⟩, ⟨⟨by norm_num, by norm_num⟩, h.1.le, h.2.le⟩, by
            show -1 < t; linarith [ht.1], ht.2⟩
      simp [hder, hsh, shift, outward]

/-- **Both bands on one coupon run along the axis.** -/
theorem prong_ribbons (f : 𝟙_ C ⟶ U ⊗ U') :
    ((drawingColumn Boundary.empty (feetEnds U U') (prongDrawing f).figure).map columnTurn).1 =
      (⨆ b : Bool, flatRibbon (Ico (1 / 4) (13 / 32)) (ray b) (if b then U' else U)).1 := by
  have hφ : ∀ s : ℝ, HasDerivAt (fun s => columnRadius (quadHeight 30 10 0 s / 40)) (1 / 32) s :=
    fun s => by
      have h := ((hasDerivAt_id s).add_const 8).div_const 32
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
      simp only [columnRadius, quadHeight, id]
      ring
  have himg : (fun s => columnRadius (quadHeight 30 10 0 s / 40)) '' Icc 0 1 =
      Icc (1 / 4) (9 / 32) := by
    rw [ContinuousOn.image_Icc_of_monotoneOn (by norm_num)
      (fun s _ => (hφ s).continuousAt.continuousWithinAt)
      fun s _ t _ h => by simp only [columnRadius, quadHeight]; linarith]
    norm_num [columnRadius, quadHeight]
  have key : ∀ (i : Fin 2) (b : Bool) (X : C),
      (∀ t, columnTurn (1 / 2, feet i, t) = ray b (columnRadius t)) →
      (curveFigureOn (Icc 0 1) ((prongDrawing f).strand i) (fun _ => (1, 0, 0)) 1 X).map
        columnTurn = flatRibbon (Icc (1 / 4) (9 / 32)) (ray b) X := fun i b X h => by
    have hst : (prongDrawing f).strand i = fun s => (1 / 2, feet i, quadHeight 30 10 0 s / 40) :=
      funext fun s => ((prongDrawing_isGridDrawing f).strand_eq i s).trans
        (Prod.ext rfl (Prod.ext (mul_div_cancel_left₀ _ (by norm_num)) rfl))
    rw [map_columnTurn (((prongDrawing f).strand_contDiff i).differentiable (by simp))
      (fun s _ => by rw [hst]) (fun s hs => by
        rw [hst]
        simp only [quadHeight]
        linarith [hs.1]), ← himg]
    exact flatRibbon_change (fun s _ => ⟨_, by norm_num, hφ s⟩) (differentiable_ray b)
      (fun s _ => Eventually.of_forall fun s => by
        rw [Function.comp_apply, hst]
        exact h _) X
  have h1 : (⨆ r, curveFigureOn (Icc 0 1) ((prongDrawing f).strand r) (fun _ => (1, 0, 0)) 1
      ((prongDrawing f).colouring.ribbon r)).map columnTurn =
      ⨆ b : Bool, flatRibbon (Icc (1 / 4) (9 / 32)) (ray b) (if b then U' else U) := by
    rw [Figure.map_iSup, iSup_bool_eq, sup_comm]
    refine (iSup_fin_two _).trans ?_
    exact congrArg₂ _ (key 0 false U fun t => (columnTurn_foot t).1)
      (key 1 true U' fun t => (columnTurn_foot t).2)
  have hI : Icc (1 / 4 : ℝ) (9 / 32) ∪ Ico (9 / 32) (13 / 32) = Ico (1 / 4) (13 / 32) :=
    Icc_union_Ico_eq_Ico (by norm_num) (by norm_num)
  rw [← hI, rays_union, ← h1, ← map_feet U U', ← Figure.map_sup]
  exact congrArg (image _) (drawingColumn_fst (prongDrawing_isGridDrawing f).isFlat)

/-! ### The bent axis -/

/-- The part of the bent axis that turns around the origin. -/
def arm (z : ℝ) : ℝ × ℝ × ℝ :=
  (armRadius z * Real.sin (armAngle z), 0, -(armRadius z * Real.cos (armAngle z)))

theorem differentiable_arm : Differentiable ℝ arm := by
  have h1 := contDiff_armRadius.differentiable (by simp)
  have h2 := contDiff_armAngle.differentiable (by simp)
  exact (h1.mul h2.sin).prodMk ((differentiable_const _).prodMk (h1.mul h2.cos).neg)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A ribbon along the axis is bent with the axis. -/
theorem map_ray {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Differentiable ℝ Φ)
    (hb : ∀ z, Φ =ᶠ[𝓝 (0, 0, z)] bend 1) (I : Set ℝ) (b : Bool) (X : C) :
    (flatRibbon I (ray b) X).map Φ = flatRibbon I (bend 1 ∘ ray b) X := by
  rw [flatRibbon, curveFigureOn_map hΦ (differentiable_ray b)]
  refine LatticeConjectures.Skein.curveFigureOn_eq_of_change (image_id I) X fun s _ =>
    ⟨(hb _).eq_of_nhds, ⟨1, by norm_num, ?_⟩, 1, one_pos, ?_⟩
  · rw [one_smul]
    exact EventuallyEq.deriv_eq (show Φ ∘ ray b =ᶠ[𝓝 s] bend 1 ∘ ray b from
      (differentiable_ray b s).continuousAt.eventually (hb _))
  · rw [one_smul, show ray b s = (0, 0, side b * s) from rfl, (hb _).fderiv_eq, fderiv_bend_snd]

/-- The height of the bent axis. -/
theorem exists_hasDerivAt_bend (b : Bool) (r : ℝ) :
    ∃ m > 0, HasDerivAt (fun r => side b * (bend 1 (ray b r)).2.2) m r := by
  have hs : side b * side b = 1 := by cases b <;> norm_num [side]
  obtain ⟨m, hm, h⟩ := exists_hasDerivAt_height (s := 1) ⟨zero_le_one, le_rfl⟩ (side b * r)
  have h1 : HasDerivAt (fun r : ℝ => side b * r) (side b) r := by
    simpa using (hasDerivAt_id r).const_mul (side b)
  refine ⟨m, hm, ((h.comp r h1).const_mul (side b)).congr_deriv ?_⟩
  linear_combination m * hs

theorem strictMono_bend (b : Bool) : StrictMono fun r => side b * (bend 1 (ray b r)).2.2 :=
  strictMono_of_hasDerivAt_pos (fun r => (exists_hasDerivAt_bend b r).choose_spec.2)
    fun r => (exists_hasDerivAt_bend b r).choose_spec.1

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Where the bent axis does not turn it is a part of the axis. -/
theorem flatRibbon_bend {I : Set ℝ} {b : Bool} (hI : ∀ r ∈ I, ∀ᶠ r in 𝓝 r,
    (bend 1 (ray b r)).1 = 0) (X : C) : flatRibbon I (bend 1 ∘ ray b) X =
      flatRibbon ((fun r => side b * (bend 1 (ray b r)).2.2) '' I) (ray b) X := by
  have hs : side b * side b = 1 := by cases b <;> norm_num [side]
  refine flatRibbon_change (fun r _ => exists_hasDerivAt_bend b r) (differentiable_ray b)
    (fun r hr => (hI r hr).mono fun r h => ?_) X
  refine Prod.ext h (Prod.ext ?_ ?_)
  · simp [ray, bend_apply]
  · show _ = side b * (side b * _)
    rw [← mul_assoc, hs, one_mul]
    rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The southern half of the bent axis. -/
theorem flatRibbon_bend_south (X : C) : flatRibbon (Ico (1 / 4) 1) (bend 1 ∘ ray false) X =
    flatRibbon (Ico (7 / 32) 1) (ray false) X := by
  rw [flatRibbon_bend fun r hr => (eventually_gt_nhds (show 0 < r by linarith [hr.1])).mono
    fun r h => ?_, ContinuousOn.image_Ico_of_strictMonoOn (by norm_num)
      (fun r _ => (exists_hasDerivAt_bend false r).choose_spec.2.continuousAt.continuousWithinAt)
      ((strictMono_bend false).strictMonoOn _)]
  · congr 2
    · norm_num [ray, side, bend_apply, hold_of_mem, armAngle_of_le, armRadius_eq]
    · norm_num [ray, side, bend_apply, hold_of_le_abs]
  · simp only [ray, side]
    rw [bend_apply, armAngle_of_le (by norm_num; linarith)]
    simp

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The northern half of the bent axis first turns around the origin. -/
theorem flatRibbon_bend_north (X : C) : flatRibbon (Ico (1 / 4) 1) (bend 1 ∘ ray true) X =
    flatRibbon (Icc (1 / 4) (5 / 8)) arm X ⊔ flatRibbon (Ioo (189 / 1024) 1) (ray true) X := by
  have hI : Ico (1 / 4 : ℝ) 1 = Icc (1 / 4) (5 / 8) ∪ Ioo (5 / 8) 1 :=
    (Icc_union_Ioo_eq_Ico (by norm_num) (by norm_num)).symm
  have h1 : flatRibbon (Icc (1 / 4) (5 / 8)) (bend 1 ∘ ray true) X =
      flatRibbon (Icc (1 / 4) (5 / 8)) arm X := by
    have h := flatRibbon_change (I := Icc (1 / 4) (5 / 8)) (γ := bend 1 ∘ ray true) (φ := id)
      (fun r _ => ⟨1, one_pos, hasDerivAt_id r⟩) differentiable_arm (fun r hr => ?_) X
    · rwa [image_id] at h
    · filter_upwards [Icc_mem_nhds (show (0 : ℝ) < r by linarith [hr.1])
        (show r < 3 / 4 by linarith [hr.2])] with r h
      simp only [Function.comp_apply, ray, side, id, arm]
      rw [bend_apply, hold_of_mem ⟨by norm_num; linarith [h.1], by norm_num; linarith [h.2]⟩]
      simp
  have h2 : flatRibbon (Ioo (5 / 8) 1) (bend 1 ∘ ray true) X =
      flatRibbon (Ioo (189 / 1024) 1) (ray true) X := by
    rw [flatRibbon_bend fun r hr => (eventually_gt_nhds hr.1).mono fun r h => ?_,
      ContinuousOn.image_Ioo_of_strictMonoOn (by norm_num)
        (fun r _ => (exists_hasDerivAt_bend true r).choose_spec.2.continuousAt.continuousWithinAt)
        ((strictMono_bend true).strictMonoOn _)]
    · congr 2
      · norm_num [ray, side, bend_apply, hold_of_mem, armAngle_of_ge, armRadius_eq]
      · norm_num [ray, side, bend_apply, hold_of_le_abs]
    · simp only [ray, side]
      rw [bend_apply, armAngle_of_ge (by norm_num; linarith)]
      simp
  rw [hI, flatRibbon, curveFigureOn_union]
  exact congrArg₂ _ h1 h2

/-! ### The cup with a coupon on its leg -/

/-- The bands of the cup. -/
def hookBand (i : Fin 2) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, hookAcross i s / 40, hookHeight i s / 40)

theorem differentiable_hookBand (i : Fin 2) : Differentiable ℝ (hookBand i) :=
  (differentiable_const _).prodMk
    ((((contDiff_hookAcross i).differentiable (by simp)).div_const 40).prodMk
      (((contDiff_hookHeight i).differentiable (by simp)).div_const 40))

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The leg with the coupon. -/
theorem hook_south (X : C) :
    (curveFigureOn (Icc 0 1) (hookBand 0) (fun _ => (1, 0, 0)) 1 X).map columnTurn =
      flatRibbon (Icc (7 / 32) (9 / 32)) (ray false) X := by
  have hst : ∀ s, hookBand 0 s = (1 / 2, feet 0, (1 + s) / 2) := fun s =>
    Prod.ext rfl (Prod.ext (by norm_num [hookBand, hookAcross, feet]) (by
      simp only [hookBand, hookHeight, quadHeight]
      ring))
  have hφ : ∀ s : ℝ, HasDerivAt (fun s => columnRadius ((1 + s) / 2)) (1 / 8 * (1 / 2)) s :=
    fun s => (hasDerivAt_columnRadius _).comp s (((hasDerivAt_id s).const_add 1).div_const 2)
  have himg : (fun s => columnRadius ((1 + s) / 2)) '' Icc 0 1 = Icc (7 / 32) (9 / 32) := by
    rw [ContinuousOn.image_Icc_of_monotoneOn (by norm_num)
      (fun s _ => (hφ s).continuousAt.continuousWithinAt)
      fun s _ t _ h => by simp only [columnRadius]; linarith]
    norm_num [columnRadius]
  rw [map_columnTurn (differentiable_hookBand 0) (fun s _ => rfl) (fun s hs => by
      rw [hst]
      show -1 < (1 + s) / 2
      linarith [hs.1]), ← himg]
  exact flatRibbon_change (fun s _ => ⟨_, by norm_num, hφ s⟩) (differentiable_ray false)
    (fun s _ => Eventually.of_forall fun s => by
      rw [Function.comp_apply, hst]
      exact (columnTurn_foot _).1) X

/-- The leg that turns is a part of the bent axis. -/
theorem columnTurn_hookBand (s : ℝ) : columnTurn (hookBand 1 s) = arm (1 / 4 + 3 / 2 * s) := by
  have h0 : smoothStep (3 / 8) (5 / 8) (1 / 4 + 3 / 2 * s) = smoothStep (1 / 12) (1 / 4) s := by
    rw [smoothStep, smoothStep]
    congr 1
    ring
  have h1 : π * (5 * (hookAcross 1 s / 40) - 1) / 3 = armAngle (1 / 4 + 3 / 2 * s) := by
    rw [armAngle, h0]
    simp only [hookAcross]
    ring
  have h2 : columnRadius (hookHeight 1 s / 40) = armRadius (1 / 4 + 3 / 2 * s) := by
    rw [armRadius_eq]
    simp only [columnRadius, hookHeight, quadHeight]
    ring
  rw [hookBand, columnTurn_mid, h1, h2]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The leg that turns. -/
theorem hook_north (X : C) :
    (curveFigureOn (Icc 0 1) (hookBand 1) (fun _ => (1, 0, 0)) 1 X).map columnTurn =
      flatRibbon (Icc (1 / 4) (5 / 8)) arm X ⊔
        flatRibbon (Ioc (189 / 1024) (9 / 32)) (ray true) X := by
  have hφ : ∀ s : ℝ, HasDerivAt (fun s => 1 / 4 + 3 / 2 * s) (3 / 2) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul (3 / 2 : ℝ)).const_add (1 / 4)
  have hρ : ∀ s : ℝ, HasDerivAt (fun s => armRadius (1 / 4 + 3 / 2 * s))
      ((1 / 4 + 3 / 2 * s - 1 / 2) / 8 * (3 / 2)) s := fun s =>
    (hasDerivAt_armRadius _).comp s (hφ s)
  have hI : Icc (0 : ℝ) 1 = Icc 0 (1 / 4) ∪ Ioc (1 / 4) 1 :=
    (Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [map_columnTurn (differentiable_hookBand 1) (fun s _ => rfl) (fun s hs => by
      have := (hook_turn_bounds hs).1.1
      show -1 < hookHeight 1 s / 40
      linarith), show columnTurn ∘ hookBand 1 = arm ∘ fun s => 1 / 4 + 3 / 2 * s from
        funext columnTurn_hookBand, hI, flatRibbon, curveFigureOn_union]
  refine congrArg₂ _ ?_ ?_
  · refine (flatRibbon_change (fun s _ => ⟨_, by norm_num, hφ s⟩) differentiable_arm
      (fun s _ => EventuallyEq.rfl) X).trans ?_
    rw [ContinuousOn.image_Icc_of_monotoneOn (by norm_num)
      (fun s _ => (hφ s).continuousAt.continuousWithinAt) fun s _ t _ h => by linarith]
    norm_num
  · refine (flatRibbon_change (φ := fun s => armRadius (1 / 4 + 3 / 2 * s))
      (fun s hs => ⟨_, ?_, hρ s⟩) (differentiable_ray true) (fun s hs => ?_) X).trans ?_
    · have := hs.1
      exact mul_pos (div_pos (by linarith) (by norm_num)) (by norm_num)
    · filter_upwards [eventually_gt_nhds hs.1] with s h
      simp only [Function.comp_apply, arm, ray, side]
      rw [armAngle_of_ge (by linarith)]
      simp
    · rw [ContinuousOn.image_Ioc_of_strictMonoOn (by norm_num)
        (fun s _ => (hρ s).continuousAt.continuousWithinAt) fun s hs t _ h => by
          simp only [armRadius_eq]
          have := hs.1
          nlinarith]
      norm_num [armRadius_eq]

/-- **The cup with a coupon on its leg, continued along the axis, is the bent axis.** -/
theorem hook_ribbons (h : (U'ᘁ : C) ⟶ U) {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Differentiable ℝ Φ)
    (hb : ∀ z, Φ =ᶠ[𝓝 (0, 0, z)] bend 1) :
    (⨆ b : Bool, flatRibbon (Ico (13 / 32) 1) (ray b) (if b then U' else U)).1 ∪
      ((drawingColumn Boundary.empty (feetEnds U U') (hookDrawing h).figure).map columnTurn).1 =
        ((⨆ b : Bool, flatRibbon (Ico (1 / 4) 1) (ray b) (if b then U' else U)).map Φ).1 := by
  have hst : ∀ r, (hookDrawing h).strand r = hookBand r := fun r => funext fun s =>
    (hookDrawing_isGridDrawing h).strand_eq r s
  have h1 : (⨆ r, curveFigureOn (Icc 0 1) ((hookDrawing h).strand r) (fun _ => (1, 0, 0)) 1
      ((hookDrawing h).colouring.ribbon r)).map columnTurn =
      flatRibbon (Icc (7 / 32) (9 / 32)) (ray false) U ⊔ (flatRibbon (Icc (1 / 4) (5 / 8)) arm U' ⊔
        flatRibbon (Ioc (189 / 1024) (9 / 32)) (ray true) U') := by
    simp only [hst]
    rw [Figure.map_iSup]
    exact (iSup_fin_two _).trans (congrArg₂ _ (hook_south U) (hook_north U'))
  have h2 := congrArg (image fun z => (columnTurn z.1, fderiv ℝ columnTurn z.1 z.2.1,
    fderiv ℝ columnTurn z.1 z.2.2.1, z.2.2.2))
    (drawingColumn_fst (hookDrawing_isGridDrawing h).isFlat)
  have h3 : Ico (7 / 32 : ℝ) 1 =
      Icc (7 / 32) (9 / 32) ∪ Ico (9 / 32) (13 / 32) ∪ Ico (13 / 32) 1 := by
    rw [Icc_union_Ico_eq_Ico (by norm_num) (by norm_num), Ico_union_Ico_eq_Ico (by norm_num)
      (by norm_num)]
  have h4 : Ioo (189 / 1024 : ℝ) 1 =
      Ioc (189 / 1024) (9 / 32) ∪ Ico (9 / 32) (13 / 32) ∪ Ico (13 / 32) 1 := by
    rw [Ioc_union_Ico_eq_Ioo (by norm_num) (by norm_num), Ioo_union_Ico_eq_Ioo (by norm_num)
      (by norm_num)]
  refine (congrArg (_ ∪ ·) h2).trans ?_
  refine congrArg Prod.fst (show _ ⊔ Figure.map columnTurn _ = _ from ?_)
  rw [Figure.map_sup, h1, map_feet, Figure.map_iSup]
  simp only [map_ray hΦ hb, iSup_bool_eq, if_true, Bool.false_eq_true, if_false,
    flatRibbon_bend_south, flatRibbon_bend_north, h3, h4]
  simp only [flatRibbon, curveFigureOn_union]
  ac_rfl

end FurtherNotions.SurfaceGluing

end
