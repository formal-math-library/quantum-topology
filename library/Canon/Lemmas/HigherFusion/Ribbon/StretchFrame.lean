/-
Frames of spread tubes stretched to the rescaled coordinates.
-/
import Canon.Lemmas.HigherFusion.Ribbon.FramedSpace
import Canon.Lemmas.HigherFusion.Ribbon.ThirdRow

/-!
# Stretched frames

The derivatives of the normal coordinates of a spread tube rescaled by the powers in `[0, b]` of
the radius form a path of onto maps.  Prefixed to the plane rows of a framing, reparametrised,
they give the plane rows of framings of the rescaled coordinates; any third row with positive
product with their cross product completes them.

## Main definitions

* `HigherFusion.slideTime τ t`, `HigherFusion.slideBack τ t`: the two clocks of the path.
* `HigherFusion.FramedSpreadSimplex.slideRows`: its rows.
* `HigherFusion.FramedSpreadSimplex.slideFrame`: the completed matrices.
-/

open HigherBord Set

open scoped Matrix

noncomputable section

namespace HigherFusion

/-- A matrix of non-zero determinant has plane rows that map onto the plane. -/
theorem surjective_planeRows {A : Matrix (Fin 3) (Fin 3) ℝ} (h : A.det ≠ 0) :
    Function.Surjective (planeRows A) := fun w => by
  obtain ⟨v, hv⟩ := TubeMap.exists_mulVec_eq h (Fin.snoc w 0)
  exact ⟨v, funext fun i => by rw [planeRows_apply, hv, Fin.snoc_castSucc]⟩

/-- The time in the framing, when the stretch takes the share `τ`. -/
def slideTime (τ t : ℝ) : ℝ :=
  max ((1 + τ) * t - τ) 0

/-- The power of the radius on the way, when the stretch takes the share `τ`. -/
def slideBack (τ t : ℝ) : ℝ :=
  max (τ - (1 + τ) * t) 0

/-- The time is at least zero. -/
theorem slideTime_nonneg (τ t : ℝ) : 0 ≤ slideTime τ t :=
  le_max_right _ _

/-- The time is at most one. -/
theorem slideTime_le_one {τ t : ℝ} (hτ : 0 ≤ τ) (ht : t ≤ 1) : slideTime τ t ≤ 1 :=
  max_le (by nlinarith) zero_le_one

/-- The power is at least zero. -/
theorem slideBack_nonneg (τ t : ℝ) : 0 ≤ slideBack τ t :=
  le_max_right _ _

/-- The power is at most the share. -/
theorem slideBack_le {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) : slideBack τ t ≤ τ :=
  max_le (by nlinarith) hτ

/-- While the power is positive the time stands. -/
theorem slideTime_eq_zero {τ t : ℝ} (h : 0 < slideBack τ t) : slideTime τ t = 0 := by
  rcases lt_max_iff.1 h with h | h
  · exact max_eq_right (by linarith)
  · exact absurd h (lt_irrefl 0)

/-- While the time runs the power is zero. -/
theorem slideBack_eq_zero {τ t : ℝ} (h : 0 < slideTime τ t) : slideBack τ t = 0 :=
  le_antisymm (le_of_not_gt fun h' => h.ne' (slideTime_eq_zero h')) (slideBack_nonneg τ t)

/-- Without stretch the time is the given one. -/
theorem slideTime_zero {t : ℝ} (ht : 0 ≤ t) : slideTime 0 t = t := by
  simp [slideTime, ht]

/-- Without stretch there is no power. -/
theorem slideBack_zero {t : ℝ} (ht : 0 ≤ t) : slideBack 0 t = 0 := by
  simp [slideBack, ht]

/-- The time at the start. -/
theorem slideTime_start {τ : ℝ} (hτ : 0 ≤ τ) : slideTime τ 0 = 0 := by
  simp [slideTime, hτ]

/-- The power at the start. -/
theorem slideBack_start {τ : ℝ} (hτ : 0 ≤ τ) : slideBack τ 0 = τ := by
  simp [slideBack, hτ]

/-- The time at the end. -/
theorem slideTime_end (τ : ℝ) : slideTime τ 1 = 1 := by
  simp [slideTime]

/-- The power at the end. -/
theorem slideBack_end (τ : ℝ) : slideBack τ 1 = 0 := by
  simp [slideBack]

namespace FramedSpreadSimplex

variable {J : Cell} {p q : ℕ} (a : FramedSpreadSimplex J p)

/-- The frame of `a` at a real time. -/
def frameAt (x : SpacePoint p) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  a.frame x (Set.projIcc 0 1 zero_le_one t)

/-- The stretched plane rows. -/
def slideRows (τ : ℝ) (x : SpacePoint p) (t : ℝ) : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  Real.exp (-(slideBack τ t * a.δ x)) •
    (planeRows (a.frameAt x (slideTime τ t)) -
      slideBack τ t • (sliceDeriv a.δ x).smulRight (a.φ x))

/-- The stretched matrices, with third row `A` times the one of the frame and `k` times the cross
product of the plane rows. -/
def slideFrame (τ A k : ℝ) (x : SpacePoint p) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  frameMatrix (a.slideRows τ x t)
    (A • a.frameAt x (slideTime τ t) 2 + k • rowCross (a.slideRows τ x t))

variable {a}

/-- While there is no power the rows are those of the frame. -/
theorem slideRows_of_back_eq_zero {τ t : ℝ} (h : slideBack τ t = 0) (x : SpacePoint p) :
    a.slideRows τ x t = planeRows (a.frameAt x (slideTime τ t)) := by
  simp [slideRows, h]

/-- Before the time runs the rows are the rescaled derivative. -/
theorem slideRows_of_time_eq_zero {τ t : ℝ} (h : slideTime τ t = 0) {x : SpacePoint p}
    (hx : x ∈ a.W) (v : Fin 3 → ℝ) :
    a.slideRows τ x t v = Real.exp (-(slideBack τ t * a.δ x)) •
      (sliceDeriv a.φ x v - (slideBack τ t * sliceDeriv a.δ x v) • a.φ x) := by
  have h0 : planeRows (a.frameAt x (slideTime τ t)) = sliceDeriv a.φ x := by
    rw [h, frameAt, projIcc_left]
    exact a.isFrame.rows x hx
  simp [slideRows, h0, mul_smul]

/-- The rows are onto. -/
theorem surjective_slideRows {τ t : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) {x : SpacePoint p}
    (hx : x ∈ a.W) (hle : slideBack τ t ≠ 0 → ‖a.φ x‖ ≤ Real.exp (a.δ x)) :
    Function.Surjective (a.slideRows τ x t) := fun w => by
  rcases eq_or_ne (slideBack τ t) 0 with h | h
  · rw [slideRows_of_back_eq_zero h]
    exact surjective_planeRows (a.isFrame.det_pos x hx _).ne' w
  · obtain ⟨v, hv⟩ := a.isSpreadTube.onto x hx (hle h) (slideBack τ t)
      ⟨slideBack_nonneg _ _, (slideBack_le hτ.1 ht).trans hτ.2⟩
      (Real.exp (slideBack τ t * a.δ x) • w)
    refine ⟨v, ((slideRows_of_time_eq_zero
      (slideTime_eq_zero ((slideBack_nonneg _ _).lt_of_ne' h)) hx v).trans
        (congrArg (Real.exp (-(slideBack τ t * a.δ x)) • ·) hv)).trans ?_⟩
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- The stretched matrices have positive determinants when the third row is positive. -/
theorem det_slideFrame_pos {τ t A k : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t)
    {x : SpacePoint p} (hx : x ∈ a.W) (hle : slideBack τ t ≠ 0 → ‖a.φ x‖ ≤ Real.exp (a.δ x))
    (hA : 0 ≤ A) (hA₀ : 0 < A → slideBack τ t = 0) (hk : 0 ≤ k) (hAk : 0 < A ∨ 0 < k) :
    0 < (a.slideFrame τ A k x t).det := by
  have hc := rowCross_dotProduct_self_pos (surjective_slideRows hτ ht hx hle)
  rw [slideFrame, det_frameMatrix_add]
  rcases eq_or_lt_of_le hA with rfl | hA'
  · simpa using mul_pos (hAk.resolve_left (lt_irrefl 0)) hc
  · have h : frameMatrix (a.slideRows τ x t) (a.frameAt x (slideTime τ t) 2) =
        a.frameAt x (slideTime τ t) := by
      rw [slideRows_of_back_eq_zero (hA₀ hA'), frameMatrix_planeRows]
    rw [h]
    exact add_pos_of_pos_of_nonneg (mul_pos hA' (a.isFrame.det_pos x hx _))
      (mul_nonneg hk hc.le)

/-- At the end the stretched matrices with the whole third row are the rotations. -/
theorem slideFrame_one (τ : ℝ) {x : SpacePoint p} (hx : x ∈ a.W) :
    a.slideFrame τ 1 0 x 1 = rotationMatrix (a.rot x.2) := by
  rw [slideFrame, slideRows_of_back_eq_zero (slideBack_end τ), slideTime_end, one_smul, zero_smul,
    add_zero, frameMatrix_planeRows, frameAt, projIcc_right]
  exact a.isFrame.frame_one x hx

/-- The stretched matrices are continuous on the set. -/
theorem continuousOn_slideFrame {S : Set (SpacePoint p)} (hS : S ⊆ a.W)
    {τ : SpacePoint p → ℝ} (hτ : ContinuousOn τ S)
    {A k : SpacePoint p × unitInterval → ℝ} (hA : ContinuousOn A (S ×ˢ univ))
    (hk : ContinuousOn k (S ×ˢ univ)) :
    ContinuousOn
      (fun z : SpacePoint p × unitInterval => a.slideFrame (τ z.1) (A z) (k z) z.1 (z.2 : ℝ))
      (S ×ˢ univ) := by
  have hfst : MapsTo Prod.fst (S ×ˢ (univ : Set unitInterval)) S := fun z hz => hz.1
  have hτ' : ContinuousOn (fun z : SpacePoint p × unitInterval => τ z.1) (S ×ˢ univ) :=
    hτ.comp continuousOn_fst hfst
  have ht : ContinuousOn (fun z : SpacePoint p × unitInterval => (z.2 : ℝ)) (S ×ˢ univ) :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have htime : ContinuousOn (fun z : SpacePoint p × unitInterval => slideTime (τ z.1) z.2)
      (S ×ˢ univ) :=
    continuous_max.comp_continuousOn (f := fun z : SpacePoint p × unitInterval =>
      ((1 + τ z.1) * (z.2 : ℝ) - τ z.1, (0 : ℝ)))
      ((((continuousOn_const.add hτ').mul ht).sub hτ').prodMk continuousOn_const)
  have hback : ContinuousOn (fun z : SpacePoint p × unitInterval => slideBack (τ z.1) z.2)
      (S ×ˢ univ) :=
    continuous_max.comp_continuousOn (f := fun z : SpacePoint p × unitInterval =>
      (τ z.1 - (1 + τ z.1) * (z.2 : ℝ), (0 : ℝ)))
      ((hτ'.sub ((continuousOn_const.add hτ').mul ht)).prodMk continuousOn_const)
  have hG : ContinuousOn (fun z : SpacePoint p × unitInterval =>
      a.frameAt z.1 (slideTime (τ z.1) z.2)) (S ×ˢ univ) :=
    a.isFrame.continuousOn.comp (continuousOn_fst.prodMk
      ((continuous_projIcc (h := zero_le_one' ℝ)).comp_continuousOn htime))
      fun z hz => ⟨hS hz.1, trivial⟩
  have hbox : S ⊆ boxFamily (J.restrictParam a.param).I := fun x hx =>
    (a.isSpreadTube.subset (hS hx)).1
  have hδ : ContinuousOn (fun z : SpacePoint p × unitInterval => a.δ z.1) (S ×ˢ univ) :=
    (a.isSpreadTube.continuousOn_log.mono hbox).comp continuousOn_fst hfst
  have hDδ : ContinuousOn (fun z : SpacePoint p × unitInterval => sliceDeriv a.δ z.1)
      (S ×ˢ univ) :=
    ((continuousOn_sliceDeriv (J.restrictParam a.param).isOpen_box
      a.isSpreadTube.smooth_log).mono hbox).comp continuousOn_fst hfst
  have hφ : ContinuousOn (fun z : SpacePoint p × unitInterval => a.φ z.1) (S ×ˢ univ) :=
    (a.isSpreadTube.continuousOn.mono hS).comp continuousOn_fst hfst
  have hrows : ContinuousOn (fun z : SpacePoint p × unitInterval =>
      a.slideRows (τ z.1) z.1 z.2) (S ×ˢ univ) := by
    refine (Real.continuous_exp.comp_continuousOn (hback.mul hδ).neg).smul
      (ContinuousOn.sub ?_ (hback.smul ?_))
    · exact (continuous_clm_apply.2 fun v => continuous_pi fun i => by
        simp only [planeRows_apply, Matrix.mulVec, dotProduct]
        fun_prop : Continuous planeRows).comp_continuousOn hG
    · exact (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)).continuous₂
        |>.comp_continuousOn (hDδ.prodMk hφ)
  exact continuous_frameMatrix.comp_continuousOn (hrows.prodMk ((hA.smul
    ((continuous_apply (2 : Fin 3)).comp_continuousOn hG)).add
      (hk.smul (continuous_rowCross.comp_continuousOn hrows))))

end FramedSpreadSimplex

end HigherFusion

end
