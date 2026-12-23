/-
The blown up coordinates of a pattern on a thin ring.
-/
import Canon.Lemmas.Jacobi.Ring.BlowUp

/-!
# The calculus of the blown up coordinates

The blown up coordinates at a positive distance are a diffeomorphism with positive Jacobian: a
scaling of the coordinates off the anchors after a shear by a function of the anchors.  In them the
density is the form of the pattern, which is continuous up to distance zero where the functions of
the edges do not vanish.

## Main results

* `Jacobi.ThinRing.Pattern.knotPosition_blowUp`: the points of a configuration.
* `Jacobi.ThinRing.Pattern.exists_hasFDerivAt_blowUp`: the positive Jacobian and the density.
* `Jacobi.ThinRing.Pattern.continuousOn_density`: continuity up to distance zero.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Jacobi.ThinRing.Pattern

open Convergence (Config configBasis pairForm pair_involutive mem_iff_pair_notMem)

section Combinatorics

variable {t s n : ℕ} {P : Pattern t s n}

theorem rank_injective : Function.Injective (rank (t := t) (s := s)) := by
  rintro (i | l) (j | m) h <;> simp only [rank, Sum.elim_inl, Sum.elim_inr] at h
  · rw [Fin.ext (by omega : (i : ℕ) = j)]
  · omega
  · omega
  · rw [Fin.ext h]

/-- The anchor of a leg is a leg. -/
theorem exists_anchor_leg (hP : P.Valid) (l : Fin s) : ∃ a, P.anchor (Sum.inr l) = Sum.inr a := by
  rcases h : P.anchor (Sum.inr l) with i | a
  · have := hP.first (Sum.inr l)
    rw [h] at this
    simp only [rank, Sum.elim_inl, Sum.elim_inr] at this
    omega
  · exact ⟨a, rfl⟩

theorem isAnchor_anchor (hP : P.Valid) (v : Fin t ⊕ Fin s) : P.IsAnchor (P.anchor v) := hP.idem v

theorem abs_winding_le (l : Fin s) : |P.winding l| ≤ n :=
  abs_le.2 ⟨by unfold winding; omega, by have := (P.lap l).isLt; unfold winding; omega⟩

theorem anchorParam_self {l : Fin s} (hl : P.IsAnchor (Sum.inr l)) (y : Config t s) :
    P.anchorParam y l = y.1 l := by
  unfold anchorParam
  rw [hl]
  rfl

/-- The parameter of a leg is that of its anchor, the laps and the offset in units of the
distance. -/
theorem param_eq (hP : P.Valid) (ε : ℝ) (y : Config t s) (l : Fin s) :
    P.param ε y l =
      P.anchorParam y l + P.winding l * (2 * Real.pi / n) + ε * P.offset y l := by
  unfold param offset
  split_ifs with h
  · simp [anchorParam_self h, hP.lap_self l h]
  · rfl

end Combinatorics

variable {R : RingData} {t s : ℕ} {P : Pattern t s R.laps}

/-- The shape of a leg is the difference from its anchor. -/
theorem shape_leg (hP : P.Valid) (ε : ℝ) (y : Config t s) (l : Fin s) :
    P.shape ε y (Sum.inr l) = stepDifference R (P.winding l) (P.anchorParam y l)
      (ε * P.offset y l) (P.offset y l) 1 := by
  unfold shape offset
  split_ifs with h
  · simp [stepDifference, hP.lap_self l h]
  · rfl

/-- The point of a vertex. -/
theorem knotPosition_blowUp (hP : P.Valid) (ε : ℝ) (y : Config t s) (v : Fin t ⊕ Fin s) :
    Diagram.knotPosition (ringCurve R ε) (P.blowUp ε y) v =
      basePoint R ε y (P.anchor v) + ε • P.shape ε y v := by
  rcases v with i | l
  · unfold shape blowUp
    simp only [Diagram.knotPosition, Sum.elim_inl]
    split_ifs with h
    · rw [h]; simp [basePoint]
    · rfl
  · obtain ⟨a, ha⟩ := exists_anchor_leg hP l
    have hap : P.anchorParam y l = y.1 a := by unfold anchorParam; rw [ha]; rfl
    simp only [Diagram.knotPosition, blowUp, Sum.elim_inr, basePoint, ha]
    rw [param_eq hP, shape_leg hP, ← stepDifference_smul, mul_one, hap, ← ringCurve_sub]
    abel

/-- The scale of the difference of two vertices. -/
def pairScale (P : Pattern t s R.laps) (ε : ℝ) (v w : Fin t ⊕ Fin s) : ℝ :=
  if P.anchor v = P.anchor w then ε else 1

/-- The difference of the ends of an edge is its scale times its function. -/
theorem knotPosition_sub_blowUp (hP : P.Valid) (D : Diagram (Fin t) (Fin s)) (ε : ℝ)
    (y : Config t s) (h : HalfEdge (Fin t) (Fin s)) :
    Diagram.knotPosition (ringCurve R ε) (P.blowUp ε y) (Diagram.vertexOf (D.pair h)) -
        Diagram.knotPosition (ringCurve R ε) (P.blowUp ε y) (Diagram.vertexOf h) =
      pairScale P ε (Diagram.vertexOf (D.pair h)) (Diagram.vertexOf h) • P.edgeValue D ε y h := by
  rw [knotPosition_blowUp hP, knotPosition_blowUp hP]
  unfold pairScale edgeValue
  split_ifs with e
  · rw [e, smul_sub]; abel
  · rw [one_smul]

/-! ### Smoothness -/

theorem contDiff_coord (l : Fin s) : ContDiff ℝ 1 fun x : ℝ × Config t s => x.2.1 l :=
  (contDiff_apply ℝ ℝ l).comp (contDiff_fst.comp contDiff_snd)

theorem contDiff_anchorParam (P : Pattern t s R.laps) (l : Fin s) :
    ContDiff ℝ 1 fun x : ℝ × Config t s => P.anchorParam x.2 l := by
  unfold anchorParam
  rcases P.anchor (Sum.inr l) with i | a
  · exact contDiff_const
  · exact contDiff_coord a

theorem contDiff_basePoint (v : Fin t ⊕ Fin s) :
    ContDiff ℝ 1 fun x : ℝ × Config t s => basePoint R x.1 x.2 v := by
  rcases v with i | l
  · exact (contDiff_apply ℝ Space i).comp (contDiff_snd.comp contDiff_snd)
  · exact ((R.base_smooth.of_le (by simp)).comp (contDiff_const.mul (contDiff_coord l))).add
      (contDiff_fst.smul ((R.shift_smooth.of_le (by simp)).comp (contDiff_coord l)))

theorem contDiff_shape (P : Pattern t s R.laps) (v : Fin t ⊕ Fin s) :
    ContDiff ℝ 1 fun x : ℝ × Config t s => P.shape x.1 x.2 v := by
  unfold shape
  split_ifs with h
  · exact contDiff_const
  · rcases v with i | l
    · exact (contDiff_apply ℝ Space i).comp (contDiff_snd.comp contDiff_snd)
    · exact (contDiff_stepDifference R (P.winding l)).comp ((contDiff_anchorParam P l).prodMk
        ((contDiff_fst.mul (contDiff_coord l)).prodMk
          ((contDiff_coord l).prodMk contDiff_const)))

theorem continuous_shape (P : Pattern t s R.laps) (ε : ℝ) (v : Fin t ⊕ Fin s) :
    Continuous fun y : Config t s => P.shape ε y v :=
  (contDiff_shape P v).continuous.comp (continuous_const.prodMk continuous_id)

theorem continuous_basePoint (ε : ℝ) (v : Fin t ⊕ Fin s) :
    Continuous fun y : Config t s => basePoint R ε y v :=
  (contDiff_basePoint v).continuous.comp (continuous_const.prodMk continuous_id)

theorem contDiff_edgeValue (P : Pattern t s R.laps) (D : Diagram (Fin t) (Fin s))
    (h : HalfEdge (Fin t) (Fin s)) :
    ContDiff ℝ 1 fun x : ℝ × Config t s => P.edgeValue D x.1 x.2 h := by
  unfold edgeValue
  split_ifs
  · exact (contDiff_shape P _).sub (contDiff_shape P _)
  · exact ((contDiff_basePoint _).add (contDiff_fst.smul (contDiff_shape P _))).sub
      ((contDiff_basePoint _).add (contDiff_fst.smul (contDiff_shape P _)))

theorem hasFDerivAt_edgeValue (P : Pattern t s R.laps) (D : Diagram (Fin t) (Fin s)) (ε : ℝ)
    (y : Config t s) (h : HalfEdge (Fin t) (Fin s)) :
    HasFDerivAt (fun z => P.edgeValue D ε z h)
      ((fderiv ℝ (fun x : ℝ × Config t s => P.edgeValue D x.1 x.2 h) (ε, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Config t s))) y :=
  (((contDiff_edgeValue P D h).differentiable one_ne_zero (ε, y)).hasFDerivAt).comp y
    (hasFDerivAt_prodMk_right ε y)

/-- The form is continuous where the functions of the edges do not vanish. -/
theorem continuousOn_density (P : Pattern t s R.laps) (D : Diagram (Fin t) (Fin s)) :
    ContinuousOn (fun x : ℝ × Config t s => P.density D x.1 x.2)
      {x | ∀ h, P.edgeValue D x.1 x.2 h ≠ 0} := by
  unfold density
  simp only [Convergence.pairForm_apply]
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun π _ =>
    continuousOn_const.mul (continuousOn_finsetProd _ fun h _ => ?_))
  have hc := (contDiff_edgeValue P D h).continuous
  have hd : ∀ u : Config t s, Continuous fun x : ℝ × Config t s =>
      fderiv ℝ (fun z => P.edgeValue D x.1 z h) x.2 u := fun u => by
    have e : (fun x : ℝ × Config t s => fderiv ℝ (fun z => P.edgeValue D x.1 z h) x.2 u) =
        fun x => fderiv ℝ (fun x : ℝ × Config t s => P.edgeValue D x.1 x.2 h) x (0, u) :=
      funext fun x => by rw [(hasFDerivAt_edgeValue P D x.1 x.2 h).fderiv]; rfl
    rw [e]
    exact ((contDiff_edgeValue P D h).continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp only [ContinuousLinearMap.coe_coe, Convergence.solidAngleForm_apply]
  refine (((continuousOn_const.mul (hc.norm.pow 3).continuousOn).inv₀ ?_).mul
    (Convergence.continuous_spaceVolume hc (hd _) (hd _)).continuousOn)
  intro x hx
  exact (mul_pos (by positivity : (0 : ℝ) < 4 * Real.pi) (pow_pos (norm_pos_iff.2 (hx h)) 3)).ne'

/-! ### The diffeomorphism -/

/-- The coordinates of the anchors, the others put to zero. -/
def anchorPart (P : Pattern t s R.laps) : Config t s →L[ℝ] Config t s :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (fun l => if P.IsAnchor (Sum.inr l) then y.1 l else 0,
        fun i => if P.IsAnchor (Sum.inl i) then y.2 i else 0)
      map_add' := fun y z => by ext <;> simp <;> split_ifs <;> simp
      map_smul' := fun r y => by ext <;> simp }

theorem anchorPart_fst (P : Pattern t s R.laps) (y : Config t s) (l : Fin s) :
    (anchorPart P y).1 l = if P.IsAnchor (Sum.inr l) then y.1 l else 0 :=
  rfl

theorem anchorPart_snd (P : Pattern t s R.laps) (y : Config t s) (i : Fin t) :
    (anchorPart P y).2 i = if P.IsAnchor (Sum.inl i) then y.2 i else 0 :=
  rfl

theorem anchorPart_anchorPart (P : Pattern t s R.laps) (y : Config t s) :
    anchorPart P (anchorPart P y) = anchorPart P y := by
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
  · simp only [anchorPart_fst]; split_ifs <;> rfl
  · simp only [anchorPart_snd]; split_ifs <;> rfl

/-- What the anchors add to the other coordinates. -/
def shear (P : Pattern t s R.laps) (ε : ℝ) (y : Config t s) : Config t s :=
  (fun l => if P.IsAnchor (Sum.inr l) then 0
    else P.anchorParam y l + P.winding l * (2 * Real.pi / R.laps),
  fun i => if P.IsAnchor (Sum.inl i) then 0 else basePoint R ε y (P.anchor (Sum.inl i)))

theorem anchorPart_shear (P : Pattern t s R.laps) (ε : ℝ) (y : Config t s) :
    anchorPart P (shear P ε y) = 0 := by
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
  · rw [anchorPart_fst]; unfold shear; split_ifs with h <;> simp [h]
  · rw [anchorPart_snd]; unfold shear; split_ifs with h <;> simp [h]

theorem shear_anchorPart (hP : P.Valid) (ε : ℝ) (y : Config t s) :
    shear P ε (anchorPart P y) = shear P ε y := by
  unfold shear anchorParam basePoint
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_) <;> dsimp only
  · have h := isAnchor_anchor hP (Sum.inr l)
    cases hv : P.anchor (Sum.inr l) with
    | inl j => rfl
    | inr a => rw [hv] at h; simp [anchorPart_fst, h]
  · have h := isAnchor_anchor hP (Sum.inl i)
    cases hv : P.anchor (Sum.inl i) with
    | inl j => rw [hv] at h; simp [anchorPart_snd, h]
    | inr a => rw [hv] at h; simp [anchorPart_fst, h]

/-- The scaling of the coordinates off the anchors. -/
def scaling (P : Pattern t s R.laps) (r : ℝ) : Config t s →L[ℝ] Config t s :=
  anchorPart P + r • (1 - anchorPart P)

theorem scaling_apply (P : Pattern t s R.laps) (r : ℝ) (y : Config t s) :
    scaling P r y = anchorPart P y + r • (y - anchorPart P y) := by
  simp [scaling]

theorem anchorPart_scaling (P : Pattern t s R.laps) (r : ℝ) (y : Config t s) :
    anchorPart P (scaling P r y) = anchorPart P y := by
  simp [scaling_apply, anchorPart_anchorPart]

theorem scaling_scaling (P : Pattern t s R.laps) (r r' : ℝ) (y : Config t s) :
    scaling P r (scaling P r' y) = scaling P (r * r') y := by
  rw [scaling_apply P r, anchorPart_scaling, scaling_apply P r', scaling_apply P (r * r'),
    add_sub_cancel_left, smul_smul]

theorem scaling_one (P : Pattern t s R.laps) (y : Config t s) : scaling P 1 y = y := by
  simp [scaling_apply]

/-- The coordinates are a shear after a scaling. -/
theorem blowUp_eq (hP : P.Valid) (ε : ℝ) (y : Config t s) :
    P.blowUp ε y = scaling P ε y + shear P ε y := by
  rw [scaling_apply]
  unfold blowUp shear
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
  · dsimp only
    rw [param_eq hP]
    unfold offset
    by_cases h : P.IsAnchor (Sum.inr l)
    · simp [anchorPart_fst, h, anchorParam_self h, hP.lap_self l h]
    · simp [anchorPart_fst, h]; ring
  · by_cases h : P.IsAnchor (Sum.inl i)
    · simp [anchorPart_snd, h]
    · simp [anchorPart_snd, h]; abel

theorem blowUp_injective (hP : P.Valid) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (P.blowUp ε) := fun y z h => by
  rw [blowUp_eq hP, blowUp_eq hP] at h
  have h1 := congrArg (anchorPart P) h
  simp only [map_add, anchorPart_shear, add_zero, anchorPart_scaling] at h1
  rw [← shear_anchorPart hP ε y, h1, shear_anchorPart hP, add_left_inj] at h
  have := congrArg (scaling P ε⁻¹) h
  rwa [scaling_scaling, scaling_scaling, inv_mul_cancel₀ hε, scaling_one, scaling_one] at this

theorem blowUp_surjective (hP : P.Valid) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Surjective (P.blowUp ε) := fun c => by
  refine ⟨scaling P ε⁻¹ (c - shear P ε c), ?_⟩
  rw [blowUp_eq hP, scaling_scaling, mul_inv_cancel₀ hε, scaling_one,
    ← shear_anchorPart hP ε (scaling P _ _), anchorPart_scaling, map_sub, anchorPart_shear,
    sub_zero, shear_anchorPart hP, sub_add_cancel]

theorem differentiable_shear (P : Pattern t s R.laps) (ε : ℝ) :
    Differentiable ℝ (shear P ε) := by
  have hd : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × Config t s → E},
      ContDiff ℝ 1 f → Differentiable ℝ fun y : Config t s => f (ε, y) := fun hf =>
    (hf.differentiable one_ne_zero).comp ((differentiable_const ε).prodMk differentiable_id)
  unfold shear
  refine Differentiable.prodMk (differentiable_pi.2 fun l => ?_) (differentiable_pi.2 fun i => ?_)
  · split_ifs
    · exact differentiable_const _
    · exact (hd (contDiff_anchorParam P l)).add (differentiable_const _)
  · split_ifs
    · exact differentiable_const _
    · exact hd (contDiff_basePoint _)

/-- **The Jacobian and the density.**  At a positive distance the coordinates have a positive
Jacobian, and the density times it is the form of the pattern. -/
theorem exists_hasFDerivAt_blowUp (hP : P.Valid) (D : Diagram (Fin t) (Fin s)) {ε : ℝ} (hε : 0 < ε)
    (y : Config t s) :
    ∃ Φ' : Config t s →L[ℝ] Config t s, HasFDerivAt (P.blowUp ε) Φ' y ∧ 0 < Φ'.det ∧
      Φ'.det * D.knotConfigurationDensity D.edgeTails (ringCurve R ε) (P.blowUp ε y) =
        P.density D ε y := by
  set N := fderiv ℝ (shear P ε) y
  have hS : HasFDerivAt (shear P ε) N y := (differentiable_shear P ε y).hasFDerivAt
  -- the derivative of the shear sees only the anchors and moves only the others
  have hNr : ∀ u, N (anchorPart P u) = N u := by
    have h1 : HasFDerivAt (shear P ε) ((fderiv ℝ (shear P ε) (anchorPart P y)).comp (anchorPart P))
        y :=
      (((differentiable_shear P ε _).hasFDerivAt).comp y (anchorPart P).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (shear_anchorPart hP ε z).symm)
    intro u
    rw [hS.unique h1]
    simp [anchorPart_anchorPart]
  have hNl : ∀ u, anchorPart P (N u) = 0 := by
    have h1 : HasFDerivAt (fun z => anchorPart P (shear P ε z)) ((anchorPart P).comp N) y :=
      (anchorPart P).hasFDerivAt.comp y hS
    have h2 : HasFDerivAt (fun z => anchorPart P (shear P ε z))
        (0 : Config t s →L[ℝ] Config t s) y := by
      simp only [anchorPart_shear]
      exact hasFDerivAt_const 0 y
    exact fun u => DFunLike.congr_fun (h1.unique h2) u
  have hNN : ∀ u, N (N u) = 0 := fun u => by rw [← hNr, hNl, map_zero]
  set Φ' := scaling P ε + N with hΦ'
  have hd : HasFDerivAt (P.blowUp ε) Φ' y :=
    ((scaling P ε).hasFDerivAt.add hS).congr_of_eventuallyEq
      (Eventually.of_forall fun z => blowUp_eq hP ε z)
  -- both factors of the derivative are squares of invertible maps
  set U : ℝ → (Config t s →ₗ[ℝ] Config t s) := fun r => LinearMap.id + r • N.toLinearMap
  set S : ℝ → (Config t s →ₗ[ℝ] Config t s) := fun r => (scaling P r).toLinearMap
  have hU : ∀ a b, (U a).comp (U b) = U (a + b) := fun a b => LinearMap.ext fun u => by
    simp [U, hNN, add_smul]; abel
  have hS2 : ∀ a b, (S a).comp (S b) = S (a * b) := fun a b => LinearMap.ext fun u => by
    simp [S, scaling_scaling]
  have hS1 : S 1 = LinearMap.id := LinearMap.ext fun u => scaling_one P u
  have hfac : Φ'.toLinearMap = (U 1).comp (S ε) := LinearMap.ext fun u => by
    have h : N (scaling P ε u) = N u := by rw [← hNr, anchorPart_scaling, hNr]
    simp [U, S, hΦ', h]
  have hpos : 0 < Φ'.det := by
    change 0 < LinearMap.det Φ'.toLinearMap
    rw [hfac, LinearMap.det_comp]
    refine mul_pos ?_ ?_
    · have h : LinearMap.det (U (1 / 2)) ≠ 0 := fun h0 => by
        have := congrArg LinearMap.det (hU (1 / 2) (-(1 / 2)))
        rw [LinearMap.det_comp, h0, zero_mul] at this
        simp [U] at this
      rw [← show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ← hU, LinearMap.det_comp]
      exact mul_self_pos.2 h
    · have hr : (0 : ℝ) < √ε := Real.sqrt_pos.2 hε
      have h : LinearMap.det (S √ε) ≠ 0 := fun h0 => by
        have := congrArg LinearMap.det (hS2 √ε (√ε)⁻¹)
        simp [LinearMap.det_comp, h0, mul_inv_cancel₀ hr.ne', hS1] at this
      rw [← Real.mul_self_sqrt hε.le, ← hS2, LinearMap.det_comp]
      exact mul_self_pos.2 h
  refine ⟨Φ', hd, hpos, ?_⟩
  rw [det_mul_density (contDiff_ringCurve R ε) D (Invariance.isEdgeDirection_edgeTails D) hd
    (σ := fun h _ => pairScale P ε (Diagram.vertexOf (D.pair h)) (Diagram.vertexOf h))
    (fun h => differentiableAt_const _) (fun h => by unfold pairScale; split_ifs <;> positivity)
    (G := fun h z => P.edgeValue D ε z h)
    (fun h => (hasFDerivAt_edgeValue P D ε y h).differentiableAt.hasFDerivAt)
    (fun h => Eventually.of_forall fun z => knotPosition_sub_blowUp hP D ε z h)]
  rfl

theorem continuous_blowUp (hP : P.Valid) (ε : ℝ) : Continuous (P.blowUp ε) := by
  rw [funext (blowUp_eq hP ε)]
  exact (scaling P ε).continuous.add (differentiable_shear P ε).continuous

end Jacobi.ThinRing.Pattern

end
