import Canon.Lemmas.HigherFusion.Ribbon.CompletingRow
import Canon.Lemmas.HigherFusion.Ribbon.Regions.LinkMaps

/-!
# Solid framings as lifts of the tangent classifier

The fibrewise tangent classifier of a constructible bundle takes a point to the tangent space of its
stratum and an exit path to an injection of tangent spaces.  A solid framing lifts it to the vector
spaces with an injection to `ℝ³` (Ayala and Francis, Definition 2.33).  For the bundle over the
1-simplex with the link map `ψ : U → K` the exit paths from the special fibre `K` to the generic one
are the points of `U`.  The injection at `x ∈ U` goes from the tangent space of the stratum of `ψ x`
to `ℝ³` and is a right inverse of the derivative or, what comes to the same, the adjoint of the
derivative.  A lift that is standard on both fibres consists of homotopies, through injections, from
these injections to the inclusions.

The homotopies of frames of a framed map give such lifts, and every lift comes from a homotopy of
frames.

## Main definitions

* `HigherFusion.Region.IsTangentLift`: the conditions on a lift.
* `HigherFusion.Region.liftFrames`: the homotopy of frames that belongs to a lift.

## Main results

* `HigherFusion.Region.IsFrameHomotopy.isTangentLift`
* `HigherFusion.Region.IsTangentLift.isFrameHomotopy_liftFrames`
* `HigherFusion.Region.IsTangentLift.zero_le_det`
-/

open Filter Set Topology
open scoped ContDiff Matrix unitInterval

noncomputable section

namespace HigherFusion.Region

variable {P : ParameterSpace} {R K : Region P} {U : Set P.Space} {ψ : P.Space → Fin 3 → ℝ}
  {D : P.Space → Matrix (Fin 3) (Fin 3) ℝ} {F L : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ}

/-- The conditions on a lift of the fibrewise tangent classifier, standard on both fibres, of the
bundle with the map `ψ` on `U` and its derivative `D`.  At a point `x` of `U` the rows of `L x t`
are the images of the standard basis under an injection to `ℝ³` of the tangent space of the stratum
of `ψ x`; over a wall this is a plane, and the third row is zero.  At the time zero the injection is
the adjoint of the derivative, at the time one the inclusion.  The image of a vector is continuous
on all points at which the vector is tangent: so the injections for the strata of `K` fit
together. -/
structure IsTangentLift (K : Region P) (U : Set P.Space) (ψ : P.Space → Fin 3 → ℝ)
    (D : P.Space → Matrix (Fin 3) (Fin 3) ℝ) (L : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ) :
    Prop where
  eq_zero : ∀ x ∉ U, L x = 0
  wall : ∀ x ∈ U, (ψ x, x.2) ∈ K.wall → ∀ t, L x t 2 = 0
  continuousOn : ∀ v, ContinuousOn (fun z : P.Space × I => v ᵥ* L z.1 z.2)
    ({x ∈ U | v ∈ K.tangentSpace (ψ x, x.2)} ×ˢ univ)
  injective : ∀ x ∈ U, ∀ t, ∀ v ∈ K.tangentSpace (ψ x, x.2), v ᵥ* L x t = 0 → v = 0
  zero : ∀ x ∈ U, ∀ v ∈ K.tangentSpace (ψ x, x.2), v ᵥ* L x 0 = v ᵥ* D x
  one : ∀ x ∈ U, ∀ v ∈ K.tangentSpace (ψ x, x.2), v ᵥ* L x 1 = v

open scoped Classical in
/-- The matrices `F x t` without their third row where `ψ x` lies on a wall. -/
def overWalls (K : Region P) (ψ : P.Space → Fin 3 → ℝ)
    (F : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ) (x : P.Space) (t : I) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if (ψ x, x.2) ∈ K.wall then frameMatrix (planeRows (F x t)) 0 else F x t

/-- Over a wall the third row is zero. -/
theorem overWalls_of_mem {x : P.Space} (h : (ψ x, x.2) ∈ K.wall) (t : I) :
    overWalls K ψ F x t = frameMatrix (planeRows (F x t)) 0 :=
  if_pos h

/-- Elsewhere nothing changes. -/
theorem overWalls_of_notMem {x : P.Space} (h : (ψ x, x.2) ∉ K.wall) (t : I) :
    overWalls K ψ F x t = F x t :=
  if_neg h

/-- The matrix over the walls depends only on the given one. -/
theorem overWalls_congr {G : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ} {x : P.Space} {t : I}
    (h : F x t = G x t) : overWalls K ψ F x t = overWalls K ψ G x t := by
  rw [overWalls, overWalls, h]

/-- The first two rows do not change. -/
theorem planeRows_overWalls (x : P.Space) (t : I) :
    planeRows (overWalls K ψ F x t) = planeRows (F x t) := by
  by_cases h : (ψ x, x.2) ∈ K.wall
  · rw [overWalls_of_mem h, planeRows_frameMatrix]
  · rw [overWalls_of_notMem h]

/-- On tangent vectors the rows over the walls do not count. -/
theorem vecMul_overWalls {x : P.Space} {v : Fin 3 → ℝ} (hv : v ∈ K.tangentSpace (ψ x, x.2))
    (t : I) : v ᵥ* overWalls K ψ F x t = v ᵥ* F x t := by
  by_cases h : (ψ x, x.2) ∈ K.wall
  · rw [overWalls_of_mem h, vecMul_frameMatrix (hv h)]
  · rw [overWalls_of_notMem h]

/-- **A homotopy of frames gives a lift of the tangent classifier.** -/
theorem IsFrameHomotopy.isTangentLift (h : IsLinkMap R K U ψ D) (hF : IsFrameHomotopy U D F) :
    IsTangentLift K U ψ D (U.indicator (overWalls K ψ F)) := by
  have e : ∀ x ∈ U, ∀ t, ∀ v ∈ K.tangentSpace (ψ x, x.2),
      v ᵥ* U.indicator (overWalls K ψ F) x t = v ᵥ* F x t := fun x hx t v hv => by
    rw [indicator_of_mem hx, vecMul_overWalls hv]
  refine ⟨fun x hx => indicator_of_notMem hx _, fun x hx hw t => ?_, fun v => ?_,
    fun x hx t v hv h0 => ?_, fun x hx v hv => ?_, fun x hx v hv => ?_⟩
  · rw [indicator_of_mem hx, overWalls_of_mem hw, frameMatrix_two]
  · refine ContinuousOn.congr (f := fun z : P.Space × I => v ᵥ* F z.1 z.2) ?_
      fun z hz => e _ hz.1.1 _ _ hz.1.2
    exact (Continuous.matrix_vecMul continuous_const continuous_id).comp_continuousOn
      (hF.continuousOn.mono fun z hz => ⟨hz.1.1, hz.2⟩)
  · rw [e x hx t v hv] at h0
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with rfl | ht
    · rw [hF.zero x hx] at h0
      exact h.eq_zero_of_vecMul hx hv h0
    · exact (Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
        (Ne.isUnit (hF.det_pos x hx t ht).ne'))) (h0.trans (Matrix.zero_vecMul _).symm)
  · rw [e x hx 0 v hv, hF.zero x hx]
  · rw [e x hx 1 v hv, hF.one x hx, Matrix.vecMul_one]

/-- Horizontal vectors are tangent to all strata. -/
theorem mem_tangentSpace {v : Fin 3 → ℝ} (hv : v 2 = 0) (y : P.Space) : v ∈ K.tangentSpace y :=
  fun _ => hv

/-- The third row of the frames that belong to a lift. -/
def liftRow (D : P.Space → Matrix (Fin 3) (Fin 3) ℝ)
    (L : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ) (x : P.Space) (t : I) : Fin 3 → ℝ :=
  thirdRow (D x 2) (planeRows (L x t)) t

namespace IsTangentLift

/-- The first two rows of a lift have a cross product. -/
theorem rowCross_pos (h : IsTangentLift K U ψ D L) {x : P.Space} (hx : x ∈ U) (t : I) :
    0 < rowCross (planeRows (L x t)) ⬝ᵥ rowCross (planeRows (L x t)) :=
  rowCross_planeRows_pos fun v hv h0 => h.injective x hx t v (mem_tangentSpace hv _) h0

/-- The first two rows of a lift are continuous. -/
theorem continuousOn_planeRows (h : IsTangentLift K U ψ D L) :
    ContinuousOn (fun z : P.Space × I => planeRows (L z.1 z.2)) (U ×ˢ univ) := by
  refine continuousOn_clm_apply.2 fun w => continuousOn_pi.2 fun i => ?_
  have h1 := (h.continuousOn (Pi.single i.castSucc 1)).mono (t := U ×ˢ univ) fun z hz =>
    ⟨⟨hz.1, mem_tangentSpace (by fin_cases i <;> simp) _⟩, hz.2⟩
  refine ContinuousOn.congr
    (f := fun z : P.Space × I => (Pi.single i.castSucc 1 ᵥ* L z.1 z.2) ⬝ᵥ w)
    ((Continuous.dotProduct continuous_id continuous_const).comp_continuousOn h1) fun z _ => ?_
  exact congrArg (· ⬝ᵥ w) (Matrix.single_one_vecMul i.castSucc (L z.1 z.2)).symm

/-- The matrices with the first two rows of a lift and continuous third rows are continuous. -/
theorem continuousOn_frameMatrix (h : IsTangentLift K U ψ D L) {S : Set (P.Space × I)}
    (hS : S ⊆ U ×ˢ univ) {q : P.Space → I → Fin 3 → ℝ}
    (hq : ContinuousOn (fun z : P.Space × I => q z.1 z.2) S) :
    ContinuousOn (fun z : P.Space × I => frameMatrix (planeRows (L z.1 z.2)) (q z.1 z.2)) S := by
  have h1 := continuous_frameMatrix.comp_continuousOn'
    ((h.continuousOn_planeRows.mono hS).prodMk hq)
  exact h1

/-- The first two rows of a lift at the time one. -/
theorem planeRows_one (h : IsTangentLift K U ψ D L) {x : P.Space} (hx : x ∈ U) :
    planeRows (L x 1) = planeRows 1 :=
  planeRows_eq_of_vecMul fun v hv =>
    (h.one x hx v (mem_tangentSpace hv _)).trans (Matrix.vecMul_one v).symm

/-- **Third rows complete a lift to a homotopy of frames.** -/
theorem isFrameHomotopy (h : IsTangentLift K U ψ D L) {q : P.Space → I → Fin 3 → ℝ}
    (hq : ContinuousOn (fun z : P.Space × I => q z.1 z.2) (U ×ˢ univ))
    (h0 : ∀ x ∈ U, q x 0 = D x 2) (h1 : ∀ x ∈ U, q x 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2)
    (hd : ∀ x ∈ U, ∀ t, 0 < t → 0 < (frameMatrix (planeRows (L x t)) (q x t)).det) :
    IsFrameHomotopy U D (U.indicator fun x t => frameMatrix (planeRows (L x t)) (q x t)) := by
  have e : ∀ x ∈ U, ∀ t, U.indicator (fun x t => frameMatrix (planeRows (L x t)) (q x t)) x t =
      frameMatrix (planeRows (L x t)) (q x t) := fun x hx t =>
    congrFun (indicator_of_mem hx fun x t => frameMatrix (planeRows (L x t)) (q x t)) t
  refine ⟨fun x hx => indicator_of_notMem hx _, ?_, fun x hx => ?_, fun x hx t ht => ?_,
    fun x hx => ?_⟩
  · exact (h.continuousOn_frameMatrix subset_rfl hq).congr fun z hz => e _ hz.1 _
  · rw [e x hx, h0 x hx, planeRows_eq_of_vecMul fun v hv => h.zero x hx v (mem_tangentSpace hv _),
      frameMatrix_planeRows]
  · rw [e x hx]
    exact hd x hx t ht
  · rw [e x hx, h1 x hx, h.planeRows_one hx]
    exact frameMatrix_planeRows 1

/-- This row is continuous. -/
theorem continuousOn_liftRow (h : IsTangentLift K U ψ D L) (hD : IsLinkMap R K U ψ D) :
    ContinuousOn (fun z : P.Space × I => liftRow D L z.1 z.2) (U ×ˢ univ) := by
  have h1 : ContinuousOn (fun z : P.Space × I => D z.1 2) (U ×ˢ univ) :=
    ((continuous_apply (2 : Fin 3)).comp_continuousOn' hD.continuousOn).comp
      continuous_fst.continuousOn fun _ hz => hz.1
  have h2 := continuousOn_thirdRow.comp' (h1.prodMk (h.continuousOn_planeRows.prodMk
    (continuous_subtype_val.comp' continuous_snd).continuousOn)) fun z hz => h.rowCross_pos hz.1 z.2
  exact h2

/-- At the time zero it is the third row of the derivative. -/
theorem liftRow_zero (h : IsTangentLift K U ψ D L) (hD : IsLinkMap R K U ψ D) {x : P.Space}
    (hx : x ∈ U) : liftRow D L x 0 = D x 2 := by
  refine thirdRow_zero ?_
  rw [planeRows_eq_of_vecMul fun v hv => h.zero x hx v (mem_tangentSpace hv _), ← det_frameMatrix,
    frameMatrix_planeRows]
  exact hD.det_nonneg x hx

/-- At the time one it is the standard row. -/
theorem liftRow_one (h : IsTangentLift K U ψ D L) {x : P.Space} (hx : x ∈ U) :
    liftRow D L x 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 := by
  rw [liftRow, h.planeRows_one hx]
  exact thirdRow_one _

/-- With this row the determinant is positive after the time zero. -/
theorem det_liftRow_pos (h : IsTangentLift K U ψ D L) {x : P.Space} (hx : x ∈ U) {t : I}
    (ht : 0 < t) : 0 < (frameMatrix (planeRows (L x t)) (liftRow D L x t)).det := by
  rw [liftRow, det_thirdRow _ (h.rowCross_pos hx t)]
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with rfl | h1
  · simp [h.planeRows_one hx, rowCross_planeRows_one, one_two_dotProduct]
  · exact add_pos_of_nonneg_of_pos (le_max_left _ _) (mul_pos ht (sub_pos.2 h1))

end IsTangentLift

/-- The frames that belong to a lift. -/
def liftFrames (U : Set P.Space) (D : P.Space → Matrix (Fin 3) (Fin 3) ℝ)
    (L : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ) : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ :=
  U.indicator fun x t => frameMatrix (planeRows (L x t)) (liftRow D L x t)

/-- The frames that belong to a lift, on its set. -/
theorem liftFrames_of_mem {x : P.Space} (hx : x ∈ U) (t : I) :
    liftFrames U D L x t = frameMatrix (planeRows (L x t)) (liftRow D L x t) :=
  congrFun (indicator_of_mem hx fun x t => frameMatrix (planeRows (L x t)) (liftRow D L x t)) t

/-- A lift gives a homotopy of frames. -/
theorem IsTangentLift.isFrameHomotopy_liftFrames (hL : IsTangentLift K U ψ D L)
    (h : IsLinkMap R K U ψ D) : IsFrameHomotopy U D (liftFrames U D L) :=
  hL.isFrameHomotopy (hL.continuousOn_liftRow h) (fun _ hx => hL.liftRow_zero h hx)
    (fun _ hx => hL.liftRow_one hx) fun _ hx _ ht => hL.det_liftRow_pos hx ht

/-- Off the walls all vectors are tangent. -/
theorem mem_tangentSpace_of_notMem {y : P.Space} (h : y ∉ K.wall) (v : Fin 3 → ℝ) :
    v ∈ K.tangentSpace y :=
  fun hy => absurd hy h

/-- Off the walls a lift starts at the derivative and ends at the unit matrix. -/
theorem IsTangentLift.ends (hL : IsTangentLift K U ψ D L) {x : P.Space} (hx : x ∈ U)
    (hw : (ψ x, x.2) ∉ K.wall) : L x 0 = D x ∧ L x 1 = 1 :=
  ⟨Matrix.ext_of_single_vecMul fun _ => hL.zero x hx _ (mem_tangentSpace_of_notMem hw _),
    Matrix.ext_of_single_vecMul fun _ =>
      (hL.one x hx _ (mem_tangentSpace_of_notMem hw _)).trans (Matrix.vecMul_one _).symm⟩

/-- Off the walls a lift has positive determinants. -/
theorem IsTangentLift.det_pos (hL : IsTangentLift K U ψ D L) {x : P.Space} (hx : x ∈ U)
    (hw : (ψ x, x.2) ∉ K.wall) (t : I) : 0 < (L x t).det := by
  have hT := mem_tangentSpace_of_notMem hw
  have hne : ∀ t, (L x t).det ≠ 0 := fun t => IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.vecMul_injective_iff_isUnit.1 fun v w hvw => sub_eq_zero.1
      (hL.injective x hx t _ (hT _) ((Matrix.sub_vecMul _ _ _).trans (sub_eq_zero.2 hvw)))))
  have hc : Continuous (L x) := by
    refine continuous_matrix fun i j => ?_
    have h1 := (hL.continuousOn (Pi.single i 1)).comp (f := fun t : I => (x, t)) (s := univ)
      (by fun_prop) fun t _ => ⟨⟨hx, hT _⟩, mem_univ _⟩
    rw [continuousOn_univ] at h1
    refine ((continuous_apply j).comp h1).congr fun t => ?_
    exact congrFun (Matrix.single_one_vecMul i (L x t)) j
  by_contra! h
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc.matrix_det (c := 0) ⟨t, h⟩
    ⟨1, by simp [(hL.ends hx hw).2]⟩
  exact hne s hs

/-- **Where the region is three-dimensional and the walls are thin, a bundle with a lift does not
reverse the orientation.** -/
theorem IsTangentLift.zero_le_det (hL : IsTangentLift K U ψ D L)
    (hU : ∃ O, IsOpen O ∧ U = O ∩ R.space) (hD : ContinuousOn D U) {x : P.Space} (hx : x ∈ U)
    (hψ : HasFDerivWithinAt (fun y => ψ (y, x.2)) (Matrix.toLin' (D x)).toContinuousLinearMap
      {y | (y, x.2) ∈ R.space} x.1)
    (hR : UniqueDiffWithinAt ℝ {y | (y, x.2) ∈ R.space} x.1)
    (hK : ∀ᶠ y in 𝓝 (ψ x), (y, x.2) ∈ K.wall → y 2 = ψ x 2) : 0 ≤ (D x).det := by
  by_contra! h
  have hpos : ∀ y ∈ U, (ψ y, y.2) ∉ K.wall → 0 < (D y).det := fun y hy hw =>
    (hL.ends hy hw).1 ▸ hL.det_pos hy hw 0
  have hmap : Tendsto (fun y => (y, x.2)) (𝓝[{y | (y, x.2) ∈ R.space}] x.1) (𝓝[U] x) := by
    obtain ⟨O, hO, rfl⟩ := hU
    have hc : Continuous fun y : Fin 3 → ℝ => (y, x.2) := by fun_prop
    refine tendsto_nhdsWithin_iff.2 ⟨hc.continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hc.continuousAt.preimage_mem_nhds (hO.mem_nhds hx.1))] with y hy hy' using ⟨hy', hy⟩
  have h1 : ∀ᶠ y in 𝓝[{y | (y, x.2) ∈ R.space}] x.1, ψ (y, x.2) 2 = ψ x 2 := by
    have hd : ∀ᶠ y in 𝓝[U] x, (D y).det < 0 := (hD x hx).eventually (p := fun A => A.det < 0)
      ((continuous_id.matrix_det.continuousAt).eventually_lt continuousAt_const h)
    filter_upwards [hmap.eventually hd, hmap.eventually self_mem_nhdsWithin,
      hψ.continuousWithinAt.eventually hK] with y hy hyU hyK
    exact hyK (by_contra fun hw => hy.not_gt (hpos _ hyU hw))
  have h2 : HasFDerivWithinAt (fun y => ψ (y, x.2) 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ)
      {y | (y, x.2) ∈ R.space} x.1 :=
    (hasFDerivWithinAt_const (ψ x 2) _ _).congr_of_eventuallyEq h1 rfl
  have h3 := hR.eq (hasFDerivWithinAt_pi'.1 hψ 2) h2
  refine h.ne (Matrix.det_eq_zero_of_row_eq_zero 2 fun j => ?_)
  simpa using DFunLike.congr_fun h3 (Pi.single j 1)

end HigherFusion.Region

end
