import Canon.Lemmas.HigherFusion.Ribbon.Regions.TangentLifts

/-!
# Motions of frames and of lifts

A homotopy of frames moves linearly to the one that belongs to its lift, and a lift moves to that of
its frames: only the third rows move, and for given first two rows those that make the determinant
positive form a convex set.

## Main definitions

* `HigherFusion.Region.mixMatrix D F u`: the matrices at the time `u`, a function of the parameters.

## Main results

* `HigherFusion.Region.IsFrameHomotopy.mix`, `HigherFusion.Region.IsTangentLift.mix`
-/

open Set
open scoped Matrix unitInterval

noncomputable section

namespace HigherFusion.Region

variable {P : ParameterSpace} {R K : Region P} {U : Set P.Space} {ψ : P.Space → Fin 3 → ℝ}
  {D : P.Space → Matrix (Fin 3) (Fin 3) ℝ} {L F : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ}

/-- The third rows on the way from those of `F` to those of `HigherFusion.Region.liftRow`. -/
def mixRow (D : P.Space → Matrix (Fin 3) (Fin 3) ℝ) (F : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ)
    (u : P.Point → ℝ) (x : P.Space) (t : I) : Fin 3 → ℝ :=
  (1 - u x.2) • F x t 2 + u x.2 • liftRow D F x t

/-- The matrices with these third rows. -/
def mixMatrix (D : P.Space → Matrix (Fin 3) (Fin 3) ℝ)
    (F : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ) (u : P.Point → ℝ) (x : P.Space) (t : I) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  frameMatrix (planeRows (F x t)) (mixRow D F u x t)

/-- At the time zero nothing has moved. -/
theorem mixMatrix_zero {u : P.Point → ℝ} (h : ∀ s, u s = 0) : mixMatrix D F u = F := by
  funext x t
  rw [mixMatrix, mixRow, h, sub_zero, one_smul, zero_smul, add_zero, frameMatrix_planeRows]

/-- At the time one the matrices are the frames that belong to a lift. -/
theorem mixMatrix_one {u : P.Point → ℝ} (h : ∀ s, u s = 1) (x : P.Space) (t : I) :
    mixMatrix D F u x t = frameMatrix (planeRows (F x t)) (liftRow D F x t) := by
  rw [mixMatrix, mixRow, h, sub_self, zero_smul, one_smul, zero_add]

/-- The frames that belong to a lift depend only on the first two rows. -/
theorem liftRow_congr {x : P.Space} {t : I} (h : planeRows (L x t) = planeRows (F x t)) :
    liftRow D L x t = liftRow D F x t := by
  rw [liftRow, liftRow, h]

/-- These rows are continuous where those of `F` are. -/
theorem IsTangentLift.continuousOn_mixRow (hL : IsTangentLift K U ψ D L) (h : IsLinkMap R K U ψ D)
    (he : ∀ x ∈ U, ∀ t, planeRows (L x t) = planeRows (F x t))
    {u : P.Point → ℝ} (hu : Continuous u) {S : Set (P.Space × I)} (hS : S ⊆ U ×ˢ univ)
    (hF : ContinuousOn (fun z : P.Space × I => F z.1 z.2 2) S) :
    ContinuousOn (fun z : P.Space × I => mixRow D F u z.1 z.2) S := by
  have hu2 : Continuous fun z : P.Space × I => u z.1.2 :=
    hu.comp (continuous_snd.comp continuous_fst)
  exact ((continuous_const.sub hu2).continuousOn.smul hF).add
    (hu2.continuousOn.smul (((hL.continuousOn_liftRow h).mono hS).congr
      fun z hz => (liftRow_congr (he _ (hS hz).1 _)).symm))

/-- Where `F` has the first two rows of a lift and a positive determinant, so have these
matrices. -/
theorem IsTangentLift.det_mixMatrix_pos (hL : IsTangentLift K U ψ D L) {x : P.Space} (hx : x ∈ U)
    {t : I} (ht : 0 < t) (he : planeRows (L x t) = planeRows (F x t)) (hF : 0 < (F x t).det)
    {u : P.Point → ℝ} (hu : ∀ s, u s ∈ Icc 0 1) : 0 < (mixMatrix D F u x t).det := by
  have h2 := hL.det_liftRow_pos hx ht
  rw [he, liftRow_congr he, det_frameMatrix] at h2
  rw [← frameMatrix_planeRows (F x t), det_frameMatrix] at hF
  rw [mixMatrix, det_frameMatrix, mixRow, add_dotProduct, smul_dotProduct, smul_dotProduct]
  obtain ⟨h3, h4⟩ := hu x.2
  rcases eq_or_lt_of_le h3 with h5 | h5
  · rw [← h5]
    simpa using hF
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h4) hF.le) (mul_pos h5 h2)

/-- Where the third row of `F` is already that of the frames, nothing moves. -/
theorem mixRow_eq {u : P.Point → ℝ} {x : P.Space} {t : I} (h : F x t 2 = liftRow D F x t) :
    mixRow D F u x t = F x t 2 := by
  rw [mixRow, ← h, ← add_smul, sub_add_cancel, one_smul]

/-- The frames on the way to those of the lift. -/
theorem IsFrameHomotopy.mix (hF : IsFrameHomotopy U D F) (h : IsLinkMap R K U ψ D)
    {u : P.Point → ℝ} (hu : Continuous u) (hu' : ∀ s, u s ∈ Icc 0 1) :
    IsFrameHomotopy U D (U.indicator (mixMatrix D F u)) := by
  have hL := hF.isTangentLift h
  have he : ∀ x ∈ U, ∀ t, planeRows (U.indicator (overWalls K ψ F) x t) = planeRows (F x t) :=
    fun x hx t => by rw [indicator_of_mem hx, planeRows_overWalls]
  refine (congrArg (IsFrameHomotopy U D) (indicator_congr fun x hx => funext fun t => ?_)).mp
    (hL.isFrameHomotopy (q := mixRow D F u) (hL.continuousOn_mixRow h he hu subset_rfl
      ((continuous_apply (2 : Fin 3)).comp_continuousOn hF.continuousOn)) (fun x hx => ?_)
      (fun x hx => ?_) fun x hx t ht => ?_)
  · rw [he x hx, mixMatrix]
  · rw [mixRow_eq (by rw [hF.zero x hx, ← liftRow_congr (he x hx 0), hL.liftRow_zero h hx]),
      hF.zero x hx]
  · rw [mixRow_eq (by rw [hF.one x hx, ← liftRow_congr (he x hx 1), hL.liftRow_one hx]),
      hF.one x hx]
  · rw [he x hx]
    exact hL.det_mixMatrix_pos hx ht (he x hx t) (hF.det_pos x hx t ht) hu'

/-- The lifts on the way to that of the frames. -/
theorem IsTangentLift.mix (hL : IsTangentLift K U ψ D L) (h : IsLinkMap R K U ψ D)
    {u : P.Point → ℝ} (hu : Continuous u) (hu' : ∀ s, u s ∈ Icc 0 1) :
    IsTangentLift K U ψ D (U.indicator (overWalls K ψ (mixMatrix D L u))) := by
  have e : ∀ x ∈ U, ∀ t, ∀ v ∈ K.tangentSpace (ψ x, x.2),
      v ᵥ* U.indicator (overWalls K ψ (mixMatrix D L u)) x t = v ᵥ* mixMatrix D L u x t :=
    fun x hx t v hv => by rw [indicator_of_mem hx, vecMul_overWalls hv]
  have e' : ∀ v : Fin 3 → ℝ, v 2 = 0 → ∀ x t, v ᵥ* mixMatrix D L u x t = v ᵥ* L x t :=
    fun v hv x t => vecMul_frameMatrix hv _ _
  have h0 : ∀ x ∈ U, (ψ x, x.2) ∉ K.wall → mixMatrix D L u x 0 = L x 0 := fun x hx hw => by
    rw [mixMatrix, mixRow_eq (by rw [(hL.ends hx hw).1, hL.liftRow_zero h hx]),
      frameMatrix_planeRows]
  have h1 : ∀ x ∈ U, (ψ x, x.2) ∉ K.wall → mixMatrix D L u x 1 = L x 1 := fun x hx hw => by
    rw [mixMatrix, mixRow_eq (by rw [(hL.ends hx hw).2, hL.liftRow_one hx]), frameMatrix_planeRows]
  refine ⟨fun x hx => indicator_of_notMem hx _, fun x hx hw t => ?_, fun v => ?_,
    fun x hx t v hv hv0 => ?_, fun x hx v hv => ?_, fun x hx v hv => ?_⟩
  · rw [indicator_of_mem hx, overWalls_of_mem hw, frameMatrix_two]
  · refine ContinuousOn.congr (f := fun z : P.Space × I => v ᵥ* mixMatrix D L u z.1 z.2) ?_
      fun z hz => e _ hz.1.1 _ _ hz.1.2
    by_cases hv : v 2 = 0
    · exact (hL.continuousOn v).congr fun z _ => e' v hv _ _
    · have hS : ({x ∈ U | v ∈ K.tangentSpace (ψ x, x.2)} ×ˢ univ : Set (P.Space × I)) ⊆
        U ×ˢ univ := fun z hz => ⟨hz.1.1, hz.2⟩
      have hc := (hL.continuousOn (Pi.single 2 1)).mono
        (t := {x ∈ U | v ∈ K.tangentSpace (ψ x, x.2)} ×ˢ univ) fun z hz =>
          ⟨⟨hz.1.1, mem_tangentSpace_of_notMem (fun h => hv (hz.1.2 h)) _⟩, hz.2⟩
      have hc' := hL.continuousOn_frameMatrix hS (hL.continuousOn_mixRow (F := L) h
        (fun _ _ _ => rfl) hu hS (hc.congr fun z _ =>
          (Matrix.single_one_vecMul 2 (L z.1 z.2)).symm))
      exact (Continuous.matrix_vecMul continuous_const continuous_id).comp_continuousOn hc'
  · rw [e x hx t v hv] at hv0
    by_cases hw : (ψ x, x.2) ∈ K.wall
    · exact hL.injective x hx t v hv ((e' v (hv hw) x t).symm.trans hv0)
    · refine (Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
        (Ne.isUnit (ne_of_gt ?_)))) (hv0.trans (Matrix.zero_vecMul _).symm)
      rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with rfl | ht
      · exact (h0 x hx hw).symm ▸ hL.det_pos hx hw 0
      · exact hL.det_mixMatrix_pos hx ht rfl (hL.det_pos hx hw t) hu'
  · rw [e x hx 0 v hv, ← hL.zero x hx v hv]
    by_cases hw : (ψ x, x.2) ∈ K.wall
    · exact e' v (hv hw) x 0
    · rw [h0 x hx hw]
  · rw [e x hx 1 v hv]
    by_cases hw : (ψ x, x.2) ∈ K.wall
    · rw [e' v (hv hw) x 1, hL.one x hx v hv]
    · rw [h1 x hx hw, hL.one x hx v hv]

end HigherFusion.Region

end
