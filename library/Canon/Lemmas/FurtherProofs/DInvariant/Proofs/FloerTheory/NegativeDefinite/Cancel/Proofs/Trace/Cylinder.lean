import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Corner

/-!
# The cylinder in the band

Over a point of the manifold the cylinder runs from the bottom of the band up to one half less the
depth, which is the positive part of three quarters less four times the square of the radius in
the tube.

## Main definitions

* `FloerTheory.NegativeDefinite.Trace.depth T`: the depth over the manifold.
* `FloerTheory.NegativeDefinite.Trace.cylinderTime T`: the height and the point of the cylinder.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.squareRadius`: the radius of the
  attaching tube. -/

open scoped Manifold ContDiff Topology unitInterval

open Set Function Filter Manifold

open Canon (coreCircle)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

/-- The radius of the attaching tube of the square. -/
def squareRadius : ℝ := √3 / 4

/-- The radius is positive. -/
theorem squareRadius_pos : 0 < squareRadius := div_pos (Real.sqrt_pos.2 (by norm_num)) four_pos

/-- Its square. -/
theorem squareRadius_sq : squareRadius ^ 2 = 3 / 16 := by
  rw [squareRadius, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

variable {N : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) N.carrier 1}
  (T : Knot.Tube K)

/-- The depth of the cylinder over a point of the manifold. -/
def depth : N.carrier → ℝ :=
  Function.extend (T.circleTube 0) (fun q => depthProfile (‖q.2‖ ^ 2)) fun _ => -1

/-- The depth in the tube. -/
theorem depth_circleTube (q : Circle × ℂ) :
    depth T (T.circleTube 0 q) = depthProfile (‖q.2‖ ^ 2) :=
  (T.injective_circleTube 0).extend_apply _ _ q

/-- Off the tube the depth is minus one. -/
theorem depth_of_notMem {x : N.carrier} (hx : x ∉ range (T.circleTube 0)) : depth T x = -1 :=
  Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨q, hq⟩

/-- The depth is at most three quarters. -/
theorem depth_le (x : N.carrier) : depth T x ≤ 3 / 4 := by
  by_cases hx : x ∈ range (T.circleTube 0)
  · obtain ⟨q, rfl⟩ := hx
    rw [depth_circleTube]
    exact depthProfile_le (sq_nonneg _)
  · rw [depth_of_notMem T hx]
    norm_num

/-- The depth is not negative exactly on the closed tube of the attaching radius. -/
theorem depth_nonneg_iff (x : N.carrier) :
    0 ≤ depth T x ↔ ∃ q, ‖q.2‖ ≤ squareRadius ∧ T.circleTube 0 q = x := by
  have key : ∀ w : ℂ, 0 ≤ depthProfile (‖w‖ ^ 2) ↔ ‖w‖ ≤ squareRadius := fun w => by
    rw [depthProfile_nonneg_iff, ← squareRadius_sq,
      pow_le_pow_iff_left₀ (norm_nonneg _) squareRadius_pos.le two_ne_zero]
  constructor
  · intro h
    by_cases hx : x ∈ range (T.circleTube 0)
    · obtain ⟨q, rfl⟩ := hx
      rw [depth_circleTube] at h
      exact ⟨q, (key q.2).1 h, rfl⟩
    · rw [depth_of_notMem T hx] at h
      norm_num at h
  · rintro ⟨q, hq, rfl⟩
    rw [depth_circleTube]
    exact (key q.2).2 hq

/-- In the closed tube of the attaching radius the depth is linear. -/
theorem depth_circleTube_of_le {q : Circle × ℂ} (hq : ‖q.2‖ ≤ squareRadius) :
    depth T (T.circleTube 0 q) = 3 / 4 - 4 * ‖q.2‖ ^ 2 := by
  rw [depth_circleTube, depthProfile_of_le]
  nlinarith [squareRadius_sq, pow_le_pow_left₀ (norm_nonneg q.2) hq 2]

/-- On the core the depth is three quarters. -/
theorem depth_core {x : N.carrier} (hx : x ∈ coreCircle (T.circleTube 0)) : depth T x = 3 / 4 := by
  obtain ⟨z, rfl⟩ := hx
  show depth T (T.circleTube 0 (z, 0)) = _
  rw [depth_circleTube_of_le T (by simp [squareRadius_pos.le])]
  simp

/-- The depth is smooth. -/
theorem contMDiff_depth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (depth T) := fun x => by
  by_cases hx : x ∈ range (T.circleTube 0)
  · obtain ⟨q, rfl⟩ := hx
    have hl := T.isLocalDiffeomorph_circleTube 0 q
    have hs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
        fun p : Circle × ℂ => depthProfile (‖p.2‖ ^ 2) :=
      (contDiff_depthProfile.comp ((contDiff_id (E := ℂ)).norm_sq ℝ)).contMDiff.comp contMDiff_snd
    refine ((hs.contMDiffAt).comp _ hl.localInverse_isLocalDiffeomorphAt.contMDiffAt
      ).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy
    conv_lhs => rw [← hl.localInverse_right_inv hy]
    exact depth_circleTube T _
  · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
    have hK : IsClosed (T.circleTube 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)) :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image
        (T.isOpenEmbedding_circleTube 0).continuous).isClosed
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
    by_cases hy' : y ∈ range (T.circleTube 0)
    · obtain ⟨p, rfl⟩ := hy'
      rw [depth_circleTube, depthProfile_of_one_le]
      have : 1 < ‖p.2‖ := lt_of_not_ge fun h => hy ⟨p, ⟨mem_univ _, by simpa using h⟩, rfl⟩
      nlinarith
    · exact depth_of_notMem T hy'

/-- The height and the point of the cylinder. -/
def cylinderTime (z : N.carrier × I) : ℝ × N.carrier :=
  (1 / 2 - cornerDrop (depth T z.1) (1 - z.2), z.1)

/-- The heights of the cylinder are in the band. -/
theorem cylinderTime_mem_Icc (z : N.carrier × I) :
    (cylinderTime T z).1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 - max (depth T z.1) 0) := by
  obtain ⟨h₁, h₂⟩ := cornerDrop_mem (a := 1 - (z.2 : ℝ)) (depth_le T z.1)
    ⟨by linarith [z.2.2.2], by linarith [z.2.2.1]⟩
  exact ⟨show -(1 / 2 : ℝ) ≤ 1 / 2 - _ by linarith, show 1 / 2 - _ ≤ 1 / 2 - _ by linarith⟩

/-- The bottom of the cylinder. -/
theorem cylinderTime_zero (x : N.carrier) : cylinderTime T (x, 0) = (-(1 / 2), x) := by
  refine Prod.ext ?_ rfl
  show 1 / 2 - cornerDrop (depth T x) (1 - ((0 : I) : ℝ)) = _
  rw [show (1 : ℝ) - ((0 : I) : ℝ) = 1 by simp, cornerDrop_one]
  norm_num

/-- The top of the cylinder. -/
theorem cylinderTime_one (x : N.carrier) :
    cylinderTime T (x, 1) = (1 / 2 - max (depth T x) 0, x) := by
  refine Prod.ext ?_ rfl
  show 1 / 2 - cornerDrop (depth T x) (1 - ((1 : I) : ℝ)) = _
  rw [show (1 : ℝ) - ((1 : I) : ℝ) = 0 by simp, cornerDrop_zero]

/-- The cylinder is injective. -/
theorem injective_cylinderTime : Injective (cylinderTime T) := fun z z' h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨x, s⟩ := z
  obtain ⟨x', s'⟩ := z'
  obtain rfl : x = x' := h₂
  simp only [cylinderTime, sub_right_inj] at h₁
  have := (strictMonoOn_cornerDrop (depth_le T x)).injOn
    ⟨by linarith [s.2.2], by linarith [s.2.1]⟩ ⟨by linarith [s'.2.2], by linarith [s'.2.1]⟩ h₁
  exact Prod.ext rfl (Subtype.ext (by linarith))

/-- The cylinder is continuous. -/
theorem continuous_cylinderTime : Continuous (cylinderTime T) := by
  have hd : Continuous fun z : N.carrier × I => depth T z.1 :=
    (contMDiff_depth T).continuous.comp continuous_fst
  have ha : Continuous fun z : N.carrier × I => 1 - (z.2 : ℝ) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  exact (continuous_const.sub (ha.add ((continuous_const.sub ha).mul
    ((hd.add ((hd.pow 2).add ((ha.pow 2).div_const 4)).sqrt).div_const 2)))).prodMk continuous_fst

/-- Off the corner the cylinder is smooth with injective differential. -/
theorem cylinderTime_spec {z : N.carrier × I} (hz : depth T z.1 ≠ 0 ∨ (z.2 : ℝ) ≠ 1) :
    ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (cylinderTime T) z ∧
      Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (cylinderTime T) z) := by
  have ha : (1 - (z.2 : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [z.2.2.2], by linarith [z.2.2.1]⟩
  have hne : depth T z.1 ≠ 0 ∨ 1 - (z.2 : ℝ) ≠ 0 := hz.imp_right fun h h' => h (by linarith)
  set G : ℝ × ℝ → ℝ := fun q => 1 / 2 - cornerDrop q.1 q.2
  have hG : ContDiffAt ℝ ∞ G (depth T z.1, 1 - (z.2 : ℝ)) :=
    contDiffAt_const.sub (contDiffAt_cornerDrop hne)
  have hin : ContMDiff ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun z : N.carrier × I => (depth T z.1, 1 - (z.2 : ℝ)) :=
    ((contMDiff_depth T).comp contMDiff_fst).prodMk_space
      (contMDiff_const.sub (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  have hsmooth : ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (cylinderTime T) z :=
    ((hG.contMDiffAt).comp z hin.contMDiffAt).prodMk contMDiffAt_fst
  refine ⟨hsmooth, ?_⟩
  obtain ⟨x, s⟩ := z
  have hmd := hsmooth.mdifferentiableAt (by simp)
  have h2 : mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡 3) (fun q : N.carrier × I => (cylinderTime T q).2)
      (x, s) = ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 1)) :=
    mfderiv_fst
  have hline : MDifferentiableAt (𝓡∂ 1) ((𝓡 3).prod (𝓡∂ 1)) (fun t : I => (x, t)) s :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hsec : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
      (fun t : I => (cylinderTime T (x, t)).1) s) := by
    obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_cornerDrop (depth_le T x) ha hne
    have hγ : HasDerivAt (fun t : ℝ => 1 / 2 - cornerDrop (depth T x) (1 - t)) d (s : ℝ) := by
      exact ((hd.comp (s : ℝ) ((hasDerivAt_id' (s : ℝ)).const_sub 1)).const_sub (1 / 2)).congr_deriv
        (by ring)
    exact injective_mfderiv_comp_subtypeVal_Icc s hγ.differentiableAt (hγ.deriv ▸ hd0.ne')
  intro v w hvw
  have e₂ : ∀ u : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1),
      u.1 = (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (cylinderTime T) (x, s) u).2 :=
    fun u => by
    have h := DFunLike.congr_fun ((((hasMFDerivAt_snd (cylinderTime T (x, s))).comp (x, s) hmd.hasMFDerivAt).mfderiv.symm).trans h2) u
    exact h.symm
  have hv : v.1 = w.1 := by rw [e₂ v, e₂ w, hvw]
  refine Prod.ext hv ?_
  have e₁ : ∀ u : EuclideanSpace ℝ (Fin 1),
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : I => (cylinderTime T (x, t)).1) s u =
        (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (cylinderTime T) (x, s)
          ((0 : EuclideanSpace ℝ (Fin 3)), u)).1 := fun u =>
    DFunLike.congr_fun ((((hasMFDerivAt_fst (cylinderTime T (x, s))).comp (x, s)
      hmd.hasMFDerivAt).comp s
      ((hasMFDerivAt_const x s).prodMk (hasMFDerivAt_id s))).mfderiv) u
  let A : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (cylinderTime T) (x, s)
  let v' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) := v
  let w' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) := w
  have hA : A v' = A w' := hvw
  have hv' : v'.1 = w'.1 := hv
  refine hsec ?_
  rw [e₁, e₁]
  show (A ((0 : EuclideanSpace ℝ (Fin 3)), v'.2)).1 = (A ((0 : EuclideanSpace ℝ (Fin 3)), w'.2)).1
  rw [show ((0 : EuclideanSpace ℝ (Fin 3)), v'.2) = v' - (v'.1, 0) from
      Prod.ext (by simp) (by simp),
    show ((0 : EuclideanSpace ℝ (Fin 3)), w'.2) = w' - (v'.1, 0) from
      Prod.ext (by simp [hv']) (by simp), map_sub, map_sub, hA]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
