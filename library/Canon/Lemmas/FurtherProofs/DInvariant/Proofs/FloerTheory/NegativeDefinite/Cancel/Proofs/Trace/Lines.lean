import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Band
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Field

/-!
# The lines of the field of a band

The field of the handles of a surgery is a positive multiple of the time field on the levels and
is the time field over the points of the surgered manifold away from the middle.  So in the band
it is the collar direction near both ends.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.exists_traceField_level_smul`: on the
  levels.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.traceField_topPoint`: over the
  surgered manifold.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.IsBand.differential_collar`: in a
  collar. -/

open scoped Manifold ContDiff Topology

open Set Function Filter Manifold BordismPresentation.Signature
  BordismPresentation.Signature.HandleCobordism
  FurtherProofs.DInvariant.BordismPresentation.Signature.HandleCobordism

open Canon (IsFramedSurgeryGluing coreCircle differential)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open FurtherProofs.DInvariant

variable {N N' : BordismB.ClosedOrientedManifold 3} {ι₀ : Type}
  {τ : ι₀ → Circle × ℂ → N.carrier} {σ : ι₀ → Circle × ℂ → N'.carrier}
  {ψ : N.carrier → N'.carrier}
  (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ)
  [Nonempty N.carrier]

/-- On the levels the field is a positive multiple of the time field. -/
theorem exists_traceField_level_smul {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) :
    ∃ s : ℝ, 0 < s ∧ traceField g (level g q) =
      s • differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (level g) q ((1 : ℝ), 0) := by
  by_cases h : ∃ i p, handle g i p = level g q
  · obtain ⟨i, p, hp⟩ := h
    obtain ⟨hp0, rfl⟩ := (level_eq_handle_iff g hq).1 hp.symm
    refine ⟨2 * handleSpeed p * handleSize p, mul_pos (mul_pos two_pos (handleSpeed_pos
      fun h0 => hp0 (by simp [h0]))) (handleSize_pos fun h0 => hp0 (by simp [h0])), ?_⟩
    rw [← hp, traceField_handle]
    have he : handle g i =ᶠ[𝓝 p] level g ∘ timeTube (τ i) := by
      filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds
        (show p ∈ Prod.fst ⁻¹' {x : ℂ | x ≠ 0} from hp0)] with r hr using handle_eq_level g i hr
    refine (DFunLike.congr_fun (he.mfderiv_eq.trans (mfderiv_comp p
      ((isLocalDiffeomorphAt_level g (timeTube_mem_levelDomain g i hp0)).mdifferentiableAt
        (by simp))
      ((isLocalDiffeomorphAt_timeTube g i hp0).mdifferentiableAt (by simp))))
      (handleVel p)).trans ?_
    show differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (level g) (timeTube (τ i) p)
      (differential 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeTube (τ i)) p (handleVel p)) = _
    rw [mfderiv_timeTube_handleVel g i hp0, ← map_smul]
    congr 1
    simp
  · refine ⟨1, one_pos, ?_⟩
    rw [one_smul, traceField_level g hq fun hb => h ?_]
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hb
    exact ⟨i, p, hp⟩

/-- **Over the surgered manifold the field is the time field** away from the middle. -/
theorem traceField_topPoint {q : ℝ × N'.carrier} (hq : 1 / 16 < q.1) :
    traceField g (topPoint g q) =
      differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (topPoint g) q ((1 : ℝ), 0) := by
  obtain ⟨T, y⟩ := q
  have hT : (0 : ℝ) < T := lt_trans (by norm_num) hq
  have hb : topPoint g (T, y) ∉ thinBalls g := notMem_thinBalls g (by
    rw [height_topPoint g (q := (T, y)) hT, abs_of_pos hT]; exact hq)
  have hline : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun t : ℝ => (t, y)) T
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
    (hasMFDerivAt_id T).prodMk (hasMFDerivAt_const y T)
  have hd := ((isLocalDiffeomorphAt_topPoint g (q := (T, y)) hT).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp T hline
  obtain ⟨x, hx, rfl⟩ | ⟨i, z, rfl⟩ := exists_image_or_core g y
  · have hdom : (T, x) ∈ levelDomain g := .inr hx
    have hline' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun t : ℝ => (t, x)) T
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
      (hasMFDerivAt_id T).prodMk (hasMFDerivAt_const x T)
    have hd' := ((isLocalDiffeomorphAt_level g hdom).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp T hline'
    rw [show level g ∘ (fun t : ℝ => (t, x)) = topPoint g ∘ fun t : ℝ => (t, ψ x) from
      funext fun t => (topPoint_image g t hx).symm] at hd'
    rw [topPoint_image g T hx] at hb ⊢
    rw [traceField_level g hdom hb]
    have h := DFunLike.congr_fun (hasMFDerivAt_unique hd' hd) (1 : ℝ)
    exact h
  · have hsq : √T ≠ 0 := (Real.sqrt_pos.2 hT).ne'
    have hpt : ∀ t : ℝ, 0 < t → newTubePoint (z, 0) t = (0, (√t : ℂ) * z) := fun t ht => by
      have hm : ((z, (0 : ℂ)), -t) ∈ Canon.RokhlinTrace.handleTarget :=
        .inr (neg_lt_zero.2 ht)
      have hr : Canon.RokhlinTrace.coreRadius ((z, (0 : ℂ)), -t) = √t := by
        simp [Canon.RokhlinTrace.coreRadius, Real.sqrt_sq ht.le]
      simp [newTubePoint, Canon.RokhlinTrace.handleUntube, hr]
    have hγ : HasDerivAt (fun t : ℝ => ((0 : ℂ), (√t : ℂ) * z))
        ((0 : ℂ), ((1 / (2 * √T) : ℝ) : ℂ) * z) T :=
      (hasDerivAt_const T (0 : ℂ)).prodMk (((Real.hasDerivAt_sqrt hT.ne').ofReal_comp).mul_const _)
    have hd' := ((isLocalDiffeomorph_handle g i _).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp T hγ.hasFDerivAt.hasMFDerivAt
    have hev : handle g i ∘ (fun t : ℝ => ((0 : ℂ), (√t : ℂ) * z)) =ᶠ[𝓝 T]
        topPoint g ∘ fun t : ℝ => (t, σ i (z, 0)) := by
      filter_upwards [eventually_gt_nhds hT] with t ht
      simp [topPoint_newTube, hpt t ht]
    have h := DFunLike.congr_fun
      (hasMFDerivAt_unique (hd'.congr_of_eventuallyEq hev.symm) hd) (1 : ℝ)
    rw [topPoint_newTube, hpt T hT, traceField_handle]
    refine Eq.trans (congrArg _ ?_) ((show differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (handle g i) _
      ((1 : ℝ) • (((0 : ℂ), ((1 / (2 * √T) : ℝ) : ℂ) * z) : ℂ × ℂ)) = _ from h))
    have hs : handleSize ((0 : ℂ), (√T : ℂ) * z) = T := by
      simp [handleSize, Circle.norm_coe, Real.sq_sqrt hT.le]
    rw [handleVel, handleSpeed_eq_inv (by rw [hs]; linarith), hs, one_smul]
    refine Prod.ext (by simp) ?_
    show (2 * T)⁻¹ • ((√T : ℂ) * z) = ((1 / (2 * √T) : ℝ) : ℂ) * z
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp
    exact Real.sq_sqrt hT.le

variable {g} {V : BordismB N N'} {ι : V.carrier → Carrier g} {δ : ℝ}

/-- In a collar the differential of the inclusion carries the collar direction to that of the
map which describes the collar, times its rate. -/
theorem IsBand.differential_collar (hV : IsBand g V ι δ)
    {L : BordismB.ClosedOrientedManifold 3} {c : EuclideanHalfSpace 1 × L.carrier → V.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c) {β : ℝ × L.carrier → Carrier g}
    {k : ℝ → ℝ} {k' : ℝ} {p : EuclideanHalfSpace 1 × L.carrier} (hp : p.1.1 0 < δ)
    (hk : HasDerivAt k k' (p.1.1 0))
    (hβ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) β (k (p.1.1 0), p.2))
    (he : ∀ q : EuclideanHalfSpace 1 × L.carrier, q.1.1 0 < δ → ι (c q) = β (k (q.1.1 0), q.2)) :
    differential (𝓡∂ 4) (𝓡 4) ι (c p) (differential ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c p
        (EuclideanSpace.single 0 1, 0)) =
      k' • differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) β (k (p.1.1 0), p.2) ((1 : ℝ), 0) := by
  have hin : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun q : EuclideanHalfSpace 1 × L.carrier => (k (halfLineCoord q.1), q.2)) p
      ((((ContinuousLinearMap.toSpanSingleton ℝ k').comp
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))).prod
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))) :=
    ((hk.hasFDerivAt.hasMFDerivAt.comp p.1 (hasMFDerivAt_halfLineCoord p.1)).comp p
      (hasMFDerivAt_fst p)).prodMk (hasMFDerivAt_snd p)
  have hr := hβ.hasMFDerivAt.comp p hin
  have hl := ((hV.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt (x := c p)).comp p
    ((hc p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hev : ι ∘ c =ᶠ[𝓝 p] β ∘ fun q : EuclideanHalfSpace 1 × L.carrier =>
      (k (halfLineCoord q.1), q.2) := by
    filter_upwards [((Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt
      (x := p)).eventually (eventually_lt_nhds hp)] with q hq
    exact he q hq
  have h := DFunLike.congr_fun (hasMFDerivAt_unique (hr.congr_of_eventuallyEq hev) hl)
    ((EuclideanSpace.single 0 1, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))
  refine h.symm.trans ?_
  rw [← map_smul]
  show differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) β (k (p.1.1 0), p.2)
    ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 • k', 0) = _
  congr 1
  simp

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
