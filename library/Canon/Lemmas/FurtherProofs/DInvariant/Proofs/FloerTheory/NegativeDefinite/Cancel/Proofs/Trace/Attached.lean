import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.EndsBoundary
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Lift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Square

/-!
# The band as a trace

With the cylinder under the cornered top and the square of the handle above it, the band of the
surgery on one tube is the trace of the surgery along the framed circle of the tube of radius
`√3 / 4`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.exists_isTraceWith`: it is the trace.
-/

open scoped Manifold ContDiff Topology ComplexConjugate

open Set Function Filter Metric Manifold BordismPresentation.Signature
  BordismPresentation.Signature.HandleCobordism
  FurtherProofs.DInvariant.BordismPresentation.Signature.HandleCobordism

open Canon (IsFramedSurgeryGluing coreCircle circleDir circleDir_coe)

open Canon.RokhlinTrace (handleTube handleUntube)

open FurtherProofs.DInvariant.FloerAnalysis (planeIso)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open FurtherProofs.DInvariant

open FloerTheory.NegativeDefinite.TraceSquare (Plane)

variable {N N' : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) N.carrier 1}
  {T : Knot.Tube K} {σ : Fin 1 → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}
  (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation
    (fun _ : Fin 1 => T.circleTube 0) σ ψ) [Nonempty N.carrier]

omit [Nonempty N.carrier] in
/-- A point of the closed tube of radius `squareRadius` is an attaching point. -/
theorem exists_attachPointOf (T : Knot.Tube K) {q : Circle × ℂ} (hq : ‖q.2‖ ≤ squareRadius) :
    ∃ (u : sphere (0 : Plane) 1) (v : closedBall (0 : Plane) 1),
      attachPointOf T u v = T.circleTube 0 q ∧ ‖(v : Plane)‖ = ‖q.2‖ / squareRadius := by
  have hr := squareRadius_pos
  have hv : ‖planeIso.symm (((squareRadius⁻¹ : ℝ) : ℂ) * conj q.2)‖ = ‖q.2‖ / squareRadius := by
    rw [LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_real, Complex.norm_conj,
      Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_eq_div]
  refine ⟨⟨planeIso.symm (q.1 : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [LinearIsometryEquiv.norm_map, Circle.norm_coe])⟩,
    ⟨planeIso.symm (((squareRadius⁻¹ : ℝ) : ℂ) * conj q.2), mem_closedBall_zero_iff.2 (by
      rw [hv]; exact (div_le_one hr).2 hq)⟩, ?_, hv⟩
  refine congrArg (T.circleTube 0) (Prod.ext (Circle.ext ?_) ?_)
  · show ((circleDir (planeIso (planeIso.symm (q.1 : ℂ))) : Circle) : ℂ) = (q.1 : ℂ)
    rw [planeIso.apply_symm_apply, circleDir_coe (Circle.coe_ne_zero _), Circle.norm_coe]
    simp
  · show (squareRadius : ℂ) * conj (planeIso (planeIso.symm _)) = q.2
    rw [planeIso.apply_symm_apply, map_mul, Complex.conj_ofReal, Complex.conj_conj, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]

omit [Nonempty N.carrier] in
/-- An attaching point is on the core exactly for the middle of the disc. -/
theorem attachPointOf_mem_core_iff (T : Knot.Tube K) (u v : Plane) :
    attachPointOf T u v ∈ coreCircle (T.circleTube 0) ↔ v = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    have h : (squareRadius : ℂ) * conj (planeIso v) = 0 :=
      (congrArg Prod.snd (T.injective_circleTube 0 hz)).symm
    have h' := ((mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 squareRadius_pos.ne'))
    rw [map_eq_zero] at h'
    exact planeIso.injective (h'.trans (map_zero _).symm)
  · rintro rfl
    exact ⟨circleDir (planeIso u), by simp [attachPointOf]⟩

/-- **The band is the trace** of the framed circle of the tube of the attaching radius. -/
theorem exists_isTraceWith {V : BordismB N N'} {ι : V.carrier → Carrier g} {δ : ℝ}
    (hV : IsBand g V ι δ) {S : Manifold.FramedSphere.Embedding N.orientation 1 2}
    (hS : ∀ p, S.toFun p = attachPointOf T p.1 p.2) :
    ∃ (c : N.carrier × unitInterval → V.carrier) (h : Plane × Plane → V.carrier),
      S.IsTraceWith N'.orientation V.orientation (Sum.elim V.inEnd V.outEnd) c h := by
  have : Nonempty V.carrier := ⟨V.inCollar (halfLineMk 0, Classical.arbitrary _)⟩
  have hcores : (⋃ _ : Fin 1, coreCircle (T.circleTube 0)) = coreCircle (T.circleTube 0) :=
    iUnion_const _
  have hτ : IsClosed (coreCircle (T.circleTube 0)) := hcores ▸ isClosed_cores g
  -- the cylinder
  let a : N.carrier × unitInterval → Carrier g := fun z => level g (cylinderTime T z)
  have hdom : ∀ z, cylinderTime T z ∈ levelDomain g := fun z => by
    by_cases hz : z.1 ∈ coreCircle (T.circleTube 0)
    · have h := (cylinderTime_mem_Icc T z).2
      rw [depth_core T hz] at h
      exact .inl (show (cylinderTime T z).1 < 0 by norm_num at h ⊢; linarith)
    · exact .inr (by show z.1 ∉ _; rwa [hcores])
  have haIcc : ∀ z, height g (a z) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := fun z => by
    obtain ⟨h₁, h₂⟩ := cylinderTime_mem_Icc T z
    rw [height_level g (hdom z)]
    exact ⟨h₁, h₂.trans (by linarith [le_max_right (depth T z.1) 0])⟩
  let b : Plane × Plane → Carrier g := squarePoint g
  let D : Set (Plane × Plane) := closedBall 0 1 ×ˢ closedBall 0 1
  have hbIcc : ∀ q ∈ D, height g (b q) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := fun q hq =>
    height_squarePoint g (mem_closedBall_zero_iff.1 hq.1) (mem_closedBall_zero_iff.1 hq.2)
  have hca : ∀ z, ι (invFun ι (a z)) = a z := fun z => hV.apply_lift (haIcc z)
  have hcb : ∀ q ∈ D, ι (invFun ι (b q)) = b q := fun q hq => hV.apply_lift (hbIcc q hq)
  have hac : Continuous a := continuous_iff_continuousAt.2 fun z =>
    ((isLocalDiffeomorphAt_level g (hdom z)).contMDiffAt.continuousAt).comp
      (continuous_cylinderTime T).continuousAt
  have hbs : ContMDiff 𝓘(ℝ, Plane × Plane) (𝓡 4) ∞ b :=
    (isLocalDiffeomorph_handle g 0).contMDiff.comp contDiff_planeSquare.contMDiff
  have hcc : Continuous (invFun ι ∘ a) := continuousOn_univ.1
    (hV.continuousOn_lift (fun z _ => haIcc z) hac.continuousOn)
  have hcinj : Injective (invFun ι ∘ a) := fun z z' h => injective_cylinderTime T
    (injOn_level g (hdom z) (hdom z') ((hca z).symm.trans ((congrArg ι h).trans (hca z'))))
  -- the square covers what the cylinder does not
  have hsq : ∀ A : ℂ × ℂ, ‖A.1‖ ≤ 1 / 2 → height g (handle g 0 A) ≤ 1 / 2 →
      handle g 0 A ∈ b '' D := fun A h₁ h₂ => by
    have hA : planeSquare (planeIso.symm (squareInv A).1, planeIso.symm (squareInv A).2) = A := by
      rw [planeSquare, planeIso.apply_symm_apply, planeIso.apply_symm_apply]
      exact squareMap_squareInv A
    refine ⟨_, ⟨?_, ?_⟩, congrArg (handle g 0) hA⟩
    · rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact (norm_squareMap_fst_le_iff (squareInv A)).1 (by rwa [squareMap_squareInv])
    · rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      refine (height_squareMap_le_iff (squareInv A)).1 ?_
      rw [squareMap_squareInv]
      rwa [height_handle] at h₂
  have hcover : ∀ x, height g x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) →
      x ∈ range a ∪ b '' D := fun x hx => by
    by_cases hxb : x ∈ b '' D
    · exact .inr hxb
    left
    obtain ⟨⟨t, y⟩, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g x
    swap
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      exact absurd (hsq (0, w) (by norm_num) hx.2) hxb
    rw [height_level g hq] at hx
    have hle : t ≤ 1 / 2 - max (depth T y) 0 := by
      rcases le_or_gt (depth T y) 0 with hd | hd
      · rw [max_eq_right hd]
        linarith [hx.2]
      · obtain ⟨⟨z, w⟩, hw, rfl⟩ := (depth_nonneg_iff T y).1 hd.le
        rw [max_eq_left hd.le, depth_circleTube_of_le T hw]
        have hqt : ((z, w), t) ∈ Canon.RokhlinTrace.handleTarget := by
          rcases eq_or_ne w 0 with rfl | hw0
          · exact .inr (hq.resolve_right fun h => h (mem_iUnion.2 ⟨0, z, rfl⟩))
          · exact .inl hw0
        set P := handleUntube ((z, w), t) with hP
        have hP1 : P.1 ≠ 0 := by
          show ((Canon.RokhlinTrace.coreRadius ((z, w), t) : ℂ) * (z : ℂ)) ≠ 0
          simp [(Canon.RokhlinTrace.coreRadius_pos hqt).ne']
        have hPt : handleTube P = ((z, w), t) := Canon.RokhlinTrace.handleTube_handleUntube hqt
        have hPl : handle g 0 P = level g (t, T.circleTube 0 (z, w)) := by
          rw [handle_eq_level g 0 hP1, hPt]
        have hPn : ‖w‖ = ‖P.1‖ * ‖P.2‖ ∧ t = ‖P.2‖ ^ 2 - ‖P.1‖ ^ 2 := by
          refine ⟨?_, (congrArg Prod.snd hPt).symm⟩
          have h : (handleTube P).1.2 = w := congrArg (fun r => r.1.2) hPt
          rw [← h]
          show ‖((‖P.1‖ : ℝ) : ℂ) * P.2‖ = _
          rw [norm_mul, Complex.norm_real, norm_norm]
        have hbig : 1 / 2 < ‖P.1‖ := lt_of_not_ge fun h => hxb (hPl ▸ hsq P h (by
          rw [height_handle, ← hPn.2]; exact hx.2))
        rw [hPn.1, hPn.2, mul_pow]
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 4 * ‖P.1‖ ^ 2 - 1 by nlinarith)
          (show (0 : ℝ) ≤ ‖P.2‖ ^ 2 + 1 / 4 by positivity)]
    have hf : Continuous fun s : unitInterval => (cylinderTime T (y, s)).1 :=
      ((continuous_cylinderTime T).comp (Continuous.prodMk_right y)).fst
    obtain ⟨s, hs⟩ := intermediate_value_univ (0 : unitInterval) 1 hf
      (show t ∈ Icc _ _ by rw [cylinderTime_zero, cylinderTime_one]; exact ⟨hx.1, hle⟩)
    exact ⟨(y, s), congrArg (level g) (Prod.ext hs rfl)⟩
  have huniv : ∀ z : Plane × Plane, z ∈ D →
      UniqueMDiffWithinAt 𝓘(ℝ, Plane × Plane) D z := fun z hz =>
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffWithinAt_convex
      ((convex_closedBall _ _).prod (convex_closedBall _ _))
      (by
        rw [interior_prod_eq, interior_closedBall _ one_ne_zero]
        exact ((nonempty_ball.2 one_pos)).prod (nonempty_ball.2 one_pos))
      (subset_closure hz))
  -- the inverse of the gluing
  let i : N'.carrier → N.carrier := invFunOn ψ (⋃ _ : Fin 1, coreCircle (T.circleTube 0))ᶜ
  let B : Set N'.carrier := ⋃ k, coreCircle (σ k)
  have hi : ∀ y ∉ B, i y ∉ (⋃ _ : Fin 1, coreCircle (T.circleTube 0)) ∧ ψ (i y) = y := fun y hy =>
    invFunOn_pos (g.image_compl.ge hy)
  have hileft : ∀ x ∉ (⋃ _ : Fin 1, coreCircle (T.circleTube 0)), i (ψ x) = x := fun x hx =>
    g.injOn.leftInvOn_invFunOn hx
  have hiloc : ∀ y ∉ B, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i y ∧
      N'.orientation.PreservesAt N.orientation i y := fun y hy => by
    obtain ⟨hx, he⟩ := hi y hy
    have hd := isLocalDiffeomorphAt_surgeryMap g hx
    have hli := hd.localInverse_isLocalDiffeomorphAt
    have hev : i =ᶠ[𝓝 (ψ (i y))] hd.localInverse := by
      filter_upwards [hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source,
        hli.contMDiffAt.continuousAt.eventually
          ((isClosed_cores g).isOpen_compl.mem_nhds (show hd.localInverse (ψ (i y)) ∈ _ by
            rw [hd.localInverse_left_inv hd.localInverse_mem_target]; exact hx))] with w hw hw'
      conv_lhs => rw [← hd.localInverse_right_inv hw]
      exact hileft _ hw'
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i (ψ (i y)) := hli.congr_of_eventuallyEq hev
    have hp : N'.orientation.PreservesAt N.orientation i (ψ (i y)) :=
      (preservesAt_surgeryMap g hx).of_comp_right
        ((Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq (by
          filter_upwards [(isClosed_cores g).isOpen_compl.mem_nhds hx] with w hw
          exact (hileft w hw).symm))
        (hl.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
    rw [he] at hl hp
    exact ⟨hl, hp⟩
  have hbelt : ∀ (u v : sphere (0 : Plane) 1) (w : closedBall (0 : Plane) 1) (θ : ℝ), 0 < θ →
      (w : Plane) = θ • (v : Plane) →
        i (beltPoint σ (θ • (u : Plane), v)) = S.toFun (u, w) := fun u v w θ hθ hw => by
    rw [hS]
    show _ = attachPointOf T (u : Plane) (w : Plane)
    rw [hw, ← surgeryMap_attachPointOf g u v hθ]
    refine hileft _ ?_
    rw [hcores, attachPointOf_mem_core_iff]
    exact smul_ne_zero hθ.ne' (ne_zero_of_mem_unit_sphere v)
  refine ⟨invFun ι ∘ a, invFun ι ∘ b, hcc.isClosedEmbedding hcinj,
    hV.continuousOn_lift hbIcc hbs.continuous.continuousOn, fun q hq q' hq' h =>
      injective_planeSquare ((handle_eq_iff g).1
        ((hcb q hq).symm.trans ((congrArg ι h).trans (hcb q' hq')))).2,
    ?_, fun p => ?_, fun z q hq hz => ?_, fun z hz => ?_, fun q hq _ => ?_, fun x => ?_,
    V.contMDiff_sumElim_ends, V.isBoundary_sumElim_ends, by simp, i, B, ?_, ?_,
    fun y hy y' hy' h => ?_, fun y hy => (hiloc y hy).2, ?_, fun y hy hyS => ?_,
    fun y hy p hp => ?_⟩
  · refine eq_univ_of_forall fun w => ?_
    rcases hcover (ι w) (hV.range_eq.le (mem_range_self w)) with ⟨z, hz⟩ | ⟨q, hq, hqw⟩
    · exact .inl ⟨z, hV.injective ((hca z).trans hz)⟩
    · exact .inr ⟨q, hq, hV.injective ((hcb q hq).trans hqw)⟩
  · show invFun ι (b ((p.1 : Plane), (p.2 : Plane))) = invFun ι (a (S.toFun p, 1))
    rw [hS]
    exact congrArg (invFun ι) (squarePoint_of_norm_fst g (norm_eq_of_mem_sphere p.1)
      (mem_closedBall_zero_iff.1 p.2.2))
  · have he : level g (cylinderTime T z) = handle g 0 (planeSquare q) :=
      (hca z).symm.trans ((congrArg ι hz).trans (hcb q hq))
    obtain ⟨hA, hzA⟩ := (level_eq_handle_iff g (hdom z)).1 he
    set A := planeSquare q with hAq
    have h1 : ‖A.1‖ ≤ 1 / 2 := (norm_squareMap_fst_le_iff _).2
      (by rw [LinearIsometryEquiv.norm_map]; exact mem_closedBall_zero_iff.1 hq.1)
    have h2 : ‖A.2‖ ^ 2 - ‖A.1‖ ^ 2 ≤ 1 / 2 :=
      (height_planeSquare_mem (mem_closedBall_zero_iff.1 hq.1) (mem_closedBall_zero_iff.1 hq.2)).2
    have h1' : ‖A.1‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg A.1]
    have hn : ‖(handleTube A).1.2‖ = ‖A.1‖ * ‖A.2‖ := by
      show ‖((‖A.1‖ : ℝ) : ℂ) * A.2‖ = _
      rw [norm_mul, Complex.norm_real, norm_norm]
    have hw : ‖(handleTube A).1.2‖ ≤ squareRadius := by
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) squareRadius_pos.le two_ne_zero, squareRadius_sq,
        hn, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left (show ‖A.2‖ ^ 2 ≤ 3 / 4 by linarith)
        (sq_nonneg ‖A.1‖)]
    have ht := (cylinderTime_mem_Icc T z).2
    rw [show z.1 = T.circleTube 0 (handleTube A).1 from congrArg Prod.snd hzA,
      show (cylinderTime T z).1 = ‖A.2‖ ^ 2 - ‖A.1‖ ^ 2 from congrArg Prod.fst hzA] at ht
    have ht' := ht.trans (sub_le_sub_left (le_max_left _ _) _)
    rw [depth_circleTube_of_le T hw, hn, mul_pow] at ht'
    have hA2 : 1 / 4 ≤ ‖A.1‖ ^ 2 := by
      by_contra hcon
      nlinarith [mul_pos (show (0 : ℝ) < 1 - 4 * ‖A.1‖ ^ 2 by linarith [not_le.1 hcon])
        (show (0 : ℝ) < ‖A.2‖ ^ 2 + 1 / 4 by positivity)]
    have hs := norm_sq_squareMap_fst (planeIso q.1, planeIso q.2)
    rw [show squareMap (planeIso q.1, planeIso q.2) = A from rfl, LinearIsometryEquiv.norm_map]
      at hs
    have hroot : (2 : ℝ) ≤ √(1 + 3 * ‖q.1‖ ^ 2) := by linarith
    rw [Real.le_sqrt (by norm_num) (by positivity)] at hroot
    have hq1 := mem_closedBall_zero_iff.1 hq.1
    exact le_antisymm hq1 (by nlinarith [norm_nonneg q.1])
  · have hne : depth T z.1 ≠ 0 ∨ (z.2 : ℝ) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨r, hr, hrx⟩ := (depth_nonneg_iff T z.1).1 hcon.1.ge
      have h0 := hcon.1
      rw [← hrx, depth_circleTube_of_le T hr] at h0
      have hr' : ‖r.2‖ = squareRadius :=
        (pow_left_inj₀ (norm_nonneg _) squareRadius_pos.le two_ne_zero).1
          (by rw [squareRadius_sq]; linarith)
      obtain ⟨u, v, huv, hv⟩ := exists_attachPointOf T hr
      exact hz ⟨Subtype.ext hcon.2, (u, v), hv.trans (by rw [hr', div_self squareRadius_pos.ne']),
        (hS (u, v)).trans (huv.trans hrx)⟩
    obtain ⟨hcs, hci⟩ := cylinderTime_spec T hne
    have hl := isLocalDiffeomorphAt_level g (hdom z)
    have has : ContMDiffWithinAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡 4) ∞ a univ z :=
      (hl.contMDiffAt.comp z hcs).contMDiffWithinAt
    refine ⟨(hV.contMDiffWithinAt_lift (Eventually.of_forall haIcc) (haIcc z) has).contMDiffAt
      univ_mem, ?_⟩
    rw [← mfderivWithin_univ]
    refine hV.injective_mfderivWithin_lift (fun y _ => haIcc y) (mem_univ z)
      (uniqueMDiffWithinAt_univ _) has ?_
    rw [mfderivWithin_univ, show a = level g ∘ cylinderTime T from rfl,
      mfderiv_comp z (hl.mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp))]
    exact (hl.mfderivToContinuousLinearEquiv (by simp)).injective.comp hci
  · refine ⟨hV.contMDiffWithinAt_lift (eventually_nhdsWithin_of_forall hbIcc) (hbIcc q hq)
      (hbs q).contMDiffWithinAt, ?_⟩
    refine hV.injective_mfderivWithin_lift hbIcc hq (huniv q hq) (hbs q).contMDiffWithinAt ?_
    have hh := isLocalDiffeomorph_handle g 0 (planeSquare q)
    have hd : MDifferentiableAt 𝓘(ℝ, Plane × Plane) 𝓘(ℝ, ℂ × ℂ) planeSquare q :=
      (contDiff_planeSquare.differentiable (by simp) q).mdifferentiableAt
    rw [mfderivWithin_eq_mfderiv (huniv q hq) ((hbs q).mdifferentiableAt (by simp)),
      show b = handle g 0 ∘ planeSquare from rfl,
      mfderiv_comp q (g := handle g 0) (hh.mdifferentiableAt (by simp)) hd, mfderiv_eq_fderiv]
    exact (hh.mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (injective_fderiv_planeSquare q)
  · refine hV.injective ((Eq.trans ?_ (hca (x, 0)).symm))
    show ι (V.inCollar (halfLineMk 0, x)) = level g (cylinderTime T (x, 0))
    have h0 : (halfLineMk 0).1 0 = (0 : ℝ) := halfLineCoord_mk_of_nonneg le_rfl
    rw [hV.inCollar _ (h0.trans_lt hV.width_pos), cylinderTime_zero]
    show level g ((halfLineMk 0).1 0 - 1 / 2, x) = _
    rw [h0, zero_sub]
  · refine ⟨beltPoint σ, fun q _ q' _ h => ?_, fun q _ => (beltPoint_spec g q).1.contMDiffWithinAt,
      fun q _ => (beltPoint_spec g q).2, ?_, fun u v w θ hθ hw => hbelt u v w θ hθ.1 hw⟩
    · have h' := congrArg (fun y => topPoint g (1 / 2, y)) h
      simp only [topPoint_beltPoint] at h'
      have h'' := injective_planeSquare ((handle_eq_iff g).1 h').2
      exact Prod.ext (Prod.ext_iff.1 h'').1 (Subtype.ext (Prod.ext_iff.1 h'').2)
    · ext y
      constructor
      · intro hy
        obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hy
        obtain rfl : k = 0 := Subsingleton.elim k 0
        refine ⟨(0, ⟨planeIso.symm (conj (z : ℂ)), mem_sphere_zero_iff_norm.2 (by
          rw [LinearIsometryEquiv.norm_map, Complex.norm_conj, Circle.norm_coe])⟩),
          ⟨rfl, mem_univ _⟩, ?_⟩
        refine congrArg (σ 0) (Prod.ext (Circle.ext ?_) (by simp))
        show ((circleDir (conj (planeIso (planeIso.symm (conj (z : ℂ))))) : Circle) : ℂ) = (z : ℂ)
        rw [planeIso.apply_symm_apply, Complex.conj_conj, circleDir_coe (Circle.coe_ne_zero _),
          Circle.norm_coe]
        simp
      · rintro ⟨⟨u, v⟩, ⟨rfl, -⟩, rfl⟩
        exact mem_iUnion.2 ⟨0, circleDir (conj (planeIso (v : Plane))),
          congrArg (σ 0) (Prod.ext rfl (by simp))⟩
  · exact fun y hy => (hiloc y hy).1.contMDiffAt.contMDiffWithinAt
  · rw [← (hi y hy).2, ← (hi y' hy').2, h]
  · have hcore : S.core = coreCircle (T.circleTube 0) := by
      ext x
      constructor
      · rintro ⟨u, rfl⟩
        show S.toFun _ ∈ _
        rw [hS, attachPointOf_mem_core_iff]
      · rintro ⟨z, rfl⟩
        obtain ⟨u, v, huv, hv⟩ := exists_attachPointOf T (q := (z, 0))
          (by simpa using squareRadius_pos.le)
        have hv0 : (v : Plane) = 0 := norm_eq_zero.1 (hv.trans (by simp))
        refine ⟨u, (hS _).trans (Eq.trans ?_ huv)⟩
        show attachPointOf T (u : Plane) 0 = _
        rw [hv0]
    rw [hcore, ← hcores]
    refine Subset.antisymm (image_subset_iff.2 fun y hy => (hi y hy).1) fun x hx => ?_
    exact ⟨ψ x, g.image_compl.le ⟨x, hx, rfl⟩, hileft x hx⟩
  · obtain ⟨hx, he⟩ := hi y hy
    have hd : depth T (i y) < 0 := by
      by_contra hd
      obtain ⟨r, hr, hrx⟩ := (depth_nonneg_iff T (i y)).1 (not_lt.1 hd)
      obtain ⟨u, v, huv, -⟩ := exists_attachPointOf T hr
      exact hyS ⟨(u, v), (hS (u, v)).trans (huv.trans hrx)⟩
    refine hV.injective (Eq.trans ?_ (hca (i y, 1)).symm)
    show ι (V.outCollar (halfLineMk 0, y)) = level g (cylinderTime T (i y, 1))
    have h0 : (halfLineMk 0).1 0 = (0 : ℝ) := halfLineCoord_mk_of_nonneg le_rfl
    rw [hV.outCollar _ (h0.trans_lt hV.width_pos), cylinderTime_one, max_eq_right hd.le, sub_zero]
    show topPoint g (1 / 2 - (halfLineMk 0).1 0, y) = _
    rw [h0, sub_zero, ← topPoint_image g (1 / 2) hx, he]
  · obtain ⟨hx, he⟩ := hi y hy
    obtain ⟨u, w⟩ := p
    have hw : (w : Plane) ≠ 0 := fun h => hx <| by
      rw [hcores, ← hp, hS, attachPointOf_mem_core_iff]
      exact h
    have hθ : 0 < ‖(w : Plane)‖ := norm_pos_iff.2 hw
    set v : sphere (0 : Plane) 1 := ⟨‖(w : Plane)‖⁻¹ • (w : Plane), mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hθ.ne'])⟩
    have hwv : (w : Plane) = ‖(w : Plane)‖ • (v : Plane) := (smul_inv_smul₀ hθ.ne' _).symm
    have hy' : y = beltPoint σ (‖(w : Plane)‖ • (u : Plane), v) := by
      rw [← surgeryMap_attachPointOf g u v hθ, ← hwv, ← he, ← hp, hS]
    have hmem : (‖(w : Plane)‖ • (u : Plane), (v : Plane)) ∈ D := by
      refine ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2
        (norm_eq_of_mem_sphere v).le⟩
      rw [norm_smul, norm_eq_of_mem_sphere u, norm_norm, mul_one]
      exact mem_closedBall_zero_iff.1 w.2
    refine hV.injective (Eq.trans ?_ (hcb _ hmem).symm)
    show ι (V.outCollar (halfLineMk 0, y)) = squarePoint g (_, (v : Plane))
    have h0 : (halfLineMk 0).1 0 = (0 : ℝ) := halfLineCoord_mk_of_nonneg le_rfl
    rw [hV.outCollar _ (h0.trans_lt hV.width_pos), ← topPoint_beltPoint g (_, v), ← hy']
    show topPoint g (1 / 2 - (halfLineMk 0).1 0, y) = _
    rw [h0, sub_zero]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
