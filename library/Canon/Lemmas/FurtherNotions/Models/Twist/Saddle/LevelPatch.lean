/-
The trace of a level between the two ends.
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.Transfer
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelFamily
import Canon.Lemmas.FurtherNotions.Models.Twist.Saddle.Stationary

/-!
# Patches of a trace between the ends

Over an interior radius and a point of the chart at which the level is regular the trace is, in
coordinates of the cone over the chart, the zero set of the level in the slice, oriented by
`levelFrames` and framed by the image of the vertical vector.

## Main results

* `Lasagna.Saddle.frameDet_slice`: the determinant of frames of the slice and the vertical.
* `Lasagna.Saddle.exists_levelPatch`: the patch.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Metric
open Lasagna.LevelSheet (Slice lift liftVec fieldVec levelFrames sliceDet sliceDet_apply gradient
  fderiv_gradient_pos sliceDet_pos_iff proj height normalVec lift_proj proj_lift height_lift
  lift_proj_add lift_injective)

noncomputable section

namespace Lasagna.Saddle

open GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-- The tangent bundle of four-space. -/
private abbrev TE4 : Type := TangentBundle (𝓡 4) E4

/-- The coordinates `(re w, im w, ρ, z)` of `(w, ρ + i z)` in `ℝ⁴`. -/
def flat : (ℂ × ℂ) ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1.re, p.1.im, p.2.re, p.2.im]
      invFun := fun x => (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)
      map_add' := fun p p' => PiLp.ext fun i => by fin_cases i <;> simp
      map_smul' := fun c p => PiLp.ext fun i => by fin_cases i <;> simp
      left_inv := fun p => by apply Prod.ext <;> apply Complex.ext <;> simp
      right_inv := fun x => PiLp.ext fun i => by fin_cases i <;> simp }

theorem flat_apply (p : ℂ × ℂ) : flat p = !₂[p.1.re, p.1.im, p.2.re, p.2.im] := rfl

/-- In flat coordinates two vectors of the slice, a third and the vertical have the determinant of
the three with the third in front. -/
theorem frameDet_flat (n u v : Slice) :
    frameDet (spaceTime (flat (lift u))) (spaceTime (flat (lift v))) (spaceTime (flat (lift n)))
      (spaceTime (flat normalVec)) = sliceDet n u v := by
  rw [sliceDet_apply]
  simp [frameDet, minor, stCoord_spaceTime, flat_apply, LevelSheet.lift_apply, normalVec]
  ring

/-- The same under a linear map. -/
theorem frameDet_slice (M : ℂ × ℂ →L[ℝ] E4) (n u v : Slice) :
    frameDet (spaceTime (M (lift u))) (spaceTime (M (lift v))) (spaceTime (M (lift n)))
      (spaceTime (M normalVec)) =
      LinearMap.det (M.comp (flat.symm : E4 →L[ℝ] ℂ × ℂ) : E4 →ₗ[ℝ] E4) * sliceDet n u v := by
  rw [← frameDet_flat n u v, ← frameDet_spaceTime_map]
  simp

variable {K : SphereLink} {q : Slice → S3} {V : Set Slice} {r : ℝ} {H : Slice → ℝ}

/-- Coordinates of `ℂ × ℂ` in which the zeros of `H` in the slice are the plane `z = 0`, inside
the half space `u₀ > 0` at the given point. -/
theorem exists_levelCoordinates (hH : ContDiff ℝ ∞ H) {s₀ : Slice} (hreg : fderiv ℝ H s₀ ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ Γ : OpenPartialHomeomorph (ℂ × ℂ) ((ℝ × ℝ) × (ℝ × ℝ)), lift s₀ ∈ Γ.source ∧
      ContDiffOn ℝ ∞ Γ Γ.source ∧ ContDiffOn ℝ ∞ Γ.symm Γ.target ∧
      0 < (Γ (lift s₀)).1.1 ∧ (∀ p, (Γ p).2 = (σ * H (proj p), height p)) := by
  let A : ℂ × ℂ →L[ℝ] ℝ := (σ • fderiv ℝ H s₀).comp proj
  let D : ℂ × ℂ →ₗ[ℝ] ℝ × ℝ := (A.prod height).toLinearMap
  have hD : Surjective D := by
    rintro ⟨a, b⟩
    set n := gradient H s₀
    have hn := fderiv_gradient_pos hreg
    refine ⟨lift ((a / (σ * fderiv ℝ H s₀ n)) • n) + b • normalVec, ?_⟩
    show (A _, height _) = (a, b)
    simp only [A, ContinuousLinearMap.comp_apply, LevelSheet.proj_add_normalVec, proj_lift,
      LevelSheet.height_add_normalVec, height_lift, smul_apply, map_smul,
      smul_eq_mul]
    rw [div_mul_eq_mul_div, mul_div_cancel_right₀ a
      (show σ * fderiv ℝ H s₀ n ≠ 0 from mul_ne_zero hσ hn.ne')]
    simp
  obtain ⟨j, hj⟩ := LinearMap.exists_rightInverse_of_surjective D (LinearMap.range_eq_top.2 hD)
  have hk : finrank ℝ (LinearMap.ker D) = finrank ℝ (ℝ × ℝ) := by
    have h := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hD, finrank_top] at h
    simp at h ⊢
    omega
  let e : LinearMap.ker D ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.ofFinrankEq _ _ hk
  let P : ℂ × ℂ →ₗ[ℝ] ℝ × ℝ := e.toLinearMap ∘ₗ ((LinearMap.id - j ∘ₗ D).codRestrict _
    fun v => LinearMap.mem_ker.2 (by
      simp [show D (j (D v)) = D v from LinearMap.congr_fun hj (D v)]))
  let P' : ℂ × ℂ →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap P
  have hbij : Bijective (P'.prod (A.prod height)) := by
    have hi : Injective (P'.prod (A.prod height)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h2 : D v = 0 := congrArg Prod.snd hv
      have h1 : P v = 0 := congrArg Prod.fst hv
      have h3 := congrArg Subtype.val (e.map_eq_zero_iff.1 h1)
      simpa [h2] using h3
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (P'.prod (A.prod height)).toLinearMap) (by simp)).1 hi⟩
  let Ψ : ℂ × ℂ → (ℝ × ℝ) × (ℝ × ℝ) := fun p =>
    (P' (p - lift s₀) + (1, 0), (σ * H (proj p), height p))
  let L : (ℂ × ℂ) ≃L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  have hL : (L : ℂ × ℂ →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ)) = P'.prod (A.prod height) :=
    ContinuousLinearMap.ext fun _ => rfl
  have h1 : HasFDerivAt (fun p => P' (p - lift s₀) + (1, 0)) P' (lift s₀) :=
    ((P'.hasFDerivAt.comp (lift s₀) ((hasFDerivAt_id (lift s₀)).sub_const (lift s₀))).add_const
      (1, 0)).congr_fderiv (ContinuousLinearMap.comp_id P')
  have h2 : HasFDerivAt (fun p => H (proj p)) ((fderiv ℝ H s₀).comp proj) (lift s₀) := by
    have h := ((hH.differentiable (by simp)) (proj (lift s₀))).hasFDerivAt.comp (lift s₀)
      proj.hasFDerivAt
    rwa [proj_lift] at h
  have hder : HasFDerivAt Ψ (L : ℂ × ℂ →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ)) (lift s₀) := by
    rw [hL]
    exact h1.prodMk ((h2.const_mul σ).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
      |>.prodMk height.hasFDerivAt)
  have hΨ : ContDiff ℝ ∞ Ψ :=
    ((P'.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const).prodMk
      ((contDiff_const.mul (hH.comp proj.contDiff)).prodMk height.contDiff)
  obtain ⟨Γ, h0, -, hΓ, hΓs, hΓi⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn isOpen_univ
    (mem_univ (lift s₀)) hΨ.contDiffOn hder
  refine ⟨Γ, h0, hΓs, hΓi, ?_, fun p => by rw [hΓ]⟩
  rw [hΓ]
  simp [Ψ]

/-- **The patch of a regular level between the ends.** -/
theorem exists_levelPatch (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V)
    (hd : ∀ s ∈ V, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q s)) (hinj : InjOn q V) (hr : 0 < r)
    (hH : ContDiff ℝ ∞ H) {s₀ : Slice} (hs₀ : ((s₀.1, 0) : Slice) ∈ V)
    (ht₀ : s₀.2 ∈ Ioo r 1) (hreg : fderiv ℝ H s₀ ≠ 0) :
    ∃ U Φ n, coneChart q (lift s₀) ∈ U ∧ IsPatch (traceCarrier K q V r H)
      (traceBoundary K q V r H) (traceFrames K q V r H) (traceNormal K q V r H) U Φ n := by
  obtain ⟨Ξ, hΞs, hΞ, hΞi⟩ := exists_coneHomeomorph hV hq hd hinj
  let κ : ℂ × ℂ → ℝ := fun p => LinearMap.det
    ((fderiv ℝ (coneChart q) p).comp (flat.symm : E4 →L[ℝ] ℂ × ℂ) : E4 →ₗ[ℝ] E4)
  have hmem₀ : lift s₀ ∈ coneDomain V :=
    ⟨by simpa [LevelSheet.lift_apply] using hs₀,
      by simpa [LevelSheet.lift_apply] using hr.trans ht₀.1⟩
  have hκ : ∀ p ∈ coneDomain V, κ p ≠ 0 := fun p hp =>
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective
      ((fderiv ℝ (coneChart q) p).comp (flat.symm : E4 →L[ℝ] ℂ × ℂ)).toLinearMap
      ((bijective_fderiv_coneChart hV hq hd hp).comp flat.symm.bijective))).ne_zero
  have hκc : ContinuousOn κ (coneDomain V) :=
    (ContinuousLinearMap.continuous_det).comp_continuousOn
      (((contDiffOn_coneChart hq).continuousOn_fderiv_of_isOpen (isOpen_coneDomain hV)
        (by simp)).clm_comp continuousOn_const)
  let σ : ℝ := if 0 < κ (lift s₀) then 1 else -1
  have hσ : σ ≠ 0 := by simp only [σ]; split_ifs <;> norm_num
  have hσκ : 0 < σ * κ (lift s₀) := by
    simp only [σ]
    split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.1 h) (hκ _ hmem₀)]
  obtain ⟨Γ, hΓ0, hΓs, hΓi, hpos₀, hΓ⟩ := exists_levelCoordinates hH hreg hσ
  -- the small domain
  have ho : IsOpen (Γ.source ∩ coneDomain V) := Γ.open_source.inter (isOpen_coneDomain hV)
  let T : Set (ℂ × ℂ) := {p | p ∈ Γ.source ∩ coneDomain V ∧ p.2.re ∈ Ioo r 1 ∧
    0 < σ * κ p ∧ 0 < (Γ p).1.1}
  have hT : IsOpen T := by
    have h1 := (((continuousOn_const (c := σ)).mul hκc).mono
      inter_subset_right).isOpen_inter_preimage ho
      (isOpen_Ioi (a := (0 : ℝ)))
    have h2 := ((continuous_fst.comp continuous_fst).comp_continuousOn
      (Γ.continuousOn.mono inter_subset_left)).isOpen_inter_preimage ho (isOpen_Ioi (a := (0 : ℝ)))
    have h3 : IsOpen {p : ℂ × ℂ | p.2.re ∈ Ioo r 1} :=
      isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_snd)
    convert (h1.inter h2).inter h3 using 1
    ext p
    simp only [T, mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq, comp_apply]
    tauto
  let Φ : OpenPartialHomeomorph E4 ((ℝ × ℝ) × (ℝ × ℝ)) := Ξ.symm.trans Γ
  let n : E4 → E4 := fun y => fderiv ℝ (coneChart q) (Ξ.symm y) normalVec
  have hU : IsOpen (Ξ '' T) :=
    Ξ.isOpen_image_of_subset_source hT fun p hp => hΞs ▸ hp.1.2
  have hback : ∀ p ∈ T, Ξ.symm (coneChart q p) = p := fun p hp => by
    rw [← hΞ]
    exact Ξ.left_inv (hΞs ▸ hp.1.2)
  have hΦ : ∀ p ∈ T, Φ (coneChart q p) = Γ p := fun p hp => by
    rw [show Φ (coneChart q p) = Γ (Ξ.symm (coneChart q p)) from rfl, hback p hp]
  have hsub : Ξ '' T ⊆ Φ.source := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨Ξ.map_source (hΞs ▸ hp.1.2), ?_⟩
    show Ξ.symm (Ξ p) ∈ Γ.source
    rw [Ξ.left_inv (hΞs ▸ hp.1.2)]
    exact hp.1.1
  have hoff : ∀ p ∈ coneDomain V, coneChart q p ∉ offCone K q V r := by
    rintro p hp ⟨x, -, hx, t, ht, e⟩
    exact hx ((smul_coe_inj hp.2 (hr.trans_le ht.1) e).2 ▸ mem_image_of_mem q hp.1)
  have hcar : ∀ p ∈ T, coneChart q p ∈ traceCarrier K q V r H ↔
      height p = 0 ∧ H (proj p) = 0 := by
    intro p hp
    constructor
    · rintro (h | ⟨s, ⟨hs, hst, hs0⟩, e⟩)
      · exact absurd h (hoff p hp.1.2)
      · have := injOn_coneChart hinj (by
          exact ⟨by simpa [LevelSheet.lift_apply] using hs,
            by simpa [LevelSheet.lift_apply] using hr.trans_le hst.1⟩) hp.1.2 e
        exact ⟨this ▸ height_lift s, by rw [← this, proj_lift]; exact hs0⟩
    · rintro ⟨hh, h0⟩
      refine Or.inr ⟨proj p, ⟨?_, ⟨hp.2.1.1.le, hp.2.1.2.le⟩, h0⟩, by simp only [lift_proj hh]⟩
      have := hp.1.2.1
      rwa [show p.2.im = 0 from hh] at this
  -- the equations on tangent vectors
  have hfd : ∀ p ∈ T, ∀ z : ℂ × ℂ,
      (fderiv ℝ Φ (coneChart q p) (fderiv ℝ (coneChart q) p z)).2 =
        (σ * fderiv ℝ H (proj p) (proj z), height z) := by
    intro p hp z
    have hxs := hsub ⟨p, hp, hΞ p⟩
    have hd1 : DifferentiableAt ℝ Φ (coneChart q p) :=
      ((hΓs.comp (hΞi.mono inter_subset_left) fun y hy => hy.2).contDiffAt
        (Φ.open_source.mem_nhds hxs)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (coneChart q) p :=
      ((contDiffOn_coneChart hq).contDiffAt ((isOpen_coneDomain hV).mem_nhds hp.1.2)
        ).differentiableAt (by simp)
    have hev : (fun x => (Φ (coneChart q x)).2) =ᶠ[𝓝 p] fun x => (σ * H (proj x), height x) := by
      filter_upwards [hT.mem_nhds hp] with x hx
      rw [hΦ x hx, hΓ]
    have hcomp : HasFDerivAt (fun x => (Φ (coneChart q x)).2) ((ContinuousLinearMap.snd ℝ _ _).comp
        ((fderiv ℝ Φ (coneChart q p)).comp (fderiv ℝ (coneChart q) p))) p :=
      (hd1.hasFDerivAt.comp p hd2.hasFDerivAt).snd
    have hrhs : HasFDerivAt (fun x => (σ * H (proj x), height x))
        ((σ • (fderiv ℝ H (proj p)).comp proj).prod height) p :=
      ((((hH.differentiable (by simp)) (proj p)).hasFDerivAt.comp p proj.hasFDerivAt).const_mul σ
        ).prodMk height.hasFDerivAt
    exact DFunLike.congr_fun ((hcomp.congr_of_eventuallyEq hev.symm).unique hrhs) z
  refine ⟨Ξ '' T, Φ, n, ⟨lift s₀, ⟨⟨hΓ0, hmem₀⟩, ?_, hσκ, hpos₀⟩, hΞ _⟩, {
    isOpen := hU
    subset_source := hsub
    contDiffOn := hΓs.comp (hΞi.mono inter_subset_left) fun y hy => hy.2
    contDiffOn_symm := ((contDiffOn_coneChart hq).congr fun p _ => hΞ p).comp
      (hΓi.mono inter_subset_left) fun w hw => hΞs ▸ hw.2
    mem_iff := ?_
    mem_boundary_iff := ?_
    frames_iff := ?_
    normal_iff := ?_
    contDiffOn_normal := (((contDiffOn_coneChart hq).fderiv_of_isOpen (isOpen_coneDomain hV)
      (by simp)).clm_apply contDiffOn_const).comp (hΞi.mono fun y hy => (hsub hy).1)
      fun y hy => hΞs ▸ Ξ.map_target (hsub hy).1
    normal_transverse := ?_ }⟩
  · simpa [LevelSheet.lift_apply] using ht₀
  · rintro _ ⟨p, hp, rfl⟩
    rw [hΞ, hcar p hp, hΦ p hp, hΓ]
    simp [Prod.ext_iff, hσ, hp.2.2.2.le, and_comm]
  · rintro _ ⟨p, hp, rfl⟩
    rw [hΞ, hΦ p hp]
    refine iff_of_false ?_ fun h => hp.2.2.2.ne' h.2
    rintro ⟨-, h | h⟩ <;> rw [norm_coneChart hp.1.2] at h
    exacts [hp.2.1.1.ne' h, hp.2.1.2.ne h]
  · rintro P ⟨hPC, p, hp, hPp⟩
    rw [hΞ] at hPp
    obtain ⟨hh, h0⟩ := (hcar p hp).1 (hPp.symm ▸ hPC)
    obtain ⟨s, rfl⟩ : ∃ s, p = lift s := ⟨proj p, (lift_proj hh).symm⟩
    rw [proj_lift] at h0
    have hsV : ((s.1, 0) : Slice) ∈ V := by simpa [LevelSheet.lift_apply] using hp.1.2.1
    have hst : s.2 ∈ Icc r 1 := by
      have := hp.2.1
      simp [LevelSheet.lift_apply] at this
      exact ⟨this.1.le, this.2.le⟩
    set M := fderiv ℝ (coneChart q) (lift s)
    have hM := bijective_fderiv_coneChart hV hq hd hp.1.2
    have hML : ∀ u : Slice, tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q) (liftVec s u) =
        (⟨coneChart q (lift s), M (lift u)⟩ : TE4) := fun u =>
      Bundle.TotalSpace.ext rfl (heq_of_eq (congrArg (fun D : ℂ × ℂ →L[ℝ] E4 => D (lift u))
        (mfderiv_eq_fderiv (f := coneChart q) (x := lift s))))
    rw [← hPp]
    constructor
    · rintro (⟨-, h⟩ | ⟨_, ⟨s', u, v, hs', -, hu, hv, hpos, rfl⟩, rfl⟩)
      · exact absurd (hPp.symm ▸ h) (hoff _ hp.1.2)
      · have hs'' : lift s' ∈ coneDomain V := ⟨by simpa [LevelSheet.lift_apply] using hs'.1,
          by simpa [LevelSheet.lift_apply] using hr.trans_le hs'.2.1.1⟩
        obtain rfl : s' = s :=
          lift_injective (injOn_coneChart hinj hs'' hp.1.2 hPp.symm)
        simp only [Prod.map_apply, hML]
        refine ⟨trivial, ?_, ?_, fun a b ha hb => ?_⟩
        · show (fderiv ℝ Φ _ (M (lift u))).2 = 0
          rw [hfd _ hp, proj_lift, proj_lift, hu]
          simp [height_lift]
        · show (fderiv ℝ Φ _ (M (lift v))).2 = 0
          rw [hfd _ hp, proj_lift, proj_lift, hv]
          simp [height_lift]
        obtain ⟨x, rfl⟩ := hM.2 a
        obtain ⟨y, rfl⟩ := hM.2 b
        rw [hfd _ hp, proj_lift] at ha hb
        simp only [Prod.ext_iff] at ha hb
        have hy : y = lift (proj y) + normalVec := by
          conv_lhs => rw [← lift_proj_add y, hb.2, one_smul]
        have hy0 : fderiv ℝ H s' (proj y) = 0 := (mul_eq_zero.1 hb.1).resolve_left hσ
        have hx : lift (proj x) = x := lift_proj ha.2
        show 0 < frameDet (spaceTime (M (lift u))) (spaceTime (M (lift v))) (spaceTime (M x))
          (spaceTime (M y))
        -- the kernel part of the last vector does not count
        have hn : 0 < sliceDet (σ • proj x) u v := hpos _ (by
          rw [map_smul, smul_eq_mul, ha.1]; exact one_pos)
        have hne : sliceDet (σ • proj x) u v ≠ 0 := hn.ne'
        obtain ⟨c, e, hz⟩ : ∃ c e : ℝ, proj y = c • u + e • v := by
          have hli := (LevelSheet.sliceBasis.is_basis_iff_det.2 (Ne.isUnit hne)).1
          let bas : Basis (Fin 3) ℝ Slice := basisOfLinearIndependentOfCardEqFinrank hli
            (by simp [finrank_eq_card_basis LevelSheet.sliceBasis])
          have hb' := bas.sum_repr (proj y)
          simp only [Fin.sum_univ_three, bas, coe_basisOfLinearIndependentOfCardEqFinrank,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons] at hb'
          have h1 := congrArg (fderiv ℝ H s') hb'
          simp only [map_add, map_smul, hu, hv, hy0, mul_zero, add_zero, smul_eq_mul, ha.1,
            mul_one] at h1
          exact ⟨_, _, by rw [← hb', h1, zero_smul, zero_add]⟩
        rw [hy, hz, ← hx]
        simp only [map_add, map_smul]
        rw [show spaceTime (M (lift (proj x))) = (0 : ℝ) • spaceTime (M (lift u)) +
            (0 : ℝ) • spaceTime (M (lift v)) + (1 : ℝ) • spaceTime (M (lift (proj x))) +
            (0 : ℝ) • spaceTime (M normalVec) by module,
          show c • spaceTime (M (lift u)) + e • spaceTime (M (lift v)) + spaceTime (M normalVec) =
            c • spaceTime (M (lift u)) + e • spaceTime (M (lift v)) +
            (0 : ℝ) • spaceTime (M (lift (proj x))) + (1 : ℝ) • spaceTime (M normalVec) by module,
          frameDet_change_right, frameDet_slice]
        have hlin : sliceDet (σ • proj x) u v = σ * sliceDet (proj x) u v := by
          simp only [sliceDet_apply, Prod.smul_fst, Prod.smul_snd, Complex.smul_re,
            Complex.smul_im, smul_eq_mul]
          ring
        have hκp : 0 < σ * κ (lift s') := hp.2.2.1
        rw [hlin] at hn
        have := mul_pos hκp hn
        have hσ2 : σ * σ = 1 := by simp only [σ]; split_ifs <;> norm_num
        simp only [one_mul, mul_zero, sub_zero, gt_iff_lt]
        have e2 : σ * κ (lift s') * (σ * sliceDet (proj x) u v) =
            κ (lift s') * sliceDet (proj x) u v := by
          rw [mul_mul_mul_comm, hσ2, one_mul]
        exact e2 ▸ this
    · rintro ⟨h2, hu, hv, hfr⟩
      obtain ⟨a, ha⟩ := hM.2 (vec P.1)
      obtain ⟨b, hb⟩ := hM.2 (vec P.2)
      rw [← ha, hfd _ hp, proj_lift] at hu
      rw [← hb, hfd _ hp, proj_lift] at hv
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hu hv
      have hla : lift (proj a) = a := lift_proj hu.2
      have hlb : lift (proj b) = b := lift_proj hv.2
      have hu0 : fderiv ℝ H s (proj a) = 0 := (mul_eq_zero.1 hu.1).resolve_left hσ
      have hv0 : fderiv ℝ H s (proj b) = 0 := (mul_eq_zero.1 hv.1).resolve_left hσ
      have hregs : fderiv ℝ H s ≠ 0 := fun he => by
        obtain ⟨w, hw⟩ := Patches.surjective_snd_fderiv
          (hΓs.comp (hΞi.mono inter_subset_left) fun y hy => hy.2 : ContDiffOn ℝ ∞ Φ Φ.source)
          (((contDiffOn_coneChart hq).congr fun p _ => hΞ p).comp
            (hΓi.mono inter_subset_left) fun w hw => hΞs ▸ hw.2 : ContDiffOn ℝ ∞ Φ.symm Φ.target)
          (hsub ⟨_, hp, hΞ _⟩) (1, 0)
        obtain ⟨x, rfl⟩ := hM.2 w
        simp only [hfd _ hp, proj_lift, he] at hw
        simp at hw
      refine Or.inr ⟨(liftVec s (proj a), liftVec s (proj b)),
        ⟨s, proj a, proj b, ⟨hsV, hst, h0⟩, h0, hu0, hv0, fun m hm => ?_, rfl⟩, ?_⟩
      · set x : Slice := (σ * fderiv ℝ H s m)⁻¹ • m
        have hcm : σ * fderiv ℝ H s m ≠ 0 := mul_ne_zero hσ hm.ne'
        have h1 : (fderiv ℝ Φ (coneChart q (lift s)) (M (lift x))).2 = (1, 0) := by
          rw [hfd _ hp, proj_lift, proj_lift, height_lift]
          simp only [x, map_smul, smul_eq_mul]
          rw [mul_left_comm, inv_mul_cancel₀ hcm]
        have h3 : (fderiv ℝ Φ (coneChart q (lift s)) (M normalVec)).2 = (0, 1) := by
          rw [hfd _ hp, show proj normalVec = (0 : Slice) by
            simp [proj, normalVec, Prod.ext_iff]]
          simp [height, normalVec]
        have h4 := hfr (M (lift x)) (M normalVec) (hPp ▸ h1) (hPp ▸ h3)
        rw [← ha, ← hb, ← hla, ← hlb, frameDet_slice] at h4
        have hlin : sliceDet x (proj a) (proj b) =
            (σ * fderiv ℝ H s m)⁻¹ * sliceDet m (proj a) (proj b) := by
          simp only [x, sliceDet_apply, Prod.smul_fst, Prod.smul_snd, Complex.smul_re,
            Complex.smul_im, smul_eq_mul]
          ring
        rw [hlin] at h4
        have hκp : 0 < σ * κ (lift s) := hp.2.2.1
        have e : κ (lift s) * ((σ * fderiv ℝ H s m)⁻¹ * sliceDet m (proj a) (proj b)) =
            (σ * κ (lift s)) * ((σ * σ * fderiv ℝ H s m)⁻¹ * sliceDet m (proj a) (proj b)) := by
          field_simp
        have hσ2 : σ * σ = 1 := by simp only [σ]; split_ifs <;> norm_num
        rw [show κ (lift s) = LinearMap.det
          (M.comp (flat.symm : E4 →L[ℝ] ℂ × ℂ) : E4 →ₗ[ℝ] E4) from rfl] at e
        rw [e, hσ2, one_mul] at h4
        exact pos_of_mul_pos_right (pos_of_mul_pos_right h4 hκp.le) (inv_nonneg.2 hm.le)
      · simp only [Prod.map_apply, hML, hla, hlb]
        exact Prod.ext (Bundle.TotalSpace.ext hPp (heq_of_eq ha))
          (Bundle.TotalSpace.ext h2.symm (heq_of_eq hb))
  · rintro v ⟨hvC, p, hp, hvp⟩
    rw [hΞ] at hvp
    obtain ⟨hh, h0⟩ := (hcar p hp).1 (hvp.symm ▸ hvC)
    have hl := lift_proj hh
    constructor
    · rintro (⟨-, h⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
      · exact absurd (hvp.symm ▸ h) (hoff _ hp.1.2)
      · have hs'' : lift s ∈ coneDomain V := ⟨by simpa [LevelSheet.lift_apply] using hs.1,
          by simpa [LevelSheet.lift_apply] using hr.trans_le hs.2.1.1⟩
        show (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q) (lift s) normalVec : E4) =
          n (coneChart q (lift s))
        simp only [n, ← hΞ, Ξ.left_inv (hΞs ▸ hs'')]
        rw [mfderiv_eq_fderiv]
        rfl
    · intro hv
      rw [← hvp] at hv
      simp only [n, hback p hp] at hv
      refine Or.inr ⟨fieldVec (proj p), ⟨proj p, ⟨?_, ?_, h0⟩, rfl⟩, ?_⟩
      · have := hp.1.2.1
        rw [show p.2.im = 0 from hh] at this
        exact this
      · exact ⟨hp.2.1.1.le, hp.2.1.2.le⟩
      · refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
        · show coneChart q (lift (proj p)) = v.proj
          rw [hl, hvp]
        · show (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q) (lift (proj p)) normalVec : E4) = vec v
          rw [mfderiv_eq_fderiv, hl, hv]
          rfl
  · rintro _ ⟨-, p, hp, rfl⟩ h
    simp only [n, hΞ, hback p hp] at h
    rw [hfd p hp] at h
    simp [height, normalVec] at h

end Lasagna.Saddle

end
