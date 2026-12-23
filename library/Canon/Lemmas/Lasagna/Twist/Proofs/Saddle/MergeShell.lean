/-
The trace of a merge moved between vertical mirrors.
-/
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.MergeComponents
import Canon.Lemmas.Lasagna.Twist.Saddle.Pushed
import Canon.Lemmas.Lasagna.Twist.Saddle.RadiusSaddle

/-!
# The shell of a merge

The trace of a merge over the radii from `1/2` to `1` has one saddle of the radius, where the
time of the level is that of the saddle of the merge.  A motion of the ends which keeps the norm
and fixes the middle of the shell carries it to a collared diagram between moved links with the
same saddle and components.

## Main results

* `Lasagna.Saddle.exists_frame_radial`, `Lasagna.Saddle.exists_saddleLevel`: the radius on the
  trace.
* `Lasagna.Saddle.exists_mergeShell`: the moved trace.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Filter Function
open Lasagna.LevelSheet (Slice lift liftVec levelFrames sliceDet sliceDet_apply)
open Lasagna.SphereLink (IsLevelMove IsMergeMove)

noncomputable section

namespace Lasagna.Saddle

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {K K' : SphereLink} {q : Slice → S3} {V : Set Slice} {G : ℝ × ℂ → ℝ} {r : ℝ}

/-- Between the collars a time is taken at one radius. -/
theorem eq_of_profile_eq (hr1 : r < 1) {ρ ρ' : ℝ} (h : profile r ρ = profile r ρ')
    (h' : profile r ρ' ∈ Ioo (0 : ℝ) 1) : ρ = ρ' := by
  have key : ∀ {σ : ℝ}, profile r σ ∈ Ioo (0 : ℝ) 1 →
      σ ∈ Icc ((3 * r + 1) / 4) ((r + 3) / 4) := fun hσ =>
    ⟨le_of_not_ge fun hle => hσ.1.ne' (profile_eq_zero hr1 hle),
      le_of_not_ge fun hge => hσ.2.ne (profile_eq_one hr1 hge)⟩
  refine (strictMonoOn_of_deriv_pos (convex_Icc _ _)
    TwistModel.contDiff_rise.continuous.continuousOn fun σ hσ => ?_).injOn (key (h ▸ h')) (key h') h
  rw [interior_Icc] at hσ
  exact TwistModel.deriv_rise_pos (by linarith) hσ.1 (by linarith [hσ.2])

/-- **Where the radius is regular.**  At a point of the trace other than the saddle a vector of a
positive basis changes the radius. -/
theorem exists_frame_radial (h : IsLevelMove q V G K K') (hr : 0 < r) {e : ℝ} {π : ℝ → ℝ}
    (hπ : IsTimeProfile r e π) {s₀ ρ₀ : ℝ} (hρ₀ : ∀ ρ, π ρ = s₀ → ρ = ρ₀) {w₀ : ℂ}
    (huniq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ((w, 0) : Slice) ∈ V → G (s, w) = 0 →
      fderiv ℝ (fun z => G (s, z)) w = 0 → s = s₀ ∧ w = w₀)
    {K'' : SphereLink} {D : Diagram (fun _ : Unit => K) K''}
    (hc : D.surface.carrier = traceCarrier K q V r (fun s => G (π s.2, s.1)))
    (hf : D.surface.frames = traceFrames K q V r (fun s => G (π s.2, s.1)))
    {x : E4} (hx : x ∈ D.surface.carrier) (hne : x ≠ ρ₀ • (q (w₀, 0) : E4)) :
    ∃ f ∈ D.surface.frames, f.1.proj = x ∧ (⟪fibreVec f.1, x⟫ ≠ 0 ∨ ⟪fibreVec f.2, x⟫ ≠ 0) := by
  obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := D.surface.exists_local_frames hx
  have hfx := hT x ⟨hx, mem_of_mem_nhds hO⟩
  rw [hc] at hx
  rcases hx with ⟨p, hp, hpV, t, ht, rfl⟩ | ⟨s, hs, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := hp
    refine ⟨(⟨t • (v.proj : E4), (v.proj : E4)⟩, ⟨t • (v.proj : E4), sphereVec v⟩), hf ▸ Or.inl
      ⟨⟨v, hv, t, ht, 1, 0, 0, 1, by norm_num, by simp⟩, v.proj, ⟨v, hv, rfl⟩, hpV, t, ht, rfl⟩,
      rfl, Or.inl ?_⟩
    show ⟪(v.proj : E4), t • (v.proj : E4)⟫ ≠ 0
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    simpa using (hr.trans_le ht.1).ne'
  dsimp only at hfx hne ⊢
  have hfx' := hfx
  rw [hf] at hfx'
  have ht0 : 0 < s.2 := hr.trans_le hs.2.1.1
  have hxe : coneChart q (lift s) = s.2 • (q (s.1, 0) : E4) := coneChart_lift s.1 s.2
  rcases hfx' with ⟨-, p, -, hpV, t, ht, e⟩ | ⟨_, ⟨s', u, v, hs', -, hu, hv, hpos, rfl⟩, e⟩
  · exact absurd ((smul_coe_inj ht0 (hr.trans_le ht.1) (hxe.symm.trans e)).2 ▸
      mem_image_of_mem q hs.1) hpV
  simp only [Prod.map, Prod.mk.injEq] at e
  have hls : ∀ {z : Slice}, z ∈ traceLevel V r (fun s => G (π s.2, s.1)) →
      lift z ∈ coneDomain V := fun hz =>
    ⟨by simpa [LevelSheet.lift_apply] using hz.1,
      by simpa [LevelSheet.lift_apply] using hr.trans_le hz.2.1.1⟩
  obtain rfl : s' = s := LevelSheet.lift_injective
    (injOn_coneChart h.injOn (hls hs') (hls hs) (congrArg Bundle.TotalSpace.proj e.1))
  rw [tangentMap_coneChart_liftVec h.isOpen h.contMDiffOn hs.1 ht0,
    tangentMap_coneChart_liftVec h.isOpen h.contMDiffOn hs.1 ht0] at e
  have hinner : ∀ a : Slice, ⟪a.2 • (q (s'.1, 0) : E4) + s'.2 • chartDiff q (s'.1, 0) (a.1, 0),
      coneChart q (lift s')⟫ = a.2 * s'.2 := fun a => by
    rw [hxe, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm (q (s'.1, 0) : E4) (chartDiff q _ _),
      inner_chartDiff h.isOpen h.contMDiffOn hs.1, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere]
    ring
  refine ⟨_, hfx, rfl, ?_⟩
  by_contra hcon
  have e₁ : _ = T₁ _ := congrArg fibreVec e.1
  have e₂ : _ = T₂ _ := congrArg fibreVec e.2
  simp only [not_or, not_not] at hcon
  change ⟪T₁ _, _⟫ = 0 ∧ ⟪T₂ _, _⟫ = 0 at hcon
  rw [← e₁, ← e₂] at hcon
  have hu2 : u.2 = 0 := (mul_eq_zero.1 ((hinner u).symm.trans hcon.1)).resolve_right ht0.ne'
  have hv2 : v.2 = 0 := (mul_eq_zero.1 ((hinner v).symm.trans hcon.2)).resolve_right ht0.ne'
  set A := fderiv ℝ (fun s : Slice => G (π s.2, s.1)) s'
  obtain ⟨n, hn⟩ : ∃ n, 0 < A n := by
    obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 (hπ.fderiv_timed_ne_zero h hs.1 hs.2.2)
    rcases hn.lt_or_gt with hlt | hlt
    · exact ⟨-n, by rw [map_neg]; exact neg_pos.2 hlt⟩
    · exact ⟨n, hlt⟩
  have hd := hpos n hn
  rw [sliceDet_apply, hu2, hv2] at hd
  set d := u.1.re * v.1.im - u.1.im * v.1.re with hd'
  have hd0 : d ≠ 0 := fun h0 => by
    have : n.2 * d = 0 := by rw [h0, mul_zero]
    nlinarith
  have hflat : ∀ z : ℂ, A (z, 0) = 0 := fun z => by
    have e' : ((z, 0) : Slice) = ((z.re * v.1.im - z.im * v.1.re) / d) • u +
        ((u.1.re * z.im - u.1.im * z.re) / d) • v := by
      refine Prod.ext (Complex.ext ?_ ?_) (by simp [hu2, hv2]) <;>
      · simp only [Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.add_im, Complex.smul_re,
          Complex.smul_im, smul_eq_mul]
        field_simp
        rw [hd']
        ring
    rw [e', map_add, map_smul, map_smul, hu, hv, smul_zero, smul_zero, add_zero]
  obtain ⟨hsρ, hw⟩ := huniq _ (hπ.mem_Icc s'.2) s'.1 hs.1 hs.2.2
    (ContinuousLinearMap.ext fun z => by
      have hz : A (z, 0) = 0 := hflat z
      rw [hπ.fderiv_timed h.contDiff] at hz
      rw [fderiv_level h.contDiff]
      simpa using hz)
  have hρ : s'.2 = ρ₀ := hρ₀ _ hsρ
  exact hne (by rw [hxe, hρ, hw])

/-- **The level at the saddle of the trace.** -/
theorem exists_saddleLevel (h : IsLevelMove q V G K K') (hr : 0 < r) {e : ℝ} {π : ℝ → ℝ}
    (hπ : IsTimeProfile r e π) {s₀ ρ₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (hρ₀ : π ρ₀ = s₀) {w₀ : ℂ}
    (hw₀ : ((w₀, 0) : Slice) ∈ V) (h0 : G (s₀, w₀) = 0)
    (hcrit : fderiv ℝ (fun z => G (s₀, z)) w₀ = 0) (hρ : 0 < ρ₀) :
    ∃ (U : Set E4) (w : E4 → ℂ) (g : E4 → ℝ), IsOpen U ∧ ρ₀ • (q (w₀, 0) : E4) ∈ U ∧
      ContDiffOn ℝ ∞ w U ∧ ContDiffOn ℝ ∞ g U ∧ w (ρ₀ • (q (w₀, 0) : E4)) = w₀ ∧
      (∀ x ∈ traceCarrier K q V r (fun s => G (π s.2, s.1)) ∩ U,
        G (π ‖x‖, w x) = 0 ∧ g x = 0) ∧
      (∀ v : E4, fderiv ℝ w (ρ₀ • (q (w₀, 0) : E4)) v = 0 →
        fderiv ℝ g (ρ₀ • (q (w₀, 0) : E4)) v = 0 → ⟪v, ρ₀ • (q (w₀, 0) : E4)⟫ = 0 → v = 0) ∧
      fderiv ℝ (fun p : ℝ × ℂ => G (π p.1, p.2)) (ρ₀, w₀) (1, 0) ≠ 0 := by
  obtain ⟨Ξ, hΞs, hΞ, hΞi⟩ :=
    exists_coneHomeomorph h.isOpen h.contMDiffOn h.mfderiv_injective h.injOn
  set x₀ := ρ₀ • (q (w₀, 0) : E4) with hx₀
  have hl : lift (w₀, ρ₀) ∈ Ξ.source := hΞs ▸
    ⟨by simpa [LevelSheet.lift_apply] using hw₀, by simpa [LevelSheet.lift_apply] using hρ⟩
  have hx₀e : Ξ (lift (w₀, ρ₀)) = x₀ := (hΞ _).trans (coneChart_lift w₀ ρ₀)
  have hx₀t : x₀ ∈ Ξ.target := hx₀e ▸ Ξ.map_source hl
  have hsym : Ξ.symm x₀ = (w₀, (ρ₀ : ℂ)) := by
    rw [← hx₀e, Ξ.left_inv hl]
    rfl
  refine ⟨Ξ.target, fun x => (Ξ.symm x).1, fun x => (Ξ.symm x).2.im, Ξ.open_target, hx₀t,
    hΞi.fst, (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).contDiff.comp_contDiffOn hΞi,
    congrArg Prod.fst hsym, ?_, fun v h1 h2 h3 => ?_, ?_⟩
  · rintro x ⟨⟨p, -, hpV, t, ht, rfl⟩ | ⟨s, hs, rfl⟩, hx⟩
    · have := Ξ.right_inv hx
      rw [hΞ] at this
      have hp' := hΞs ▸ Ξ.map_target hx
      exact absurd ((smul_coe_inj hp'.2 (hr.trans_le ht.1) this).2 ▸ mem_image_of_mem q hp'.1) hpV
    · have hls : lift s ∈ Ξ.source := hΞs ▸ ⟨by simpa [LevelSheet.lift_apply] using hs.1,
        by simpa [LevelSheet.lift_apply] using hr.trans_le hs.2.1.1⟩
      have e : Ξ.symm (coneChart q (lift s)) = (s.1, (s.2 : ℂ)) := by
        rw [← hΞ, Ξ.left_inv hls]
        rfl
      have hn : ‖coneChart q (lift s)‖ = s.2 := by
        rw [norm_coneChart (hΞs ▸ hls)]
        simp [LevelSheet.lift_apply]
      simp only [e, hn]
      exact ⟨hs.2.2, Complex.ofReal_im _⟩
  · set L := fderiv ℝ Ξ.symm x₀
    have hd : HasFDerivAt Ξ.symm L x₀ :=
      ((hΞi.contDiffAt (Ξ.open_target.mem_nhds hx₀t)).differentiableAt (by simp)).hasFDerivAt
    have hdc : HasFDerivAt (coneChart q) (fderiv ℝ (coneChart q) (Ξ.symm x₀)) (Ξ.symm x₀) :=
      (((contDiffOn_coneChart h.contMDiffOn).contDiffAt ((isOpen_coneDomain h.isOpen).mem_nhds
        (hΞs ▸ Ξ.map_target hx₀t))).differentiableAt (by simp)).hasFDerivAt
    have hev : (fun x => coneChart q (Ξ.symm x)) =ᶠ[𝓝 x₀] id := by
      filter_upwards [Ξ.open_target.mem_nhds hx₀t] with x hx
      rw [← hΞ, Ξ.right_inv hx, id]
    have hv : fderiv ℝ (coneChart q) (Ξ.symm x₀) (L v) = v :=
      DFunLike.congr_fun (((hdc.comp x₀ hd).congr_of_eventuallyEq hev.symm).unique
        (hasFDerivAt_id x₀)) v
    have hfst : (L v).1 = 0 := by
      rw [hd.fst.fderiv] at h1
      exact h1
    have him : (L v).2.im = 0 := by
      have hg : HasFDerivAt (fun x => (Ξ.symm x).2.im)
          (Complex.imCLM.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp L)) x₀ :=
        Complex.imCLM.hasFDerivAt.comp x₀ hd.snd
      rw [hg.fderiv] at h2
      exact h2
    rw [fderiv_coneChart h.isOpen h.contMDiffOn (hΞs ▸ Ξ.map_target hx₀t), hfst, him, hsym] at hv
    simp only [Complex.ofReal_im, map_zero, Prod.mk_zero_zero, smul_zero, add_zero] at hv
    rw [← hv, real_inner_smul_left, hx₀, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere] at h3
    have hre : (L v).2.re = 0 := by
      simpa [hρ.ne'] using h3
    rw [← hv, hre, zero_smul]
  · intro hz
    have hp : HasDerivAt π (deriv π ρ₀) ρ₀ :=
      (hπ.contDiff.differentiable (by simp) ρ₀).hasDerivAt
    have hσ : HasFDerivAt G (fderiv ℝ G (s₀, w₀)) (π ρ₀, w₀) := by
      rw [hρ₀]
      exact ((h.contDiff.differentiable (by simp)) _).hasFDerivAt
    have hF : HasFDerivAt (fun p : ℝ × ℂ => G (π p.1, p.2)) ((fderiv ℝ G (s₀, w₀)).comp
        ((deriv π ρ₀ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℂ))) (ρ₀, w₀) :=
      hσ.comp (ρ₀, w₀) (f := fun p : ℝ × ℂ => (π p.1, p.2))
        ((hp.comp_hasFDerivAt (ρ₀, w₀) hasFDerivAt_fst).prodMk hasFDerivAt_snd)
    rw [hF.fderiv] at hz
    replace hz : fderiv ℝ G (s₀, w₀) (deriv π ρ₀, 0) = 0 := by simpa using hz
    refine h.regular s₀ ⟨hs₀.1.le, hs₀.2.le⟩ w₀ hw₀ h0 (ContinuousLinearMap.ext fun v => ?_)
    have hu : fderiv ℝ G (s₀, w₀) (0, v.2) = 0 := by
      rw [← fderiv_level h.contDiff, hcrit]
      rfl
    have hd0 : deriv π ρ₀ ≠ 0 := fun hd => by
      rcases hπ.flat ρ₀ hd with e | e <;> rw [hρ₀] at e
      exacts [hs₀.1.ne' e, hs₀.2.ne e]
    rw [show v = (v.1 / deriv π ρ₀) • ((deriv π ρ₀, 0) : ℝ × ℂ) + (0, v.2) by
      refine Prod.ext ?_ (by simp)
      simp [div_mul_cancel₀ _ hd0], map_add, map_smul, hz, hu, smul_zero, zero_add]
    rfl

/-- A map which keeps the norm keeps the radial part of tangent vectors. -/
theorem inner_fderiv_apply_of_norm_eq {f : E4 → E4} (hn : ∀ y, ‖f y‖ = ‖y‖) {x : E4}
    (hf : DifferentiableAt ℝ f x) (v : E4) : ⟪fderiv ℝ f x v, f x⟫ = ⟪v, x⟫ := by
  have h1 := hf.hasFDerivAt.norm_sq
  simp only [hn] at h1
  have h2 := DFunLike.congr_fun (h1.unique (hasStrictFDerivAt_norm_sq x).hasFDerivAt) v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat] at h2
  rw [real_inner_comm (f x), real_inner_comm x]
  linarith

variable {K₁ K₁' : SphereLink} {Θ Θ' : ℝ → E3 → E3} {Ξ Ξ' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}

/-- **The shell of a merge.**  For a merge off the pole and isotopies of space which move both
links, a diagram with the ball of radius `1/2` between the moved links misses the ray over the
pole, is a cone in collars, has one saddle of the radius and no component of its surface meets
two components of the last link. -/
theorem exists_mergeShell (h : IsMergeMove q V G K K') (hq : Knot.spherePole ∉ range q)
    (hK : Knot.spherePole ∉ K.carrier)
    (hΘ : Manifold.IsSupportedFamily univ Θ) (hΘ' : Manifold.IsSupportedFamily univ Θ')
    (hΞ : ∀ x, Ξ (Knot.stereoInv x) = Knot.stereoInv (Θ 1 x))
    (hΞ' : ∀ x, Ξ' (Knot.stereoInv x) = Knot.stereoInv (Θ' 1 x))
    (hK₁ : K.IsMappedTo Ξ K₁) (hK₁' : K'.IsMappedTo Ξ' K₁') :
    ∃ (E : Diagram (fun _ : Unit => K₁) K₁') (y₀ : E4),
      (∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = (1 / 2 : ℝ) • p) ∧
      (∀ y ∈ E.surface.carrier, y 3 ≠ ‖y‖) ∧
      (∀ p : S3, ∀ t ∈ Icc (1 / 2 : ℝ) (1 / 2 + 1 / 32),
        t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K₁.carrier) ∧
      (∀ p : S3, ∀ t ∈ Icc (1 - 1 / 32 : ℝ) 1,
        t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K₁'.carrier) ∧
      E.surface.IsRadiusSaddle y₀ ∧
      ∀ a ∈ K₁'.carrier, ∀ b ∈ K₁'.carrier,
        (b : E4) ∈ connectedComponentIn E.surface.carrier (a : E4) →
          b ∈ connectedComponentIn K₁'.carrier a := by
  have hL := h.isLevelMove
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨D, hDb, hDc, hDf⟩ := exists_traceDiagram hL hr hr1
  obtain ⟨Φ, hn, hlo, hhi, hmid, hkeep⟩ := exists_endsMotion hΘ hΘ' hΞ hΞ'
  have hΦ1 : ∀ p : S3, Φ (p : E4) = Ξ' p := fun p => by
    simpa using hhi p 1 ⟨by norm_num, le_rfl⟩
  obtain ⟨E, hEb, hEs⟩ := D.exists_pushed hr (fun p _ => hDb p) Φ hn
    (fun p => hlo p _ ⟨le_rfl, by norm_num⟩) hΦ1 hK₁ hK₁'
  have hEc : E.surface.carrier = Φ '' D.surface.carrier := by rw [hEs]; rfl
  have hcoll : ∀ {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {L L₁ : SphereLink}, L.IsMappedTo g L₁ →
      ∀ t : ℝ, (∀ p : S3, Φ (t • (p : E4)) = t • (g p : E4)) →
      (∀ p : S3, t • (p : E4) ∈ D.surface.carrier ↔ p ∈ L.carrier) →
      ∀ p : S3, t • (p : E4) ∈ E.surface.carrier ↔ p ∈ L₁.carrier := by
    intro g L L₁ hg t ht hcar p
    obtain ⟨p, rfl⟩ : ∃ z, g z = p := g.surjective p
    rw [hEc, ← ht, Function.Injective.mem_set_image (f := ⇑Φ) Φ.injective, hcar,
      OrientedFramedLink.carrier_eq_image hg,
      Function.Injective.mem_set_image (f := ⇑g) g.injective]
  obtain ⟨s₀, hs₀, w₀, hw₀, h0, hcrit, huniq, u, v, hu, hv⟩ := h.saddle
  obtain ⟨ρ₀, hρ₀I, hρ₀⟩ : ∃ ρ ∈ Icc (5 / 8 : ℝ) (7 / 8), profile (1 / 2) ρ = s₀ := by
    refine intermediate_value_Icc (by norm_num) TwistModel.contDiff_rise.continuous.continuousOn
      ⟨?_, ?_⟩
    · exact (profile_eq_zero hr1 (by norm_num)).le.trans hs₀.1.le
    · exact hs₀.2.le.trans (profile_eq_one hr1 (by norm_num)).ge
  have hρ5 : 5 / 8 < ρ₀ := lt_of_le_of_ne hρ₀I.1 fun e =>
    hs₀.1.ne' (hρ₀ ▸ e ▸ profile_eq_zero hr1 (by norm_num))
  have hρ7 : ρ₀ < 7 / 8 := lt_of_le_of_ne hρ₀I.2 fun e =>
    hs₀.2.ne (hρ₀ ▸ e ▸ profile_eq_one hr1 (by norm_num))
  set x₀ := ρ₀ • (q (w₀, 0) : E4) with hx₀
  have hnx₀ : ‖x₀‖ = ρ₀ := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]
  have hfix : Φ x₀ = x₀ := hmid x₀ (by rw [hnx₀]; exact hρ₀I)
  have hx₀D : x₀ ∈ D.surface.carrier := by
    rw [hDc]
    exact Or.inr ⟨(w₀, ρ₀), ⟨hw₀, ⟨by linarith, by linarith⟩,
      show G (profile (1 / 2) ρ₀, w₀) = 0 by rw [hρ₀]; exact h0⟩, coneChart_lift w₀ ρ₀⟩
  obtain ⟨U, w, g, hU, hxU, hw, hg, hwx, hmem, hinj, hFρ⟩ :=
    exists_saddleLevel hL hr (isTimeProfile_profile hr1) hs₀ hρ₀ hw₀ h0 hcrit (by linarith)
  refine ⟨E, x₀, fun p _ => by rw [hEb]; exact hDb p, ?_,
    fun p t ht => hcoll hK₁ t (fun p => hlo p t ⟨ht.1, by linarith [ht.2]⟩) (fun p => ?_) p,
    fun p t ht => hcoll hK₁' t (fun p => hhi p t ⟨by linarith [ht.1], ht.2⟩) (fun p => ?_) p,
    ⟨?_, by rw [hnx₀]; exact ⟨by linarith, by linarith⟩, ?_, ?_⟩, ?_⟩
  · rw [hEc, hDc]
    rintro _ ⟨x, hx, rfl⟩
    refine hkeep x ?_
    obtain ⟨p, t, ht, hp, rfl⟩ : ∃ (p : S3) (t : ℝ), t ∈ Icc (1 / 2 : ℝ) 1 ∧
        p ≠ Knot.spherePole ∧ x = t • (p : E4) := by
      rcases hx with ⟨p, hp, -, t, ht, rfl⟩ | ⟨s, hs, rfl⟩
      · exact ⟨p, t, ht, fun e => hK (e ▸ hp), rfl⟩
      · exact ⟨q (s.1, 0), s.2, hs.2.1, fun e => hq ⟨_, e⟩, coneChart_lift s.1 s.2⟩
    have ht0 : 0 < t := hr.trans_le ht.1
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht0.le,
      PiLp.smul_apply, smul_eq_mul]
    exact fun e => Knot.apply_three_ne_one_of_ne_spherePole hp
      (mul_left_cancel₀ ht0.ne' (e.trans (mul_one t).symm))
  · rw [hDc]
    exact smul_mem_trace_lower hL hr hr1 ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2])
  · rw [hDc]
    exact smul_mem_trace_upper hL hr hr1 ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1])
  · rw [hEc]
    exact ⟨x₀, hx₀D, hfix⟩
  · rintro y hy hyn hyne
    rw [hEc] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨f, hf, rfl, hf'⟩ := exists_frame_radial hL hr (isTimeProfile_profile hr1)
      (fun ρ hρ => eq_of_profile_eq hr1 (hρ.trans hρ₀.symm) (hρ₀ ▸ hs₀)) huniq hDc hDf hx
      fun e => hyne (by rw [e]; exact hfix)
    have hd : DifferentiableAt ℝ Φ f.1.proj :=
      (contMDiff_iff_contDiff.1 Φ.contMDiff).differentiable (by simp) _
    have hrad : ∀ a : TangentBundle (𝓡 4) E4, a.proj = f.1.proj →
        ⟪fibreVec (tangentMap (𝓡 4) (𝓡 4) Φ a), Φ f.1.proj⟫ = ⟪fibreVec a, f.1.proj⟫ := by
      intro a ha
      have hfv : fibreVec (tangentMap (𝓡 4) (𝓡 4) Φ a) = fderiv ℝ Φ a.proj (fibreVec a) := by
        show mfderiv (𝓡 4) (𝓡 4) Φ a.proj a.2 = _
        rw [mfderiv_eq_fderiv]
        rfl
      rw [hfv, ha]
      exact inner_fderiv_apply_of_norm_eq hn hd _
    have h12 : f.2.proj = f.1.proj := D.surface.proj_snd_of_mem_frames hf
    refine ⟨(tangentMap (𝓡 4) (𝓡 4) Φ f.1, tangentMap (𝓡 4) (𝓡 4) Φ f.2), ?_, rfl, ?_⟩
    · rw [hEs]
      exact ⟨f, hf, rfl⟩
    · rw [hrad f.1 rfl, hrad f.2 h12]
      exact hf'
  · refine ⟨U ∩ {x | ‖x‖ ∈ Ioo (5 / 8 : ℝ) (7 / 8)}, w, g,
      fun p => traceFn (1 / 2) G (p.2, p.1),
      hU.inter (isOpen_Ioo.preimage continuous_norm), ⟨hxU, by rw [mem_ofPred_eq, hnx₀]; exact
        ⟨hρ5, hρ7⟩⟩,
      hw.mono inter_subset_left, hg.mono inter_subset_left,
      ((isTimeProfile_profile hr1).contDiff_timed hL.contDiff).comp
        (contDiff_snd.prodMk contDiff_fst), ?_, hinj, ?_, ?_⟩
    · rintro _ ⟨hy, hyU, hyn⟩
      rw [hEc] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hxn : ‖x‖ ∈ Ioo (5 / 8 : ℝ) (7 / 8) := hn x ▸ hyn
      rw [hmid x ⟨hxn.1.le, hxn.2.le⟩] at hyU ⊢
      exact hmem x ⟨hDc ▸ hx, hyU⟩
    · rw [hnx₀, hwx]
      exact hFρ
    · rw [hnx₀, hwx]
      simp only [traceFn, hρ₀]
      exact ⟨hcrit, u, v, hu, hv⟩
  · intro a ha b hb hab
    rw [OrientedFramedLink.carrier_eq_image hK₁'] at ha hb ⊢
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨p', hp', rfl⟩ := hb
    let e := Ξ'.toHomeomorph
    refine (Homeomorph.image_connectedComponentIn e hp).subset ⟨p', ?_, rfl⟩
    refine mem_connectedComponentIn_of_merge h hr hr1 p hp p' hp' ?_
    rw [hEc, ← hΦ1, ← hΦ1] at hab
    have hpD : (p : E4) ∈ D.surface.carrier := by
      rw [hDc, ← one_smul ℝ (p : E4)]
      exact (smul_mem_trace_upper hL hr hr1 ⟨hr1.le, le_rfl⟩ (by norm_num)).2 hp
    rw [show (⇑Φ : E4 → E4) = ⇑Φ.toHomeomorph from rfl,
      ← Φ.toHomeomorph.image_connectedComponentIn hpD, Φ.toHomeomorph.injective.mem_set_image]
      at hab
    rw [← hDc]
    exact hab

end Lasagna.Saddle

end
