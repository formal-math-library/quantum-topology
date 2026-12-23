/-
A regular family of level surfaces in a slice is carried along by a supported family.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.SignFlow
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Families of level surfaces

Let `G s`, `s ∈ [0, 1]`, be functions on the slice whose zeros with `0 ≤ H` are regular and lie in
a compact set, and let them be stationary outside an open set `O` of `ℂ × ℂ`.  Then a family of
diffeomorphisms supported in `O` keeps the slice and carries these level surfaces along, with
their positive bases and their framing `(0, I)`.

## Main results

* `Lasagna.LevelSheet.exists_suspension`: isotopies of the slice as supported families.
* `Lasagna.LevelSheet.exists_levelFamily`: the family.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna.LevelSheet

/-- The projection onto the slice. -/
def proj : ℂ × ℂ →L[ℝ] Slice :=
  (ContinuousLinearMap.id ℝ ℂ).prodMap Complex.reCLM

/-- The coordinate that vanishes on the slice. -/
def height : ℂ × ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem proj_lift (q : Slice) : proj (lift q) = q :=
  Prod.ext rfl (Complex.ofReal_re q.2)

theorem height_lift (q : Slice) : height (lift q) = 0 := Complex.ofReal_im q.2

theorem lift_proj {p : ℂ × ℂ} (hp : height p = 0) : lift (proj p) = p :=
  Prod.ext rfl (Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hp.symm))

/-- The part with `0 ≤ H` of the zero set of the stage `s` of a family. -/
def levelPiece (G : ℝ × Slice → ℝ) (H : Slice → ℝ) (s : ℝ) : Set Slice :=
  {q | G (s, q) = 0 ∧ 0 ≤ H q}

/-- The derivative of a stage of a family of functions. -/
theorem fderiv_stage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ × E → ℝ}
    (hG : Differentiable ℝ G) (s : ℝ) (q v : E) :
    fderiv ℝ (fun r => G (s, r)) q v = fderiv ℝ G (s, q) (0, v) := by
  have h : HasFDerivAt (fun r => G (s, r))
      ((fderiv ℝ G (s, q)).comp (ContinuousLinearMap.inr ℝ ℝ E)) q :=
    (hG (s, q)).hasFDerivAt.comp q (hasFDerivAt_prodMk_right s q)
  rw [h.fderiv]
  rfl

/-- The unit vector along which the slice is thickened. -/
def normalVec : ℂ × ℂ := ((0 : ℂ), Complex.I)

theorem proj_add_normalVec (p : ℂ × ℂ) (h : ℝ) : proj (p + h • normalVec) = proj p :=
  Prod.ext (by simp [proj, normalVec]) (by simp [proj, normalVec])

theorem height_add_normalVec (p : ℂ × ℂ) (h : ℝ) :
    height (p + h • normalVec) = height p + h := by
  simp [height, normalVec]

theorem lift_proj_add (p : ℂ × ℂ) : lift (proj p) + height p • normalVec = p :=
  Prod.ext (by simp [lift_apply, proj, normalVec])
    (Complex.ext (by simp [lift_apply, proj, height, normalVec])
      (by simp [lift_apply, proj, height, normalVec]))

/-- An isotopy of the slice which moves points only within a compact set whose lift lies in `O`
extends to a family supported in `O`, which keeps the height and near the slice commutes with the
translations along `(0, I)`. -/
theorem exists_suspension {O : Set (ℂ × ℂ)} (hO : IsOpen O) {θ θi : ℝ → Slice → Slice}
    (hθ : ContDiff ℝ ∞ (uncurry θ)) (hθi : ContDiff ℝ ∞ (uncurry θi))
    (hl : ∀ t q, θi t (θ t q) = q) (hr : ∀ t q, θ t (θi t q) = q) (h0 : ∀ q, θ 0 q = q)
    {C : Set Slice} (hC : IsCompact C) (hCO : lift '' C ⊆ O)
    (hfix : ∀ t, ∀ q ∉ C, θ t q = q) :
    ∃ Θ : ℝ → ℂ × ℂ → ℂ × ℂ, Manifold.IsSupportedFamily O Θ ∧
      (∀ t p, height (Θ t p) = height p) ∧ (∀ t q, Θ t (lift q) = lift (θ t q)) ∧
      (∀ t q, ∀ᶠ p in 𝓝 (lift q), proj (Θ t p) = θ t (proj p)) ∧
      ∀ t q, fderiv ℝ (Θ t) (lift q) normalVec = normalVec := by
  obtain ⟨δ, hδ, hδO⟩ := (hC.image lift.continuous).exists_cthickening_subset_open hO hCO
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let ext : (ℝ → Slice → Slice) → ℝ → ℂ × ℂ → ℂ × ℂ := fun F t p =>
    lift (F (b (height p) * t) (proj p)) + height p • normalVec
  have hsm : ∀ F : ℝ → Slice → Slice, ContDiff ℝ ∞ (uncurry F) →
      ContDiff ℝ ∞ (uncurry (ext F)) := fun F hF =>
    (lift.contDiff.comp (hF.comp (((b.contDiff.comp (height.contDiff.comp contDiff_snd)).mul
      contDiff_fst).prodMk (proj.contDiff.comp contDiff_snd)))).add
      ((height.contDiff.comp contDiff_snd).smul contDiff_const)
  have hh : ∀ F t p, height (ext F t p) = height p := fun F t p => by
    simp only [ext, height_add_normalVec, height_lift, zero_add]
  have hp : ∀ F t p, proj (ext F t p) = F (b (height p) * t) (proj p) := fun F t p => by
    simp only [ext, proj_add_normalVec, proj_lift]
  refine ⟨ext θ, ⟨hsm θ hθ, fun p => ?_, ⟨ext θi, hsm θi hθi, fun t p => ⟨?_, ?_⟩⟩,
      (fun x : Slice × ℝ => lift x.1 + x.2 • normalVec) '' (C ×ˢ Icc (-δ) δ),
      (hC.prod isCompact_Icc).image ((lift.continuous.comp continuous_fst).add
        (continuous_snd.smul continuous_const)), ?_, fun t p hpC => ?_⟩,
    hh θ, fun t q => ?_, fun t q => ?_, fun t q => ?_⟩
  · simp only [ext, mul_zero, h0, lift_proj_add]
  · conv_lhs => rw [show ext θi t (ext θ t p) = lift (θi (b (height (ext θ t p)) * t)
      (proj (ext θ t p))) + height (ext θ t p) • normalVec from rfl]
    rw [hh, hp, hl, lift_proj_add]
  · conv_lhs => rw [show ext θ t (ext θi t p) = lift (θ (b (height (ext θi t p)) * t)
      (proj (ext θi t p))) + height (ext θi t p) • normalVec from rfl]
    rw [hh, hp, hr, lift_proj_add]
  · rintro _ ⟨⟨q, h⟩, ⟨hq, hh'⟩, rfl⟩
    refine hδO (Metric.mem_cthickening_of_dist_le _ (lift q) δ _ (mem_image_of_mem _ hq) ?_)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      show ‖normalVec‖ = 1 by simp [normalVec, Prod.norm_def], mul_one]
    exact abs_le.2 hh'
  · by_cases hq : proj p ∈ C
    · have hδp : δ ≤ dist (height p) 0 := by
        rw [Real.dist_eq, sub_zero]
        by_contra hlt
        exact hpC ⟨(proj p, height p), ⟨hq, abs_le.1 (not_le.1 hlt).le⟩, lift_proj_add p⟩
      simp only [ext, b.zero_of_le_dist hδp, zero_mul, h0, lift_proj_add]
    · simp only [ext, hfix _ _ hq, lift_proj_add]
  · simp [ext, height_lift, proj_lift, b.one_of_mem_closedBall
      (Metric.mem_closedBall_self (half_pos hδ).le)]
  · have hb : Metric.closedBall (0 : ℝ) (δ / 2) ∈ 𝓝 (height (lift q)) := by
      rw [height_lift]
      exact Metric.closedBall_mem_nhds 0 (half_pos hδ)
    filter_upwards [height.continuous.continuousAt.preimage_mem_nhds hb] with p hp'
    rw [hp θ, b.one_of_mem_closedBall hp', one_mul]
  · have hc : ContDiff ℝ ∞ fun p : ℂ × ℂ => ext θ t p :=
      (ContDiff.comp (g := uncurry (ext θ)) (f := fun p : ℂ × ℂ => (t, p)) (hsm θ hθ)
        (contDiff_const.prodMk contDiff_id) :)
    have hd := hc.differentiable (by simp) (lift q)
    change fderiv ℝ (fun p => ext θ t p) (lift q) normalVec = normalVec
    refine (hd.hasFDerivAt.hasLineDerivAt normalVec).lineDeriv.symm.trans ?_
    refine HasLineDerivAt.lineDeriv ?_
    have e : (fun h : ℝ => ext θ t (lift q + h • normalVec)) =ᶠ[𝓝 0]
        fun h => lift (θ t q) + h • normalVec := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hδ)] with h hh'
      simp [ext, height_add_normalVec, height_lift, proj_add_normalVec, proj_lift,
        b.one_of_mem_closedBall hh']
    exact (((hasDerivAt_id (0 : ℝ)).smul_const normalVec).const_add (lift (θ t q))).congr_of_eventuallyEq
      e |>.congr_deriv (one_smul ℝ normalVec)

/-- A family of linear maps which keep the three vectors independent keeps their sign. -/
theorem sliceDet_pos_iff_of_continuous {A : ℝ → Slice →L[ℝ] Slice}
    (hA : ∀ v, Continuous fun s => A s v) (hinj : ∀ s, Injective (A s))
    (h0 : ∀ v, A 0 v = v) (s : ℝ) (a b c : Slice) :
    0 < sliceDet (A s a) (A s b) (A s c) ↔ 0 < sliceDet a b c := by
  have hT : Continuous fun s => ((A s a, A s b, A s c) : Slice × Slice × Slice) :=
    (hA a).prodMk ((hA b).prodMk (hA c))
  have hc : Continuous fun s => sliceDet (A s a) (A s b) (A s c) :=
    (continuous_sliceDet.comp hT :)
  have hv : ∀ t, sliceDet (A t a) (A t b) (A t c) =
      LinearMap.det (A t).toLinearMap * sliceDet a b c := fun t => by
    simp only [sliceDet]
    rw [show (![A t a, A t b, A t c] : Fin 3 → Slice) = (A t).toLinearMap ∘ ![a, b, c] from
      funext fun i => by fin_cases i <;> rfl, sliceBasis.det_comp]
  have hne : ∀ t, LinearMap.det (A t).toLinearMap ≠ 0 := fun t =>
    (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo (A t).toLinearMap (hinj t))).ne_zero
  rcases eq_or_ne (sliceDet a b c) 0 with h | h
  · simp [hv, h]
  have hnz : ∀ t, sliceDet (A t a) (A t b) (A t c) ≠ 0 := fun t => by
    rw [hv]
    exact mul_ne_zero (hne t) h
  have e0 : sliceDet (A 0 a) (A 0 b) (A 0 c) = sliceDet a b c := by simp [h0]
  constructor <;> intro hp <;> by_contra hle <;> rw [not_lt] at hle
  · obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := s) hc.continuousOn
      (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (.inl ⟨e0.le.trans hle, hp.le⟩))
    exact hnz t ht
  · obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := s) hc.continuousOn
      (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (.inr ⟨hle, (hp.trans_eq e0.symm).le⟩))
    exact hnz t ht

variable {G : ℝ × Slice → ℝ} {H : Slice → ℝ} {O : Set (ℂ × ℂ)}

/-- A supported family which keeps the slice and the zeros near `K` of the stages of a family
carries `levelFrames` of the first stage to those of a later one. -/
theorem tangentMap_image_levelFrames {Θ : ℝ → ℂ × ℂ → ℂ × ℂ}
    (hΘ : Manifold.IsSupportedFamily O Θ) (hh : ∀ t p, height (Θ t p) = height p)
    (hG : Differentiable ℝ G) {s : ℝ}
    (hgerm : ∀ q ∈ levelPiece G H 0,
      ∀ᶠ p in 𝓝 (lift q), G (s, proj (Θ s p)) = G (0, proj p))
    (himg : Θ s '' (lift '' levelPiece G H 0) = lift '' levelPiece G H s) :
    Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Θ s))
        (tangentMap 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Θ s)) ''
        levelFrames (fun r => G (0, r)) (levelPiece G H 0) =
      levelFrames (fun r => G (s, r)) (levelPiece G H s) := by
  have hd : ∀ t, Differentiable ℝ (Θ t) := fun t => (hΘ.contDiff t).differentiable (by simp)
  let A : Slice → ℝ → Slice →L[ℝ] Slice := fun q t =>
    proj.comp ((fderiv ℝ (Θ t) (lift q)).comp lift)
  have hliftA : ∀ q t v, lift (A q t v) = fderiv ℝ (Θ t) (lift q) (lift v) := fun q t v => by
    refine lift_proj ?_
    have e : height ∘ Θ t = height := funext (hh t)
    have h1 : fderiv ℝ (height ∘ Θ t) (lift q) =
        height.comp (fderiv ℝ (Θ t) (lift q)) := by
      rw [fderiv_comp _ height.differentiableAt (hd t _), height.fderiv]
    rw [e, height.fderiv] at h1
    exact (DFunLike.congr_fun h1 (lift v)).symm.trans (height_lift v)
  have hinj : ∀ q t, Injective (A q t) := fun q t a b hab =>
    lift_injective ((hΘ.bijective_fderiv t (lift q)).1 (by rw [← hliftA, ← hliftA, hab]))
  have hsurj : ∀ q t, Surjective (A q t) := fun q t =>
    (LinearMap.injective_iff_surjective (f := (A q t).toLinearMap)).1 (hinj q t)
  have hA0 : ∀ q v, A q 0 v = v := fun q v => by
    have e : Θ 0 = id := funext hΘ.2.1
    simp only [A, e, fderiv_id, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      proj_lift]
  have hAc : ∀ q v, Continuous fun t => A q t v := fun q v => by
    have h : ContDiff ℝ 0 fun t => fderiv ℝ (Θ t) (lift q) :=
      ContDiff.fderiv (f := Θ) (g := fun _ : ℝ => lift q) (n := 0) (m := 1)
        (hΘ.1.of_le (by simp)) contDiff_const (by norm_num)
    exact proj.continuous.comp (h.continuous.clm_apply continuous_const)
  have hkey : ∀ q ∈ levelPiece G H 0, ∀ v, fderiv ℝ (fun r => G (0, r)) q v =
      fderiv ℝ (fun r => G (s, r)) (proj (Θ s (lift q))) (A q s v) := by
    intro q hq v
    have e : (fun r => G (0, r)) =ᶠ[𝓝 q] fun r => G (s, proj (Θ s (lift r))) := by
      filter_upwards [lift.continuous.continuousAt.eventually (hgerm q hq)] with r hr
      rw [hr, proj_lift]
    have hin : DifferentiableAt ℝ (fun r => proj (Θ s (lift r))) q :=
      proj.differentiableAt.comp q ((hd s _).comp q lift.differentiableAt)
    have hout : Differentiable ℝ fun r : Slice => G (s, r) :=
      hG.comp ((differentiable_const s).prodMk differentiable_id)
    rw [e.fderiv_eq, show (fun r => G (s, proj (Θ s (lift r)))) =
      (fun r => G (s, r)) ∘ fun r => proj (Θ s (lift r)) from rfl,
      fderiv_comp q (hout _) hin]
    refine congrArg (fderiv ℝ (fun r => G (s, r)) _) ?_
    have h3 : fderiv ℝ (fun r => proj (Θ s (lift r))) q = A q s := by
      rw [show (fun r => proj (Θ s (lift r))) = proj ∘ (Θ s ∘ lift) from rfl,
        fderiv_comp q proj.differentiableAt ((hd s _).comp q lift.differentiableAt),
        fderiv_comp q (hd s _) lift.differentiableAt, proj.fderiv, lift.fderiv]
    rw [h3]
    rfl
  have htm : ∀ q v, tangentMap 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Θ s) (liftVec q v) =
      ⟨Θ s (lift q), lift (A q s v)⟩ := fun q v => by
    rw [hliftA]
    simp only [tangentMap, liftVec, mfderiv_eq_fderiv]
    rfl
  have hpt : ∀ q ∈ levelPiece G H 0,
      proj (Θ s (lift q)) ∈ levelPiece G H s ∧ lift (proj (Θ s (lift q))) = Θ s (lift q) := by
    intro q hq
    obtain ⟨q', hq', e⟩ := himg.subset (mem_image_of_mem _ (mem_image_of_mem _ hq))
    rw [← e, proj_lift]
    exact ⟨hq', rfl⟩
  ext x
  constructor
  · rintro ⟨_, ⟨q, u, v, hq, -, hu, hv, hpos, rfl⟩, rfl⟩
    obtain ⟨hq', e⟩ := hpt q hq
    refine ⟨proj (Θ s (lift q)), A q s u, A q s v, hq', hq'.1, (hkey q hq u).symm.trans hu,
      (hkey q hq v).symm.trans hv, fun n hn => ?_, ?_⟩
    · obtain ⟨n₀, rfl⟩ := hsurj q s n
      rw [sliceDet_pos_iff_of_continuous (hAc q) (hinj q) (hA0 q)]
      exact hpos n₀ (by rwa [hkey q hq])
    · rw [Prod.map_apply, htm, htm, liftVec, liftVec, e]
  · rintro ⟨q', u', v', hq', -, hu, hv, hpos, rfl⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := himg.symm.subset (mem_image_of_mem lift hq')
    have e' : proj (Θ s (lift q)) = q' := by rw [e, proj_lift]
    obtain ⟨u, rfl⟩ := hsurj q s u'
    obtain ⟨v, rfl⟩ := hsurj q s v'
    refine ⟨(liftVec q u, liftVec q v), ⟨q, u, v, hq, hq.1, ?_, ?_, fun n hn => ?_, rfl⟩, ?_⟩
    · rwa [hkey q hq, e']
    · rwa [hkey q hq, e']
    · rw [← sliceDet_pos_iff_of_continuous (hAc q) (hinj q) (hA0 q) s]
      exact hpos _ (by rw [← e', ← hkey q hq]; exact hn)
    · rw [Prod.map_apply, htm, htm, liftVec, liftVec, ← e]

/-- **A regular family of level surfaces is carried along.**  The zeros with `0 ≤ H` of the
stages are regular, lie in one compact set, and each of them lies in `O` or is stationary. -/
theorem exists_levelFamily (hG : ContDiff ℝ ∞ G) (hH : Continuous H) (hO : IsOpen O)
    (hOH : ∀ q, lift q ∈ O → 0 ≤ H q) {K : Set Slice} (hK : IsCompact K)
    (hGK : ∀ s ∈ Icc (0 : ℝ) 1, levelPiece G H s ⊆ K)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ levelPiece G H s, fderiv ℝ (fun r => G (s, r)) q ≠ 0)
    (hmove : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ levelPiece G H s,
      lift q ∈ O ∨ ∀ᶠ x in 𝓝 (s, q), fderiv ℝ G x (1, 0) = 0) :
    ∃ Θ : ℝ → ℂ × ℂ → ℂ × ℂ, Manifold.IsSupportedFamily O Θ ∧
      (∀ t p, height (Θ t p) = height p) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Θ s '' (lift '' levelPiece G H 0) = lift '' levelPiece G H s ∧
        Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Θ s))
          (tangentMap 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Θ s)) ''
          levelFrames (fun r => G (0, r)) (levelPiece G H 0) =
        levelFrames (fun r => G (s, r)) (levelPiece G H s) ∧
        tangentMap 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Θ s) '' (fieldVec '' levelPiece G H 0) =
          fieldVec '' levelPiece G H s := by
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  set d := fderiv ℝ G
  have hd1 : ∀ v, ContDiff ℝ ∞ fun x => d x v := fun v =>
    (hG.fderiv_right (by simp)).clm_apply contDiff_const
  -- the gradient of the stages and the derivative along it
  let grad : ℝ × Slice → Slice := fun x => gradient (fun r => G (x.1, r)) x.2
  have hgrad : ContDiff ℝ ∞ grad := by
    simp only [grad, gradient, fderiv_stage hGd]
    exact (Complex.equivRealProdCLM.symm.contDiff.comp ((hd1 _).prodMk (hd1 _))).prodMk (hd1 _)
  let den : ℝ × Slice → ℝ := fun x => d x (0, grad x)
  have hden : ContDiff ℝ ∞ den :=
    (hG.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk hgrad)
  set W₀ : Set (ℝ × Slice) := interior {x | d x (1, 0) = 0}
  set Z : Set (ℝ × Slice) := ((Icc (0 : ℝ) 1 ×ˢ K) ∩ {x | G x = 0 ∧ 0 ≤ H x.2}) \ W₀
  have hZ : IsCompact Z := ((isCompact_Icc.prod hK).inter_right
    ((isClosed_eq hG.continuous continuous_const).inter
      (isClosed_le continuous_const (hH.comp continuous_snd)))).diff isOpen_interior
  let W₁ : Set (ℝ × Slice) := {x | lift x.2 ∈ O ∧ den x ≠ 0}
  have hW₁ : IsOpen W₁ := (hO.preimage (lift.continuous.comp continuous_snd)).inter
    (isOpen_ne_fun hden.continuous continuous_const)
  have hZW : Z ⊆ W₁ := by
    rintro ⟨s, q⟩ ⟨⟨⟨hs, -⟩, hq⟩, hq0⟩
    refine ⟨(hmove s hs q hq).resolve_right fun h => hq0 (mem_interior_iff_mem_nhds.2 h), ?_⟩
    simp only [den, grad, d, ← fderiv_stage hGd]
    exact (fderiv_gradient_pos (hreg s hs q hq)).ne'
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCW, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hZ hW₁ hZW
  let c : ℝ × Slice → ℝ := fun x => -(χ x * d x (1, 0) / den x)
  let w : ℝ × Slice → Slice := fun x => c x • grad x
  have hw : ContDiff ℝ ∞ w := by
    have h : ContDiff ℝ ∞ fun x => χ x * d x (1, 0) / den x := ?_
    · exact h.neg.smul hgrad
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : den x = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => (hCW h).2 hx] with y hy
      simp [hχ0 y hy]
    · exact ((hχ.mul (hd1 _)).contDiffAt).div hden.contDiffAt hx
  have hwc : HasCompactSupport w :=
    HasCompactSupport.intro hC fun x hx => by simp [w, c, hχ0 x hx]
  obtain ⟨θ, θi, hθ, hθi, hl, hr, h0, hvel, -, hfix, hsign⟩ :=
    HandleCalculus.Gamma4.exists_isotopy_keeping_sign hw hwc
  have hCO : lift '' (Prod.snd '' C) ⊆ O := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hCW hx).1
  have hfixC : ∀ t, ∀ q ∉ Prod.snd '' C, θ t q = q := fun t q hq =>
    hfix q (fun u => by simp [w, c, hχ0 (u, q) fun h => hq ⟨_, h, rfl⟩]) t
  obtain ⟨Θ, hΘ, hh, hΘl, hΘp, hΘn⟩ :=
    exists_suspension hO hθ hθi hl hr h0 (hC.image continuous_snd) hCO hfixC
  have hwd : ∀ x, fderiv ℝ G x (1, w x) = d x (1, 0) + c x * den x := fun x => by
    have e : ((1 : ℝ), w x) = (1, 0) + c x • ((0 : ℝ), grad x) := by simp [w]
    simp only [e, map_add, map_smul, smul_eq_mul, den, d]
  set A : Set Slice := {q | 0 ≤ H q}
  have hA : ∀ t, ∀ q, θ t q ∈ A ↔ q ∈ A := fun t q => by
    by_cases hq : q ∈ Prod.snd '' C
    · have hq' : θ t q ∈ Prod.snd '' C := by
        by_contra hne
        rw [← hl t q, show θi t (θ t q) = θ t q by
          conv_lhs => rw [← hfixC t (θ t q) hne]
          exact hl t _] at hq
        exact hne hq
      exact iff_of_true (hOH _ (hCO (mem_image_of_mem _ hq')))
        (hOH _ (hCO (mem_image_of_mem _ hq)))
    · rw [hfixC t q hq]
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ A, G (s, q) = 0 →
      ∀ᶠ x in 𝓝 (s, q), fderiv ℝ G x (1, w x) = 0 := by
    intro s hs q hq hz
    by_cases hq0 : (s, q) ∈ W₀
    · filter_upwards [mem_interior_iff_mem_nhds.1 hq0] with x hx
      simp [hwd, c, show d x (1, 0) = 0 from hx]
    · have hxZ : (s, q) ∈ Z := ⟨⟨⟨hs, hGK s hs ⟨hz, hq⟩⟩, hz, hq⟩, hq0⟩
      filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hxZ), hW₁.mem_nhds (hZW hxZ)] with x h1 h2
      rw [hwd]
      simp only [c, h1, one_mul, neg_mul, div_mul_cancel₀ _ h2.2, add_neg_cancel]
  have hzeros : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ A, (G (0, q) = 0 ↔ G (s, θ s q) = 0) :=
    fun s hs q hq => by
      simpa [h0] using (hsign G hGd A (fun t q hq => (hA t q).2 hq) 0 1 hzero 0
        (left_mem_Icc.2 zero_le_one) s hs q hq).1
  have hgerm : ∀ q ∈ levelPiece G H 0, ∀ᶠ q' in 𝓝 q,
      ∀ s ∈ Icc (0 : ℝ) 1, G (s, θ s q') = G (0, q') := by
    intro q hq
    have hev : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ x : Slice × ℝ in 𝓝 (q, s),
        fderiv ℝ G (x.2, θ x.2 x.1) (1, w (x.2, θ x.2 x.1)) = 0 := fun s hs => by
      have hcur : Continuous fun x : Slice × ℝ => (x.2, θ x.2 x.1) :=
        continuous_snd.prodMk (hθ.continuous.comp (continuous_snd.prodMk continuous_fst))
      exact (hcur.continuousAt (x := (q, s))).eventually
        (hzero s hs _ ((hA s _).2 hq.2) ((hzeros s hs _ hq.2).1 hq.1))
    filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun q' t => fderiv ℝ G (t, θ t q') (1, w (t, θ t q')) = 0) hev] with q' hq' s hs
    have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => G (t, θ t q')) 0 (Icc 0 1) t :=
      fun t ht => by
        have := (hGd (t, θ t q')).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hvel t q'))
        rw [show fderiv ℝ G (t, θ t q') (1, w (t, θ t q')) = 0 from hq' t ht] at this
        exact this.hasDerivWithinAt
    have := constant_of_derivWithin_zero (f := fun t => G (t, θ t q')) (a := 0) (b := 1)
      (fun t ht => (hder t ht).differentiableWithinAt)
      (fun t ht => (hder t (Ico_subset_Icc_self ht)).derivWithin
        ((uniqueDiffOn_Icc zero_lt_one) t (Ico_subset_Icc_self ht))) s hs
    simpa [h0] using this
  have himg : ∀ s ∈ Icc (0 : ℝ) 1, θ s '' levelPiece G H 0 = levelPiece G H s := by
    intro s hs
    ext q
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(hzeros s hs _ hq.2).1 hq.1, (hA s _).2 hq.2⟩
    · intro hq
      have e : θ s (θi s q) = q := hr s _
      have hqA : θi s q ∈ A := (hA s _).1 (e.symm ▸ hq.2)
      exact ⟨_, ⟨(hzeros s hs _ hqA).2 (e.symm ▸ hq.1), hqA⟩, e⟩
  have himg' : ∀ s ∈ Icc (0 : ℝ) 1,
      Θ s '' (lift '' levelPiece G H 0) = lift '' levelPiece G H s := fun s hs => by
    rw [← himg s hs, image_image, image_image]
    exact image_congr fun q _ => hΘl s q
  refine ⟨Θ, hΘ, hh, fun s hs => ⟨himg' s hs, tangentMap_image_levelFrames hΘ hh hGd
    (fun q hq => ?_) (himg' s hs), ?_⟩⟩
  · have hq' : ∀ᶠ q' in 𝓝 (proj (lift q)), G (s, θ s q') = G (0, q') := by
      rw [proj_lift]
      exact (hgerm q hq).mono fun q' h => h s hs
    have h1 : ∀ᶠ p in 𝓝 (lift q), G (s, θ s (proj p)) = G (0, proj p) :=
      proj.continuous.continuousAt.eventually hq'
    filter_upwards [h1, hΘp s q] with p hp hp'
    rw [hp', hp]
  · rw [← himg s hs, image_image, image_image]
    refine image_congr fun q _ => ?_
    simp only [tangentMap, fieldVec, mfderiv_eq_fderiv]
    exact Bundle.TotalSpace.ext (hΘl s q) (heq_of_eq (hΘn s q))

end Lasagna.LevelSheet

end
