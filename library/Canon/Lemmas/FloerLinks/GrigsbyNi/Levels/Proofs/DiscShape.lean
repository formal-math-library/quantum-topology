/-
Disc levels are discs.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.DiscLevels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRecognition
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# Disc levels are discs

A compact connected regular part of a level in the closed unit cylinder, horizontal at the side,
is an orientable surface whose boundary is its part on the side, so with Euler characteristic one it
is a closed disc.

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsDiscLevels.exists_disc_map`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff RealInnerProductSpace

namespace FloerLinks

namespace GrigsbyNi

open Canon Canon.Sutured

/-- The height beyond `T` on either side, with a slope that is nowhere zero there. -/
theorem exists_cylinder_cap (T : ℝ) (hT : 0 ≤ T) : ∃ ν : ℝ → ℝ, ContDiff ℝ ∞ ν ∧ (∀ t, 0 ≤ ν t) ∧
    (∀ t, |t| ≤ T → ν t = 0) ∧ (∀ t, ν t ≤ 1 → |t| ≤ T + 1) ∧ ∀ t, ν t = 1 → deriv ν t ≠ 0 := by
  set f : ℝ → ℝ := fun x => x * smoothTransition x
  have hf : ContDiff ℝ ∞ f := contDiff_id.mul smoothTransition.contDiff
  have hf0 : ∀ x ≤ 0, f x = 0 := fun x hx => by simp [f, smoothTransition.zero_of_nonpos hx]
  have hfn : ∀ x, 0 ≤ f x := fun x => by
    rcases le_or_gt x 0 with h | h
    · rw [hf0 x h]
    · exact mul_nonneg h.le (smoothTransition.nonneg x)
  have hf1 : ∀ x, f x ≤ 1 → x ≤ 1 := fun x hx => by
    by_contra h
    rw [not_le] at h
    simp only [f, smoothTransition.one_of_one_le h.le, mul_one] at hx
    linarith
  have hfd : ∀ x, 0 < x → 0 < deriv f x := fun x hx => by
    have hd := (hasDerivAt_id x).mul
      ((smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp) (x := x)).hasDerivAt
    have hd' : HasDerivAt f _ x := hd
    rw [hd'.deriv]
    refine add_pos_of_pos_of_nonneg (by simpa using smoothTransition.pos_of_pos hx)
      (mul_nonneg hx.le ?_)
    exact smoothTransition.monotone.deriv_nonneg
  refine ⟨fun t => f (t - T) + f (-t - T), (hf.comp (contDiff_id.sub contDiff_const)).add
    (hf.comp (contDiff_id.neg.sub contDiff_const)), fun t => add_nonneg (hfn _) (hfn _),
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have := abs_le.1 ht
    simp [hf0 (t - T) (by linarith), hf0 (-t - T) (by linarith)]
  · have h1 := hf1 (t - T) (by linarith [hfn (-t - T)])
    have h2 := hf1 (-t - T) (by linarith [hfn (t - T)])
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hd : HasDerivAt (fun t => f (t - T) + f (-t - T))
        (deriv f (t - T) * 1 + deriv f (-t - T) * (-1)) t :=
      (((hf.differentiable (by simp)) _).hasDerivAt.comp t ((hasDerivAt_id t).sub_const T)).add
        (((hf.differentiable (by simp)) _).hasDerivAt.comp t ((hasDerivAt_id t).neg.sub_const T))
    rw [hd.deriv]
    have hcst : ∀ x < 0, deriv f x = 0 := fun x hx => by
      have : f =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact hf0 y (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
    rcases le_or_gt (t - T) 0 with h | h
    · rcases le_or_gt (-t - T) 0 with h' | h'
      · replace ht : f (t - T) + f (-t - T) = 1 := ht
        rw [hf0 _ h, hf0 _ h'] at ht
        norm_num at ht
      · rw [hcst _ (by linarith)]
        linarith [hfd _ h']
    · rw [hcst (-t - T) (by linarith)]
      linarith [hfd _ h]

namespace LiftedExterior

namespace IsDiscLevels

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  {X : LiftedExterior N n} {k : ℕ} {G : ℂ × ℝ → ℝ} {A : ℤ → Set (ℂ × ℝ)}
  (hA : X.IsDiscLevels k G A) (hk : 0 < k)
include hA hk

/-- **A disc level is a disc** whose rim is its part on the side. -/
theorem exists_disc_map (m : ℤ) : ∃ f : ℂ → ℂ × ℝ, ContinuousOn f (closedBall 0 1) ∧
    InjOn f (closedBall 0 1) ∧ f '' closedBall 0 1 = A m ∧
      f '' sphere 0 1 = A m ∩ {p | ‖p.1‖ = 1} := by
  obtain ⟨r, hr, c, -, hlin, hring⟩ := hA.ring
  obtain ⟨W, hW, hAW⟩ := hA.exists_isOpen m
  obtain ⟨T, hT⟩ := (hA.isCompact m).exists_bound_of_continuousOn continuous_snd.continuousOn
  set T' := |T| + 1
  obtain ⟨ν, hνs, hν0, hνz, hνb, hνd⟩ := exists_cylinder_cap T' (by positivity)
  set η : ℂ × ℝ → ℝ := fun p => 1 - ‖p.1‖ ^ 2 - ν p.2
  have hηs : ContDiff ℝ ∞ η :=
    (contDiff_const.sub (contDiff_fst.norm_sq ℝ)).sub (hνs.comp contDiff_snd)
  have hηd : ∀ p, DifferentiableAt ℝ η p := fun p => hηs.differentiable (by simp) p
  -- derivatives of the side along the radius and the height
  have hrad : ∀ p : ℂ × ℝ, fderiv ℝ η p (p.1, 0) = -2 * ‖p.1‖ ^ 2 := fun p => by
    have h1 : HasDerivAt (fun s : ℝ => η (p.1 + s • p.1, p.2)) (fderiv ℝ η p (p.1, 0)) 0 := by
      have hl : HasDerivAt (fun s : ℝ => ((p.1 + s • p.1, p.2) : ℂ × ℝ)) (p.1, 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const p.1).const_add p.1).congr_deriv (one_smul _ _)
          |>.prodMk (hasDerivAt_const _ _)
      exact (show HasFDerivAt η (fderiv ℝ η p) (p.1 + (0 : ℝ) • p.1, p.2) by
        simpa using (hηd p).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl
    have h2 : HasDerivAt (fun s : ℝ => η (p.1 + s • p.1, p.2)) (-2 * ‖p.1‖ ^ 2) 0 := by
      have he : (fun s : ℝ => η (p.1 + s • p.1, p.2)) =
          fun s : ℝ => 1 - (1 + s) ^ 2 * ‖p.1‖ ^ 2 - ν p.2 := funext fun s => by
        show 1 - ‖p.1 + s • p.1‖ ^ 2 - ν p.2 = _
        rw [show p.1 + s • p.1 = (1 + s) • p.1 by rw [add_smul, one_smul], norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs]
      rw [he]
      refine ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (‖p.1‖ ^ 2)
        |>.const_sub 1 |>.sub_const (ν p.2)).congr_deriv ?_
      simp
    exact h1.unique h2
  have hvert : ∀ p : ℂ × ℝ, fderiv ℝ η p (0, 1) = -deriv ν p.2 := fun p => by
    have hl : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℂ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    have h1 : HasDerivAt (fun s : ℝ => η (p.1, s)) (fderiv ℝ η p (0, 1)) p.2 :=
      (show HasFDerivAt η (fderiv ℝ η p) (p.1, p.2) from (hηd p).hasFDerivAt).comp_hasDerivAt p.2 hl
    exact h1.unique (((hνs.differentiable (by simp)) p.2).hasDerivAt.const_sub (1 - ‖p.1‖ ^ 2))
  -- the part as a level part in space
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  set h : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => η (e x)
  set F : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => G (e x) - m
  set O : Set (EuclideanSpace ℝ (Fin 3)) := e ⁻¹' (W ∩ {p | |p.2| < T'})
  set L : Set (EuclideanSpace ℝ (Fin 3)) := e ⁻¹' A m
  have hO : IsOpen O :=
    (hW.inter (isOpen_lt continuous_snd.abs continuous_const)).preimage e.continuous
  have hAT : ∀ p ∈ A m, |p.2| < T' := fun p hp =>
    ((Real.norm_eq_abs p.2).symm.trans_le ((hT p hp).trans (le_abs_self T))).trans_lt
      (lt_add_one _)
  have hηA : ∀ p : ℂ × ℝ, |p.2| < T' → η p = 1 - ‖p.1‖ ^ 2 := fun p hp => by
    show 1 - ‖p.1‖ ^ 2 - ν p.2 = _
    rw [hνz _ hp.le, sub_zero]
  have hLeq : L = {x | x ∈ O ∧ 0 ≤ h x ∧ F x = 0} := by
    ext x
    constructor
    · intro hx
      have hs := hA.subset m hx
      refine ⟨⟨(hAW.subset hx).2, hAT _ hx⟩, ?_, sub_eq_zero.2 hs.2⟩
      show 0 ≤ η (e x)
      rw [hηA _ (hAT _ hx)]
      nlinarith [hs.1, norm_nonneg (e x).1]
    · rintro ⟨⟨hxW, hxT⟩, hx0, hxF⟩
      change 0 ≤ η (e x) at hx0
      rw [hηA _ hxT] at hx0
      exact hAW.superset ⟨⟨by nlinarith [norm_nonneg (e x).1], sub_eq_zero.1 hxF⟩, hxW⟩
  have hzero : ∀ (g : ℂ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (g ∘ e) x = 0 → fderiv ℝ g (e x) = 0 := fun g x h0 =>
    ContinuousLinearMap.ext fun v => by
      rw [e.comp_right_fderiv] at h0
      simpa using DFunLike.congr_fun h0 (e.symm v)
  have hh : Chartwise.IsCompactSide h := by
    refine ⟨(hηs.comp e.contDiff).contMDiff, fun x hx => ?_, ?_⟩
    · rw [mfderiv_eq_fderiv]
      intro h0
      have h0' : fderiv ℝ η (e x) = 0 := hzero η x h0
      have h1 := hrad (e x)
      rw [h0'] at h1
      have hz : (e x).1 = 0 := by simpa using h1
      have h2 := hvert (e x)
      rw [h0'] at h2
      refine hνd (e x).2 ?_ (by simpa using h2)
      change η (e x) = 0 at hx
      simp only [η, hz, norm_zero] at hx
      linarith
    · have hK : IsCompact (closedBall (0 : ℂ) 1 ×ˢ Icc (-(T' + 1)) (T' + 1)) :=
        (isCompact_closedBall _ _).prod isCompact_Icc
      refine (e.toHomeomorph.isCompact_preimage.2 hK).of_isClosed_subset
        (isClosed_le continuous_const (hηs.continuous.comp e.continuous)) fun x hx => ?_
      change 0 ≤ 1 - ‖(e x).1‖ ^ 2 - ν (e x).2 at hx
      have h1 : ‖(e x).1‖ ≤ 1 := by nlinarith [hν0 (e x).2, norm_nonneg (e x).1]
      have h2 : ν (e x).2 ≤ 1 := by nlinarith [norm_nonneg (e x).1]
      exact ⟨mem_closedBall_zero_iff.2 h1, abs_le.1 (hνb _ h2)⟩
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F :=
    ((hA.contDiff.comp e.contDiff).sub contDiff_const).contMDiff
  have hFd : ∀ x, fderiv ℝ F x = (fderiv ℝ G (e x)).comp (e : _ →L[ℝ] ℂ × ℝ) := fun x => by
    rw [show F = fun y => (G ∘ e) y - m from rfl, fderiv_sub_const, e.comp_right_fderiv]
  have hreg : ∀ x ∈ L, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0 := fun x hx h0 => by
    rw [mfderiv_eq_fderiv] at h0
    refine hA.fderiv_ne_zero m _ hx (hzero G x ?_)
    rw [e.comp_right_fderiv, ← hFd x]
    exact h0
  have htr : ∀ x ∈ L, h x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, h y)) x) := fun x hx h0 => by
    change η (e x) = 0 at h0
    rw [hηA _ (hAT _ hx)] at h0
    have hz : ‖(e x).1‖ = 1 := by nlinarith [norm_nonneg (e x).1]
    have hGt : fderiv ℝ G (e x) (0, 1) = 2 * k := by
      have hl : HasDerivAt (fun s : ℝ => ((e x).1, s)) ((0 : ℂ), (1 : ℝ)) (e x).2 :=
        (hasDerivAt_const (e x).2 (e x).1).prodMk (hasDerivAt_id' (e x).2)
      have h1 : HasDerivAt (fun s : ℝ => G ((e x).1, s)) (fderiv ℝ G (e x) (0, 1)) (e x).2 :=
        (show HasFDerivAt G (fderiv ℝ G (e x)) ((e x).1, (e x).2) from
          ((hA.contDiff.differentiable (by simp)) (e x)).hasFDerivAt).comp_hasDerivAt (e x).2 hl
      rw [funext fun s => hlin (e x).1 s (hz.symm ▸ hr.le)] at h1
      exact h1.unique (((hasDerivAt_id (e x).2).const_mul (2 * (k : ℝ))).add_const c
        |>.congr_deriv (mul_one _))
    have hHt : fderiv ℝ η (e x) (0, 1) = 0 := by
      rw [hvert]
      have : ν =ᶠ[𝓝 (e x).2] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (hAT _ hx)] with t ht
        exact hνz t (le_of_lt ht)
      rw [this.deriv_eq, deriv_const, neg_zero]
    have hHr := hrad (e x)
    rw [hz] at hHr
    have hk' : (0 : ℝ) < 2 * k := by positivity
    have hd2 : fderiv ℝ (fun y => (F y, h y)) x = (fderiv ℝ F x).prod (fderiv ℝ (η ∘ e) x) :=
      DifferentiableAt.fderiv_prodMk
        (((hA.contDiff.differentiable (by simp) _).comp x e.differentiableAt).sub_const (m : ℝ))
        ((hηd _).comp x e.differentiableAt)
    suffices hs : Surjective (fderiv ℝ (fun y => (F y, h y)) x) by
      rw [mfderiv_eq_fderiv]
      exact hs
    rw [hd2]
    rintro ⟨u, v⟩
    refine ⟨e.symm (((u + v / 2 * fderiv ℝ G (e x) ((e x).1, 0)) / (2 * k)) • (0, 1) +
      (-v / 2) • ((e x).1, 0)), ?_⟩
    show ((fderiv ℝ F x) _, fderiv ℝ (η ∘ e) x _) = (u, v)
    rw [hFd, e.comp_right_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, map_add, map_smul, hGt, hHt, hHr, smul_eq_mul]
    refine Prod.ext ?_ ?_
    · field_simp; ring
    · ring
  have hLc : IsCompact L := e.toHomeomorph.isCompact_preimage.2 (hA.isCompact m)
  obtain ⟨-, hB⟩ := isTopologicalManifoldWithBoundary_levelPart hh hF hO hLeq hLc hreg htr
  let Φ : A m ≃ₜ L := (e.toHomeomorph.subtype (p := (· ∈ L)) (q := (· ∈ A m)) fun x => Iff.rfl).symm
  -- a point of the rim
  set p₀ : ℂ × ℝ := (1, (m - c) / (2 * k))
  have hp₀ : p₀ ∈ A m := hring m p₀ (by simp [p₀, hr.le]) (by simp [p₀]) (by
    rw [hlin 1 _ (by simp [hr.le])]; field_simp; ring)
  have hor := isOrientableManifold_levelPart isOrientableManifold_euclideanSpace hh hF hO hLeq
    hLc hreg htr ⟨_, (Φ ⟨p₀, hp₀⟩).2⟩
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  have : ConnectedSpace (A m) := Subtype.connectedSpace (hA.isConnected m)
  have : ConnectedSpace L := Φ.surjective.connectedSpace Φ.continuous
  obtain ⟨g, b, hgb, -, -⟩ := hor.exists_isSurfaceOfType (Φ ⟨p₀, hp₀⟩)
  obtain ⟨σ⟩ := hgb.boundaryComponents
  have hp₀b : Φ ⟨p₀, hp₀⟩ ∈ manifoldBoundary 2 L := hB.superset (show η (e (e.symm p₀)) = 0 by
    rw [e.apply_symm_apply, hηA _ (hAT _ hp₀)]; simp [p₀])
  have hb : 0 < b := Fin.pos (σ (ConnectedComponents.mk ⟨_, hp₀b⟩))
  have hχ := (hgb.hasEulerChar hb).unique ((hA.hasEulerChar m).of_homeomorph Φ)
  simp only [surfaceEulerChar] at hχ
  obtain ⟨rfl, rfl⟩ : g = 0 ∧ b = 1 := by omega
  obtain ⟨d⟩ := hgb.nonempty_homeomorph_disc
  obtain ⟨f, hf, hfi, hfe, hfb⟩ := exists_map_of_homeomorph_disc d
  refine ⟨fun v => e (f v), e.continuous.comp_continuousOn hf,
    fun u hu v hv he => hfi hu hv (e.injective he), ?_, ?_⟩
  · rw [← image_image e f, hfe]
    exact e.surjective.image_preimage _
  · rw [← image_image e f, hfb, hB]
    ext p
    constructor
    · rintro ⟨_, ⟨⟨x, hx⟩, h0, rfl⟩, rfl⟩
      change η (e x) = 0 at h0
      rw [hηA _ (hAT _ hx)] at h0
      exact ⟨hx, show ‖(e x).1‖ = 1 by nlinarith [norm_nonneg (e x).1]⟩
    · rintro ⟨hp, hn⟩
      refine ⟨_, ⟨Φ ⟨p, hp⟩, show η (e (e.symm p)) = 0 from ?_, rfl⟩, e.apply_symm_apply p⟩
      rw [e.apply_symm_apply, hηA _ (hAT _ hp)]
      simp only [mem_ofPred_eq] at hn
      rw [hn]; norm_num

end IsDiscLevels

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
