/-
A link divided in two, and tubes of a link with one of them prescribed.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Radial
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents
import Canon.Other.Proofs.Lemmas.Knot.Satellite.LoopPattern
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes

/-!
# Splitting links and prescribing a tube

A framed link is the join of the components in a set and the others.  When coordinates about one
component give its framing up to deformation and keep the other components away, its tube is read
in these coordinates and the other components get tubes beside it.

## Main definitions

* `HandleCalculus.frameTube`: coordinates read through the squeeze as a tube.

## Main results

* `HandleCalculus.exists_join_of_set`: the division.
* `HandleCalculus.exists_hasTubeFramings_frame`: the tubes.
-/

noncomputable section

open Set Metric Function Filter Topology Module
open scoped ContDiff
open Canon (SpatialFramedLink)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A framed link is the join of the components in a set and the others. -/
theorem exists_join_of_set (W : SpatialFramedLink) (s : Set (Fin W.numComponents)) :
    ∃ (F L : SpatialFramedLink) (h : F.IsApart L)
      (p : Fin (F.join L h).numComponents ≃ Fin W.numComponents),
      (∀ x, (F.join L h).curve x = W.curve (p x) ∧ (F.join L h).framing x = W.framing (p x)) ∧
        ∀ x, p x ∈ s ↔ x.val < F.numComponents := by
  classical
  let e₁ := (Fintype.equivFin {x // x ∈ s}).symm
  let e₂ := (Fintype.equivFin {x // x ∉ s}).symm
  let F := W.selectComponents (e₁.toEmbedding.trans (.subtype _))
  let L := W.selectComponents (e₂.toEmbedding.trans (.subtype _))
  have h : F.IsApart L := fun i j t t' e => (e₂ j).2 (by
    have he : (e₁ i : Fin W.numComponents) = e₂ j := (W.eq_imp _ _ _ _ e).1
    rw [← he]
    exact (e₁ i).2)
  let p : Fin (F.join L h).numComponents ≃ Fin W.numComponents :=
    finSumFinEquiv.symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl fun x => x ∈ s))
  have hl : ∀ i, p (Fin.castAdd L.numComponents i) = (e₁ i).1 := fun i =>
    congrArg ((e₁.sumCongr e₂).trans (Equiv.sumCompl fun x => x ∈ s))
      (finSumFinEquiv_symm_apply_castAdd i)
  have hr : ∀ i, p (Fin.natAdd F.numComponents i) = (e₂ i).1 := fun i =>
    congrArg ((e₁.sumCongr e₂).trans (Equiv.sumCompl fun x => x ∈ s))
      (finSumFinEquiv_symm_apply_natAdd i)
  refine ⟨F, L, h, p, fun x => ?_, fun x => ?_⟩
  · induction x using Fin.addCases with
    | left i => exact ⟨by rw [SpatialFramedLink.join_curve_left, hl]; rfl,
        by rw [SpatialFramedLink.join_framing_left, hl]; rfl⟩
    | right i => exact ⟨by rw [SpatialFramedLink.join_curve_right, hr]; rfl,
        by rw [SpatialFramedLink.join_framing_right, hr]; rfl⟩
  · induction x using Fin.addCases with
    | left i =>
      rw [hl]
      exact iff_of_true (e₁ i).2 i.2
    | right i =>
      rw [hr]
      exact iff_of_false (e₂ i).2 (Nat.not_lt.2 (Nat.le_add_right _ _))

/-- The coordinates read through the squeeze, at nine tenths of the radius. -/
def frameTube (G : ℝ → ℂ → E3) (q : ℝ × ℂ) : E3 :=
  G q.1 ((9 / 10 : ℝ) • Cerf.squeeze q.2)

variable {G : ℝ → ℂ → E3}

/-- The squeezed point stays well inside the coordinates. -/
theorem norm_nine_tenths_squeeze_lt (z : ℂ) : ‖(9 / 10 : ℝ) • Cerf.squeeze z‖ < 9 / 5 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
  linarith [Cerf.norm_squeeze_lt z]

/-- The prescribed tube is smooth, of period one and immersed, and injective up to the period. -/
theorem frameTube_spec (hG : Canon.IsFrameMap G)
    (hemb : Canon.IsEmbeddedNear G {p | ‖p.2‖ < 3}) :
    ContDiff ℝ ∞ (frameTube G) ∧ (∀ t z, frameTube G (t + 1, z) = frameTube G (t, z)) ∧
      (∀ q, Bijective (fderiv ℝ (frameTube G) q)) ∧
      ∀ q q', frameTube G q = frameTube G q' → q.2 = q'.2 ∧ ∃ k : ℤ, q'.1 = q.1 + k := by
  set Λ : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, (9 / 10 : ℝ) • Cerf.squeeze q.2)
  have hsq : ContDiff ℝ ∞ Cerf.squeeze :=
    Cerf.contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contDiff_id)
  have hΛ : ContDiff ℝ ∞ Λ :=
    contDiff_fst.prodMk ((hsq.comp contDiff_snd).const_smul (9 / 10 : ℝ))
  have hmem : ∀ q, Λ q ∈ {p : ℝ × ℂ | ‖p.2‖ < 3} := fun q =>
    (norm_nine_tenths_squeeze_lt q.2).trans (by norm_num)
  refine ⟨hG.contDiff.comp hΛ, fun t z => hG.periodic t _, fun q => ?_, fun q q' e => ?_⟩
  · have hd : HasFDerivAt Λ
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((9 / 10 : ℝ) •
          (fderiv ℝ Cerf.squeeze q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) q :=
      hasFDerivAt_fst.prodMk
        (((hsq.differentiable (by simp) q.2).hasFDerivAt.comp q hasFDerivAt_snd).fun_const_smul
          (9 / 10 : ℝ))
    have hd' : fderiv ℝ (frameTube G) q = (fderiv ℝ (uncurry G) (Λ q)).comp (fderiv ℝ Λ q) :=
      fderiv_comp q (hG.contDiff.differentiable (by simp) _) (hΛ.differentiable (by simp) q)
    have hinj : Injective (fderiv ℝ (frameTube G) q) := by
      rw [hd', hd.fderiv]
      refine (hemb.2 _ (hmem q)).comp fun v w h => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj
        (show ((v.1, (9 / 10 : ℝ) • fderiv ℝ Cerf.squeeze q.2 v.2) : ℝ × ℂ) =
          (w.1, (9 / 10 : ℝ) • fderiv ℝ Cerf.squeeze q.2 w.2) from h)
      exact Prod.ext h1 (Cerf.injective_fderiv_squeezeMix le_rfl zero_le_one (by norm_num) q.2
        (smul_right_injective ℂ (by norm_num : (9 / 10 : ℝ) ≠ 0) h2))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 hinj⟩
  · obtain ⟨k, hk⟩ := hemb.1 _ (hmem q) _ (hmem q') e
    simp only [Λ, Prod.mk_add_mk, add_zero, Prod.mk.injEq] at hk
    exact ⟨(Cerf.injective_squeezeMix le_rfl zero_le_one (by norm_num)
      (smul_right_injective ℂ (by norm_num : (9 / 10 : ℝ) ≠ 0) hk.2)).symm, k, hk.1⟩

/-- At the axis the real unit leaves along a multiple of the frame field. -/
theorem fderiv_frameTube (hG : Canon.IsFrameMap G) (t : ℝ) :
    fderiv ℝ (frameTube G) (t, 0) (0, 1) = (9 / 10 : ℝ) • Canon.frameField G t := by
  set Λ₀ : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((9 / 10 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hev : frameTube G =ᶠ[𝓝 (t, (0 : ℂ))] uncurry G ∘ Λ₀ := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds (0 : ℂ) one_pos)] with q hq
    simp [frameTube, Λ₀, Cerf.squeeze_of_norm_le (mem_closedBall_zero_iff.1 hq)]
  rw [hev.fderiv_eq, fderiv_comp _ (hG.contDiff.differentiable (by simp) _) Λ₀.differentiableAt,
    Λ₀.fderiv, ContinuousLinearMap.comp_apply, Canon.frameField, ← map_smul]
  simp [Λ₀]

/-- Tubes of a link with the one of a component in given coordinates. -/
theorem exists_hasTubeFramings_frame (K : SpatialFramedLink) (a : Fin K.numComponents)
    {G : ℝ → ℂ → E3} (hG : Canon.IsFrameMap G)
    (hemb : Canon.IsEmbeddedNear G {p | ‖p.2‖ < 3}) (haxis : K.curve a = fun t => G t 0)
    (hfr : Canon.AreFramingsHomotopic (K.curve a) (K.framing a) (Canon.frameField G))
    (havoid : ∀ k, k ≠ a → ∀ t x w, ‖w‖ < 2 → K.curve k t ≠ G x w) :
    ∃ τ, K.toLink.HasTubeFramings τ K.framingNumber ∧
      ∀ u z, τ a (u, z) = G u ((9 / 10 : ℝ) • Cerf.squeeze z) := by
  classical
  obtain ⟨hTs, hTp, hTd, hTi⟩ := frameTube_spec hG hemb
  obtain ⟨τ₀, c, hc, hτ₀, hvec⟩ := K.exists_hasTubeFramings_along
  set C : Set E3 := uncurry G '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) (9 / 5))
  have hC : IsClosed C :=
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).image hG.contDiff.continuous).isClosed
  have hTC : ∀ q, frameTube G q ∈ C := fun q =>
    ⟨(Int.fract q.1, (9 / 10 : ℝ) • Cerf.squeeze q.2), ⟨⟨Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩,
      mem_closedBall_zero_iff.2 (norm_nine_tenths_squeeze_lt q.2).le⟩, by
      have hp : Periodic (fun x => G x ((9 / 10 : ℝ) • Cerf.squeeze q.2)) 1 := fun x =>
        hG.periodic x _
      show G (Int.fract q.1) _ = G q.1 _
      rw [show Int.fract q.1 = q.1 - ⌊q.1⌋ * (1 : ℝ) by rw [mul_one]; rfl]
      exact hp.sub_int_mul_eq _⟩
  have hd : ∀ k, ∃ δ > 0, k ≠ a → ∀ t z, ‖z‖ < δ → τ₀ k (t, z) ∉ C := fun k => by
    by_cases hk : k = a
    · exact ⟨1, one_pos, fun h => absurd hk h⟩
    · obtain ⟨δ, hδ, h⟩ := hτ₀.1.exists_thin k hC fun t ⟨q, hq, e⟩ => havoid k hk t q.1 q.2
        (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hq.2) (by norm_num)) e.symm
      exact ⟨δ, hδ, fun _ => h⟩
  choose δ hδ hthin using hd
  set τ₁ : Fin K.numComponents → ℝ × ℂ → E3 := fun k p => τ₀ k (p.1, Canon.squeeze (δ k) p.2)
  have h₁ : K.toLink.IsOpenTubeFamily τ₁ := hτ₀.1.shrink hδ
  have hoff : ∀ k, k ≠ a → ∀ q, τ₁ k q ∉ C := fun k hk q => hthin k hk _ _ (by
    rw [Canon.squeeze_eq (hδ k), norm_smul, Real.norm_of_nonneg (by have := hδ k; positivity),
      mul_assoc]
    refine mul_lt_of_lt_one_right (hδ k) ?_
    rw [← div_eq_inv_mul, div_lt_one (by positivity)]
    exact (Real.lt_sqrt (norm_nonneg _)).2 (by linarith))
  set τ := update τ₁ a (frameTube G)
  have ha : τ a = frameTube G := update_self ..
  have hk : ∀ k, k ≠ a → τ k = τ₁ k := fun k hk => update_of_ne hk ..
  have hτ : K.toLink.IsOpenTubeFamily τ := by
    refine ⟨fun k => ?_, fun k t z => ?_, fun k q => ?_, fun k l q q' e => ?_, fun k t => ?_⟩
    · rcases eq_or_ne k a with rfl | h
      exacts [ha ▸ hTs, hk k h ▸ h₁.smooth k]
    · rcases eq_or_ne k a with rfl | h
      exacts [by rw [ha]; exact hTp t z, by rw [hk k h]; exact h₁.periodic k t z]
    · rcases eq_or_ne k a with rfl | h
      exacts [by rw [ha]; exact hTd q, by rw [hk k h]; exact h₁.deriv_bijective k q]
    · rcases eq_or_ne k a with rfl | h <;> rcases eq_or_ne l k with rfl | h'
      · rw [ha] at e
        exact ⟨rfl, hTi q q' e⟩
      · rw [ha, hk l h'] at e
        exact absurd (e ▸ hTC q) (hoff l h' q')
      · rw [hk l h] at e
        exact h₁.eq_imp l l q q' e
      · rcases eq_or_ne l a with rfl | hl
        · rw [ha, hk k h] at e
          exact absurd (e.symm ▸ hTC q') (hoff k h q)
        · rw [hk k h, hk l hl] at e
          exact h₁.eq_imp k l q q' e
    · rcases eq_or_ne k a with rfl | h
      · rw [ha, haxis]
        simp [frameTube, Cerf.squeeze, Cerf.squeezeMix]
      · rw [hk k h]
        exact h₁.core k t
  refine ⟨τ, Canon.Link.hasTubeFramings_of_hasPushOffLinking hτ fun k => ?_, fun u z => by
    rw [ha]; rfl⟩
  rcases eq_or_ne k a with rfl | h
  · rw [show Canon.Link.tubeVector τ k = fun t => (9 / 10 : ℝ) • Canon.frameField G t from
      funext fun t => by rw [Canon.Link.tubeVector, ha, fderiv_frameTube hG]]
    refine Canon.HasPushOffLinking.smul_pos ?_ (by norm_num)
    obtain ⟨F, hF, hFf, hF0, hF1⟩ := hfr
    have hn := K.hasPushOffLinking_framingNumber k
    rw [← hF0] at hn
    rw [← hF1]
    exact hn.of_family (Γ := fun _ => K.curve k) ((K.smooth k).comp contDiff_snd) hF
      (fun _ => K.periodic k) (fun _ s t e => (K.eq_imp k k s t e).2) (fun _ => K.deriv_ne_zero k)
      hFf
  · have hv : Canon.Link.tubeVector τ k = fun t => (δ k * c) • K.framing k t := funext fun t => by
      rw [Canon.Link.tubeVector, hk k h]
      exact (hτ₀.1.tubeVector_shrink hδ k t).trans (by rw [hvec, smul_smul])
    rw [hv]
    exact (K.hasPushOffLinking_framingNumber k).smul_pos (mul_pos (hδ k) hc)

end HandleCalculus

end
