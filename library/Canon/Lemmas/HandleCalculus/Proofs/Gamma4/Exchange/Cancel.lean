/-
Cancelling a saddle against the cap of its loop.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cancel.Band
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Chain.Capped
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Extremum
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Steady

/-!
# Cancelling a saddle against the cap of its loop

A ball which in the slab is given by the model with the loop at the first saddle capped off, and
nothing inside the loop at the top, moves, with support between the heights of the saddle and
the cap, through balls whose tangencies there have the sign of the side, to one without tangency
there.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.exists_cancellation`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-! ## Two equations of one set -/

/-- Equations of one set vanish together. -/
theorem eq_zero_of_eventually_nonpos_iff {f g : ℂ × ℝ → ℝ} {x : ℂ × ℝ} (hf : ContinuousAt f x)
    (h : ∀ᶠ y in 𝓝 x, f y ≤ 0 ↔ g y ≤ 0) (hg : g x = 0) (hdg : fderiv ℝ g x ≠ 0) : f x = 0 := by
  refine (h.self_of_nhds.2 hg.le).antisymm (not_lt.1 fun hlt => hdg ?_)
  refine IsLocalMax.fderiv_eq_zero ?_
  filter_upwards [h, hf.eventually_lt continuousAt_const hlt] with y h1 h2
  rw [hg]
  exact h1.1 h2.le

/-! ## The cancellation -/

/-- **A saddle cancels against the cap of its loop.** -/
theorem SaddlePair.exists_cancellation (X : SaddlePair) {c : Cut} (hL : X.IsLoop c.chart)
    (hempty : ∀ v ∈ c.chart '' ball 0 1, X.sectionFun (1 / 100) (-(1 / 100)) v ≠ 0)
    {r' : ℝ} (hr' : r' ≤ 0) {P : Set (ℂ × ℝ)} (hP : X.IsCappedBall (3 / 2) r' c P) :
    ∃ (K : Set ℂ) (Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)), X.IsCancellation c P K Φ := by
  obtain ⟨D⟩ := X.exists_cancelFunctions hL hempty
  set σ := c.scale / X.unit
  have hσ0 : 0 < σ := hP.scale_pos
  have hσ : σ ≤ 1 / 20 := hP.scale_le
  have hside := X.side_ne_zero
  obtain ⟨φ, -, hφ⟩ := hP.isBall
  set K : Set ℂ := D.plane '' D.support
  have hK : IsCompact K := D.isCompact_support.image D.plane.continuous
  let L : ℂ × ℝ → ℂ × ℝ := fun p => (D.plane.symm p.1, X.relHeight p)
  have hLc : ContDiff ℝ ∞ L :=
    (D.plane.symm.contDiff.comp contDiff_fst).prodMk X.contDiff_relHeight
  set g := ballFun φ
  have hg : ContDiff ℝ ∞ g := contDiff_ballFun φ
  let H : ℝ → ℂ × ℝ → ℝ := fun u p => X.side * D.bandFun σ u (L p)
  have hH : ∀ u, ContDiff ℝ ∞ (H u) := fun u =>
    contDiff_const.mul ((D.contDiff_bandFun σ u).comp hLc)
  -- the differential of the band functions
  have hd : ∀ (u : ℝ) (p v : ℂ × ℝ), fderiv ℝ (H u) p v =
      X.side * fderiv ℝ (D.bandFun σ u) (L p)
        (fderiv ℝ D.plane.symm p.1 v.1, v.2 / X.unit) := fun u p v => by
    have hr : HasFDerivAt X.relHeight
        ((X.unit)⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℝ) p := by
      have e : X.relHeight = fun q : ℂ × ℝ => X.unit⁻¹ * (q.2 - X.level) := funext fun q => by
        rw [SaddlePair.relHeight, div_eq_inv_mul]
      rw [e]
      exact (hasFDerivAt_snd.sub_const _).const_mul _
    have h1 : HasFDerivAt L (((fderiv ℝ D.plane.symm p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
        ((X.unit)⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℝ)) p :=
      ((D.plane.symm.contDiff.differentiable (by simp) _).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
        hr
    have h2 : HasFDerivAt (H u) _ p :=
      (((D.contDiff_bandFun σ u).differentiable (by simp) (L p)).hasFDerivAt.comp p h1).const_mul
        X.side
    rw [h2.fderiv]
    simp [div_eq_inv_mul]
  have hzero : ∀ u p, H u p = 0 → D.bandFun σ u (L p) = 0 := fun u p h =>
    (mul_eq_zero.1 h).resolve_left hside
  have hslice : ∀ (u : ℝ) p, (∀ a : ℂ, fderiv ℝ (H u) p (a, 0) = 0) →
      ∀ v : ℂ, fderiv ℝ (D.bandFun σ u) (L p) (v, 0) = 0 := fun u p hh v => by
    have h0 := hh (fderiv ℝ D.plane (D.plane.symm p.1) v)
    rw [hd, zero_div] at h0
    have hid : fderiv ℝ D.plane.symm p.1 (fderiv ℝ D.plane (D.plane.symm p.1) v) = v := by
      have h3 := fderiv_comp (D.plane.symm p.1) (g := D.plane.symm) (f := D.plane)
        (D.plane.symm.contDiff.differentiable (by simp) _)
        (D.plane.contDiff.differentiable (by simp) _)
      rw [show (D.plane.symm : ℂ → ℂ) ∘ D.plane = id from funext D.plane.symm_apply_apply,
        fderiv_id, D.plane.apply_symm_apply] at h3
      exact (congrArg (fun T : ℂ →L[ℝ] ℂ => T v) h3).symm
    rw [hid] at h0
    exact (mul_eq_zero.1 h0).resolve_left hside
  have hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p, H u p = 0 → fderiv ℝ (H u) p ≠ 0 := fun u hu p hp h0 => by
    have hh : ∀ v : ℂ, fderiv ℝ (D.bandFun σ u) (L p) (v, 0) = 0 :=
      hslice u p fun a => by rw [h0]; rfl
    have hpos := D.deriv_bandFun_pos hσ0 hσ hu (hzero u p hp) hh
    have h1 := hd u p (0, X.unit)
    rw [h0, map_zero, div_self X.unit_ne_zero] at h1
    exact mul_ne_zero hside hpos.ne' h1.symm
  have hball : ∀ p, p ∈ P ↔ g p ≤ 0 := fun p => by rw [← hφ, image_unitBall_eq]; rfl
  have hband : ∀ p, X.relHeight p ∈ Icc (1 / 2 : ℝ) (7 / 2) → (H 0 p ≤ 0 ↔ g p ≤ 0) :=
    fun p hp => (D.bandFun_mem_iff hr' hP hp).symm.trans (hball p)
  have haff : ∀ u p, H u p = (1 - u) * H 0 p + u * H 1 p := fun u p => by
    simp only [H]
    rw [D.bandFun_eq]
    ring
  -- the region in which anything moves
  set Mov : Set (ℂ × ℝ) := {p | p.1 ∈ K ∧ X.relHeight p ∈ Icc (3 / 5) (3 - σ / 2)} with hMov
  have hMovc : IsClosed Mov := (hK.isClosed.preimage continuous_fst).inter
    (isClosed_Icc.preimage X.contDiff_relHeight.continuous)
  have hconst : ∀ u p, p ∉ Mov → H u p = H 0 p := fun u p hp => by
    have e : H 1 p = H 0 p := by
      refine congrArg (X.side * ·) (D.bandFun_one_eq hσ0 hσ ?_)
      rcases not_and_or.1 hp with h | h
      · exact .inl fun h' => h ⟨_, h', D.plane.apply_symm_apply _⟩
      · exact .inr h
    rw [haff, e]
    ring
  -- the blend with the function of the ball
  let ρ : ℝ → ℝ := fun z =>
    Real.smoothTransition (40 * (z - 11 / 20)) * Real.smoothTransition (5 * (17 / 5 - z))
  have hρ : ContDiff ℝ ∞ ρ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hρ01 : ∀ z, ρ z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hρ1 : ∀ z ∈ Icc (23 / 40 : ℝ) (16 / 5), ρ z = 1 := fun z hz => by
    simp only [ρ, Real.smoothTransition.one_of_one_le (by linarith [hz.1] : 1 ≤ 40 * (z - 11 / 20)),
      Real.smoothTransition.one_of_one_le (by linarith [hz.2] : 1 ≤ 5 * (17 / 5 - z)), mul_one]
  have hρ0 : ∀ z, z ∉ Ioo (11 / 20 : ℝ) (17 / 5) → ρ z = 0 := fun z hz => by
    rcases not_and_or.1 hz with h | h
    · simp only [ρ, Real.smoothTransition.zero_of_nonpos
        (by linarith [not_lt.1 h] : 40 * (z - 11 / 20) ≤ 0), zero_mul]
    · simp only [ρ, Real.smoothTransition.zero_of_nonpos
        (by linarith [not_lt.1 h] : 5 * (17 / 5 - z) ≤ 0), mul_zero]
  set G : ℝ × (ℂ × ℝ) → ℝ := fun q =>
    ρ (X.relHeight q.2) * ((1 - q.1) * H 0 q.2 + q.1 * H 1 q.2) +
      (1 - ρ (X.relHeight q.2)) * g q.2 with hGdef
  have hGval : ∀ u p, G (u, p) = ρ (X.relHeight p) * H u p + (1 - ρ (X.relHeight p)) * g p :=
    fun u p => by rw [hGdef, haff u p]
  have hρc : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => ρ (X.relHeight q.2) :=
    hρ.comp (X.contDiff_relHeight.comp contDiff_snd)
  have hG : ContDiff ℝ ∞ G :=
    (hρc.mul (((contDiff_const.sub contDiff_fst).mul ((hH 0).comp contDiff_snd)).add
      (contDiff_fst.mul ((hH 1).comp contDiff_snd)))).add
      ((contDiff_const.sub hρc).mul (hg.comp contDiff_snd))
  have hmov1 : ∀ p ∈ Mov, ρ (X.relHeight p) = 1 := fun p hp =>
    hρ1 _ ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  -- in the band the blend is an equation of the same set
  have hsame : ∀ u p, X.relHeight p ∈ Icc (1 / 2 : ℝ) (7 / 2) →
      (G (u, p) ≤ 0 ↔ H u p ≤ 0) := fun u p hp => by
    rw [hGval]
    by_cases hm : p ∈ Mov
    · simp [hmov1 p hm]
    obtain ⟨a0, a1⟩ := hρ01 (X.relHeight p)
    rw [hconst u p hm]
    refine ⟨fun h => not_lt.1 fun h' => ?_, fun h => ?_⟩
    · have hgp : 0 < g p := not_le.1 fun e => h'.not_ge ((hband p hp).2 e)
      rcases a0.lt_or_eq with e | e
      · nlinarith [mul_pos e h']
      · rw [← e] at h; linarith
    · have hgp := (hband p hp).1 h
      nlinarith
  have hbandnhds : ∀ p, X.relHeight p ∈ Ioo (1 / 2 : ℝ) (7 / 2) →
      ∀ᶠ q in 𝓝 p, X.relHeight q ∈ Icc (1 / 2 : ℝ) (7 / 2) := fun p hp =>
    Filter.mem_of_superset ((isOpen_Ioo.preimage X.contDiff_relHeight.continuous).mem_nhds hp)
      fun q hq => Ioo_subset_Icc_self hq
  have hgreg : ∀ p, g p = 0 → fderiv ℝ g p ≠ 0 := fun p hp => fderiv_ballFun_ne_zero φ hp
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- zeros off the moving region lie on the boundary, regularly
  have hstill : ∀ u p, p ∉ Mov → G (u, p) = 0 →
      g p = 0 ∧ fderiv ℝ (fun y => G (u, y)) p ≠ 0 := by
    intro u p hm hp
    by_cases hin : X.relHeight p ∈ Ioo (1 / 2 : ℝ) (7 / 2)
    · have hev : ∀ᶠ q in 𝓝 p, H 0 q ≤ 0 ↔ g q ≤ 0 := (hbandnhds p hin).mono hband
      have hzz : H 0 p = 0 ∧ g p = 0 := by
        have hz1 : g p = 0 → H 0 p = 0 := fun e =>
          eq_zero_of_eventually_nonpos_iff (hH 0).continuous.continuousAt hev e (hgreg p e)
        have hz2 : H 0 p = 0 → g p = 0 := fun e => eq_zero_of_eventually_nonpos_iff
          hg.continuous.continuousAt (hev.mono fun q h => h.symm) e (hreg 0 h01 p e)
        rw [hGval, hconst u p hm] at hp
        obtain ⟨a0, a1⟩ := hρ01 (X.relHeight p)
        rcases lt_trichotomy (H 0 p) 0 with e | e | e
        · have e' := hev.self_of_nhds.1 e.le
          rcases e'.lt_or_eq with e'' | e''
          · rcases a0.lt_or_eq with a | a
            · nlinarith [mul_neg_of_pos_of_neg a e]
            · rw [← a] at hp; linarith
          · exact absurd (hz1 e'') e.ne
        · exact ⟨e, hz2 e⟩
        · have e' : 0 < g p := not_le.1 fun h => e.not_ge (hev.self_of_nhds.2 h)
          rcases a0.lt_or_eq with a | a
          · nlinarith [mul_pos a e]
          · rw [← a] at hp; linarith
      refine ⟨hzz.2, fun h0 => ?_⟩
      have hlocal : (fun y => G (u, y)) =ᶠ[𝓝 p]
          fun y => ρ (X.relHeight y) * H 0 y + (1 - ρ (X.relHeight y)) * g y :=
        Filter.mem_of_superset (hMovc.isOpen_compl.mem_nhds hm) fun y hy => by
          show G (u, y) = _
          rw [hGval, hconst u y hy]
      obtain ⟨v, hv⟩ := exists_blend_ne_zero (f := H 0) (g := g)
        (γ := fun y => ρ (X.relHeight y)) ((hH 0).differentiable (by simp) p)
        (hg.differentiable (by simp) p)
        ((hρ.comp X.contDiff_relHeight).differentiable (by simp) p) (hρ01 _).1 (hρ01 _).2
        hzz.1 hzz.2 (hreg 0 h01 p hzz.1) (hgreg p hzz.2)
        (hev.mono fun y hy h => hy.1 h.le)
      refine hv ?_
      rw [← hlocal.fderiv_eq, h0]
      rfl
    · have hρz : ∀ᶠ q in 𝓝 p, ρ (X.relHeight q) = 0 := by
        have hopen : IsOpen {q | X.relHeight q ∉ Icc (11 / 20 : ℝ) (17 / 5)} :=
          (isClosed_Icc.preimage X.contDiff_relHeight.continuous).isOpen_compl
        refine Filter.mem_of_superset (hopen.mem_nhds fun h => hin ⟨?_, ?_⟩) fun q hq =>
          hρ0 _ fun h => hq (Ioo_subset_Icc_self h)
        · linarith [h.1]
        · linarith [h.2]
      have hlocal : (fun y => G (u, y)) =ᶠ[𝓝 p] g := hρz.mono fun q hq => by
        show G (u, q) = _
        rw [hGval, hq]
        ring
      have e : g p = 0 := hlocal.eq_of_nhds ▸ hp
      exact ⟨e, hlocal.fderiv_eq.trans_ne (hgreg p e)⟩
  have hslG : ∀ s p v, fderiv ℝ G (s, p) (0, v) = fderiv ℝ (fun y => G (s, y)) p v :=
      fun s p v => by
    have h : HasFDerivAt (fun y => G (s, y)) _ p :=
      (hG.differentiable (by simp) (s, p)).hasFDerivAt.comp p
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) s p)
    rw [h.fderiv]
    rfl
  have hGreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, G (s, p) = 0 →
      ∃ v : ℂ × ℝ, fderiv ℝ G (s, p) (0, v) ≠ 0 := by
    intro s hs p hp
    simp only [hslG]
    refine ContinuousLinearMap.exists_ne_zero ?_
    by_cases hm : p ∈ Mov
    · have hev : (fun y => G (s, y)) =ᶠ[𝓝 p] H s := by
        have hopen : IsOpen (X.relHeight ⁻¹' Ioo (23 / 40 : ℝ) (16 / 5)) :=
          isOpen_Ioo.preimage X.contDiff_relHeight.continuous
        refine Filter.mem_of_superset (hopen.mem_nhds ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩)
          fun y hy => ?_
        show G (s, y) = H s y
        rw [hGval, hρ1 _ (Ioo_subset_Icc_self hy)]
        ring
      rw [hev.fderiv_eq]
      exact hreg s hs p (hev.eq_of_nhds ▸ hp)
    · exact (hstill s p hm hp).2
  set C : Set (ℂ × ℝ) := frontier P ∪ K ×ˢ uIcc (X.level + 3 / 5 * X.unit)
    (X.level + (3 - σ / 2) * X.unit)
  have hC : IsCompact C := by
    refine IsCompact.union ?_ (hK.prod isCompact_uIcc)
    rw [← hφ]
    exact isCompact_frontier_image_unitBall φ
  have hout : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, G (s, p) = 0 → (s, p) ∈ Icc (0 : ℝ) 1 ×ˢ C := by
    intro s hs p hp
    refine ⟨hs, ?_⟩
    by_cases hm : p ∈ Mov
    · refine .inr ⟨hm.1, ?_⟩
      have hz : p.2 = X.level + X.relHeight p * X.unit := by
        rw [SaddlePair.relHeight, div_mul_cancel₀ _ X.unit_ne_zero]
        ring
      rcases le_total 0 X.unit with hu | hu
      · refine mem_uIcc.2 (.inl ⟨?_, ?_⟩) <;> rw [hz] <;>
          nlinarith [hm.2.1, hm.2.2]
      · refine mem_uIcc.2 (.inr ⟨?_, ?_⟩) <;> rw [hz] <;>
          nlinarith [hm.2.1, hm.2.2]
    · refine .inl ?_
      rw [← hφ, frontier_image_unitBall]
      exact (hstill s p hm hp).1
  obtain ⟨θ, θi, hθ, hθi, hθl, hθr, hθ0, hθfix, hθsign⟩ :=
    exists_isotopy_resting hG (isCompact_Icc.prod hC) hout hGreg
  let Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun s =>
    { toEquiv := ⟨θ s, θi s, hθl s, hθr s⟩
      contMDiff_toFun := (hθ.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hθi.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  have hrest : ∀ u p, p ∉ Mov → Φ u p = p := fun u p hp => by
    refine hθfix p (fun s => ?_) u
    have h1 : HasDerivAt (fun t => G (t, p)) (fderiv ℝ G (s, p) (1, 0)) s :=
      (hG.differentiable (by simp) (s, p)).hasFDerivAt.comp_hasDerivAt (f := fun t => (t, p)) s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s p))
    refine h1.unique ((hasDerivAt_const s (G (0, p))).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_))
    simp only [hGval, hconst t p hp]
  have hzeroG : ∀ p, G (0, p) ≤ 0 ↔ g p ≤ 0 := fun p => by
    by_cases hp : X.relHeight p ∈ Icc (1 / 2 : ℝ) (7 / 2)
    · exact (hsame 0 p hp).trans (hband p hp)
    · rw [hGval, hρ0 _ fun h => hp ⟨by linarith [h.1], by linarith [h.2]⟩]
      simp
  have himage : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p, p ∈ Φ u '' P ↔ G (u, p) ≤ 0 := fun u hu p => by
    obtain ⟨q, rfl⟩ : ∃ q, Φ u q = p := ⟨(Φ u).symm p, (Φ u).apply_symm_apply p⟩
    rw [Function.Injective.mem_set_image (f := (Φ u : ℂ × ℝ → ℂ × ℝ)) (Φ u).injective, hball,
      ← hzeroG]
    obtain ⟨e1, e2⟩ := hθsign u hu q
    exact le_iff_lt_or_eq.trans ((or_congr e2 e1).trans le_iff_lt_or_eq.symm)
  -- tangencies are those of the band functions
  have htan : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y τ, IsTangency (Φ u '' P) y τ →
      X.relHeight y ∈ Ioo (1 / 2 : ℝ) (7 / 2) → H u y = 0 ∧
        (∀ a : ℂ, fderiv ℝ (H u) y (a, 0) = 0) ∧ 0 < τ * fderiv ℝ (H u) y (0, 1) := by
    intro u hu y τ hy hyb
    have himg : φ.trans (Φ u) '' unitBall = Φ u '' P := by
      rw [← hφ, ← image_comp]
      rfl
    rw [← himg, isTangency_image_iff] at hy
    obtain ⟨hy0, hyh, hyτ⟩ := hy
    have hev : ∀ᶠ q in 𝓝 y, H u q ≤ 0 ↔ ballFun (φ.trans (Φ u)) q ≤ 0 :=
      (hbandnhds y hyb).mono fun q hq => by
        rw [← hsame u q hq, ← himage u hu, ← himg, image_unitBall_eq]
        rfl
    have hfy := eq_zero_of_eventually_nonpos_iff (hH u).continuous.continuousAt hev hy0
      (fderiv_ballFun_ne_zero _ hy0)
    obtain ⟨l, hl, e⟩ := exists_pos_ratio ((contDiff_ballFun _).differentiable (by simp) y)
      ((hH u).differentiable (by simp) y) hy0 hfy (fderiv_ballFun_ne_zero _ hy0) (hreg u hu y hfy)
      (hev.mono fun q h h' => h.2 h'.le)
    refine ⟨hfy, fun a => by rw [e, smul_apply, hyh, smul_zero], ?_⟩
    rw [e, smul_apply, smul_eq_mul]
    linarith [mul_pos hl hyτ]
  refine ⟨K, Φ, hK, D.disjoint_box, ?_, ?_, IsDiffeoPath.mk hθ hθi, hθ0,
    fun u p hp => hrest u p hp, fun u hu y τ hy _ hyb => ?_, fun y τ hy hyc => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, D.ball_subset_support hw,
      D.plane_eq w (le_trans (mem_closedBall_zero_iff.1 hw) (by norm_num))⟩
  · intro v hv
    have hw : D.plane.symm v ∈ modelDisc :=
      (D.plane_mem_iff _).1 (by rwa [D.plane.apply_symm_apply])
    exact ⟨_, D.mem_support _ (D.raise_pos_of_capMul _ (D.capMul_pos _ hw).1.ne').ne',
      D.plane.apply_symm_apply v⟩
  · obtain ⟨h0, hh, hτ⟩ := htan u hu y τ hy ⟨hyb.1, by linarith [hyb.2]⟩
    have hpos := D.deriv_bandFun_pos hσ0 hσ hu (hzero u y h0) (hslice u y hh)
    rw [hd, map_zero] at hτ
    have e : ((0 : ℂ), 1 / X.unit) = (1 / X.unit) • ((0 : ℂ), (1 : ℝ)) := by simp
    simp only at hτ
    rw [e, map_smul, smul_eq_mul] at hτ
    have hu2 : 0 < X.unit * X.unit := mul_self_pos.2 X.unit_ne_zero
    have h1 := mul_pos hτ hu2
    refine (mul_pos_iff_of_pos_right hpos).1 ?_
    calc (0 : ℝ) < _ := h1
      _ = _ := by simp only [L]; field_simp [X.unit_ne_zero]
  · obtain ⟨h0, hh, -⟩ := htan 1 ⟨zero_le_one, le_rfl⟩ y τ hy ⟨hyc.2.1, by linarith [hyc.2.2]⟩
    obtain ⟨v, hv⟩ := D.fderiv_bandFun_one_ne_zero hσ0 hσ (hzero 1 y h0)
    exact hv (hslice 1 y hh v)

end HandleCalculus.Gamma4

end
