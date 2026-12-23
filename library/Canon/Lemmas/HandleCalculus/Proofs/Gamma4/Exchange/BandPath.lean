/-
A regular family of functions in a band, fixed near its edges, is followed by a path of balls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Steady
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Extremum
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Orientation
import Canon.Lemmas.HandleCalculus.Gamma4.SlabForm

/-!
# Changing a ball in a band of heights

Let a family of functions in a band of heights have regular zero sets, give the ball at time zero
and give it near the edges of the band at all times. Then a path of markings follows it: the balls
are given by the family in the band and agree with the first outside.

## Main results

* `HandleCalculus.Gamma4.IsTangency.of_agree`
* `HandleCalculus.Gamma4.exists_band_path`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm)

/-- The horizontal differential vanishes and the vertical one has the sign, for any regular
function with the same sublevel set near the point. -/
theorem IsTangency.of_agree {B : Set (ℂ × ℝ)} {x : ℂ × ℝ} {τ : ℝ} (h : IsTangency B x τ)
    {G : ℂ × ℝ → ℝ} (hG : ∀ᶠ y in 𝓝 x, (y ∈ B ↔ G y ≤ 0)) (hd : DifferentiableAt ℝ G x)
    (hreg : G x = 0 → fderiv ℝ G x ≠ 0) :
    G x = 0 ∧ (∀ a : ℂ, fderiv ℝ G x (a, 0) = 0) ∧ 0 < τ * fderiv ℝ G x (0, 1) := by
  obtain ⟨ψ, rfl, hx, hh, hτ⟩ := h
  have hxfr : x ∈ frontier (ψ '' unitBall) := by rw [frontier_image_unitBall]; exact hx
  have hxB : x ∈ ψ '' unitBall := by rw [image_unitBall_eq]; exact hx.le
  have hGx : G x = 0 := by
    refine le_antisymm (hG.self_of_nhds.1 hxB) (not_lt.1 fun hlt => ?_)
    have hint : x ∈ interior (ψ '' unitBall) := mem_interior_iff_mem_nhds.2 <| by
      filter_upwards [hG, hd.continuousAt.eventually_lt_const hlt] with y hy hy'
      exact hy.2 hy'.le
    exact hxfr.2 hint
  obtain ⟨l, hl, e⟩ := exists_pos_ratio ((contDiff_ballFun ψ).differentiable (by simp) x) hd hx
    hGx (fderiv_ballFun_ne_zero ψ hx) (hreg hGx) <| by
      filter_upwards [hG] with y hy hy'
      exact hy.1 (by rw [image_unitBall_eq]; exact hy'.le)
  refine ⟨hGx, fun a => by rw [e]; simp [hh a], ?_⟩
  rw [e, smul_apply, smul_eq_mul, mul_left_comm]
  exact _root_.mul_pos hl hτ

/-- **A path of balls following a family in a band.** -/
theorem exists_band_path {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hφ : IsPositive φ) {c ε : ℝ} (hε : 0 < ε)
    {H : ℝ × (ℂ × ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, |p.2 - c| ≤ ε → H (s, p) = 0 → p ∈ K)
    (hedge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, |p.2 - c| ≤ ε → ε / 2 ≤ |p.2 - c| →
      (H (s, p) = 0 ↔ ballFun φ p = 0) ∧ (H (s, p) < 0 ↔ ballFun φ p < 0))
    (h0 : ∀ p, |p.2 - c| ≤ ε →
      (H (0, p) = 0 ↔ ballFun φ p = 0) ∧ (H (0, p) < 0 ↔ ballFun φ p < 0))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, |p.2 - c| ≤ ε → H (s, p) = 0 →
      fderiv ℝ (fun y => H (s, y)) p ≠ 0) :
    ∃ P : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath P ∧ P 0 = φ ∧ (∀ t, IsPositive (P t)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (∀ p, |p.2 - c| ≤ ε → (p ∈ P s '' unitBall ↔ H (s, p) ≤ 0)) ∧
        (∀ p, ε / 2 ≤ |p.2 - c| → (p ∈ P s '' unitBall ↔ p ∈ φ '' unitBall)) ∧
        ∀ x τ, IsTangency (P s '' unitBall) x τ →
          (|x.2 - c| < ε → H (s, x) = 0 ∧ (∀ a : ℂ, fderiv ℝ (fun y => H (s, y)) x (a, 0) = 0) ∧
            0 < τ * fderiv ℝ (fun y => H (s, y)) x (0, 1)) ∧
          (ε / 2 < |x.2 - c| → IsTangency (φ '' unitBall) x τ) := by
  set F := ballFun φ
  have hF : ContDiff ℝ ∞ F := contDiff_ballFun φ
  set γ : ℝ → ℝ := fun z =>
    Real.smoothTransition ((9 / 16 * ε ^ 2 - (z - c) ^ 2) / (5 / 16 * ε ^ 2))
  have hγ : ContDiff ℝ ∞ γ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _)
  have hγ01 : ∀ z, 0 ≤ γ z ∧ γ z ≤ 1 := fun z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hγ1 : ∀ z, |z - c| ≤ ε / 2 → γ z = 1 := fun z hz => by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ (by positivity), ← sq_abs (z - c)]
    nlinarith [abs_nonneg (z - c)]
  have hγ0 : ∀ z, 3 / 4 * ε ≤ |z - c| → γ z = 0 := fun z hz => by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    rw [← sq_abs (z - c)]
    nlinarith [abs_nonneg (z - c)]
  set G : ℝ × (ℂ × ℝ) → ℝ := fun q => γ q.2.2 * H q + (1 - γ q.2.2) * F q.2
  have hγc : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => γ q.2.2 :=
    hγ.comp (contDiff_snd.comp contDiff_snd)
  have hG : ContDiff ℝ ∞ G :=
    (hγc.mul hH).add ((contDiff_const.sub hγc).mul (hF.comp contDiff_snd))
  have hGH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, |p.2 - c| ≤ ε →
      (G (s, p) = 0 ↔ H (s, p) = 0) ∧ (G (s, p) < 0 ↔ H (s, p) < 0) := fun s hs p hp => by
    rcases le_or_gt |p.2 - c| (ε / 2) with h | h
    · simp [G, hγ1 _ h]
    · obtain ⟨e1, e2⟩ := hedge s hs p hp h.le
      have key := sign_combination (t := 1 - γ p.2) ⟨by linarith [hγ01 p.2], by linarith [hγ01 p.2]⟩
        e2 e1
      simp only [sub_sub_cancel] at key
      exact ⟨key.2, key.1⟩
  have hGF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, ε / 2 ≤ |p.2 - c| →
      (G (s, p) = 0 ↔ F p = 0) ∧ (G (s, p) < 0 ↔ F p < 0) := fun s hs p hp => by
    rcases le_or_gt |p.2 - c| ε with h | h
    · exact ⟨(hGH s hs p h).1.trans (hedge s hs p h hp).1,
        (hGH s hs p h).2.trans (hedge s hs p h hp).2⟩
    · simp [G, hγ0 _ (by linarith : 3 / 4 * ε ≤ |p.2 - c|)]
  have hG0 : ∀ p, (G (0, p) = 0 ↔ F p = 0) ∧ (G (0, p) < 0 ↔ F p < 0) := fun p => by
    rcases le_or_gt |p.2 - c| ε with h | h
    · exact ⟨(hGH 0 ⟨le_rfl, zero_le_one⟩ p h).1.trans (h0 p h).1,
        (hGH 0 ⟨le_rfl, zero_le_one⟩ p h).2.trans (h0 p h).2⟩
    · exact hGF 0 ⟨le_rfl, zero_le_one⟩ p (by linarith)
  have hGreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, G (s, p) = 0 →
      fderiv ℝ (fun y => G (s, y)) p ≠ 0 := by
    intro s hs p hp
    have hHs : ContDiff ℝ ∞ fun y => H (s, y) := hH.comp (contDiff_const.prodMk contDiff_id)
    rcases lt_or_ge |p.2 - c| ε with h | h
    · rcases lt_or_ge |p.2 - c| (ε / 2) with h2 | h2
      · have he : (fun y => G (s, y)) =ᶠ[𝓝 p] fun y => H (s, y) := by
          filter_upwards [(Continuous.continuousAt (by fun_prop :
            Continuous fun y : ℂ × ℝ => |y.2 - c|)).eventually_lt continuousAt_const h2] with y hy
          simp [G, hγ1 _ hy.le]
        rw [he.fderiv_eq]
        exact hreg s hs p h.le ((hGH s hs p h.le).1.1 hp)
      · have hp' := (hGH s hs p h.le).1.1 hp
        have hpF := (hedge s hs p h.le h2).1.1 hp'
        rcases eq_or_lt_of_le h2 with h3 | h3
        · have d1 : DifferentiableAt ℝ (fun y : ℂ × ℝ => γ y.2) p :=
            (hγ.comp contDiff_snd).differentiable (by simp) p
          have d2 := hHs.differentiable (by simp) p
          have d3 := hF.differentiable (by simp) p
          have e : fderiv ℝ (fun y => G (s, y)) p = fderiv ℝ (fun y => H (s, y)) p := by
            show fderiv ℝ (fun y => γ y.2 * H (s, y) + (1 - γ y.2) * F y) p = _
            rw [fderiv_fun_add (d1.fun_mul d2) ((d1.const_sub 1).fun_mul d3), fderiv_fun_mul d1 d2,
              fderiv_fun_mul (d1.const_sub 1) d3, hp', hpF, hγ1 p.2 h3.symm.le]
            simp
          rw [e]
          exact hreg s hs p h.le hp'
        · obtain ⟨v, hv⟩ := exists_blend_ne_zero (f := fun y => H (s, y)) (g := F)
            (γ := fun y => γ y.2) (hHs.differentiable (by simp) p) (hF.differentiable (by simp) p)
            ((hγ.comp contDiff_snd).differentiable (by simp) p) (hγ01 p.2).1 (hγ01 p.2).2 hp' hpF
            (hreg s hs p h.le hp') (fderiv_ballFun_ne_zero φ hpF) (by
              filter_upwards [(Continuous.continuousAt (by fun_prop :
                Continuous fun y : ℂ × ℝ => |y.2 - c|)).eventually_lt continuousAt_const h,
                continuousAt_const.eventually_lt (Continuous.continuousAt (by fun_prop :
                  Continuous fun y : ℂ × ℝ => |y.2 - c|)) h3] with y hy hy' hneg
              exact ((hedge s hs y hy.le hy'.le).2.1 hneg).le)
          exact fun h0 => hv (by rw [show (fun y => γ y.2 * H (s, y) + (1 - γ y.2) * F y) =
            fun y => G (s, y) from rfl, h0]; simp)
    · have he : (fun y => G (s, y)) =ᶠ[𝓝 p] F := by
        filter_upwards [continuousAt_const.eventually_lt (Continuous.continuousAt (by fun_prop :
          Continuous fun y : ℂ × ℝ => |y.2 - c|)) (show 3 / 4 * ε < |p.2 - c| by linarith)] with y
              hy
        simp [G, hγ0 _ hy.le]
      rw [he.fderiv_eq]
      exact fderiv_ballFun_ne_zero φ ((hGF s hs p (by linarith)).1.1 hp)
  obtain ⟨θ, θi, hθ, hθi, hl, hr, hθ0, -, hsign⟩ := exists_isotopy_resting hG
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (hK.union (isCompact_frontier_image_unitBall φ)))
    (fun s hs p hp => ⟨hs, by
      rcases le_or_gt |p.2 - c| ε with h | h
      · exact .inl (hzero s hs p h ((hGH s hs p h).1.1 hp))
      · refine .inr ?_
        rw [frontier_image_unitBall]
        exact (hGF s hs p (by linarith)).1.1 hp⟩)
    (fun s hs p hp => by
      obtain ⟨v, hv⟩ := exists_fderiv_neg (hGreg s hs p hp)
      refine ⟨v, ?_⟩
      have h : HasFDerivAt (fun y => G (s, y)) _ p := (hG.differentiable (by simp)
        (s, p)).hasFDerivAt.comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) s p)
      rw [h.fderiv] at hv
      exact hv.ne)
  let D : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun s =>
    { toEquiv := ⟨θ s, θi s, hl s, hr s⟩
      contMDiff_toFun := (hθ.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hθi.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  have hP : IsDiffeoPath fun s => φ.trans (D s) :=
    (IsDiffeoPath.mk hθ hθi : IsDiffeoPath D).const_trans φ
  have hP0 : φ.trans (D 0) = φ := Diffeomorph.ext fun p => hθ0 _
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, p ∈ φ.trans (D s) '' unitBall ↔ G (s, p) ≤ 0 := by
    intro s hs p
    rw [image_unitBall_eq]
    show ballFun φ (θi s p) ≤ 0 ↔ _
    obtain ⟨e1, e2⟩ := hsign s hs (θi s p)
    rw [hr] at e1 e2
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, ← e1, ← e2, (hG0 _).1, (hG0 _).2]
  refine ⟨fun s => φ.trans (D s), hP, hP0,
    fun t => IsPositive.of_path hP (s := 0) (by rw [hP0]; exact hφ) t,
    fun s hs => ⟨fun p hp => ?_, fun p hp => ?_, fun x τ hx => ⟨fun hxe => ?_, fun hxe => ?_⟩⟩⟩
  · rw [hmem s hs, le_iff_lt_or_eq, le_iff_lt_or_eq, (hGH s hs p hp).1, (hGH s hs p hp).2]
  · rw [hmem s hs, image_unitBall_eq, mem_ofPred_eq, le_iff_lt_or_eq, le_iff_lt_or_eq,
      (hGF s hs p hp).1, (hGF s hs p hp).2]
  · refine hx.of_agree ?_ (((hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      x) (hreg s hs x hxe.le)
    filter_upwards [(Continuous.continuousAt (by fun_prop :
      Continuous fun y : ℂ × ℝ => |y.2 - c|)).eventually_lt continuousAt_const hxe] with y hy
    show _ ↔ H (s, y) ≤ 0
    rw [hmem s hs, le_iff_lt_or_eq, le_iff_lt_or_eq, (hGH s hs y hy.le).1, (hGH s hs y hy.le).2]
  · refine isTangency_image_iff.2 (hx.of_agree ?_ (hF.differentiable (by simp) x)
      (fun h => fderiv_ballFun_ne_zero φ h))
    filter_upwards [continuousAt_const.eventually_lt (Continuous.continuousAt (by fun_prop :
      Continuous fun y : ℂ × ℝ => |y.2 - c|)) hxe] with y hy
    rw [hmem s hs, le_iff_lt_or_eq, le_iff_lt_or_eq, (hGF s hs y hy.le).1, (hGF s hs y hy.le).2]

end HandleCalculus.Gamma4

end
