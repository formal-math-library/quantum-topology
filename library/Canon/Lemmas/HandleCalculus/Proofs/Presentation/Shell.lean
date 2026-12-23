/-
Orbits in the shell of a hollow ball cross its cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.HollowModel
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Inverse
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Orbits

/-!
# The shell of a hollow ball

A field which leaves a copy of a hollow ball and raises the barrier between a cut and the
boundary carries every point of this shell backwards across the cut.

## Main results

* `HandleCalculus.HollowModel.isCompact_setOf_barrier_le`;
* `HandleCalculus.exists_nonpos_crossing`.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology
open Kirby (secondCoord hollowBall)
open HandleCalculus.HollowModel (hollowFun mem_hollowBall_iff openHollow barrier
  contDiff_hollowFun)

namespace HandleCalculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {c : Fin k → ℂ} {ε : ℝ}

/-- The sublevels of the barrier are compact. -/
theorem HollowModel.isCompact_setOf_barrier_le (hε : 0 < ε) (ℓ : E4 →L[ℝ] ℝ) (a : ℝ) :
    IsCompact {q | q ∈ openHollow c ε ∧ barrier c ε ℓ q ≤ a} := by
  classical
  set H := hollowBall (range c) ε
  have hH : IsCompact H := Kirby.isCompact_hollowBall _ _
  obtain ⟨R, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ q ∈ H, ∀ b, -hollowFun c ε b q ≤ R := by
    have hb : ∀ b, ∃ B, ∀ q ∈ H, ‖hollowFun c ε b q‖ ≤ B := fun b =>
      hH.exists_bound_of_continuousOn (contDiff_hollowFun b).continuous.continuousOn
    choose B hB using hb
    obtain ⟨R, hR⟩ := (finite_range B).bddAbove
    exact ⟨max 1 R, le_max_left _ _, fun q hq b => ((neg_le_abs _).trans (hB b q hq)).trans
      ((hR (mem_range_self b)).trans (le_max_right _ _))⟩
  obtain ⟨B, hB⟩ := hH.exists_bound_of_continuousOn ℓ.continuous.continuousOn
  set δ := Real.exp (-(a + B + (Fintype.card (Option (Fin k)) : ℝ) * Real.log R))
  have hδ : 0 < δ := Real.exp_pos _
  have hmargin : ∀ q ∈ openHollow c ε, barrier c ε ℓ q ≤ a → ∀ b, hollowFun c ε b q ≤ -δ := by
    intro q hq hqa b
    have hqH : q ∈ H := (mem_hollowBall_iff hε).2 fun b => (hq b).le
    have hl : ∀ b, -Real.log R ≤ -Real.log (-hollowFun c ε b q) := fun b =>
      neg_le_neg (Real.log_le_log (neg_pos.2 (hq b)) (hR.2 q hqH b))
    have hsum : -Real.log (-hollowFun c ε b q) -
        (Fintype.card (Option (Fin k)) : ℝ) * Real.log R ≤
        ∑ b', -Real.log (-hollowFun c ε b' q) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
      have h1 : ((Finset.univ.erase b).card : ℝ) * -Real.log R ≤
          ∑ b' ∈ Finset.univ.erase b, -Real.log (-hollowFun c ε b' q) := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun b' _ => hl b'
      have h2 : ((Finset.univ.erase b).card : ℝ) ≤ Fintype.card (Option (Fin k)) := by
        exact_mod_cast Finset.card_le_univ _
      nlinarith [Real.log_nonneg hR.1, mul_le_mul_of_nonneg_right h2 (Real.log_nonneg hR.1)]
    have hℓ := hB q hqH
    rw [Real.norm_eq_abs, abs_le] at hℓ
    have h3 : -Real.log (-hollowFun c ε b q) ≤
        a + B + (Fintype.card (Option (Fin k)) : ℝ) * Real.log R := by
      simp only [barrier] at hqa
      linarith
    have h4 : δ ≤ -hollowFun c ε b q := by
      rw [← Real.exp_log (neg_pos.2 (hq b))]
      exact Real.exp_le_exp.2 (by linarith)
    linarith
  have hK : IsCompact {q | ∀ b, hollowFun c ε b q ≤ -δ} := by
    refine hH.of_isClosed_subset ?_ fun q hq => (mem_hollowBall_iff hε).2 fun b => by
      linarith [hq b]
    simp only [ofPred_forall]
    exact isClosed_iInter fun b => isClosed_le (contDiff_hollowFun b).continuous continuous_const
  have hKo : {q | ∀ b, hollowFun c ε b q ≤ -δ} ⊆ openHollow c ε := fun q hq b => by
    linarith [hq b]
  refine hK.of_isClosed_subset ?_ fun q hq => hmargin q hq.1 hq.2
  have heq : {q | q ∈ openHollow c ε ∧ barrier c ε ℓ q ≤ a} =
      {q | q ∈ {q | ∀ b, hollowFun c ε b q ≤ -δ} ∧ barrier c ε ℓ q ≤ a} := by
    ext q
    exact ⟨fun h => ⟨hmargin q h.1 h.2, h.2⟩, fun h => ⟨hKo h.1, h.2⟩⟩
  rw [heq]
  exact hK.isClosed.isClosed_le (HollowModel.contDiffOn_barrier.continuousOn.mono hKo)
    continuousOn_const

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] {g : E4 → M} {U : Set E4} {e : M → E4} {X : M → E4} {φ : ℝ → M → M}

/-- Every point of the copy of the hollow ball not below the cut goes backwards to the cut. -/
theorem exists_nonpos_crossing (hc : Kirby.IsDotConfiguration (range c) ε)
    (hg : IsInverseNhds 4 g (hollowBall (range c) ε) U e)
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) {h : M → ℝ} (hh : Continuous h) {cut : E4 → ℝ}
    (hset : {x | h x ≤ 0} = g '' {q | cut q ≤ 0})
    (hzero : {x | h x = 0} = g '' {q | cut q = 0})
    (hcut : {q | cut q ≤ 0} ⊆ openHollow c ε) (hcutc : Continuous cut)
    (hbd : ∀ p ∈ hollowBall (range c) ε, ∀ a, hollowFun c ε a p = 0 →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (hollowFun c ε a ∘ e) (g p) (X (g p)))
    {ℓ : E4 →L[ℝ] ℝ} (hΦ : ∀ q ∈ openHollow c ε, 0 ≤ cut q →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (barrier c ε ℓ ∘ e) (g q) (X (g q)))
    {q : E4} (hq : q ∈ hollowBall (range c) ε) (hq0 : 0 ≤ cut q) :
    ∃ s, s ≤ 0 ∧ h (φ s (g q)) = 0 := by
  have hWH : openHollow c ε ⊆ hollowBall (range c) ε := fun p hp =>
    (mem_hollowBall_iff hc.2.1).2 fun a => (hp a).le
  have hWU : openHollow c ε ⊆ U := hWH.trans hg.subset
  have hle : ∀ p ∈ U, h (g p) ≤ 0 → cut p ≤ 0 := fun p hp hh' => by
    obtain ⟨p', hp', he⟩ := hset.subset hh'
    rwa [hg.injOn hp (hWU (hcut hp')) he.symm]
  have hline : ∀ x, Continuous fun s => φ s x := fun x =>
    hφ.continuous.comp (continuous_id.prodMk continuous_const)
  -- it suffices to get below
  suffices hex : ∃ s, s ≤ 0 ∧ h (φ s (g q)) ≤ 0 by
    obtain ⟨s, hs, hneg⟩ := hex
    have h0 : 0 ≤ h (φ 0 (g q)) := by
      rw [hφ.map_zero]
      by_contra hlt
      have hlt : h (g q) < 0 := not_le.1 hlt
      have hz : cut q = 0 := le_antisymm (hle q (hg.subset hq) hlt.le) hq0
      exact hlt.ne (hzero.ge ⟨q, hz, rfl⟩)
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hs (hh.comp (hline (g q))).continuousOn
      ⟨hneg, h0⟩
    exact ⟨r, hr.2, hr0⟩
  by_contra hnot
  push Not at hnot
  -- from inside, the orbit would stay in a compact sublevel of the barrier
  have hinside : ∀ p ∈ openHollow c ε, (∀ s, s ≤ 0 → 0 < h (φ s (g p))) → False := by
    intro p hp hpos
    set S := g '' {q' | (q' ∈ openHollow c ε ∧ barrier c ε ℓ q' ≤ barrier c ε ℓ p) ∧ 0 ≤ cut q'}
    have hS₀ := (HollowModel.isCompact_setOf_barrier_le (c := c) hc.2.1 ℓ
      (barrier c ε ℓ p)).inter_right
        (isClosed_le (f := fun _ : E4 => (0 : ℝ)) continuous_const hcutc)
    have hS : IsCompact S :=
      hS₀.image_of_continuousOn (hg.contMDiffOn.continuousOn.mono fun _ hq' => hWU hq'.1.1)
    have hOimg : IsOpen (g '' openHollow c ε) := by
      have : g '' openHollow c ε = g '' U ∩ e ⁻¹' openHollow c ε := by
        ext x
        constructor
        · rintro ⟨p', hp', rfl⟩
          exact ⟨mem_image_of_mem _ (hWU hp'),
            show e (g p') ∈ openHollow c ε by rwa [hg.leftInvOn (hWU hp')]⟩
        · rintro ⟨⟨p', hp', rfl⟩, hx⟩
          rw [mem_preimage, hg.leftInvOn hp'] at hx
          exact ⟨p', hx, rfl⟩
      rw [this]
      exact hg.contMDiffOn_inv.continuousOn.isOpen_inter_preimage hg.isOpen_image
        HollowModel.isOpen_openHollow
    have hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 (barrier c ε ℓ ∘ e) (g '' openHollow c ε) :=
      (HollowModel.contDiffOn_barrier.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffOn.comp
        (hg.contMDiffOn_inv.mono (image_mono hWU)) (by
          rintro _ ⟨p', hp', rfl⟩
          rwa [mem_preimage, hg.leftInvOn (hWU hp')])
    have hSO : S ⊆ g '' openHollow c ε := image_mono fun _ hq' => hq'.1.1
    have hrate : ∀ y ∈ S, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (barrier c ε ℓ ∘ e) y (X y) := by
      rintro _ ⟨p', hp', rfl⟩
      exact hΦ p' hp'.1.1 hp'.2
    have hmem : ∀ p' ∈ openHollow c ε, 0 < h (g p') → 0 ≤ cut p' := fun p' _ hpos' =>
      not_lt.1 fun hlt => (hpos'.trans_le (hset.ge ⟨p', hlt.le, rfl⟩)).false
    obtain ⟨s, hs, hsS⟩ := (exists_notMem_of_rate_pos hX hφ hS hOimg hSO hf hrate (g p)).2
    have hp0 : 0 < h (g p) := by simpa [hφ.map_zero] using hpos 0 le_rfl
    obtain ⟨T, hT0, hTs, hTmem, hTf⟩ := exists_exit hφ.reverse hS.isClosed
      (x := g p) ⟨p, ⟨⟨hp, le_rfl⟩, hmem p hp hp0⟩, rfl⟩ (t := -s) (by linarith)
      (by simpa using hsS)
    obtain ⟨y, hy, hye⟩ := hTmem T ⟨hT0, le_rfl⟩
    have hyU := hWU hy.1.1
    have hmd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (barrier c ε ℓ ∘ e) (φ (-T) (g p)) := by
      rw [← hye]
      exact ((hf _ (mem_image_of_mem g hy.1.1)).contMDiffAt
        (hOimg.mem_nhds (mem_image_of_mem g hy.1.1))).mdifferentiableAt one_ne_zero
    have hneg : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (barrier c ε ℓ ∘ e) (φ (-T) (g p))
        (X (φ (-T) (g p))) := by
      rw [← hye]
      exact hΦ y hy.1.1 hy.2
    have hev := (eventually_lt_of_rate_pos hφ hmd hneg).2
    have hin : ∀ᶠ r in 𝓝[<] (-T), φ r (g p) ∈ g '' openHollow c ε :=
      ((hline (g p)).continuousAt.eventually_mem (hOimg.mem_nhds
        (hye ▸ mem_image_of_mem g hy.1.1))).filter_mono nhdsWithin_le_nhds
    have hgood : ∀ᶠ r in 𝓝[<] (-T), φ r (g p) ∈ S := by
      filter_upwards [hev, hin, self_mem_nhdsWithin] with r hr ⟨y', hy', hye'⟩ (hr' : r < -T)
      refine ⟨y', ⟨⟨hy', ?_⟩, hmem y' hy' (hye' ▸ hpos r (by linarith))⟩, hye'⟩
      have hr2 := hr
      simp only [comp_apply, ← hye', ← hye, hg.leftInvOn (hWU hy'), hg.leftInvOn hyU] at hr2
      exact hr2.le.trans hy.1.2
    have hneg' : Tendsto (fun r : ℝ => -r) (𝓝[>] T) (𝓝[<] (-T)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto T).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun r (hr : T < r) => neg_lt_neg hr⟩
    obtain ⟨r, hr, hr'⟩ := (hTf.and_eventually (hneg'.eventually hgood)).exists
    exact hr hr'
  by_cases hqo : q ∈ openHollow c ε
  · exact hinside q hqo hnot
  -- from the boundary, go a little backwards
  have hqU := hg.subset hq
  have hgq := mem_image_of_mem g hqU
  have hev : ∀ a, ∀ᶠ r in 𝓝[<] (0 : ℝ), hollowFun c ε a (e (φ r (g q))) < 0 := by
    intro a
    have hmd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (hollowFun c ε a ∘ e) (φ 0 (g q)) := by
      rw [hφ.map_zero]
      exact ((contDiff_hollowFun a).differentiable (by simp) _).mdifferentiableAt.comp (g q)
        (hg.mdifferentiableAt_inv hqU)
    have he0 : e (φ 0 (g q)) = q := by rw [hφ.map_zero, hg.leftInvOn hqU]
    rcases ((mem_hollowBall_iff hc.2.1).1 hq a).lt_or_eq with hlt | heq
    · exact (((hmd.continuousAt.comp (f := fun r => φ r (g q))
        (hline (g q)).continuousAt).eventually_lt continuousAt_const
        (by simpa [comp_apply, he0] using hlt))).filter_mono nhdsWithin_le_nhds
    · have := (eventually_lt_of_rate_pos hφ hmd (by rw [hφ.map_zero]; exact hbd q hq a heq)).2
      simpa [comp_apply, he0, heq] using this
  have hU : ∀ᶠ r in 𝓝[<] (0 : ℝ), φ r (g q) ∈ g '' U :=
    ((hline (g q)).continuousAt.eventually_mem (hg.isOpen_image.mem_nhds
      (by rwa [hφ.map_zero]))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hra, ⟨p, hp, hpe⟩, hr⟩ :=
    ((eventually_all.2 hev).and (hU.and self_mem_nhdsWithin)).exists
  have hp' : p ∈ openHollow c ε := fun a => by simpa [← hpe, hg.leftInvOn hp] using hra a
  refine hinside p hp' fun s hs => ?_
  rw [hpe, ← hφ.map_add]
  exact hnot _ (by linarith [show r < 0 from hr])

end HandleCalculus

end
