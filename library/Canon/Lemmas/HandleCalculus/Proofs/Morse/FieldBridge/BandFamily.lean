/-
The stages of an isotopy of a level put into a band.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.TwistFamily
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.UnitBand

/-!
# A family of fields realising an isotopy of a level

Over an interval of values crossed at unit speed an isotopy of the bottom level is put into the
band by a smooth family of pseudo-gradients of one function: they are the given one outside the
band, and the orbit from a point of the level leaves the band where the given orbit from its
preimage under the stage of the isotopy does.  So the forward limit of a point of the level under
a member is that of its preimage and the backward limit is unchanged.

## Main results

* `HandleCalculus.exists_bandFamily`: the family.
-/

noncomputable section

open Set Filter Function Real Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]
  [CompactSpace M] {g : M → ℝ} {X : M → EuclideanSpace ℝ (Fin (n + 1))} {φ : ℝ → M → M}

/-- **An isotopy of a level as a family of fields.**  The stages of an isotopy of the bottom level
of a band crossed at unit speed are realised by pseudo-gradients equal to the given one outside
the band: below it the orbits go back as the given ones, above it they go on as the given ones,
and the orbit from `y` crosses as the given one from `(Φ u)⁻¹ y`. -/
theorem exists_bandFamily (hg : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ g) (hX : IsPseudoGradient g X)
    (hφ : IsFlowOf φ X) {c c' : ℝ} (hcc : c < c')
    (hunit : ∀ x, g x ∈ Icc c c' → differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) g x (X x) = 1)
    (hh : IsFlowCut X fun x => g x - c)
    [Nonempty (cutClock hh hφ).Section]
    (Φ : ℝ → (cutClock hh hφ).Section ≃ₘ⟮𝓡 n, 𝓡 n⟯ (cutClock hh hφ).Section)
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
      fun p : ℝ × (cutClock hh hφ).Section => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
      fun p : ℝ × (cutClock hh hφ).Section => (Φ p.1).symm p.2)
    (h0 : ∀ y, Φ 0 y = y) :
    ∃ (W : ℝ → M → EuclideanSpace ℝ (Fin (n + 1))) (ψ : ℝ → ℝ → M → M),
      ContMDiff (𝓘(ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)).tangent ∞
        (fun q : ℝ × M => (⟨q.2, W q.1 q.2⟩ : TangentBundle (𝓡 (n + 1)) M)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 (n + 1)))) (𝓡 (n + 1)) ∞
        (fun q : ℝ × ℝ × M => ψ q.1 q.2.1 q.2.2) ∧
      (∀ u, IsFlowOf (ψ u) (W u)) ∧ W 0 = X ∧ (∀ u, IsPseudoGradient g (W u)) ∧
      (∀ u x, g x ∉ Ioo c c' → W u x = X x) ∧
      (∀ u x, g x ∈ Icc c c' → differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) g x (W u x) = 1) ∧
      (∀ u x t, g x ≤ c → t ≤ 0 → ψ u t x = φ t x) ∧
      (∀ u x t, c' ≤ g x → 0 ≤ t → ψ u t x = φ t x) ∧
      ∀ u y, ψ u (c' - c) (FlowClock.incl y) = φ (c' - c) (FlowClock.incl ((Φ u).symm y)) := by
  have := compactSpace_cutClock hh hφ
  set C : (cutClock hh hφ).Section × ℝ → M := (cutClock hh hφ).flowOut with hCdef
  set η := c' - c with hη
  have hη0 : 0 < η := sub_pos.2 hcc
  have hheight : ∀ p, ∀ s ∈ Icc 0 η, g (C (p, s)) = c + s := fun p s hs =>
    height_eq_add hX hφ hg hunit (sub_eq_zero.1 (apply_incl_cutClock p)) hs
  set B := C '' (univ ×ˢ Icc (η / 4) (3 * η / 4)) with hBdef
  have hBg : ∀ x ∈ B, g x ∈ Ioo c c' := by
    rintro _ ⟨⟨p, s⟩, ⟨-, hs⟩, rfl⟩
    rw [hheight p s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨W, ψ, hWs, hψs, hψ, hW0, htr, hoff, hseg⟩ := exists_twistFamily (Φ := Φ) (C := C)
    (r := η / 4) (r' := 3 * η / 4) FlowClock.injective_flowOut
    (fun p s t => FlowClock.flow_flowOut p s t) hΦ hΦ' h0 (K := univ)
    (fun t p hp => absurd (mem_univ p) hp) isCompact_univ hφ
    FlowClock.isLocalDiffeomorph_flowOut (by linarith)
  have hrate : ∀ u, ∀ x ∈ B, differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) g x (W u x) = 1 := by
    rintro u _ ⟨⟨q, s⟩, ⟨-, hs⟩, rfl⟩
    set σ : ℝ → ℝ := fun s => u * smoothTransition ((s - η / 4) / (3 * η / 4 - η / 4))
    have e : ((Φ (σ s)).symm (Φ (σ s) q), s) = (q, s) := by rw [Diffeomorph.symm_apply_apply]
    rw [← e]
    have hd := (hψ u).hasDerivAt_comp (hg.mdifferentiable (by simp))
      (C ((Φ (σ s)).symm (Φ (σ s) q), s)) 0
    rw [(hψ u).map_zero] at hd
    refine hd.unique (((hasDerivAt_id (0 : ℝ)).const_add (c + s)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds (show -(η / 8) < (0 : ℝ) by linarith)
      (show (0 : ℝ) < η / 8 by linarith)] with t ht
    rw [htr, hheight _ _ ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩, id_eq]
    ring
  have hout : ∀ u x, g x ∉ Ioo c c' → W u x = X x := fun u x hx =>
    hoff u x fun hm => hx (hBg x hm)
  refine ⟨W, ψ, hWs, hψs, hψ, hW0, fun u => ⟨?_, fun p hp => ?_, fun x hx => ?_⟩, hout,
    fun u x hx => ?_, fun u x t hx ht => ?_, fun u x t hx ht => ?_, fun u y => ?_⟩
  · exact hWs.comp (contMDiff_const.prodMk contMDiff_id)
  · have hpB : p ∉ B := fun hm => by
      have := hunit p (Ioo_subset_Icc_self (hBg p hm))
      rw [hX.eq_zero p hp, map_zero] at this
      exact zero_ne_one this
    rw [hoff u p hpB, hX.eq_zero p hp]
  · by_cases hm : x ∈ B
    · rw [hrate u x hm]
      exact one_pos
    · rw [hoff u x hm]
      exact hX.pos x hx
  · by_cases hm : x ∈ B
    · exact hrate u x hm
    · rw [hoff u x hm, hunit x hx]
  · refine hseg u x t fun v hv hm => ?_
    have hle := monotone_height hX hφ hg x (hv.2.trans (max_le le_rfl ht))
    simp only [hφ.map_zero] at hle
    exact (hle.trans hx).not_gt (hBg _ hm).1
  · refine hseg u x t fun v hv hm => ?_
    have hle := monotone_height hX hφ hg x ((le_min le_rfl ht).trans hv.1)
    simp only [hφ.map_zero] at hle
    exact (hx.trans hle).not_gt (hBg _ hm).2
  · have e := htr u y 0 η
    rw [add_zero, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero,
      show (Φ 0).symm y = y from (Φ 0).symm_apply_eq.2 (h0 y).symm,
      smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 (by linarith)), mul_one] at e
    rw [show FlowClock.incl y = C (y, 0) from (hφ.map_zero _).symm]
    exact e

end HandleCalculus

end
