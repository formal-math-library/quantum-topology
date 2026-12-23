import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.Proofs.ConnectedHandles.BandCopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.MorsePostcomp

/-!
# Back on the bordism

A function of the double which agrees with the height of a bordism in the band is changed inside
the band, two critical points removed and the function affine increasing near the others.  Copied
back, it is an adapted Morse function of the bordism with the other critical points and their
indices.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_adapted_of_band`: the adapted
  function. -/

noncomputable section

open Set Filter Function Canon BordismB FurtherProofs.DInvariant.BordismB

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- **Back on the bordism.**  A change inside the band of a function which is the height there,
removing the critical points `p` and `q` and affine increasing near each of the others, gives an
adapted Morse function of the bordism with the remaining critical points and their indices. -/
theorem exists_adapted_of_band {M N : BordismB.ClosedOrientedManifold 3} {U : BordismB M N}
    (F : BordismB.AdaptedMorseFunction U) {δ b : ℝ} (hh : IsCollaredHeight U F.toFun δ)
    (hb : 0 < b) (hbδ : b < δ) {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Q] [IsManifold (𝓡 4) ∞ Q] {j : U.carrier → Q}
    {g₀ g g' : Q → ℝ} {O : Set Q} (hB : IsBandCopy U F.toFun b j g₀ O)
    (hg : ∀ z ∉ O, g =ᶠ[𝓝 z] g₀)
    (hgF : ∀ w, F.toFun w ∈ Icc b (1 - b) → g ∘ j =ᶠ[𝓝 w] F.toFun)
    (hg' : IsMorseFunction (𝓡 4) g') (hband : HandleCalculus.IsHeightBand 4 g' O b (1 - b))
    (hout : ∀ z ∉ O, g' =ᶠ[𝓝 z] g)
    (hinj : InjOn g' ({z | Canon.IsCriticalPoint (𝓡 4) g' z} ∩ O)) {p q : Q}
    (hcrit : ∀ z ∈ O, (Canon.IsCriticalPoint (𝓡 4) g' z ↔
        Canon.IsCriticalPoint (𝓡 4) g z ∧ z ≠ p ∧ z ≠ q) ∧
      (Canon.IsCriticalPoint (𝓡 4) g' z →
        ∃ A B : ℝ, 0 < B ∧ g' =ᶠ[𝓝 z] fun x => A + B * g x)) :
    ∃ G : BordismB.AdaptedMorseFunction U,
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x ↔
        Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x ∧ j x ≠ p ∧ j x ≠ q) ∧
      ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x →
        Manifold.morseIndexB (𝓡∂ 4) G.toFun x = Manifold.morseIndexB (𝓡∂ 4) F.toFun x := by
  have hFs := F.contMDiff_toFun
  obtain ⟨G, -, hGin, -, -, hGcr⟩ := hB.exists_adapted hh hFs hb hbδ hg' hband
    (fun z hz => (hout z hz).trans (hg z hz)) hinj
  have hld : ∀ {w}, F.toFun w ∈ Ioo b (1 - b) → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ j w :=
    fun hw => hB.isLocalDiffeomorphAt _ (hh.isInteriorPoint ⟨hb.trans hw.1, by linarith [hw.2]⟩)
  have hmem : ∀ {w}, F.toFun w ∈ Ioo b (1 - b) → j w ∈ O := fun {w} hw =>
    hB.eq_image ▸ ⟨w, hw, rfl⟩
  -- the height read through the copy
  have hiff : ∀ {w}, F.toFun w ∈ Ioo b (1 - b) → (Canon.IsCriticalPoint (𝓡 4) g (j w) ↔
      Canon.IsCriticalPoint (𝓡∂ 4) F.toFun w) := fun {w} hw => by
    have hl := hld hw
    have hli : Tendsto hl.localInverse (𝓝 (j w)) (𝓝 w) := by
      have := hl.localInverse_contMDiffAt.continuousAt.tendsto
      rwa [hl.localInverse_left_inv hl.localInverse_mem_target] at this
    have hgd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) g (j w) := by
      refine ((hFs.contMDiffAt.comp _ hl.localInverse_contMDiffAt).congr_of_eventuallyEq
        ?_).mdifferentiableAt (by simp)
      filter_upwards [hli.eventually (hgF w (Ioo_subset_Icc_self hw)),
        hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy hys
      conv_lhs => rw [← hl.localInverse_right_inv hys]
      exact hy
    rw [← SmallFacts.isCriticalPoint_comp_isLocalDiffeomorphAt_iff hl hgd]
    exact Manifold.isCriticalPoint_congr_of_eventuallyEq (hgF w (Ioo_subset_Icc_self hw))
  refine ⟨G, fun x => ⟨fun hx => ?_, fun ⟨hx, hxp, hxq⟩ => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨hxb, hxg, -⟩ := hGcr x hx
    obtain ⟨hxc, hxp, hxq⟩ := (hcrit _ (hmem hxb)).1.1 hxg
    exact ⟨(hiff hxb).1 hxc, hxp, hxq⟩
  · have hxb := hB.mem_Ioo x hx
    exact (Manifold.isCriticalPoint_congr_of_eventuallyEq (hGin x hxb)).2
      ((SmallFacts.isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hld hxb)
        (hg'.1.mdifferentiable (by simp) _)).2 ((hcrit _ (hmem hxb)).1.2
          ⟨(hiff hxb).2 hx, hxp, hxq⟩))
  · obtain ⟨hxb, hxg, -⟩ := hGcr x hx
    obtain ⟨A, B, hB0, he⟩ := (hcrit _ (hmem hxb)).2 hxg
    have hFx := (hiff hxb).1 ((hcrit _ (hmem hxb)).1.1 hxg).1
    have hG : G.toFun =ᶠ[𝓝 x] (fun t => A + B * t) ∘ F.toFun := by
      filter_upwards [hGin x hxb, he.comp_tendsto hB.continuous.continuousAt,
        hgF x (Ioo_subset_Icc_self hxb)] with y h₁ h₂ h₃
      rw [h₁, h₂]
      exact congrArg (fun t => A + B * t) h₃
    rw [Manifold.morseIndex_congr_of_eventuallyEq hG]
    refine Manifold.morseIndexB_postcomp (hFs.contMDiffAt.of_le (by norm_cast)) (by fun_prop)
      ?_ hFx
    simpa using hB0

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
