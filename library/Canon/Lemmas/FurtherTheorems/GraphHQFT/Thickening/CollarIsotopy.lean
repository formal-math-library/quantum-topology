/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.AbsorbCylinder
import Canon.Lemmas.Manifold.CollarConj
import Canon.Lemmas.Manifold.Orientation.CollarSupport
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.ArcPair
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.TileCollar

/-!
# Isotopies of the boundary, spread over a collar

An isotopy of the boundary surface is extended to one of the manifold that changes only a collar.
If the collar follows a thick box that ends on the boundary, and the isotopy keeps the middle of its
tile with the direction of the framing, then the extension keeps the middle line of the box with its
framing.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_diffeo_of_isotopy`: the extension.
* `FurtherTheorems.GraphHQFT.Thickening.line_of_collar`: the middle lines of boxes.
-/

open Set Filter Function Topology Manifold Clasper RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (face)

variable {W : HQFT.Cobordism.{0} 2} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {c : EuclideanHalfSpace 1 × M → W.W}

/-- A continuous family of maps of a collar is one of the manifold. -/
theorem continuous_collarConj [CompactSpace M] {Z : Type*} [TopologicalSpace Z]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    {Θ : Z → EuclideanHalfSpace 1 × M → EuclideanHalfSpace 1 × M} (hΘ : Continuous (uncurry Θ))
    {R : ℝ} (hR : ∀ z q, R ≤ halfLineCoord q.1 → Θ z q = q) :
    Continuous fun p : Z × W.W => collarConj c (Θ p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨z, w⟩ => ?_
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    have hq := hc q
    have h₀ : Tendsto (fun p : Z × W.W => hq.localInverse p.2) (𝓝 (z, c q))
      (𝓝 (hq.localInverse (c q))) := hq.localInverse_contMDiffAt.continuousAt.tendsto.comp
        continuousAt_snd
    have h₁ : ContinuousAt (fun p : Z × W.W => c (Θ p.1 (hq.localInverse p.2))) (z, c q) :=
      (hc.contMDiff.continuous.comp hΘ).continuousAt.tendsto.comp (continuousAt_fst.prodMk h₀)
    refine h₁.congr ?_
    filter_upwards [prod_mem_nhds univ_mem (hq.localInverse.open_source.mem_nhds
      hq.localInverse_mem_source)] with p hp
    have h₂ : c (hq.localInverse p.2) = p.2 := hq.localInverse_right_inv hp.2
    conv_rhs => rw [← h₂]
    rw [collarConj_apply hci]
  · have hw' : w ∉ c '' {q | halfLineCoord q.1 ≤ R} := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    refine continuousAt_snd.congr ?_
    filter_upwards [prod_mem_nhds univ_mem ((isClosed_image_halfLineCoord_le
      hc.contMDiff.continuous R).isOpen_compl.mem_nhds hw')] with p hp
    exact (collarConj_of_notMem_image hci (hR p.1) hp.2).symm

/-- **An isotopy of the boundary surface, spread over a collar.** -/
theorem exists_diffeo_of_isotopy [CompactSpace M]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    (ψ : SupportedIsotopy (𝓡 2) M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ℝ → W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W) (s : ℝ → ℝ),
      (∀ u, W.orientation.IsPreserving W.orientation (Φ u)) ∧
      Continuous (fun p : ℝ × W.W => Φ p.1 p.2) ∧ s 0 = 1 ∧
      (∀ u t x, Φ u (c (t, x)) = c (t, ψ.toFun (u * s (halfLineCoord t)) x)) ∧
      ∀ u, ∀ w ∉ c '' {p | halfLineCoord p.1 ≤ ε}, Φ u w = w := by
  set s : ℝ → ℝ := fun t => Real.smoothTransition (1 - t / ε) with hs
  have hss : ContDiff ℝ ∞ s := by
    have h : ContDiff ℝ ∞ fun t : ℝ => 1 - t / ε := by fun_prop
    exact Real.smoothTransition.contDiff.comp h
  have hs₀ : ∀ t, ε ≤ t → s t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((one_le_div hε).2 ht))
  have hΘ : ∀ {g : ℝ → M → M}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × M => g p.1 p.2) →
      ∀ u, ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
        fun p : EuclideanHalfSpace 1 × M => (p.1, g (u * s (halfLineCoord p.1)) p.2) :=
    fun {g} hg u => contMDiff_fst.prodMk (hg.comp (((contDiff_const.mul hss).contMDiff.comp
      (contMDiff_halfLineCoord.comp contMDiff_fst)).prodMk contMDiff_snd))
  have hR : ∀ u, ∀ q : EuclideanHalfSpace 1 × M, ε ≤ halfLineCoord q.1 →
      (q.1, ψ.toFun (u * s (halfLineCoord q.1)) q.2) = q := fun u q hq => by
    rw [hs₀ _ hq, mul_zero, ψ.map_zero]
  set Φ := fun u => collarConjDiffeomorph hc hci (hΘ ψ.contMDiff_toFun u) (hΘ ψ.contMDiff_invFun u)
    (hR u) (fun q hq => by rw [hs₀ _ hq, mul_zero, ψ.invFun_zero])
    (fun q => Prod.ext rfl (ψ.right_inv _ _)) fun q => Prod.ext rfl (ψ.left_inv _ _) with hΦ
  have hoff : ∀ u, ∀ w ∉ c '' {p | halfLineCoord p.1 ≤ ε}, Φ u w = w := fun u w hw =>
    collarConj_of_notMem_image hci (hR u) hw
  refine ⟨Φ, s, fun u x => (W.orientation.preservesAt_toOrientation_iff _ x).1
    (Orientation.preserves_of_eq_id_off_collar W.orientation.toOrientation (n := ∞) (by simp)
      (Φ u).isLocalDiffeomorph hc.contMDiff.continuous hci (hoff u) x), ?_, ?_, fun u t x => ?_,
        hoff⟩
  · refine continuous_collarConj (Θ := fun u q => (q.1, ψ.toFun (u * s (halfLineCoord q.1)) q.2)) hc
      hci ?_ hR
    have h₁ : Continuous fun z : ℝ × EuclideanHalfSpace 1 × M => z.1 * s (halfLineCoord z.2.1) :=
      continuous_fst.mul (hss.continuous.comp (continuous_halfLineCoord.comp
        (continuous_fst.comp continuous_snd)))
    exact (continuous_fst.comp continuous_snd).prodMk (ψ.contMDiff_toFun.continuous.comp
      (h₁.prodMk (continuous_snd.comp continuous_snd)))
  · simp [hs]
  · exact collarConj_apply hci (fun p => (p.1, ψ.toFun (u * s (halfLineCoord p.1)) p.2)) (t, x)

/-- **A collar that follows a thick box.**  A map that moves the points of the collar over their
bases, and keeps the middle of the tile with the direction of the framing, keeps the middle line of
the box near the boundary with its framing. -/
theorem line_of_collar {i : M → W.W} {A : ℝ × ℝ × ℝ → W.W} {e : Bool} {ε : ℝ}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hcA : ∀ q ∈ tile, ∀ x, i x = face A e q → ∀ t, halfLineCoord t ≤ ε →
      c (t, x) = A (q 0, inward e (halfLineCoord t), q 1))
    {Q : EuclideanSpace ℝ (Fin 2) → M} (hQi : ∀ᶠ q in 𝓝 tileMid, i (Q q) = face A e q)
    {A' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA' : HasMFDerivAt (𝓡 2) (𝓡 2) Q tileMid A') {Φ : W.W → W.W} {σ : ℝ → M → M}
    (hΦ : ∀ t x, Φ (c (t, x)) = c (t, σ (halfLineCoord t) x))
    (hσ : ∀ t, KeepsRay (𝓡 2) (σ t) (Q tileMid) (A' (EuclideanSpace.single 1 1))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : |t - level e| ≤ ε) : Φ (A (mid t)) = A (mid t) ∧
      SameRay ℝ (speed fun z => A (1 / 2, t, z)) (speed fun z => Φ (A (1 / 2, t, z))) := by
  set d : ℝ := |t - level e| with hd
  have hd₀ : 0 ≤ d := abs_nonneg _
  have hdt : inward e d = t := by
    cases e
    · simp [hd, inward, level, abs_of_nonneg ht.1]
    · simp [hd, inward, level, abs_of_nonpos (sub_nonpos.2 ht.2)]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun z => tileMid + z • EuclideanSpace.single 1 1
  have hγ₀ : ∀ z, γ z 0 = 1 / 2 := fun z => by simp [γ, tileMid]
  have hγ₁ : ∀ z, γ z 1 = z := fun z => by simp [γ, tileMid]
  have hγm : γ 0 = tileMid := by simp [γ]
  have hγc : Tendsto γ (𝓝 0) (𝓝 tileMid) := by
    rw [← hγm]
    exact (by fun_prop : Continuous γ).continuousAt
  have hγ : ∀ᶠ z in 𝓝 0, A (1 / 2, t, z) = c (halfLineMk d, Q (γ z)) := by
    filter_upwards [hγc.eventually hQi, Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos]
      with z hz hz₁
    rw [hcA (γ z) ⟨by rw [hγ₀]; norm_num, by rw [hγ₁]; exact hz₁⟩ _ hz _
      (by rwa [halfLineCoord_mk_of_nonneg hd₀]), halfLineCoord_mk_of_nonneg hd₀, hdt, hγ₀, hγ₁]
  obtain ⟨hψm, D, hD, l, hl, hDl⟩ := hσ d
  have hΦc' : ∀ᶠ z in 𝓝 0, Φ (A (1 / 2, t, z)) = c (halfLineMk d, σ d (Q (γ z))) :=
    hγ.mono fun z hz => by rw [hz, hΦ, halfLineCoord_mk_of_nonneg hd₀]
  refine ⟨hΦc'.self_of_nhds.trans (by rw [hγm, hψm, ← hγm]; exact hγ.self_of_nhds.symm), ?_⟩
  let G : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (halfLineMk d, x)) (Q tileMid)
  have hG : HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (halfLineMk d, x)) (Q tileMid) G :=
    ((hc.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)).hasMFDerivAt
  let γ' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 1 1)
  have hγ' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) γ 0 γ' := (γ'.hasFDerivAt.const_add tileMid).hasMFDerivAt
  have hQγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (Q ∘ γ) 0 (A'.comp γ') :=
    HasMFDerivAt.comp 0 (by rw [hγm]; exact hA') hγ'
  have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z => A (1 / 2, t, z)) 0
      (G.comp (A'.comp γ')) :=
    (HasMFDerivAt.comp (f := Q ∘ γ) (g := fun x => c (halfLineMk d, x)) 0
      (by rw [comp_apply, hγm]; exact hG) hQγ).congr_of_eventuallyEq hγ
  have h₂ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z => Φ (A (1 / 2, t, z))) 0
      (G.comp (D.comp (A'.comp γ'))) :=
    (HasMFDerivAt.comp (f := σ d ∘ Q ∘ γ) (g := fun x => c (halfLineMk d, x)) 0
      (by rw [comp_apply, comp_apply, hγm, hψm]; exact hG)
        (HasMFDerivAt.comp (f := Q ∘ γ) 0 (by rw [comp_apply, hγm]; exact hD)
          hQγ)).congr_of_eventuallyEq hΦc'
  have hγ'₁ : γ' 1 = EuclideanSpace.single 1 1 := by simp [γ']
  have h₃ : speed (fun z => Φ (A (1 / 2, t, z))) = l • speed fun z => A (1 / 2, t, z) :=
    calc speed (fun z => Φ (A (1 / 2, t, z)))
      _ = G (D (A' (γ' 1))) := DFunLike.congr_fun h₂.mfderiv (1 : ℝ)
      _ = l • G (A' (γ' 1)) := by rw [hγ'₁, hDl, map_smul]
      _ = l • speed fun z => A (1 / 2, t, z) :=
        congrArg (l • ·) (DFunLike.congr_fun h₁.mfderiv (1 : ℝ)).symm
  rw [h₃]
  exact SameRay.sameRay_pos_smul_right _ hl

end FurtherTheorems.GraphHQFT.Thickening

end
