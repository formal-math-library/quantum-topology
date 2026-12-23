/-
Diagrams read on nodes with the lower side of a node of a Morse function.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.MoveCut
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.HollowBall
import Canon.Lemmas.HandleCalculus.Proofs.Morse.OrderedValues
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Side
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.SpatialDiagram
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Unlink
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.LevelCopy
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Ambient
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Value
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.HollowLevel
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.PoleChoice
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Pair

/-!
# Nodes over hollow balls are read

On a connected closed oriented four-manifold the lower side of a node of a Morse function is a
hollow ball, whose boundary is surgery with framings zero on round circles.  So every regular node
with this lower side and level has a diagram with the round circles as its dots.

## Main results

* `HandleCalculus.exists_isSurgeryGluing_level`: the level is surgery on round circles;
* `HandleCalculus.exists_isReading_of_sameLow`: a diagram is read on the node.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology Real
open Canon (IsMorseFunction ClosedOrientedManifold SpatialFramedLink SphereThree toSphereThree
  FramedLink IsFlowCut IsLinearZero)
open Kirby (hollowBall openSqueezedHollow squeezedHollow stretchSq secondCoord)
open HandleCalculus.HollowModel (hollowFun openHollow)
open HandleCalculus.HollowCut (cutFun IsCutData)

namespace HandleCalculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M]

/-- The open hollow ball of radius one is the open hollow ball of the defining functions. -/
theorem openSqueezedHollow_one_subset {k : ℕ} {c : Fin k → ℂ} {ε : ℝ} (hε : 0 < ε) :
    openSqueezedHollow c ε 1 ⊆ openHollow c ε := by
  rintro q ⟨h1, h2⟩ (_ | i)
  · simp only [hollowFun, sub_neg]
    simpa [stretchSq, Kirby.norm_sq_eq_add] using h1
  · simp only [hollowFun, sub_neg]
    exact pow_lt_pow_left₀ (h2 i) hε.le two_ne_zero

omit [T2Space M] in
/-- The field of a low region increases the defining functions of the hollow ball where they
vanish. -/
theorem hollowFun_rate_pos {o : Manifold.Orientation (𝓡 4) M} {f : M → ℝ} {φ : ℝ → M → M}
    {a : ℝ} {k : ℕ} {c : Fin k → ℂ} {ε : ℝ} {Φ : E4 → M} {U U' : Set E4} {e : M → E4}
    {Y : M → E4} (hR : Kirby.IsLowRegion o f φ a c ε Φ U) (hφ : Canon.IsFlowOf φ Y)
    (hg : IsInverseNhds 4 Φ (hollowBall (range c) ε) U' e) {q : E4}
    (hq : q ∈ hollowBall (range c) ε) {b : Option (Fin k)} (hb : hollowFun c ε b q = 0) :
    0 < fderiv ℝ (hollowFun c ε b) q (hg.pull Y q) := by
  have hε := hR.config.2.1
  have hq1 : q ∈ squeezedHollow c ε 1 := by rwa [Kirby.squeezedHollow_one]
  have hqU := hR.hollow_subset hq1
  have hqU' := hg.subset hq
  have he : e (Φ q) = q := hg.leftInvOn hqU'
  set G := hollowFun c ε b
  have hG : DifferentiableAt ℝ G q :=
    (HollowModel.contDiff_hollowFun b).differentiable (by simp) q
  have hu : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (G ∘ e) (Φ q) :=
    (show MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) G (e (Φ q)) from he.symm ▸ hG.mdifferentiableAt).comp
      (Φ q) (hg.mdifferentiableAt_inv hqU')
  have hd : HasDerivAt (fun t => G (e (φ t (Φ q)))) (fderiv ℝ G q (hg.pull Y q)) 0 := by
    have h0 := (show MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (G ∘ e) (φ 0 (Φ q)) by
      rwa [hφ.map_zero]).hasMFDerivAt.comp 0 (hφ.isIntegralCurve (Φ q) 0)
    have h1 : HasFDerivAt (fun s => G (e (φ s (Φ q))))
        ((Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) (G ∘ e) (φ 0 (Φ q))).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (φ 0 (Φ q))))) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 h0
    refine h1.hasDerivAt.congr_deriv ?_
    rw [IsInverseNhds.pull, ← hg.differential_comp hqU' hG, hφ.map_zero]
    simp
  -- the two inverses agree near the image
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), invFunOn Φ U (φ t (Φ q)) = e (φ t (Φ q)) := by
    have hc : Tendsto (fun t => φ t (Φ q)) (𝓝 0) (𝓝 (Φ q)) := by
      have h0 : Continuous fun t => φ t (Φ q) :=
        hφ.continuous.comp (continuous_id.prodMk continuous_const)
      simpa [hφ.map_zero] using h0.tendsto 0
    have h2 : ∀ᶠ x in 𝓝 (Φ q), invFunOn Φ U x = e x := by
      filter_upwards [hg.isOpen_image.mem_nhds (mem_image_of_mem Φ hqU'),
        (hg.mdifferentiableAt_inv hqU').continuousAt.preimage_mem_nhds
          (he.symm ▸ hR.isOpen.mem_nhds hqU)] with x hx hxU
      obtain ⟨p, hp, rfl⟩ := hx
      have hep : e (Φ p) = p := hg.leftInvOn hp
      rw [mem_preimage, hep] at hxU
      rw [hep, hR.injOn.leftInvOn_invFunOn hxU]
    exact hc.eventually h2
  rcases b with _ | i
  · have hn : stretchSq 1 q = 1 := by
      have hb' : ‖q‖ ^ 2 = 1 := sub_eq_zero.1 hb
      simpa [stretchSq, Kirby.norm_sq_eq_add] using hb'
    obtain ⟨d, hd0, hdd⟩ := hR.outward 1 ⟨one_pos, le_rfl⟩ q hq1 hn
    have h3 : HasDerivAt (fun t => G (e (φ t (Φ q)))) d 0 := by
      refine (hdd.sub_const 1).congr_of_eventuallyEq (hev.mono fun t ht => ?_)
      simp [G, hollowFun, ← ht, stretchSq, Kirby.norm_sq_eq_add]
    exact hd.unique h3 ▸ hd0
  · have hn : ‖secondCoord q - c i‖ = ε := by
      exact ((pow_left_inj₀ hε.le (norm_nonneg _) two_ne_zero).1 (sub_eq_zero.1 hb)).symm
    obtain ⟨d, hd0, hdd⟩ := hR.inward q hq1 i hn
    have h3 : HasDerivAt (fun t => G (e (φ t (Φ q)))) (-d) 0 := by
      refine (hdd.const_sub (ε ^ 2)).congr_of_eventuallyEq (hev.mono fun t ht => ?_)
      simp [G, hollowFun, ← ht]
    exact hd.unique h3 ▸ neg_pos.2 hd0

variable [CompactSpace M] [ConnectedSpace M] {f : M → ℝ}

/-- On a connected closed oriented four-manifold the level of a node with the lower side and the
level of a node of a Morse function is surgery with framings zero on round circles. -/
theorem exists_isSurgeryGluing_level (hf : IsMorseFunction (𝓡 4) f) {N N₀ : Cerf.Node M}
    (hN₀ : Cerf.IsNodeOf f N₀) (hN : N.IsRegular) (hlow : N.low = N₀.low)
    (hlev : N.level = N₀.level) (o : Manifold.Orientation (𝓡 4) M) :
    ∃ (Y : ClosedOrientedManifold 3) (j : Y.carrier → M) (k : ℕ) (A : E4 ≃ₗᵢ[ℝ] E4)
      (c : Fin k → ℂ) (δ : ℝ) (hC : IsCircleSystem A c δ) (ψ : SphereThree → Y.carrier)
      (σ : Fin k → ℝ × ℂ → Y.carrier), IsLevelCopy N o Y j ∧
        (roundFramedLink hC).toLink.IsSurgeryGluing Y.orientation (roundTube A c δ) ψ σ := by
  obtain ⟨g, V, φ, b, k, c, ε, Φ, U, hO, -, -, hcut₀, hR⟩ := hN₀.exists_hollowBall hf o
  have hε := hR.config.2.1
  have hH : hollowBall (range c) ε ⊆ U := Kirby.squeezedHollow_one (c := c) ▸ hR.hollow_subset
  have hsub : openHollow c ε ⊆ hollowBall (range c) ε := fun q hq =>
    (HollowModel.mem_hollowBall_iff hε).2 fun a => (hq a).le
  obtain ⟨U', e, hI⟩ := exists_inverse_nhds (f := Φ) (Kirby.isCompact_hollowBall (range c) ε)
    (fun p hp => (hR.localDiffeo p (hH hp)).contMDiffAt)
    (fun p hp => ((hR.localDiffeo p (hH hp)).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (hR.injOn.mono hH)
  have hV := hO.isGradientLike.1
  obtain ⟨μ, ν, ρ, ℓ, h, F, Z, hcut, -, -, hh, -, -, hle, hzero, heq, -, -, hrate, hgood, -, -⟩ :=
    exists_sideModel hR.config hR.injective hI hV
      (fun q hq a ha => hollowFun_rate_pos hR hO.isFlow hI hq ha)
      (ρ₀ := 0) (ν₀ := ε ^ 2 + 1) one_pos (lt_add_one _)
  have hin : ∀ q, cutFun c μ ν ρ q ≤ 0 → q ∈ openHollow c ε := fun q hq a => by
    have h' := hcut.setOf_le_subset hq
    rcases a with _ | i
    · simp only [hollowFun, sub_neg]
      exact (sq_lt_one_iff₀ (norm_nonneg _)).2 h'.1
    · simp only [hollowFun, sub_neg]
      exact pow_lt_pow_left₀ (h'.2 i) hε.le two_ne_zero
  have hh' : IsFlowCut V h := ⟨hh, hrate⟩
  -- both cuts have the same zeros of the field below
  have hdiv : ∀ p, V p = 0 → (N₀.cut p < 0 ↔ h p < 0) := fun p hp => by
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · obtain ⟨t, -, q, hq, hqp⟩ := hR.backward 1 ⟨one_pos, le_rfl⟩ p hlt.le
      rw [hO.isFlow.eq_self_of_field_eq_zero hV hp] at hqp
      subst hqp
      have hqo := openSqueezedHollow_one_subset hε hq
      have hneg : cutFun c μ ν ρ q < 0 := not_le.1 fun h0 => (hgood q hqo h0).ne' (by
        rw [IsInverseNhds.pull, hp, map_zero, map_zero])
      exact lt_of_eq_of_lt ((heq q hneg.le).1.self_of_nhds) hneg
    · obtain ⟨q, hq, rfl⟩ : p ∈ Φ '' {q | cutFun c μ ν ρ q ≤ 0} := hle ▸ hlt.le
      exact hR.below q (hH (hsub (hin q hq)))
  -- the copy of the level of the cut, carried to the level of the node
  let N₁ : Cerf.Node M := ⟨h, 0, fun i => i.elim0⟩
  have hN₁ : N₁.IsRegular := Trisect.isRegular_node_of_isFlowCut hh'
  obtain ⟨Y, j, hj⟩ := exists_isLevelCopy hN₁ o
  obtain ⟨χ, Z', -, hχ, hz₁, hn₁, -⟩ := Cerf.exists_flow_crossPoint
    (isPseudoGradient_of_isGradientLike hO.isGradientLike) hO.isMorse hO.isFlow hh' hcut₀ hdiv
  have hflow : Cerf.IsFlowMap (χ 1) := Cerf.IsFlowMap.step (ψ := id) .id hχ
  have hbij := Canon.IsIsotopicToIdIn.bijective hflow
  have himage : ∀ {s : Set M} {t : Set M}, (∀ x, χ 1 x ∈ t ↔ x ∈ s) → χ 1 '' s = t := fun hst => by
    rw [← show χ 1 ⁻¹' _ = _ from Set.ext hst, image_preimage_eq _ hbij.2]
  have hjN := hj.map hN₁ hN (Canon.IsIsotopicToIdIn.contMDiff hflow) hbij.1 (hflow.preserves o)
    (himage fun x => by rw [hlow]; exact hn₁ x) (himage fun x => by rw [hlev]; exact hz₁ x)
  -- the pole and the surgery
  obtain ⟨A, hA, hp, -⟩ := exists_pole (m := 0) hcut (fun i => i.elim0) fun i => i.elim0
  have hU : ∀ p, cutFun c μ ν ρ p = 0 → p ∈ U := fun p hp0 => hH (hsub (hin p hp0.le))
  obtain ⟨ψ, σ, hgl, -⟩ := exists_isSurgeryGluing_of_cutFun (g := Φ) hN₁ hj hcut
    (hR.injOn.mono hU) (fun p hp0 => hR.localDiffeo p (hU p hp0))
    (fun p hp0 => hR.oriented p (hU p hp0)) hzero (fun p hp0 => (heq p hp0.le).1) hA
    fun i => (hp i).le
  exact ⟨Y, χ 1 ∘ j, k, A, _, _, _, ψ, σ, hjN, hgl⟩

/-- **Nodes over hollow balls are read**: on a connected closed oriented four-manifold a diagram
is read on every regular node with the lower side and the level of a node of a Morse function. -/
theorem exists_isReading_of_sameLow (hf : IsMorseFunction (𝓡 4) f) {N N₀ : Cerf.Node M}
    (hN₀ : Cerf.IsNodeOf f N₀) (hN : N.IsRegular) (hlow : N.low = N₀.low)
    (hlev : N.level = N₀.level) (o : Manifold.Orientation (𝓡 4) M) :
    ∃ D : KirbyDiagram, IsReading N o D := by
  obtain ⟨Y, j, k, A, c, δ, hC, ψ, σ, hj, g⟩ := exists_isSurgeryGluing_level hf hN₀ hN hlow hlev o
  obtain ⟨T, hTb, hT⟩ := hj.exists_isFramedLinkBand hN
  let L : FramedLink (𝓡 3) Y.carrier := ⟨N.count, T, hTb⟩
  obtain ⟨D, -, g', -, hoff⟩ := g.exists_general_position (n := 0) (σ := fun i => i.elim0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩ L
  obtain ⟨R, ι, hd, hR⟩ := exists_framedLink_tangentMap_eq g' L hoff
  set F := roundFramedLink hC
  set G := Canon.Skein.WritheForm.toSpatial R
  have hd' : Disjoint G.toFramedLink.image F.toFramedLink.image :=
    (image_toFramedLink F).symm ▸ hd
  have hp : IsPairPresentation Y T F G ι :=
    ⟨hd', _, D ∘ ψ, fun i => D ∘ σ i, hasTubeFramings_roundTube hC, g',
      fun i t => (hR i t).symm⟩
  have hFG : F.IsApart G := isApart_of_disjoint hd'.symm
  obtain ⟨Δ, hΔ⟩ := exists_discs_of_sublink_eq (L' := (pairLink hFG).toLink)
    (exists_discs_roundFramedLink hC) (Fin.castAddEmb G.numComponents)
    (Knot.Link.ext fun i t =>
      congrArg Knot.stereoInv (congrFun (SpatialFramedLink.join_curve_left hFG i) _))
  refine ⟨_, isReading_pairDiagram hj hT hp (linkingMatrix_roundFramedLink hC) hFG ⟨Δ, ?_⟩⟩
  have hs : pairDots hFG = Fin.castAddEmb G.numComponents '' univ := by
    ext i
    exact ⟨fun hi => ⟨⟨i.val, hi⟩, trivial, Fin.ext rfl⟩, fun ⟨l, _, hl⟩ => hl ▸ l.isLt⟩
  rwa [hs]

end HandleCalculus

end
