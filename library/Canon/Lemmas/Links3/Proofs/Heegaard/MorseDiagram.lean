import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Orbits
import Canon.Lemmas.Links2.Proofs.Manifold.HandleOrder
import Canon.Lemmas.Links2.Proofs.Morse.SelfIndexing
import Canon.Lemmas.Links3.Proofs.Dynamics.StableSet
import Canon.Lemmas.Links3.Proofs.Heegaard.KnotDiagram
import Canon.Published3.HeegaardDiagram.MorseDiagram

/-!
# Diagrams read off from a Morse function: the notion of the proofs and the official one

In the proofs a diagram lies on an abstract oriented surface, and it is read off from a
self-indexing Morse function and a gradient-like field if a map places its surface as the level
`3 / 2` of the function. The official notion `Published3.HeegaardDiagram.IsMorseDiagram` speaks of
circles and points in the manifold and not of orientations. When the surface is placed as the level,
with its orientation, the two notions say the same of the circles and base points.

The official field has rate two in the Morse charts, the field of the proofs has rate one.

## Main result

* `Published3.Links.MorseDiagram.isMorseDiagram_iff`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MorseDiagram

open Canon Canon.Floer.Heegaard Dynamics

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {M : ClosedOrientedManifold 3} {f : M.carrier → ℝ}
  {X : M.carrier → EuclideanSpace ℝ (Fin 3)}

/-- Twice a smooth field is smooth. -/
theorem contMDiff_of_half (hX : IsGradientLike f fun x => (2⁻¹ : ℝ) • X x) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier) :=
  (ContMDiff.const_smul_section (a := (2 : ℝ)) hX.1).congr fun x =>
    congrArg _ (smul_inv_smul₀ (two_ne_zero' ℝ) (X x)).symm

/-- The orbits of half the field that come from `p` form the unstable set of `p`. -/
theorem exists_half_unstable_iff (hX : IsGradientLike f fun x => (2⁻¹ : ℝ) • X x)
    {x p : M.carrier} : (∃ γ : ℝ → M.carrier, IsMIntegralCurve (I := 𝓡 3) γ
      (fun x => (2⁻¹ : ℝ) • X x) ∧ γ 0 = x ∧ Tendsto γ atBot (𝓝 p)) ↔
      x ∈ unstableSet (I := 𝓡 3) X univ p := by
  have hX' := contMDiff_of_half hX
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX'
  have e := StableSet.unstableIn_eq (fun _ : M.carrier => 1) X p
  simp only [zero_lt_one, ofPred_true] at e
  rw [KnotDiagram.exists_isMIntegralCurve_iff hX
    (_root_.Manifold.isFlowOf_halfSpeed hX' hφ.map_zero hφ.isIntegralCurve), ← e,
    Sutured.mem_unstableIn_iff hX' hφ]
  simpa using _root_.Manifold.tendsto_halfSpeed_atBot_iff

/-- The orbits of half the field that run to `p` form the stable set of `p`. -/
theorem exists_half_stable_iff (hX : IsGradientLike f fun x => (2⁻¹ : ℝ) • X x)
    {x p : M.carrier} : (∃ γ : ℝ → M.carrier, IsMIntegralCurve (I := 𝓡 3) γ
      (fun x => (2⁻¹ : ℝ) • X x) ∧ γ 0 = x ∧ Tendsto γ atTop (𝓝 p)) ↔
      x ∈ stableSet (I := 𝓡 3) X univ p := by
  have hX' := contMDiff_of_half hX
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX'
  have e := StableSet.stableIn_eq (fun _ : M.carrier => 1) X p
  simp only [zero_lt_one, ofPred_true] at e
  rw [KnotDiagram.exists_isMIntegralCurve_iff hX
    (_root_.Manifold.isFlowOf_halfSpeed hX' hφ.map_zero hφ.isIntegralCurve), ← e,
    Sutured.mem_stableIn_iff hX' hφ]
  simpa using _root_.Manifold.tendsto_halfSpeed_atTop_iff

variable {H : PointedHeegaardDiagram} {ι : H.surface → M.carrier}
  {α β : Fin (H.genus + H.numBasepoints - 1) → Circle → M.carrier}

/-- **The diagrams read off from a Morse function** in the proofs are the official ones: the surface
of the diagram is placed as the level `3 / 2`, oriented as the boundary of the part below it, and
the images of the circles and base points are an official diagram of the function and the field. -/
theorem isMorseDiagram_iff (hα : ∀ i, IsEmbedding (α i)) (hβ : ∀ i, IsEmbedding (β i))
    (hα' : ∀ i, range (α i) = ι '' H.curves.alpha i)
    (hβ' : ∀ i, range (β i) = ι '' H.curves.beta i) :
    H.IsMorseDiagram M f (fun x => (2⁻¹ : ℝ) • X x) ι ↔
      (Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι ∧ range ι = f ⁻¹' {3 / 2} ∧
        ∀ y, PreservesOrientation
          (normalFirstMap (𝓡 3) (𝓡 2) ι y ((2⁻¹ : ℝ) • X (ι y))).toLinearMap
          (prodOrientation realOrientation (H.orientation.orient y)) (M.orientation.orient (ι y))) ∧
      Published3.HeegaardDiagram.IsMorseDiagram f X H.genus H.numBasepoints α β
        (ι ∘ H.curves.base) := by
  have hidx (hf : IsSelfIndexing 3 f) {i : ℕ} {r : ℝ} (hi : (i : ℝ) = r) (p : M.carrier) :
      (_root_.Manifold.IsCriticalPoint (𝓡 3) f p ∧ _root_.Manifold.morseIndexB (𝓡 3) f p = i) ↔
        IsCriticalPoint (𝓡 3) f p ∧ f p = r := and_congr_right fun hp => by
    rw [(Published2.Links.Morse.isSelfIndexing_iff.1 hf).apply_eq p hp, ← hi, Nat.cast_inj]
  have h0' : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  have h1' : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  have h2' : ((2 : ℕ) : ℝ) = 2 := Nat.cast_ofNat
  have h3' : ((3 : ℕ) : ℝ) = 3 := Nat.cast_ofNat
  constructor
  · intro hM
    have hpt := KnotDiagram.isPointedHeegaardDiagram hM hα hα' hβ hβ' H.base_mem_complement
      H.existsUnique_base_alpha H.existsUnique_base_beta
    obtain ⟨hf, hX, hι, hr, ho, h0, h3, ⟨p, hp⟩, q, hq⟩ := hM
    refine ⟨⟨hι, hr, ho⟩, Published2.Links.Manifold.isPseudoGradient_iff.2 ⟨hf.1, hX⟩,
      (Published2.Links.Morse.isSelfIndexing_iff.1 hf).apply_eq,
      (Nat.card_congr (.subtypeEquivRight (hidx hf h0'))).trans h0,
      (Nat.card_congr (.subtypeEquivRight (hidx hf h3'))).trans h3, hpt,
      ⟨p.trans (.subtypeEquivRight fun x => (hidx hf h1' x).symm), fun i => ?_⟩,
      ⟨q.trans (.subtypeEquivRight fun x => (hidx hf h2' x).symm), fun i => ?_⟩⟩
    · rw [hα', hp, hr]
      exact Set.ext fun x => and_congr_right fun _ => exists_half_unstable_iff hX
    · rw [hβ', hq, hr]
      exact Set.ext fun x => and_congr_right fun _ => exists_half_stable_iff hX
  · rintro ⟨⟨hι, hr, ho⟩, hD⟩
    obtain ⟨hf, hX⟩ := Published2.Links.Manifold.isPseudoGradient_iff.1 hD.isPseudoGradient
    have hf : IsSelfIndexing 3 f := Published2.Links.Morse.isSelfIndexing_iff.2
      ⟨hf.1, hD.isPseudoGradient.isMorseFunction.nondegenerate, hD.eq_morseIndex⟩
    obtain ⟨p, hp⟩ := hD.lower
    obtain ⟨q, hq⟩ := hD.upper
    refine ⟨hf, hX, hι, hr, ho,
      (Nat.card_congr (.subtypeEquivRight (hidx hf h0'))).symm.trans hD.ncard_zero,
      (Nat.card_congr (.subtypeEquivRight (hidx hf h3'))).symm.trans hD.ncard_three,
      ⟨p.trans (.subtypeEquivRight (hidx hf h1')), fun i => ?_⟩,
      ⟨q.trans (.subtypeEquivRight (hidx hf h2')), fun i => ?_⟩⟩
    · rw [← hα', hp, hr]
      exact Set.ext fun x => and_congr_right fun _ => (exists_half_unstable_iff hX).symm
    · rw [← hβ', hq, hr]
      exact Set.ext fun x => and_congr_right fun _ => (exists_half_stable_iff hX).symm

end Published3.Links.MorseDiagram
