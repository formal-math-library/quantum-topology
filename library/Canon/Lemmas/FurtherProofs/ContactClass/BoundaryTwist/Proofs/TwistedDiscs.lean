/-
The last circles of a twisted frame bound discs.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.FrameAxes
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.CoreValues
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.CrossingDegrees
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.MiddleCurve
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.MovedSystem
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.TwistedCurve
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.RadiusCrossing

/-!
# Twisted frames

The surface of a turned two-handle triple carries the frame of a surgery triangle whose meridian is
the framing of the knot and whose longitude is the dual circle, turned once along the framing.  For
the binding of an open book with one more twist along the boundary the longitude bounds a disc in
the manifold of the old open book, and the middle curve one in that of the new open book.

## Main definition

* `FurtherProofs.ContactClass.IsTwistedFrame`

## Main results

* `FurtherProofs.ContactClass.IsTwistedFrame.boundsDiscIn_longitude`
* `FurtherProofs.ContactClass.IsTwistedFrame.boundsDiscIn_middle`
-/

open Set Function Topology HeegaardFloer FloerAnalysis FloerAnalysis.Surgery VanKampen
open FloerAnalysis.Isotopy (IsBand)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open DualCore

/-- The frame `F` is *twisted* for the circles `b` and `c`: its tunnels are the circles `b` but for
`b i`, its meridian is `b i`, and its longitude is `c k`, turned once along `b i` against the
direction of the core of the positive band `G`. -/
structure IsTwistedFrame {S ι : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    (b c : ι → Circle → S) (F : TriangleFrame S t) (i k : ι) (G : ℝ × ℝ → S) (γ : Circle → S)
    (s₀ δ : ℝ) (χ : ℝ → ℝ) : Prop where
  /-- The tunnels are the other circles. -/
  tunnel : ∀ j, ∃ l ≠ i, range (graphCircle (F.band j) 0) = range (b l)
  /-- The meridian is the special circle. -/
  meridian : range (graphCircle F.meridianChart 0) = range (b i)
  /-- The special circle has a band. -/
  isBand : IsBand G
  /-- The band is positive. -/
  pos : ∀ p : ℝ × ℝ, |p.2| < 1 →
    0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((0 : ℝ), (1 : ℝ)))
  /-- The special circle is the core of the band. -/
  core : range (graphCircle G 0) = range (b i)
  /-- The dual circle. -/
  radius : range γ = range (c k)
  /-- The dual circle is a radius of the band. -/
  isBandRadius : IsBandRadius G γ s₀
  /-- The turn is a shift of the band. -/
  isShift : IsShift δ χ
  /-- The turn fixes the low half of the band. -/
  shift_of_nonpos : ∀ r ≤ 0, χ r = 0
  /-- The turn is one full turn backwards. -/
  shift_of_ge : ∀ r, δ ≤ r → χ r = -(2 * π)
  /-- The longitude is the turned circle. -/
  longitude : range (graphCircle F.longitudeChart 0) = range (bandShift G χ ∘ γ)

section Triple

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {W : BasedCobordism X X₀} {c : X.carrier × unitInterval → W.bordism.carrier}
  {h : W.IsTwoHandle T c} {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J}
  {t : ℕ} {F : TriangleFrame D₀.Surface t} {i k : Fin (D₀.genus + 1 - 1)} {G : ℝ × ℝ → D₀.Surface}
  {γ : Circle → D₀.Surface} {s₀ δ : ℝ} {χ : ℝ → ℝ}

/-- The circles of a triple with the core and the radius of a twisted frame as special circles. -/
theorem IsTwistedFrame.exists_isCoreSystem
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ) :
    ∃ (n : ℕ) (b g : Fin (n + 1) → C(Circle, D₀.Surface)), IsCoreSystem σ b g ∧ ⇑(b 0) = γ ∧
      ⇑(g 0) = coreFrom G s₀ ∧ crossingSign (b 0) (g 0) 1 1 = -1 := by
  obtain ⟨n, b, g, hs⟩ := DualCore.exists_isCoreSystem σ
  have hG := hF.isBand
  have hγ := hF.isBandRadius
  have h0 : IsShift 0 (0 : ℝ → ℝ) := ⟨zero_lt_one, contDiff_const, fun _ _ => ⟨0, by simp⟩⟩
  have hid : bandShift G 0 ∘ γ = γ := funext fun u =>
    hG.bandShift_eq_self h0 fun p hp => absurd hp (abs_nonneg _).not_gt
  have hmeet : ∀ s u, coreFrom G s₀ s = γ u ↔ s = 1 ∧ u = 1 := fun s u => by
    rw [← coreFrom_eq_twisted_iff hG hγ (χ := 0) rfl, hid]
  have hpos := im_coreFrom_twisted_pos hG hF.pos hγ h0 rfl
  rw [hid] at hpos
  have hsign : crossingSign γ (coreFrom G s₀) 1 1 = -1 := by
    have : ((starRingEnd ℂ) (velocity γ 1) * velocity (coreFrom G s₀) 1).im < 0 := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hpos ⊢
      linarith
    rw [crossingSign, sign_neg this]
    rfl
  have hcore : range (coreFrom G s₀) = range (D₀.upper i) := (range_coreFrom hG).trans hF.core
  obtain ⟨t₀, ht₀⟩ := hcore.subset (mem_range_self 1)
  obtain ⟨s₁, hs₁⟩ := hF.radius.subset (mem_range_self 1)
  obtain ⟨hb, hg⟩ := hs.range_eq_of_crossing (i := i) (k := k) (s₀ := s₁) (t₀ := t₀)
    (by rw [ht₀, hs₁, (hmeet 1 1).2 ⟨rfl, rfl⟩]) fun s hs => by
      obtain ⟨u, hu⟩ := hF.radius.superset (mem_range_self s)
      obtain ⟨v, hv⟩ := hcore.superset hs
      refine (σ.third_isSmoothEmbedding k).isEmbedding.injective ?_
      rw [hs₁, ← hu, ((hmeet v u).1 (hv.trans hu.symm)).2]
  let β : C(Circle, D₀.Surface) := ⟨γ, hγ.isSmoothEmbedding.isEmbedding.continuous⟩
  let κ : C(Circle, D₀.Surface) :=
    ⟨coreFrom G s₀, (isSmoothEmbedding_coreFrom hG).isEmbedding.continuous⟩
  refine ⟨n, _, _, hs.update (β := β) (κ := κ) hγ.isSmoothEmbedding (isSmoothEmbedding_coreFrom hG)
    (hF.radius.trans hb.symm) (hcore.trans hg.symm)
    (fun s u => eq_comm.trans ((hmeet u s).trans and_comm)) (hsign.trans_ne (by simp)), ?_, ?_, ?_⟩
  · rw [Function.update_self]
    rfl
  · rw [Function.update_self]
    rfl
  · rw [Function.update_self, Function.update_self]
    exact hsign

/-- The longitude of a twisted frame is parametrised by the turned circle, its meridian by the core,
in directions of which just one is reversed. -/
theorem IsTwistedFrame.exists_degrees (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ) :
    ∃ ρ ρ' : C(Circle, Circle),
      graphCircle F.longitudeChart 0 = (bandShift G χ ∘ γ) ∘ ρ ∧
      graphCircle F.meridianChart 0 = coreFrom G s₀ ∘ ρ' ∧ ρ 1 = 1 ∧ ρ' 1 = 1 ∧
      (Circle.degree ρ = 1 ∨ Circle.degree ρ = -1) ∧ Circle.degree ρ' = -Circle.degree ρ := by
  obtain ⟨hS, -⟩ := σ.surfaceEquiv.2.2.2.2.1.1
  have : CompactSpace D₀.Surface := hS.compactSpace
  have hG := hF.isBand
  have hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (bandShift G χ ∘ γ) :=
    hF.isBandRadius.isSmoothEmbedding.diffeomorph_comp (hG.shiftDiffeomorph hF.isShift)
  have hκ := isSmoothEmbedding_coreFrom (s₀ := s₀) hG
  obtain ⟨ρ, hρ⟩ := Manifold3.exists_circle_reparametrisation
    (isSmoothEmbedding_longitude F).isEmbedding hδ.isEmbedding hF.longitude
  obtain ⟨ρ', hρ'⟩ := Manifold3.exists_circle_reparametrisation
    F.isSmoothEmbedding_meridianChart.isEmbedding hκ.isEmbedding
    (hF.meridian.trans (hF.core.symm.trans (range_coreFrom hG).symm))
  obtain ⟨h1, h2, h3⟩ := degree_mul_degree_eq hκ hδ (isSmoothEmbedding_longitude F)
    F.isSmoothEmbedding_meridianChart
    (coreFrom_eq_twisted_iff hG hF.isBandRadius (hF.shift_of_nonpos 0 le_rfl))
    (im_coreFrom_twisted_pos hG hF.pos hF.isBandRadius hF.isShift (hF.shift_of_nonpos 0 le_rfl))
    (longitude_eq_meridian_iff F) (im_longitude_meridian_pos F) (ρ := ρ) (ρ' := ρ')
    (fun z => (hρ z).symm) (fun z => (hρ' z).symm) hF.longitude
  refine ⟨ρ, ρ', funext fun z => (hρ z).symm, funext fun z => (hρ' z).symm, h1, h2,
    Circle.degree_homeomorph ρ, ?_⟩
  rcases Circle.degree_homeomorph ρ with h4 | h4 <;> rw [h4] at h3 ⊢ <;> linarith

/-- **The middle curve bounds a disc** in the manifold of the knot. -/
theorem IsTwistedFrame.boundsDiscIn_middle
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hr : ε ≤ F.radius) :
    MOV.BoundsDiscIn D.upperBody (surfaceMap σ ∘ F.middleSystem hε hε'.le (Fin.last t)) := by
  obtain ⟨n, b, g, hs, hb, hg, -⟩ := hF.exists_isCoreSystem
  obtain ⟨ρ, ρ', hl, hm, h1, h1', hd, hd'⟩ := hF.exists_degrees
  have hG := hF.isBand
  have hj : Continuous (surfaceMap σ) := isEmbedding_surfaceMap.continuous
  have hjU : ∀ x, surfaceMap σ x ∈ D.upperBody := fun x =>
    (range_surfaceMap.subset (mem_range_self x)).2
  have hmid := (F.isSmoothEmbedding_middleSystem hε hε' hr (Fin.last t)).isEmbedding.continuous
  obtain ⟨H, _, Φ, hΦ, hdisc⟩ := exists_cocycle_boundsDiscIn (A := D.upperBody)
    ⟨surfaceMap σ ∘ F.middleSystem hε hε'.le (Fin.last t), hj.comp hmid⟩ fun z => hjU _
  refine hdisc ?_
  have hΦS := hΦ.comap_of_mapsTo hj (s' := univ) fun x _ => hjU x
  have hγc := hF.isBandRadius.isSmoothEmbedding.isEmbedding.continuous
  have hκc := (isSmoothEmbedding_coreFrom (s₀ := s₀) hG).isEmbedding.continuous
  have e1 := circleValue_bandShift hΦS hG hF.isBandRadius (c := coreFrom G s₀) (coreFrom_exp hG)
    hF.isShift hF.shift_of_nonpos hF.shift_of_ge
  have e2 : circleValue Φ (surfaceMap σ ∘ γ) = 1 := by
    obtain ⟨f, hf, hfU, -, hfb⟩ := hs.exists_disc
    exact circleValue_eq_one hΦ ⟨⟨f, hf.continuous⟩, hfU, fun z u hz => by
      rw [comp_apply, ← hb]
      exact hfb z u hz⟩
  rw [circleValue_map hj hγc, e2, mul_one] at e1
  obtain ⟨a, ha⟩ := exists_circleValue_middle hΦS F hε hε'.le hr
  rw [hl, hm, circleValue_comp hΦS ((hG.contMDiff_bandShift hF.isShift).continuous.comp hγc)
    (fun _ => trivial) h1 hd, circleValue_comp hΦS hκc (fun _ => trivial) h1' (by
      rw [hd', neg_eq_iff_eq_neg, neg_inj]
      exact hd.symm), e1, hd', circleValue_map hj hmid] at ha
  refine ha.trans ?_
  group

end Triple

variable {N X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}
  {E : DualTube N X (backTurn T)} {W : BasedCobordism X X₀}
  {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle E.tube c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J}
  {t : ℕ} {F : TriangleFrame D₀.Surface t} {i k : Fin (D₀.genus + 1 - 1)} {G : ℝ × ℝ → D₀.Surface}
  {γ : Circle → D₀.Surface} {s₀ δ : ℝ} {χ : ℝ → ℝ}

/-- **The longitude bounds a disc** in the manifold with one twist less. -/
theorem IsTwistedFrame.boundsDiscIn_longitude (hN : ∀ p, ∃ φ, IsSpaceChart N p φ)
    (hTo : T.PreservesOrientation N.orientation)
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ) :
    MOV.BoundsDiscIn (E.toBase '' D.upperBody)
      (E.toBase ∘ surfaceMap σ ∘ graphCircle F.longitudeChart 0) := by
  obtain ⟨n, b, g, hs, hb, hg, hc⟩ := hF.exists_isCoreSystem
  have : CompactSpace D₀.Surface := (σ.surfaceEquiv.2.2.2.2.1.1.1).compactSpace
  have hG := hF.isBand
  obtain ⟨j, hj'⟩ : ∃ j, j = E.toBase ∘ surfaceMap σ := ⟨_, rfl⟩
  have hj : Continuous j := hj' ▸ continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := E.toBase) (E.contMDiffAt_toBase _ (surfaceMap_mem σ x).2).continuousAt
      isEmbedding_surfaceMap.continuous.continuousAt
  have hjA : ∀ x, j x ∈ E.toBase '' D.upperBody := fun x =>
    hj' ▸ mem_image_of_mem _ (surfaceMap_mem σ x).1
  have hjE : IsEmbedding j := (hj.isClosedEmbedding
    (hj' ▸ E.toBase.injective.comp isEmbedding_surfaceMap.injective)).isEmbedding
  have hδ : IsEmbedding (bandShift G χ ∘ γ) := (hF.isBandRadius.isSmoothEmbedding.diffeomorph_comp
    (hG.shiftDiffeomorph hF.isShift)).isEmbedding
  have hγc := hF.isBandRadius.isSmoothEmbedding.isEmbedding.continuous
  have hκc := (isSmoothEmbedding_coreFrom (s₀ := s₀) hG).isEmbedding.continuous
  obtain ⟨H, _, Φ, hΦ, hdisc⟩ := exists_cocycle_boundsDiscIn (A := E.toBase '' D.upperBody)
    ⟨j ∘ bandShift G χ ∘ γ, hj.comp hδ.continuous⟩ fun z => hjA _
  have e1 := circleValue_bandShift (hΦ.comap_of_mapsTo hj (s' := univ) fun x _ => hjA x) hG
    hF.isBandRadius (c := coreFrom G s₀) (coreFrom_exp hG) hF.isShift hF.shift_of_nonpos
    hF.shift_of_ge
  have e2 : circleValue Φ (j ∘ γ) = circleValue Φ (j ∘ coreFrom G s₀) := by
    rw [← hb, ← hg, hj']
    exact circleValue_toBase_eq hN hTo hs hc hΦ
  rw [circleValue_map hj hδ.continuous, circleValue_map hj hγc, circleValue_map hj hκc, e2,
    inv_mul_cancel] at e1
  rw [← comp_assoc, ← hj']
  refine MOV.exists_disc_of_range_eq (f := j ∘ bandShift G χ ∘ γ) (hjE.comp hδ)
    (hj.comp (isSmoothEmbedding_longitude F).isEmbedding.continuous) ?_ (hdisc e1)
  rw [range_comp, range_comp j, hF.longitude]

end FurtherProofs.ContactClass

end
