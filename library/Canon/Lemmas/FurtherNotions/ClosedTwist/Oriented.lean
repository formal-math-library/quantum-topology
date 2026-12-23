/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.ClosedTwist
import Canon.Lemmas.FurtherNotions.WeilPetersson.Coverings

/-!
# Oriented twist functions on closed surfaces

On a surface oriented by charts, closed or punctured, every curve of every pants decomposition has
a twist function in the orientation of the charts.  A crossing of a seam curve is positive or
negative in the charts, and in every covering that keeps the orientation its lift has the same sign,
so that the same half lies on the right.  So the orientation decides which half is the right one: the
halves in the other order have no twist function.

## Main statements

* `FurtherNotions.ClosedTwist.isOrientationPreservingAt_or_mirror`: a covering or its mirror image keeps
  the orientation.
* `FurtherNotions.ClosedTwist.exists_isOrientedTwistFunction`: **every curve has an oriented twist
  function**.
* `FurtherNotions.ClosedTwist.not_isOrientedTwistFunction_swap`: the orientation decides the order of
  the halves.
-/

open UpperHalfPlane Topology Filter Set
open Teichmuller Teichmuller.FurtherTheory
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace FurtherNotions.ClosedTwist

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {κ : Type*}
  {c : κ → C(Circle, S)} {i : κ} {p : ℍ → S} {o : Set (OpenPartialHomeomorph S ℂ)}

/-- Near a point a local homeomorphism of the half-plane is injective in a chart. -/
theorem exists_injOn_chart (hp : IsLocalHomeomorph p) (e : OpenPartialHomeomorph S ℂ) {z : ℍ}
    (hz : p z ∈ e.source) : ∃ U : Set ℂ, IsOpen U ∧ (z : ℂ) ∈ U ∧
      (∀ w ∈ U, 0 < w.im ∧ p (ofComplex w) ∈ e.source) ∧ ContinuousOn (e ∘ p ∘ ofComplex) U ∧
      InjOn (e ∘ p ∘ ofComplex) U := by
  obtain ⟨Q, hQ, rfl⟩ := hp z
  have hO : IsOpen (Q.source ∩ Q ⁻¹' e.source) := Q.isOpen_inter_preimage e.open_source
  have hcoe : ∀ w : ℍ, ofComplex (w : ℂ) = w := fun w => ofComplex_apply w
  refine ⟨UpperHalfPlane.coe '' (Q.source ∩ Q ⁻¹' e.source),
    isOpenEmbedding_coe.isOpenMap _ hO, mem_image_of_mem _ ⟨hQ, hz⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.im_pos, by rw [hcoe]; exact hw.2⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt ofComplex (w : ℂ) :=
      (contMDiffAt_ofComplex (n := 0) w.im_pos).continuousAt
    refine ContinuousAt.comp (f := Q ∘ ofComplex) (g := e) ?_ (ContinuousAt.comp ?_ h1)
    · rw [Function.comp_apply, hcoe]
      exact e.continuousAt hw.2
    · rw [hcoe]
      exact Q.continuousAt hw.1
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
    simp only [Function.comp_apply, hcoe] at h
    exact congrArg _ (Q.injOn hw.1 hw'.1 (e.injOn hw.2 hw'.2 h))

/-- **A covering or its mirror image keeps the orientation.** -/
theorem isOrientationPreservingAt_or_mirror (ho : FurtherTheory.IsOrientedAtlas o)
    (hp : IsLocalHomeomorph p) :
    (∀ e ∈ o, ∀ z : ℍ, p z ∈ e.source → IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) ∨
      ∀ e ∈ o, ∀ z : ℍ, (p ∘ mirror) z ∈ e.source →
        IsOrientationPreservingAt (e ∘ (p ∘ mirror) ∘ ofComplex) z := by
  -- the sign does not depend on the chart
  have hchart : ∀ e ∈ o, ∀ e' ∈ o, ∀ z : ℍ, p z ∈ e.source → p z ∈ e'.source →
      IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z →
      IsOrientationPreservingAt (e' ∘ p ∘ ofComplex) z := by
    intro e he e' he' z hz hz' h
    obtain ⟨U, hU, hzU, hUe, -, -⟩ := exists_injOn_chart hp e hz
    have h1 := ho.2 e he e' he' (p z) ⟨hz, hz'⟩
    rw [show e (p z) = (e ∘ p ∘ ofComplex) z by simp] at h1
    refine (h1.comp h).congr ?_
    filter_upwards [hU.mem_nhds hzU] with w hw
    simp only [Function.comp_apply]
    rw [e.left_inv (hUe w hw).2]
  let P : Set ℍ := {z | ∃ e ∈ o, p z ∈ e.source ∧ IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z}
  have hlocal : ∀ e ∈ o, ∀ z : ℍ, p z ∈ e.source → ∀ᶠ w : ℍ in 𝓝 z, (w ∈ P ↔ z ∈ P) := by
    intro e he z hz
    obtain ⟨U, hU, hzU, hUe, hc, hi⟩ := exists_injOn_chart hp e hz
    have h1 := (continuous_coe.tendsto z).eventually
      (Complex.eventually_localSign_eq hU hc hi hzU)
    filter_upwards [h1, continuous_coe.continuousAt.eventually_mem (hU.mem_nhds hzU)] with w hw hwU
    have hwe : p w ∈ e.source := by simpa using (hUe w hwU).2
    have hP : ∀ y : ℍ, p y ∈ e.source →
        (y ∈ P ↔ Complex.localSign (e ∘ p ∘ ofComplex) y = 1) := fun y hy => by
      unfold Complex.localSign
      constructor
      · rintro ⟨e', he', hy', h⟩
        exact if_pos (hchart e' he' e he y hy' hy h)
      · intro h
        split_ifs at h with h'
        exacts [⟨e, he, hy, h'⟩, by norm_num at h]
    rw [hP w hwe, hP z hz, hw]
  have hclopen : IsClopen P := by
    constructor
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
      obtain ⟨e, he, hze⟩ := ho.1 (p z)
      filter_upwards [hlocal e he z hze] with w hw
      exact fun h => hz (hw.1 h)
    · refine isOpen_iff_mem_nhds.2 fun z hz => ?_
      obtain ⟨e, he, hze⟩ := ho.1 (p z)
      filter_upwards [hlocal e he z hze] with w hw
      exact hw.2 hz
  rcases isClopen_iff.1 hclopen with hP | hP
  · refine Or.inr fun e he z hz => ?_
    obtain ⟨U, hU, hzU, hUe, hc, hi⟩ := exists_injOn_chart hp e hz
    have hconj := (Complex.isOrientationPreservingAt_or_conj hU hc hi hzU).resolve_left fun h =>
      hP.subset ⟨e, he, hz, h⟩
    have hneg : IsOrientationPreservingAt (fun w : ℂ => -w) (-(mirror z : ℂ)) :=
      Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_neg _) (by simp)
        (Eventually.of_forall fun w => continuous_neg.continuousAt)
    have h0 : IsOrientationPreservingAt
        ((fun w => conj ((e ∘ p ∘ ofComplex) w)) ∘ fun w : ℂ => -w) (-(mirror z : ℂ)) :=
      IsOrientationPreservingAt.comp (by rwa [neg_neg]) hneg
    have h1 := Complex.isOrientationPreservingAt_comp_conj
      (k := fun w => (e ∘ p ∘ ofComplex) (-w)) h0
    have hz' : conj (-(mirror z : ℂ)) = z := Complex.ext (by simp [mirror]) (by simp [mirror])
    rw [hz'] at h1
    refine h1.congr ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    have hw' : 0 < (-conj w).im := by simpa using hw
    simp only [Function.comp_apply]
    rw [ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw']
    exact congrArg (fun y => e (p y)) (UpperHalfPlane.ext (Complex.ext (by simp [mirror])
      (by simp [mirror])))
  · refine Or.inl fun e he z hz => ?_
    obtain ⟨e', he', hz', h⟩ := hP.superset (mem_univ z)
    exact hchart e' he' e he z hz' hz h

/-- **Every curve of every pants decomposition has an oriented twist function**, in the orientation
of any oriented atlas, on a closed surface as on a punctured one. -/
theorem exists_isOrientedTwistFunction {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    (ho : FurtherTheory.IsOrientedAtlas o) (hc : IsPantsSystem c) (i : κ) :
    ∃ (aR aL : C(Circle, S)) (τ : FiniteAreaSpace S → ℝ),
      IsOrientedTwistFunction ι o c i aR aL τ := by
  have : Finite κ := hc.2.2.2.2
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨A, hA, hi⟩ := _root_.FurtherTheory.exists_seamSystem hS hc
  obtain ⟨φ, hφ⟩ := exists_isCrossing hc.2.1 hA (hi i)
  obtain ⟨ψ, θ, hψ, hθ, hθ0, hψθ⟩ := exists_forward_crossing hc hφ
  obtain ⟨aR, aL, haR, haL, h⟩ := exists_halfSeams hS hc hA (hi i) hψ hθ hθ0 hψθ
  -- the sign of the crossing is that of its lift
  obtain ⟨e, he, hie⟩ := ho.1 (c i 1)
  have hsign : ∀ p, IsLocalHomeomorph p → (∀ e ∈ o, ∀ z : ℍ, p z ∈ e.source →
      IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) → ∀ u : C(ℂ, ℍ),
      (∀ z, p (u z) = ψ (-z.im, z.re)) → (IsOrientationPreservingAt (fun z => (u z : ℂ)) 0 ↔
        IsOrientationPreservingAt (fun z : ℂ => e (ψ (-z.im, z.re))) 0) := by
    intro p hp hop u hu
    have hu0 : p (u 0) ∈ e.source := by simpa [hu, hψ.zero] using hie
    obtain ⟨U, hU, huU, -, hc, hi⟩ := exists_injOn_chart hp e hu0
    have hcomp : (e ∘ p ∘ ofComplex) ∘ (fun z => (u z : ℂ)) = fun z : ℂ => e (ψ (-z.im, z.re)) :=
      funext fun z => by simp [hu]
    rw [← hcomp]
    exact ⟨fun h => (hop e he _ hu0).comp h, fun h => h.of_comp_left (hop e he _ hu0) hU hc hi huU
      (continuous_coe.comp u.continuous).continuousAt⟩
  obtain ⟨bR, bL, hbR, hbL, hb⟩ : ∃ bR bL : C(Circle, S), IsHalfSeam c i A bR ∧
      IsHalfSeam c i A bL ∧ ∀ p, IsFiniteAreaUniformization p → (∀ e ∈ o, ∀ z : ℍ, p z ∈ e.source →
        IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) →
        (auxiliaryTwists ι p c i bR bL).Nonempty := by
    have hloc : ∀ {p : ℍ → S}, IsFiniteAreaUniformization p → IsLocalHomeomorph p := by
      rintro p ⟨⟨Δ, hΔ⟩, -⟩
      exact (isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2).isLocalHomeomorph
    by_cases hpos : IsOrientationPreservingAt (fun z : ℂ => e (ψ (-z.im, z.re))) 0
    · refine ⟨aR, aL, haR, haL, fun p hp hop => ?_⟩
      obtain ⟨u, hu, ⟨-, ht⟩ | ⟨hn, -⟩⟩ := h p hp
      exacts [ht, absurd ((hsign p (hloc hp) hop u hu).2 hpos) hn]
    · refine ⟨aL, aR, haL, haR, fun p hp hop => ?_⟩
      obtain ⟨u, hu, ⟨hn, -⟩ | ⟨-, ht⟩⟩ := h p hp
      exacts [absurd ((hsign p (hloc hp) hop u hu).1 hn) hpos, ht]
  have key : ∀ x : FiniteAreaSpace S, ∃ t p hp, FiniteAreaSpace.mk p hp = x ∧
      (∀ e ∈ o, ∀ z : ℍ, p z ∈ e.source → IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) ∧
      t ∈ auxiliaryTwists ι p c i bR bL := fun x => by
    obtain ⟨⟨p, hp⟩, rfl⟩ := Quot.exists_rep x
    have hloc : IsLocalHomeomorph p := by
      obtain ⟨⟨Δ, hΔ⟩, -⟩ := id hp
      exact (isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2).isLocalHomeomorph
    rcases isOrientationPreservingAt_or_mirror ho hloc with hop | hop
    · obtain ⟨t, ht⟩ := hb p hp hop
      exact ⟨t, p, hp, rfl, hop, ht⟩
    · obtain ⟨t, ht⟩ := hb _ hp.comp_mirror hop
      exact ⟨t, _, hp.comp_mirror, FiniteAreaSpace.mk_comp_mirror hp, hop, ht⟩
  choose t ht using key
  obtain ⟨τ, rfl⟩ := exists_twistLength_eq (t := t) hS fun x =>
    let ⟨p, hp, hpx, _, hx⟩ := ht x
    ⟨p, hp, hpx, hx⟩
  refine ⟨bR, bL, τ, hc, ⟨g, n, hS⟩, ho, ⟨A, hA, hbR, hbL⟩, fun x =>
    Set.eq_singleton_iff_unique_mem.2 ⟨ht x, ?_⟩⟩
  rintro s ⟨p, hp, hpx, -, hs⟩
  obtain ⟨q, hq, hqx, -, ht⟩ := ht x
  exact auxiliaryTwists_eq hS (hpx.trans hqx.symm) hs ht

/-- The reflection in the imaginary axis is no matrix. -/
theorem not_forall_mirror_eq_smul (B : SL(2, ℝ)) : ¬ ∀ w : ℍ, mirror w = B • w := fun h => by
  have hneg : ∀ z : ℂ, IsOrientationPreservingAt (fun w : ℂ => -w) z := fun z =>
    Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_neg _) (by simp)
      (Eventually.of_forall fun w => continuous_neg.continuousAt)
  refine Complex.not_isOrientationPreservingAt_conj (isOrientationPreservingAt_id (I : ℂ)) ?_
  refine ((hneg _).comp (FurtherNotions.WeilPetersson.isOrientationPreservingAt_smul B I)).congr ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds I.im_pos] with w hw
  simp only [Function.comp_apply, ← h]
  rw [ofComplex_apply_of_im_pos hw]
  exact Complex.ext (by simp [mirror]) (by simp [mirror])

/-- **The orientation decides which half is the right one**: if two halves have a twist function in
an orientation, then in the other order they have none. -/
theorem not_isOrientedTwistFunction_swap [Nonempty (FiniteAreaSpace S)] {aR aL : C(Circle, S)}
    {θ θ' : FiniteAreaSpace S → ℝ} (h : IsOrientedTwistFunction ι o c i aR aL θ) :
    ¬ IsOrientedTwistFunction ι o c i aL aR θ' := fun h' => by
  obtain ⟨x⟩ := ‹Nonempty (FiniteAreaSpace S)›
  obtain ⟨g, n, hS⟩ := h.2.1
  obtain ⟨p, hp, hpx, hop, ht⟩ := (h.2.2.2.2 x).superset rfl
  obtain ⟨q, hq, hqx, hoq, γ, -, a, z, -, ⟨δ, L, hL, hδ, hdil⟩, δl, δr, Rl, Rr, hl, hlf, hr, hrf,
    -⟩ := (h'.2.2.2.2 x).superset rfl
  obtain ⟨k, B, hk, hB⟩ := FurtherNotions.WeilPetersson.exists_smul_of_mk_eq_mk h.2.2.1.1
    (hpx.trans hqx.symm) hop hoq
  obtain ⟨ε, R, R', rfl | ⟨-, A, hA⟩, hf, -⟩ := exists_feet_of_deck hS hp
    (φ := IsometryEquiv.constSMul B) ⟨hk, funext hB⟩ ht hL hδ hdil hr hl
  · linarith [hf.2, hrf.2]
  · refine not_forall_mirror_eq_smul (A⁻¹ * B⁻¹ * a) fun w => ?_
    have e : B⁻¹ • a • w = A • mirror w := hA w
    rw [mul_smul, mul_smul, e, inv_smul_smul]

end FurtherNotions.ClosedTwist
