/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.HalfSeam.Crossing
import Canon.Lemmas.FurtherTheory.HalfSeam.Partner
import Canon.Lemmas.FurtherTheory.SeamSystem
import Canon.Lemmas.FurtherTheory.TwistFeet
import Canon.Lemmas.FurtherNotions.ClosedTwist.Side
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Teichmuller.Penner.MirrorMetric
import Canon.Lemmas.Teichmuller.Penner.WPAuxiliaryLoops

/-!
# Twists on closed surfaces

Every curve of every pants decomposition has a twist angle, on closed surfaces as on punctured
ones: no triangulation is used.  A seam curve crosses the curve; the two halves of the crossing lie
in the pieces on its two sides, and in every metric the loops of these halves are seam partners of
the curve, so they have a twist in the metric or in its mirror image, which is the same point.

## Main statements

* `FurtherNotions.ClosedTwist.exists_halfSeam`: the half seam on one side of a crossing.
* `FurtherNotions.ClosedTwist.neg_mem_auxiliaryTwists_mirror`: right and left in the mirrored metric.
* `FurtherNotions.ClosedTwist.exists_halfSeams`: the two half seams of a crossing, with their sides.
* `FurtherNotions.ClosedTwist.exists_isTwistAngle`: **every curve has a twist angle**.
-/

open UpperHalfPlane Topology Filter Set Matrix MeasureTheory
open Teichmuller Teichmuller.FurtherTheory
open scoped MatrixGroups unitInterval

noncomputable section

namespace FurtherNotions.ClosedTwist

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {κ : Type*}
  {c : κ → C(Circle, S)} {i : κ} {A : Set S} {φ : ℝ × ℝ → S} {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S}
  {R R' : Set ℍ}

/-- **The half seam on one side of a crossing.**  In every metric its loop is a seam partner of the
curve, for the piece that begins on this side. -/
theorem exists_halfSeam [T2Space S] [LocallyPathConnectedSpace S] [Finite κ] (hc : IsPantsSystem c)
    (hA : IsSeamSystem c A) (hi : c i 1 ∈ A) (h : IsCrossing c A i φ) :
    ∃ a : C(Circle, S), IsHalfSeam c i A a ∧
      ∀ {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} (_ : IsUniformization Δ p) {D : Set ℍ},
        MeasurableSet D → p '' D = univ → volume D < ⊤ →
        ∀ {l : C(ℝ, ℍ)}, (∀ s, p (l s) = turns (c i) s) →
        ∀ {N : SL(2, ℝ)}, N ∈ Δ → (∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s) →
        ∀ {u : C(ℝ × ℝ, ℍ)}, (∀ x, p (u x) = φ x) → u (0, 0) = l 0 →
        ∀ {R : Set ℍ}, Penner.IsPiece p c R → range l ⊆ frontier R →
        (∀ t s, 0 < t → u (t, s) ∈ R) →
        ∃ K ∈ Δ, IsSeamPartner Δ p c R (range l) N K ∧
          ((N : Matrix (Fin 2) (Fin 2) ℝ) * K - (K : Matrix (Fin 2) (Fin 2) ℝ) * N).det < 0 ∧
          ∀ q : SL(2, ℝ), IsDeckOfLoop (fun z => p (q • z)) a (q⁻¹ • l 0) (q⁻¹ * K * q) := by
  obtain ⟨χ, hχ⟩ := h.exists_isSideChart hA
  have hP := fun t s (ht : (0 : ℝ) < t) => h.mem_piece ht s
  obtain ⟨a, ha1, haP, haA, hlift⟩ := hχ.exists_loop h.isOpenEmbedding h.preimage_seams hP
  refine ⟨a, ⟨ha1.trans h.zero, hi, fun j z hz hmem =>
    connectedComponentIn_subset _ _ (haP z hz) (mem_iUnion.2 ⟨j, hmem⟩), haA⟩, ?_⟩
  intro Δ p hp D hDm hDs hDf l hl N hN hNl u hu hu0 R hR hlR huR
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ _ hp.2.1 hp.2.2.1 hp.2.2.2
  obtain ⟨K, hK, hKP, hneg, F, F', hF, hF', hFu, hFu', hFF⟩ :=
    exists_partner_of_sideChart hp hc hR.isOpen hR.isPreconnected hR.free
      hR.frontier_over hDm hDs hDf hl hlR hN hNl hχ rfl h.isOpenEmbedding h.preimage_seams
      hP hu hu0 huR
  refine ⟨K, hK, hKP, hneg, ?_⟩
  have hKp : ∀ z : ℍ, p (K • z) = p z := fun z => hp.apply_smul hK z
  obtain ⟨L, hL0, hL1, hL⟩ := hlift ℍ ⟨p, cov.continuous⟩ u F F'
    ⟨fun z => K • z, continuous_const_smul K⟩ hKp hu hF hF' hFu hFu' hFF
  obtain ⟨M, hM0, hM1, hMp⟩ := exists_line_lift cov hL
  refine fun q => ⟨fun z => ?_, ⟨fun s => q⁻¹ • M s, (continuous_const_smul _).comp M.continuous⟩,
    congrArg (q⁻¹ • ·) ((hM0.trans hL0).trans hu0), ?_, fun s => ?_⟩
  · show p (q • (q⁻¹ * K * q) • z) = _
    rw [mul_smul, mul_smul, smul_inv_smul, hKp]
  · show q⁻¹ • M 1 = _
    rw [mul_smul, mul_smul, smul_inv_smul, hM1, hL1]
    exact congrArg (fun e => q⁻¹ • K • e) hu0
  · show p (q • q⁻¹ • M s) = _
    rw [smul_inv_smul, hMp]

/-- A lifted crossing begins on both sides of the lift: no side holds both pieces beside it. -/
theorem notMem_closure_of_subset (hp : IsUniformization Δ p) (h : IsCrossing c A i φ)
    {u : C(ℝ × ℝ, ℍ)} (hu : ∀ x, p (u x) = φ x) (huR : ∀ t s, 0 < t → u (t, s) ∈ R)
    (huR' : ∀ t s, 0 < t → u (-t, s) ∈ R') {V W : Set ℍ} (hW : IsOpen W) (hd : Disjoint V W)
    (hRV : R ⊆ V) (hRV' : R' ⊆ V) : u (0, 0) ∉ closure W := by
  intro hmem
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ _ hp.2.1 hp.2.2.1 hp.2.2.2
  have hopen : IsOpenMap u := (IsLocalHomeomorph.of_comp (g := p)
    (by rw [show p ∘ u = φ from funext hu]; exact h.isOpenEmbedding.isLocalHomeomorph)
    cov.isLocalHomeomorph u.continuous).isOpenMap
  obtain ⟨_, ⟨⟨t, s⟩, rfl⟩, hw⟩ := mem_closure_iff.1 hmem _ hopen.isOpen_range ⟨_, rfl⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact disjoint_left.1 hd (hRV' (by simpa using huR' (-t) s (neg_pos.2 ht))) hw
  · have hc : Continuous fun r : ℝ => u (r, s) := u.continuous.comp (by fun_prop)
    obtain ⟨r, hr, hr0⟩ := (((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (hW.mem_nhds hw) |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact disjoint_left.1 hd (hRV (huR r s hr0)) hr
  · exact disjoint_left.1 hd (hRV (huR t s ht)) hw

/-- **The pieces beside a crossing are on the two sides of the curve.** -/
theorem isRightOf_of_crossing [T2Space S] [Finite κ] (hp : IsUniformization Δ p)
    (hc : IsPantsSystem c) (h : IsCrossing c A i φ) {l : C(ℝ, ℍ)}
    (hl : ∀ s, p (l s) = turns (c i) s) {u : C(ℝ × ℝ, ℍ)} (hu : ∀ x, p (u x) = φ x)
    (hu0 : u (0, 0) = l 0) (hR : Penner.IsPiece p c R) (hR' : Penner.IsPiece p c R')
    (hlR : range l ⊆ frontier R) (huR : ∀ t s, 0 < t → u (t, s) ∈ R)
    (huR' : ∀ t s, 0 < t → u (-t, s) ∈ R') {g : SL(2, ℝ)} (hg : IsAxisFrame p c (range l) g) :
    (IsRightOf p c R (range l) g ∧ IsRightOf p c R' (range l) (g * axisFlip)) ∨
      (IsRightOf p c R (range l) (g * axisFlip) ∧ IsRightOf p c R' (range l) g) := by
  have hRl : Disjoint R (range l) := disjoint_range_of_free hR.free hl
  have hRl' : Disjoint R' (range l) := disjoint_range_of_free hR'.free hl
  obtain ⟨V, W, k, hV, hW, hVp, hWp, hd, hVW, hr, hlf⟩ := hg.exists_sides hp hc
  obtain ⟨-, V', W', hV', hW', hVp', hWp', hd', hVW', hlW', hRV', -, -, -⟩ :=
    exists_side_of_mem_frontier hp hc (fun b r hr => isLine_range_lift hp hc hr) hR.isOpen
      hR.isPreconnected hR.free hR.frontier_over hl ⟨l 0, mem_range_self 0, hlR (mem_range_self 0)⟩
  -- the second piece is on the other side
  have hRW' : R' ⊆ W' := (subset_or_subset_of_sides hV' hW' hd' hVW' hR'.isPreconnected
    hRl').resolve_left fun hsub => notMem_closure_of_subset hp h hu huR huR' hW' hd' hRV' hsub
      (hu0 ▸ hlW' (mem_range_self 0))
  have hne : ∀ {O Q : Set ℍ}, IsOpen O → IsOpen Q → Disjoint O Q → O ∪ Q = (range l)ᶜ →
      Q.Nonempty → R ⊆ O → R' ⊆ O → False := by
    intro O Q hO hQ hd₁ hOQ ⟨q, hq⟩ h1 h2
    have hcl : ∀ {P : Set ℍ}, P ⊆ (range l)ᶜ → Disjoint P (range l) := fun hP =>
      subset_compl_iff_disjoint_right.1 hP
    obtain ⟨r, hr⟩ := hR.nonempty
    obtain ⟨r', hr'⟩ := hR'.nonempty
    have e1 : V' ⊆ O := (subset_or_subset_of_sides hO hQ hd₁ hOQ hVp'
      (hcl (hVW' ▸ subset_union_left))).resolve_right fun hs =>
        disjoint_left.1 hd₁ (h1 hr) (hs (hRV' hr))
    have e2 : W' ⊆ O := (subset_or_subset_of_sides hO hQ hd₁ hOQ hWp'
      (hcl (hVW' ▸ subset_union_right))).resolve_right fun hs =>
        disjoint_left.1 hd₁ (h2 hr') (hs (hRW' hr'))
    have hq' : q ∈ V' ∪ W' := hVW' ▸ hOQ ▸ Or.inr hq
    exact disjoint_left.1 hd₁ (hq'.elim (fun h => e1 h) fun h => e2 h) hq
  -- both sides hold points
  have hpt : ∀ ε : ℝ, ∃ z : ℍ, (g⁻¹ • z).re = ε * (|k| + 1) ∧ (g⁻¹ • z).im = 1 := fun ε =>
    ⟨g • UpperHalfPlane.mk ⟨ε * (|k| + 1), 1⟩ one_pos, by rw [inv_smul_smul]; exact ⟨rfl, rfl⟩⟩
  obtain ⟨z₁, h1, h1'⟩ := hpt 1
  obtain ⟨z₂, h2, h2'⟩ := hpt (-1)
  have hVne : V.Nonempty := ⟨z₁, hr z₁ (by rw [h1, h1']; linarith [le_abs_self k])⟩
  have hWne : W.Nonempty := ⟨z₂, hlf z₂ (by rw [h2, h2']; linarith [le_abs_self k])⟩
  rcases subset_or_subset_of_sides hV hW hd hVW hR.isPreconnected hRl with e | e <;>
    rcases subset_or_subset_of_sides hV hW hd hVW hR'.isPreconnected hRl' with e' | e'
  · exact (hne hV hW hd hVW hWne e e').elim
  · exact Or.inl ⟨⟨hg, V, W, k, hV, hW, hVp, hWp, hd, hVW, e, hr, hlf⟩,
      hg.isRightOf_flip hV hW hVp hWp hd hVW hr hlf e'⟩
  · exact Or.inr ⟨hg.isRightOf_flip hV hW hVp hWp hd hVW hr hlf e,
      ⟨hg, V, W, k, hV, hW, hVp, hWp, hd, hVW, e', hr, hlf⟩⟩
  · exact (hne hW hV hd.symm (union_comm W V ▸ hVW) hVne e e').elim

/-- **A twist from two seam partners.**  Loops whose deck elements are seam partners of a curve, one
for the piece on its right and one for the piece on its left, have a twist. -/
theorem nonempty_auxiliaryTwists_of_partners [Finite κ] {g₀ n₀ : ℕ}
    (hS : Surface.IsPuncturedSurface ι g₀ n₀) (hp : IsUniformization Δ p) (hc : IsPantsSystem c)
    {l : κ → C(ℝ, ℍ)} (hl : ∀ k s, p (l k s) = turns (c k) s) {N : κ → SL(2, ℝ)}
    (hN : ∀ k, N k ∈ Δ) (hNl : ∀ k (n : ℤ) (s : ℝ), l k (s + n) = N k ^ n • l k s)
    {g : κ → SL(2, ℝ)} {t : κ → ℝ} (ht : ∀ k, 0 < t k)
    (hg : ∀ k (w : ℍ), N k • g k • w = g k • dil (t k) • w)
    (hk : ∀ k, ∃ r : ℝ, ∀ z ∈ range (l k), |((g k)⁻¹ • z).re| ≤ r * ((g k)⁻¹ • z).im)
    (hR : Penner.IsPiece p c R) (hR' : Penner.IsPiece p c R') (hlR : range (l i) ⊆ frontier R)
    (hlR' : range (l i) ⊆ frontier R') (hside : IsRightOf p c R (range (l i)) (g i))
    (hside' : IsRightOf p c R' (range (l i)) (g i * axisFlip)) {K K' : SL(2, ℝ)} (hK : K ∈ Δ)
    (hK' : K' ∈ Δ) (hP : IsSeamPartner Δ p c R (range (l i)) (N i) K)
    (hP' : IsSeamPartner Δ p c R' (range (l i)) (N i) K')
    (hneg : ((N i : Matrix (Fin 2) (Fin 2) ℝ) * K -
      (K : Matrix (Fin 2) (Fin 2) ℝ) * N i).det < 0)
    (hneg' : ((N i : Matrix (Fin 2) (Fin 2) ℝ) * K' -
      (K' : Matrix (Fin 2) (Fin 2) ℝ) * N i).det < 0) {aR aL : C(Circle, S)}
    (ha : IsDeckOfLoop (fun z => p (g i • z)) aR ((g i)⁻¹ • l i 0) ((g i)⁻¹ * K * g i))
    (ha' : IsDeckOfLoop (fun z => p (g i • z)) aL ((g i)⁻¹ • l i 0) ((g i)⁻¹ * K' * g i)) :
    (auxiliaryTwists ι p c i aR aL).Nonempty := by
  have : T2Space S := hS.isOfType.t2Space
  have : T2Space Sbar := hS.1.t2Space
  have hG : IsFrameSystem p c g := fun k => ⟨l k, hl k, k, l k, hl k, rfl, hk k⟩
  choose Γ hΓc hΓ using fun k => hp.exists_geodesic_loop (l := l k) (hl k) (hN k)
    (by simpa using (hNl k 1 0).symm) (L := 2 * t k)
    fun z => by rw [hg, mul_div_cancel_left₀ _ two_ne_zero]
  have hrange : ∀ k, range (Γ k) = range fun r => p (g k • radialPoint r 0) :=
    fun k => range_geodesic_loop (q := p) (mul_pos two_pos (ht k)).ne' (hΓ k)
  obtain ⟨r, hr⟩ := hk i
  have hne : ∀ {X : SL(2, ℝ)}, X ∈ Δ → ((N i : Matrix (Fin 2) (Fin 2) ℝ) * X -
      (X : Matrix (Fin 2) (Fin 2) ℝ) * N i).det < 0 →
      ((g i)⁻¹ * X * g i) 1 0 ≠ 0 ∧ ((g i)⁻¹ * X * g i) 0 1 ≠ 0 := by
    intro X hX hneg
    have hun := unlinked_of_det_commutator_neg hp hc (hl i) (hN i) (hNl i) hX hneg
      (ht i).ne' (hg i) hr
    obtain ⟨⟨⟨-, hB⟩, hC⟩, -⟩ : ((_ ∧ _) ∧ _) ∧ _ := by simpa [mul_eq_zero, not_or] using hun.ne'
    exact ⟨hC, hB⟩
  refine ⟨_, Γ, fun k => ⟨hΓc k, g k, 2 * t k, mul_pos two_pos (ht k), hΓ k⟩, g i,
    (g i)⁻¹ • l i 0, fun r => by rw [hrange]; exact ⟨r, rfl⟩,
    ⟨dil (t i), 2 * t i, mul_pos two_pos (ht i), ⟨fun w => ?_,
      ⟨fun s => (g i)⁻¹ • l i s, (continuous_const_smul _).comp (l i).continuous⟩, rfl, ?_,
      fun s => ?_⟩, fun w => dil_smul_coe (t i) w⟩,
    (g i)⁻¹ * K * g i, (g i)⁻¹ * K' * g i, footHeight ((g i)⁻¹ * K * g i),
    footHeight ((g i)⁻¹ * K' * g i), ha, ?_, ha', ?_, ?_, ?_, rfl⟩
  · show p (g i • dil (t i) • w) = _
    rw [← hg, hp.apply_smul (hN i)]
  · show (g i)⁻¹ • l i 1 = dil (t i) • (g i)⁻¹ • l i 0
    rw [inv_smul_eq_iff, ← hg, smul_inv_smul]
    simpa using hNl i 1 0
  · show p (g i • (g i)⁻¹ • l i s) = _
    rw [smul_inv_smul, hl]
    rfl
  · exact isFootOf_right_of_turn hp hc hG hR.isPreconnected hR.free hlR hS hP.turn (hne hK hneg).1
      (hne hK hneg).2 hside
  · exact isFootOf_left_of_turn hp hc hG hR'.isPreconnected hR'.free hlR' hS hP'.turn
      (hne hK' hneg').1 (hne hK' hneg').2 hside'
  · simp only [hrange]
    exact (hP.isSeamFoot_right_iff hp hc hS hG hR.isOpen hR.isPreconnected hR.free
      hR.frontier_over hR.nonempty hlR (ht i) (hN i) (hg i) hside _).2 ⟨0, by simp [footHeight]⟩
  · simp only [hrange]
    exact (hP'.isSeamFoot_left_iff hp hc hS hG hR'.isOpen hR'.isPreconnected hR'.free
      hR'.frontier_over hR'.nonempty hlR' (ht i) (hN i) (hg i) hside' _).2
      ⟨0, by simp [footHeight]⟩

/-- The reflection in the axis exchanges its sides. -/
theorem mirror_radialPoint (R : {R : ℝ // 0 < R}) (s : ℝ) :
    mirror (radialPoint R s) = radialPoint R (-s) :=
  UpperHalfPlane.ext (Complex.ext (by simp [radialPoint, mirror, Real.sinh_neg]; ring)
    (by simp [radialPoint, mirror]))

/-- **Right and left in the mirrored metric**: the halves change their places and the twist changes
its sign. -/
theorem neg_mem_auxiliaryTwists_mirror {aR aL : C(Circle, S)} {t : ℝ}
    (h : t ∈ auxiliaryTwists ι p c i aR aL) : -t ∈ auxiliaryTwists ι (p ∘ mirror) c i aL aR := by
  obtain ⟨γ, hγ, g, z, hg, ⟨δ, L, hL, hδ, hdil⟩, δr, δl, Rr, Rl, hr, hfr, hl, hfl, hsr, hsl, e⟩ := h
  have hq : ∀ w, p (mirror (mirrorConj g • w)) = p (g • mirror w) := fun w => by
    rw [mirror_smul, mirrorConj_mirrorConj]
  have hdeck : ∀ {a : C(Circle, S)} {d : SL(2, ℝ)},
      IsDeckOfLoop (fun w => p (g • w)) a z d →
      IsDeckOfLoop (fun w => (p ∘ mirror) (mirrorConj g • w)) a (mirror z) (mirrorConj d) := by
    rintro a d ⟨hd, m, hm0, hm1, hm⟩
    refine ⟨fun w => ?_, ⟨fun s => mirror (m s),
      mirrorHomeomorph.continuous.comp m.continuous⟩, congrArg mirror hm0, ?_, fun s => ?_⟩
    · show p (mirror _) = p (mirror _)
      rw [hq, hq, mirror_smul, mirrorConj_mirrorConj]
      exact hd _
    · exact (congrArg mirror hm1).trans (mirror_smul _ _)
    · exact (hq _).trans ((congrArg (fun w => p (g • w)) (mirror_mirror (m s))).trans (hm s))
  have hfoot : ∀ {d : SL(2, ℝ)} {ε : ℝ} {R : {R : ℝ // 0 < R}}, IsFootOf d ε R →
      IsFootOf (mirrorConj d) (-ε) R := by
    rintro d ε R ⟨h1, h2⟩
    exact ⟨by simp [mirrorConj]; linarith, by simp [mirrorConj]; linarith⟩
  have hseam : ∀ {ε : ℝ} {R : {R : ℝ // 0 < R}},
      IsSeamFoot ι (fun w => p (g • w)) (⋃ j, range (γ j)) ε R →
      IsSeamFoot ι (fun w => (p ∘ mirror) (mirrorConj g • w)) (⋃ j, range (γ j)) (-ε) R := by
    intro ε R h
    have hk : ∀ R' s, (p ∘ mirror) (mirrorConj g • radialPoint R' (-ε * s)) =
        p (g • radialPoint R' (ε * s)) := fun R' s => by
      rw [Function.comp_apply, hq, mirror_radialPoint, neg_mul, neg_neg]
    rcases h with ⟨h1, h2, v, hv, hlim⟩ | ⟨L, hL, h1, h2, ⟨a, ha, hend⟩, hback⟩
    · exact Or.inl ⟨by simpa only [hk] using h1, by simpa only [hk] using h2, v, hv,
        by simpa only [hk] using hlim⟩
    refine Or.inr ⟨L, hL, by simpa only [hk] using h1, by simpa only [hk] using h2,
      ⟨mirrorConj (a * axisFlip), fun r => ?_, fun s => ?_⟩, fun ⟨R', h'⟩ => hback ⟨R',
        fun s hs => ?_⟩⟩
    · show p (mirror _) ∈ _
      rw [hq, mirror_smul, mirrorConj_mirrorConj, mirror_radialPoint, neg_zero, mul_smul,
        axisFlip_smul_radialPoint, neg_zero]
      exact ha _
    · rw [← mirror_mirror (mirrorConj _ • _), mirror_smul, mirrorConj_mirrorConj,
        mirror_radialPoint, mul_smul, axisFlip_smul_radialPoint, neg_neg,
        show (⟨((⟨1, one_pos⟩ : {R : ℝ // 0 < R}) : ℝ)⁻¹, _⟩ : {R : ℝ // 0 < R}) = ⟨1, one_pos⟩
          from Subtype.ext inv_one, hend, mirror_radialPoint, neg_mul]
    · simpa only [hk] using h' s hs
  refine ⟨γ, fun j => ?_, mirrorConj g, mirror z, fun r => ?_, ⟨δ, L, hL, ?_, hdil⟩, mirrorConj δl,
    mirrorConj δr, Rl, Rr, hdeck hl, by simpa using hfoot hfl, hdeck hr, hfoot hfr,
    by simpa using hseam hsl, hseam hsr, (congrArg Neg.neg e).trans (by ring)⟩
  · obtain ⟨h1, k, L', hL', h2⟩ := hγ j
    refine ⟨h1, mirrorConj k, L', hL', fun s => (h2 s).trans ?_⟩
    show _ = p (mirror _)
    rw [mirror_smul, mirrorConj_mirrorConj, mirror_radialPoint, neg_zero]
  · show p (mirror _) ∈ _
    rw [hq, mirror_radialPoint, neg_zero]
    exact hg r
  · have hd := hdeck hδ
    obtain ⟨e01, e10, -⟩ := entries_of_smul_eq_mul hdil
    rwa [show mirrorConj δ = δ from Subtype.ext (by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [mirrorConj, e01, e10])] at hd

/-- A crossing runs along its curve, forwards when it is turned in the right way. -/
theorem exists_forward_crossing [Finite κ] [T2Space S] (hc : IsPantsSystem c)
    (h : IsCrossing c A i φ) : ∃ (ψ : ℝ × ℝ → S) (θ : C(ℝ, ℝ)), IsCrossing c A i ψ ∧
      StrictMono θ ∧ θ 0 = 0 ∧ ∀ s, ψ (0, s) = turns (c i) (θ s) := by
  have hφc : Continuous fun s : ℝ => φ (0, s) := h.isOpenEmbedding.continuous.comp (by fun_prop)
  have hclosed : ∀ j, IsClosed (range (c j)) := fun j => (isCompact_range (c j).continuous).isClosed
  have hmem : ∀ s : ℝ, φ (0, s) ∈ range (c i) := by
    have hcl : IsClosed ((fun s : ℝ => φ (0, s)) ⁻¹' ⋃ j ∈ {j | j ≠ i}, range (c j)) :=
      ((toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => hclosed j).preimage hφc
    have hcompl : ((fun s : ℝ => φ (0, s)) ⁻¹' ⋃ j ∈ {j | j ≠ i}, range (c j))ᶜ =
        (fun s : ℝ => φ (0, s)) ⁻¹' range (c i) := by
      ext s
      have hs : φ (0, s) ∈ ⋃ j, range (c j) := h.preimage_curves.superset rfl
      obtain ⟨j, hj⟩ := mem_iUnion.1 hs
      simp only [mem_compl_iff, mem_preimage, mem_iUnion, not_exists]
      refine ⟨fun hn => ?_, fun hi k hk hk' => disjoint_left.1 (hc.2.1 hk) hk' hi⟩
      by_contra hni
      exact hn j (fun e => hni (e ▸ hj)) hj
    have huniv := IsClopen.eq_univ ⟨(hclosed i).preimage hφc, hcompl ▸ hcl.isOpen_compl⟩
      ⟨0, show φ (0, 0) ∈ range (c i) from h.zero ▸ mem_range_self 1⟩
    exact fun s => huniv.superset (mem_univ s)
  -- the crossing in the parameter of the curve
  let e := (hc.1 i).toHomeomorph
  let f : C(ℝ, Circle) := ⟨fun s => e.symm ⟨φ (0, s), hmem s⟩,
    e.symm.continuous.comp (hφc.subtype_mk hmem)⟩
  have hf : ∀ s, c i (f s) = φ (0, s) := fun s =>
    congrArg Subtype.val (e.apply_symm_apply ⟨φ (0, s), hmem s⟩)
  have hf0 : f 0 = 1 := (hc.1 i).injective ((hf 0).trans h.zero)
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0 (by
    rw [hf0, Circle.exp_zero])
  let θ : C(ℝ, ℝ) := ⟨fun s => F s / (2 * Real.pi), by fun_prop⟩
  have hθ : ∀ s, φ (0, s) = turns (c i) (θ s) := fun s => by
    rw [← hf, ← show Circle.exp (F s) = f s from congrFun hF s, turns]
    exact congrArg (fun x => c i (Circle.exp x)) (mul_div_cancel₀ _ Real.two_pi_pos.ne').symm
  have hθ0 : θ 0 = 0 := by simp [θ, hF0]
  have hinj : Function.Injective θ := fun s t hst => by
    have := h.isOpenEmbedding.injective ((hθ s).trans ((congrArg _ hst).trans (hθ t).symm))
    exact (Prod.ext_iff.1 this).2
  rcases θ.continuous.strictMono_of_inj hinj with hm | hm
  · exact ⟨φ, θ, h, hm, hθ0, hθ⟩
  · refine ⟨fun x => φ (x.1, -x.2), θ.comp ⟨fun s => -s, by fun_prop⟩, ⟨h.isOpenEmbedding.comp
      ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding, by simpa using h.zero,
      ?_, ?_⟩, fun s t hst => hm (neg_lt_neg hst), by simpa using hθ0, fun s => hθ (-s)⟩
    · ext x
      simpa using Set.ext_iff.1 h.preimage_seams (x.1, -x.2)
    · ext x
      simpa using Set.ext_iff.1 h.preimage_curves (x.1, -x.2)

/-- What lies to the right of the turned axis lies to the left of the axis. -/
theorem exists_left_of_isRightOf_flip {L : Set ℍ} {g : SL(2, ℝ)}
    (h : IsRightOf p c R L (g * axisFlip)) : ∃ (V : Set ℍ) (r : ℝ), IsPreconnected V ∧
      Disjoint V L ∧ R ⊆ V ∧ ∀ z : ℍ, r * (g⁻¹ • z).im < -1 * (g⁻¹ • z).re → z ∈ V := by
  obtain ⟨-, V, W, r, -, -, hV, -, -, hVW, hRV, hr, -⟩ := h
  refine ⟨V, r, hV, subset_compl_iff_disjoint_right.1 (hVW ▸ subset_union_left), hRV,
    fun z hz => hr z ?_⟩
  have hD : 0 < (g⁻¹ • z).re ^ 2 + (g⁻¹ • z).im ^ 2 := by
    nlinarith [(g⁻¹ • z).im_pos, sq_nonneg (g⁻¹ • z).re]
  rw [mul_axisFlip_inv_smul, (axisFlip_smul_re _).1, (axisFlip_smul_re _).2, ← mul_div_assoc,
    div_lt_div_iff_of_pos_right hD]
  linarith

/-- **The halves of a seam crossing have a twist in every metric.**  Which of them is on the right
is the orientation of the crossing in the metric. -/
theorem exists_halfSeams [Finite κ] {g₀ n₀ : ℕ} (hS : Surface.IsPuncturedSurface ι g₀ n₀)
    (hc : IsPantsSystem c) (hA : IsSeamSystem c A) (hi : c i 1 ∈ A) (h : IsCrossing c A i φ)
    {θ : C(ℝ, ℝ)} (hθ : StrictMono θ) (hθ0 : θ 0 = 0) (hφθ : ∀ s, φ (0, s) = turns (c i) (θ s)) :
    ∃ aR aL : C(Circle, S), IsHalfSeam c i A aR ∧ IsHalfSeam c i A aL ∧
      ∀ p, IsFiniteAreaUniformization p → ∃ u : C(ℂ, ℍ), (∀ z, p (u z) = φ (-z.im, z.re)) ∧
        (IsOrientationPreservingAt (fun z => (u z : ℂ)) 0 ∧
            (auxiliaryTwists ι p c i aR aL).Nonempty ∨
          ¬IsOrientationPreservingAt (fun z => (u z : ℂ)) 0 ∧
            (auxiliaryTwists ι p c i aL aR).Nonempty) := by
  have : T2Space S := hS.isOfType.t2Space
  have : LocallyPathConnectedSpace S := hS.isOfType.locallyPathConnectedSpace
  obtain ⟨aR, haR, hmodR⟩ := exists_halfSeam hc hA hi h
  obtain ⟨aL, haL, hmodL⟩ := exists_halfSeam hc hA hi h.neg
  refine ⟨aR, aL, haR, haL, fun p ⟨⟨Δ, hp⟩, D₀, hD₀, hvol⟩ => ?_⟩
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ _ hp.2.1 hp.2.2.1 hp.2.2.2
  have hDm : MeasurableSet (toMeasurable volume D₀) := measurableSet_toMeasurable _ _
  have hDs : p '' toMeasurable volume D₀ = univ :=
    univ_subset_iff.1 (hD₀ ▸ image_mono (subset_toMeasurable _ _))
  have hDf : volume (toMeasurable volume D₀) < ⊤ := by rwa [measure_toMeasurable]
  -- the lifts of the curves, their deck elements and coordinates along their axes
  have hlift : ∀ k, ∃ l : C(ℝ, ℍ), ∀ s, p (l s) = turns (c k) s := fun k => by
    obtain ⟨z, hz⟩ := hp.2.1.surjective (c k 1)
    obtain ⟨l, ⟨-, hl⟩, -⟩ := cov.existsUnique_continuousMap_lifts
      ⟨fun s : ℝ => c k (Circle.exp (2 * Real.pi * s)), by fun_prop⟩ 0 z (by simp [hz])
    exact ⟨l, congrFun hl⟩
  choose l hl using hlift
  choose N hN hNl using fun k => exists_deck_lift hp (hl k)
  choose g t ht hg hk using fun k => (exists_axis_coordinate hp hc (hl k) (hN k) (hNl k)).2
  obtain ⟨u, ⟨hu0, hu⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    ⟨φ, h.isOpenEmbedding.continuous⟩ (0, 0) (l i 0) (by
      show p (l i 0) = φ (0, 0)
      rw [hl, h.zero]
      simp [turns])
  have hu' : ∀ x, p (u x) = φ x := congrFun hu
  let v : C(ℝ × ℝ, ℍ) := u.comp ⟨fun x => (-x.1, x.2), by fun_prop⟩
  -- the piece on one side of the crossing
  have hpiece : ∀ {ψ : ℝ × ℝ → S} {w : C(ℝ × ℝ, ℍ)}, IsCrossing c A i ψ → (∀ x, p (w x) = ψ x) →
      w (0, 0) = l i 0 → ∃ R, Penner.IsPiece p c R ∧ range (l i) ⊆ frontier R ∧
        ∀ t s, 0 < t → w (t, s) ∈ R := by
    intro ψ w hψ hw hw0
    have hfree : ∀ t s, 0 < t → p (w (t, s)) ∉ ⋃ k, range (c k) := fun t s ht hmem =>
      ht.ne' (hψ.preimage_curves.subset (show ψ (t, s) ∈ _ from hw _ ▸ hmem))
    obtain ⟨R, hwR, hRo, hRc, hRfree, hRfr⟩ := exists_component hp (hfree 1 0 one_pos)
    have hmem : ∀ t s, 0 < t → w (t, s) ∈ R := fun t s ht =>
      mem_of_isPreconnected hRo hRfr ((((convex_Ioi (0 : ℝ)).prod convex_univ).isPreconnected).image
        w w.continuous.continuousOn) (by rintro _ ⟨x, hx, rfl⟩; exact hfree x.1 x.2 hx.1)
        ⟨w (1, 0), hwR, mem_image_of_mem w (mk_mem_prod (zero_lt_one' ℝ) (mem_univ _))⟩
        (mem_image_of_mem w (mk_mem_prod ht (mem_univ s)))
    refine ⟨R, ⟨hRo, hRc, ⟨_, hwR⟩, hRfree, hRfr⟩, ?_, hmem⟩
    refine (exists_side_of_mem_frontier hp hc (fun b r hr => isLine_range_lift hp hc hr) hRo hRc
      hRfree hRfr (hl i) ⟨l i 0, mem_range_self 0, ?_, fun hint => ?_⟩).1
    · have hc0 : Continuous fun r : ℝ => w (r, 0) := w.continuous.comp (by fun_prop)
      rw [← hw0]
      exact mem_closure_of_tendsto ((hc0.tendsto 0).mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun r (hr : r ∈ Ioi (0 : ℝ)) => hmem r 0 hr)
    · exact hRfree _ (interior_subset hint) (mem_iUnion.2 ⟨i, _, (hl i 0).symm⟩)
  obtain ⟨R, hR, hlR, huR⟩ := hpiece h hu' hu0
  obtain ⟨R', hR', hlR', hvR⟩ := hpiece (w := v) h.neg (fun x => hu' _) (by simpa [v] using hu0)
  obtain ⟨K, hK, hP, hneg, hd⟩ := hmodR hp hDm hDs hDf (hl i) (hN i) (hNl i) hu' hu0 hR hlR huR
  obtain ⟨K', hK', hP', hneg', hd'⟩ := hmodL hp hDm hDs hDf (hl i) (hN i) (hNl i) (u := v)
    (fun x => hu' _) (by simpa [v] using hu0) hR' hlR' hvR
  have hframe : IsAxisFrame p c (range (l i)) (g i) := ⟨i, l i, hl i, rfl, hk i⟩
  -- the orientation of the lifted crossing, read on the side of the left half
  let U : C(ℂ, ℍ) := u.comp ⟨fun z => (-z.im, z.re), by fun_prop⟩
  have hUp : ∀ z, p (U z) = φ (-z.im, z.re) := fun z => hu' _
  have hR'U : ∀ z : ℂ, 0 < z.im → U z ∈ R' := fun z hz => hvR z.im z.re hz
  have hUi : Function.Injective U := fun z w hzw => by
    have := h.isOpenEmbedding.injective ((hUp z).symm.trans ((congrArg p hzw).trans (hUp w)))
    exact Complex.ext (Prod.ext_iff.1 this).2 (neg_injective (Prod.ext_iff.1 this).1)
  have hUl : ∀ z, U z ∈ range (l i) → z.im = 0 := by
    rintro z ⟨s, hs⟩
    have hz : φ (-z.im, z.re) ∈ ⋃ j, range (c j) := by
      rw [← hUp, ← hs, hl]
      exact mem_iUnion.2 ⟨i, _, rfl⟩
    exact neg_eq_zero.1 (h.preimage_curves.subset hz)
  have hUθ : ∀ x : ℝ, U x = l i (θ x) := congrFun (cov.eq_of_comp_eq
    (g₁ := fun x : ℝ => U x) (g₂ := fun x => l i (θ x))
    (U.continuous.comp Complex.continuous_ofReal) ((l i).continuous.comp θ.continuous)
    (funext fun x => by simp [hUp, hl, hφθ]) 0 (by simp [U, hθ0, hu0]))
  obtain ⟨r₀, hr₀⟩ := hk i
  obtain ⟨hbot, htop⟩ := tendsto_horoCayley_of_periodic (m := fun s => (g i)⁻¹ • l i s)
    ((continuous_const_smul _).comp (l i).continuous) (ht i) (fun n s => by
      rw [hNl]
      exact zpow_smul_coordinate (Φ := (Homeomorph.smul (g i)⁻¹ : ℍ ≃ₜ ℍ)) (fun w => by
        have := hg i ((g i)⁻¹ • w)
        rw [smul_inv_smul] at this
        simp only [Homeomorph.smul_apply]
        rw [this, inv_smul_smul]) n (l i s)) fun s => hr₀ _ (mem_range_self s)
  have hor : ∀ {ε : ℝ} {V : Set ℍ} {r : ℝ}, ε = 1 ∨ ε = -1 → IsPreconnected V →
      Disjoint V (range (l i)) → R' ⊆ V →
      (∀ z : ℍ, r * ((g i)⁻¹ • z).im < ε * ((g i)⁻¹ • z).re → z ∈ V) →
      (IsOrientationPreservingAt (fun z => (U z : ℂ)) 0 ↔ ε = -1) := fun hε hV hd hRV hr =>
    isOrientationPreservingAt_iff_of_side (l i).continuous (injective_lift hp hc (hl i)) hbot htop
      U.continuous hUi hθ hUθ hUl hε hV hd hr fun z hz => hRV (hR'U z hz)
  refine ⟨U, hUp, ?_⟩
  rcases isRightOf_of_crossing hp hc h (hl i) hu' hu0 hR hR' hlR huR hvR hframe with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨V, r, hV, hVl, hRV, hr⟩ := exists_left_of_isRightOf_flip h2
    exact Or.inl ⟨(hor (Or.inr rfl) hV hVl hRV hr).2 rfl,
      nonempty_auxiliaryTwists_of_partners hS hp hc hl hN hNl ht hg hk hR hR' hlR hlR'
        h1 h2 hK hK' hP hP' hneg hneg' (hd _) (hd' _)⟩
  · obtain ⟨-, V, W, r, -, -, hV, -, -, hVW, hRV, hr, -⟩ := id h2
    refine Or.inr ⟨fun hop => ?_, nonempty_auxiliaryTwists_of_partners hS hp hc hl hN hNl ht hg hk
      hR' hR hlR' hlR h2 h1 hK' hK hP' hP hneg' hneg (hd' _) (hd _)⟩
    have := (hor (Or.inl rfl) hV (subset_compl_iff_disjoint_right.1 (hVW ▸ subset_union_left)) hRV
      fun z hz => hr z (by simpa using hz)).1 hop
    norm_num at this

/-- **Every curve of every pants decomposition has a twist angle**, on a closed surface as on a
punctured one. -/
theorem exists_isTwistAngle {g₀ n₀ : ℕ} (hS : Surface.IsPuncturedSurface ι g₀ n₀)
    (hc : IsPantsSystem c) (i : κ) : ∃ (aR aL : C(Circle, S)) (τ : FiniteAreaSpace S → ℝ),
      IsTwistAngle ι c i aR aL τ := by
  have : Finite κ := hc.2.2.2.2
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨A, hA, hi⟩ := _root_.FurtherTheory.exists_seamSystem hS hc
  obtain ⟨φ, hφ⟩ := exists_isCrossing hc.2.1 hA (hi i)
  obtain ⟨ψ, θ, hψ, hθ, hθ0, hψθ⟩ := exists_forward_crossing hc hφ
  obtain ⟨aR, aL, haR, haL, h⟩ := exists_halfSeams hS hc hA (hi i) hψ hθ hθ0 hψθ
  have key : ∀ x : FiniteAreaSpace S, ∃ t p hp, FiniteAreaSpace.mk p hp = x ∧
      t ∈ auxiliaryTwists ι p c i aR aL := fun x => by
    obtain ⟨p, hp, rfl⟩ : ∃ p hp, FiniteAreaSpace.mk p hp = x := by
      obtain ⟨⟨p, hp⟩, rfl⟩ := Quot.exists_rep x
      exact ⟨p, hp, rfl⟩
    obtain ⟨-, -, ⟨-, t, ht⟩ | ⟨-, t, ht⟩⟩ := h p hp
    · exact ⟨t, p, hp, rfl, ht⟩
    · exact ⟨-t, p ∘ mirror, hp.comp_mirror, FiniteAreaSpace.mk_comp_mirror hp,
        neg_mem_auxiliaryTwists_mirror ht⟩
  choose t ht using key
  obtain ⟨τ, rfl⟩ := exists_twistLength_eq hS ht
  exact ⟨aR, aL, τ, IsTwistAngle.of_mem hS hc hA haR haL ht⟩

end FurtherNotions.ClosedTwist
