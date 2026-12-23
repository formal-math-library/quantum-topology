/-
Values along a segment of transverse positions of a cocore.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Moved
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Generic
import Canon.Lemmas.Lasagna.TwoHandle.Fold.PlaneMove

/-!
# Transport of values along transverse positions

If a filling is transverse to all discs over a segment in one handle and its balls miss them, its
values for the charts with cocores at the two ends agree.  Indeed a move of the cocore along the
segment, cut off near the rim, carries an isotopy to a standard filling through fillings
transverse at one end to one through fillings transverse at the other, and keeps standard
fillings standard.

## Main results

* `Lasagna.HandleChart.TransversePoint.map`: transversality after a diffeomorphism.
* `Lasagna.HandleChart.HasValue.transport`: values at the two ends of a transverse segment.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}

namespace HandleChart

/-- A diffeomorphism which carries a disc `w = const` to such a disc by the identity of the
second coordinate keeps transversality to it. -/
theorem TransversePoint.map {i : Fin m} {y y' : ℂ × ℂ} {S : Surface (𝓡∂ 4) W}
    (h : H.TransversePoint i y S.frames) (φ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
    (hy : φ (H i y) = H i y')
    (hd : ∀ v : ℂ, tangentMap (𝓡∂ 4) (𝓡∂ 4) φ (H.push i y (0, v)) = H.push i y' (0, v)) :
    H.TransversePoint i y'
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) '' S.frames) := by
  rintro _ ⟨Q, hQ, rfl⟩ hQp
  have hpr := S.proj_eq_of_mem_frames hQ
  obtain ⟨⟨x, v₁⟩, ⟨x', v₂⟩⟩ := Q
  cases (hpr : x' = x)
  have hx : x = H i y := φ.injective (hQp.trans hy.symm)
  subst hx
  have ht := h _ hQ rfl
  let w₁ : EuclideanSpace ℝ (Fin 4) := v₁
  let w₂ : EuclideanSpace ℝ (Fin 4) := v₂
  let D : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) φ (H i y)).toLinearMap
  have hsurj : Surjective D := (φ.mfderivToContinuousLinearEquiv (by simp) (H i y)).surjective
  have ht' : Submodule.span ℝ ({w₁, w₂} : Set (EuclideanSpace ℝ (Fin 4))) ⊔
      Submodule.span ℝ (range fun v : ℂ =>
        ((H.push i y (0, v)).snd : EuclideanSpace ℝ (Fin 4))) = ⊤ := ht
  have e := congrArg (Submodule.map D) ht'
  rw [Submodule.map_top, LinearMap.range_eq_top.2 hsurj, Submodule.map_sup, Submodule.map_span,
    Submodule.map_span, image_pair] at e
  refine Eq.trans ?_ e
  show Submodule.span ℝ ({D w₁, D w₂} : Set (EuclideanSpace ℝ (Fin 4))) ⊔ _ = _
  refine congrArg _ (congrArg (Submodule.span ℝ) (Eq.trans (congrArg range (funext fun v => ?_))
    (range_comp D _)))
  exact (congrArg (fun r : TangentBundle (𝓡∂ 4) W => (r.snd : EuclideanSpace ℝ (Fin 4)))
    (hd v)).symm

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {i : Fin m} {a b : ℂ}
  {A : Theory.{v} R N} {d : ι → ℤ × ℤ} {v : ∀ j, A.space (Ls j) (d j)}
  {x : ⨁ α : Fin m → ℤ, CabledHomology A T α}
  {P P' : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w}
  {hP' : ∀ j w, 1 ≤ ‖w‖ → P' j w = w}

/-- **Values along a transverse segment.**  If all discs over the segment from `a` to `b` in the
`i`-th handle are transverse to the surface and miss the balls, a value for cocores at `a` is one
for cocores at `b`, the other cocores unchanged. -/
theorem HasValue.transport (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hi : P i 0 = a) (hi' : P' i 0 = b) (hne : ∀ j ≠ i, P' j 0 = P j 0)
    (htr : ∀ w ∈ segment ℝ a b, H.TransverseAt i w F.surface.frames)
    (hball : ∀ j, ∀ y ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1, H i y ∉ (F.ball j).image)
    (h : (H.shift P hP).HasValue A F d v x) : (H.shift P' hP').HasValue A F d v x := by
  classical
  have ha1 : ‖a‖ < 1 := hi ▸ norm_apply_lt_one (P i) (hP i) (by simp)
  have hb1 : ‖b‖ < 1 := hi' ▸ norm_apply_lt_one (P' i) (hP' i) (by simp)
  obtain ⟨k, r, D, G, hFG, hD, rfl⟩ := h
  have hF := hFG.isTransverse.1
  obtain ⟨ψ, hψ, hst⟩ := hFG
  have hG : H.IsStandard r D G := (H.isStandard_shift_iff P hP).1 hD
  -- the compact set swept out, and a radius beyond it
  set B : Set W := ⋃ j, (F.ball j).image
  set X : Set W := (fun q : ℝ × W => ψ q.1 q.2) '' (Icc (0 : ℝ) 1 ×ˢ (F.surface.carrier ∪ B))
  have hX : IsCompact X := (isCompact_Icc.prod (F.surface.isCompact_carrier'.union
    (isCompact_iUnion fun j => (F.ball j).isCompact_image))).image hψ.1.continuous
  have hXi : ∀ y ∈ X, (𝓡∂ 4).IsInteriorPoint y := by
    rintro _ ⟨⟨u, y⟩, ⟨-, hy⟩, rfl⟩
    have hy' : (𝓡∂ 4).IsInteriorPoint y := by
      rcases hy with hy | hy
      · exact isInteriorPoint_of_mem_carrier F hy
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy
        obtain ⟨U, -, hU, -, -, -, hi⟩ := (F.ball j).exists_open'
        exact hi p (hU hp)
    rcases (𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint (ψ u y) with h | h
    · exact h
    · have e : y = ψ u y := (ψ u).injective (hψ.2.2.1 u _ h).symm
      show (𝓡∂ 4).IsInteriorPoint (ψ u y)
      rw [← e]
      exact hy'
  have hXmem : ∀ u ∈ Icc (0 : ℝ) 1,
      ψ u '' F.surface.carrier ⊆ X ∧ ∀ j, ψ u '' (F.ball j).image ⊆ X := fun u hu =>
    ⟨image_subset_iff.2 fun y hy => ⟨(u, y), ⟨hu, Or.inl hy⟩, rfl⟩,
      fun j => image_subset_iff.2 fun y hy => ⟨(u, y), ⟨hu, Or.inr (mem_iUnion.2 ⟨j, hy⟩)⟩, rfl⟩⟩
  have hF₀ : F.surface.carrier ⊆ X ∧ ∀ j, (F.ball j).image ⊆ X := by
    obtain ⟨h1, h2⟩ := hXmem 0 (left_mem_Icc.2 zero_le_one)
    refine ⟨fun y hy => ?_, fun j y hy => ?_⟩
    · exact h1 ⟨y, hy, hψ.2.1 y⟩
    · exact h2 j ⟨y, hy, hψ.2.1 y⟩
  have hK := isCompact_prod_handlePart (H := H) hg i hX hXi isClosed_closedBall
    (subset_refl (closedBall (0 : ℂ) 1))
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hρ⟩ := exists_pos_lt_subset_ball (x := (0 : ℂ)) one_pos
    (hK.image continuous_snd).isClosed (by rintro _ ⟨y, hy, rfl⟩; exact hy.1.2)
  obtain ⟨χ, hχ, hχI, hχ1, Cχ, hCχ, hCχb, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_closedBall (0 : ℂ) ρ) isOpen_ball (closedBall_subset_ball hρ1)
  -- the move of the cocores
  obtain ⟨Bp, c, hBp, hc0, hc1, hc⟩ := exists_planeMove ha1 hb1
  have hBc : ∀ s, Bp s (c s) = b := fun s => by
    rw [(hc s).2.self_of_nhds]
    exact add_sub_cancel _ _
  obtain ⟨Bp', hBp', hBinv⟩ := hBp.exists_inverse
  obtain ⟨CB, hCB, hCBb, hBid⟩ := hBp.2.2.2
  let σ : ℝ → ℂ → ℝ := fun τ z => Real.smoothTransition τ * χ z
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ => σ p.1 p.2.2 :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hχ.comp (contDiff_snd.comp contDiff_snd))
  let Ξ : ℝ → ℂ × ℂ → ℂ × ℂ := fun τ q => (Bp (σ τ q.2) q.1, q.2)
  have hBU : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ⊆ handleDomain := ball_prod_subset
  have hΞ : Manifold.IsSupportedFamily (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) Ξ := by
    refine ⟨(hBp.1.comp (hσ.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd), fun q => ?_, ⟨fun τ q => (Bp' (σ τ q.2) q.1, q.2),
      (hBp'.1.comp (hσ.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd), fun τ q => ?_⟩,
      CB ×ˢ Cχ, hCB.prod hCχ, prod_mono hCBb hCχb, fun τ q hq => ?_⟩
    · simp [Ξ, σ, Real.smoothTransition.zero_of_nonpos, hBp.2.1]
    · simp only [Ξ, (hBinv _ _).1, (hBinv _ _).2, and_self]
    · by_cases h1 : q.1 ∈ CB
      · have h2 : χ q.2 = 0 := hχ0 _ fun h => hq ⟨h1, h⟩
        simp [Ξ, σ, h2, hBp.2.1]
      · simp [Ξ, hBid _ _ h1]
  obtain ⟨Φ, hΦ, hΦ0, hΦb, ⟨C, hC, hCO, -, hΦout⟩, hΦH, hΦd⟩ := exists_isotopy_implant
    isOpen_domain (H.isLocalDiffeomorphAt' i) (H.injOn_apply i) hBU hΞ
  -- the points moved onto the new cocore
  have hpre : ∀ τ, ∀ y ∈ X, ∀ z : ℂ, ‖z‖ < 1 → Φ τ y = H i (b, z) →
      y = H i (c (Real.smoothTransition τ), z) ∧ z ∈ ball (0 : ℂ) ρ := by
    intro τ y hy z hz he
    have hbz : ((b, z) : ℂ × ℂ) ∈ handleDomain :=
      hBU ⟨mem_ball_zero_iff.2 hb1, mem_ball_zero_iff.2 hz⟩
    obtain ⟨q, hq, rfl⟩ : y ∈ H i '' handleDomain := by
      by_contra hn
      exact hn ⟨_, hbz, he.symm.trans (hΦout τ y fun h => hn (image_mono (hCO.trans hBU) h))⟩
    have hΞq : Ξ τ q = (b, z) := H.injOn_apply i ((hΞ.mono hBU).mem_iff τ q |>.2 hq) hbz
      ((hΦH τ q hq).symm.trans he)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hΞq
    have h2' : q.2 = z := h2
    have hq1 : ‖q.1‖ < 1 := by
      by_contra hge
      have : Bp (σ τ q.2) q.1 = q.1 := hBp.eq_of_notMem _ fun h =>
        hge (mem_ball_zero_iff.1 h)
      exact hge ((this.symm.trans h1) ▸ hb1)
    have hzρ : z ∈ ball (0 : ℂ) ρ :=
      hρ ⟨q, ⟨⟨mem_closedBall_zero_iff.2 hq1.le, hq.2⟩, hq, hy⟩, h2'⟩
    have hσ1 : σ τ q.2 = Real.smoothTransition τ := by
      simp [σ, h2', hχ1.self_of_nhdsSet z (ball_subset_closedBall hzρ)]
    have h1' : Bp (σ τ q.2) q.1 = Bp (σ τ q.2) (c (Real.smoothTransition τ)) := by
      rw [hσ1, hBc, ← hσ1]
      exact h1
    exact ⟨congrArg (H i) (Prod.ext ((hBp.bijective _).1 h1') h2'), hzρ⟩
  have hgerm : ∀ τ, ∀ z ∈ ball (0 : ℂ) ρ,
      Φ τ (H i (c (Real.smoothTransition τ), z)) = H i (b, z) ∧
      ∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ τ) (H.push i (c (Real.smoothTransition τ), z) v) =
        H.push i (b, z) v := by
    intro τ z hz
    set s := Real.smoothTransition τ with hs
    have hq : ((c s, z) : ℂ × ℂ) ∈ handleDomain := hBU ⟨(convex_ball (0 : ℂ) 1).segment_subset
      (mem_ball_zero_iff.2 ha1) (mem_ball_zero_iff.2 hb1) (hc s).1,
      ball_subset_ball hρ1.le hz⟩
    have hχn : ∀ᶠ z' in 𝓝 z, χ z' = 1 :=
      hχ1.filter_mono (nhds_le_nhdsSet (ball_subset_closedBall hz))
    have hev : Ξ τ =ᶠ[𝓝 (c s, z)] fun q => q + ((b - c s, 0) : ℂ × ℂ) := by
      filter_upwards [continuous_fst.continuousAt.eventually (hc s).2,
        continuous_snd.continuousAt.eventually hχn] with q hq1 hq2
      simp only [Ξ, σ, hq2, mul_one, ← hs, hq1]
      exact Prod.ext rfl (add_zero _).symm
    have he : Ξ τ (c s, z) = (b, z) := by
      rw [hev.eq_of_nhds]
      simp
    refine ⟨by rw [hΦH τ _ hq, he], fun v => ?_⟩
    show tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ τ) (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) ⟨(c s, z), v⟩) = _
    rw [hΦd τ _ hq v, he, hev.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    rfl
  have hclosed : IsClosed (H i '' C) := (hC.image_of_continuousOn
    ((H.contMDiffOn_apply i).continuousOn.mono (hCO.trans hBU))).isClosed
  have hout : ∀ τ, ∀ y ∉ H i '' C, ⇑(Φ τ) =ᶠ[𝓝 y] id := fun τ y hy =>
    eventually_of_mem (hclosed.isOpen_compl.mem_nhds hy) fun y' hy' => hΦout τ y' hy'
  have hother : ∀ j ≠ i, ∀ q ∈ handleDomain, H j q ∉ H i '' C := fun j hj q hq ⟨q', hq', e⟩ =>
    hj (H.injective' i j q' (hBU (hCO hq')) q hq e).1.symm
  -- a set of balls and a surface in `X`, before and after a move
  have hmove : ∀ τ, ∀ S : Surface (𝓡∂ 4) W, S.carrier ⊆ X → ∀ Bs : ι → Set W,
      (∀ j, Bs j ⊆ X) →
      H.TransverseAt i (c (Real.smoothTransition τ)) S.frames →
      (∀ j z, ‖z‖ < 1 → H i (c (Real.smoothTransition τ), z) ∉ Bs j) →
      (∀ j ≠ i, H.TransverseAt j (P j 0) S.frames) →
      (∀ l, ∀ j ≠ i, ∀ z, ‖z‖ < 1 → H j (P j 0, z) ∉ Bs l) →
      (H.shift P' hP').IsTransverse (fun j => Φ τ '' Bs j)
        (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ τ)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ τ)) ''
          S.frames) := by
    intro τ S hS Bs hBs ht hb ht' hb'
    refine (isTransverse_shift_iff H P' hP').2 ⟨fun l j z hz hmem => ?_, fun j => ?_⟩
    · obtain ⟨y, hy, he⟩ := hmem
      by_cases hji : j = i
      · subst hji
        rw [hi'] at he
        obtain ⟨rfl, -⟩ := hpre τ y (hBs l hy) z hz he
        exact hb l z hz hy
      · have hq : ((P' j 0, z) : ℂ × ℂ) ∈ handleDomain := hBU
          ⟨mem_ball_zero_iff.2 (norm_apply_lt_one (P' j) (hP' j) (by simp)),
            mem_ball_zero_iff.2 hz⟩
        have := (Φ τ).injective (he.trans (hΦout τ _ (hother j hji _ hq)).symm)
        subst this
        rw [hne j hji] at hy
        exact hb' l j hji z hz hy
    · refine transverseAt_iff_transversePoint.2 fun z hz => ?_
      by_cases hji : j = i
      · subst hji
        rw [hi']
        intro Q hQ hQp
        obtain ⟨Q₀, hQ₀, rfl⟩ := id hQ
        obtain ⟨he, hzρ⟩ := hpre τ Q₀.1.proj
          (hS (S.proj_mem_carrier_of_mem_frames hQ₀).1) z hz hQp
        obtain ⟨h1, h2⟩ := hgerm τ z hzρ
        exact (transverseAt_iff_transversePoint.1 ht z hz).map (Φ τ) h1 (fun v => h2 _) _ hQ hQp
      · rw [hne j hji]
        have hq : ((P j 0, z) : ℂ × ℂ) ∈ handleDomain := hBU
          ⟨mem_ball_zero_iff.2 (norm_apply_lt_one (P j) (hP j) (by simp)),
            mem_ball_zero_iff.2 hz⟩
        refine (transverseAt_iff_transversePoint.1 (ht' j hji) z hz).map (Φ τ)
          (hΦout τ _ (hother j hji _ hq)) fun v => ?_
        exact tangentMap_eq_self_of_eventuallyEq (hout τ _ (hother j hji _ hq))
  obtain ⟨hFb, hFt⟩ := (isTransverse_shift_iff H P hP).1 hF
  -- the moved filling
  obtain ⟨F', hF', -, -⟩ := F.exists_isIsotopyTo hΦ hΦ0 hΦb
  have hFF' : (H.shift P' hP').TransverseIsotopic F F' := ⟨Φ, hF', fun τ _ =>
    hmove τ F.surface hF₀.1 _ hF₀.2 (htr _ (hc _).1)
      (fun j z hz => hball j _ ⟨(hc _).1, mem_ball_zero_iff.2 hz⟩) (fun j _ => hFt j)
      fun l j _ z hz => hFb l j z hz⟩
  -- the conjugate isotopy
  let θ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W := fun u => (Φ 1).symm.trans ((ψ u).trans (Φ 1))
  have hθ : ∀ u y, θ u (Φ 1 y) = Φ 1 (ψ u y) := fun u y => by simp [θ]
  have hθt : ∀ u (q : TangentBundle (𝓡∂ 4) W),
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ u) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ 1) q) =
        tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ 1) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u) q) := fun u q => by
    rw [tangentMap_symm_trans_apply, tangentMap_trans_apply]
  obtain ⟨G', hG', -, -⟩ := F'.exists_isIsotopyTo (ψ := θ)
    ((Φ 1).contMDiff.comp (hψ.1.comp (contMDiff_fst.prodMk
      ((Φ 1).symm.contMDiff.comp contMDiff_snd))))
    (fun y => by simp [θ, hψ.2.1])
    (fun u y hy => by
      have h' : (Φ 1).symm y = y := by
        conv_lhs => rw [← hΦb 1 y hy]
        exact (Φ 1).symm_apply_apply y
      simp [θ, h', hψ.2.2.1 u y hy, hΦb 1 y hy])
  have hfr' := hF'.2.2.2.2.2.1
  have hF'G' : (H.shift P' hP').TransverseIsotopic F' G' := by
    refine ⟨θ, hG', fun u hu => ?_⟩
    obtain ⟨hb', ht'⟩ := (isTransverse_shift_iff H P hP).1 (hst u hu)
    have key := hmove 1 (F.surface.push (ψ u)) (hXmem u hu).1 _ (hXmem u hu).2
      (by rw [Real.smoothTransition.one, hc1, ← hi]; exact ht' i)
      (fun j z hz => by rw [Real.smoothTransition.one, hc1, ← hi]; exact hb' j i z hz)
      (fun j _ => ht' j) fun l j _ z hz => hb' l j z hz
    have e1 : (fun j => θ u '' (F'.ball j).image) =
        fun j => Φ 1 '' (ψ u '' (F.ball j).image) := funext fun j => by
      rw [← image_image_ball hF', image_image, image_image]
      exact image_congr fun y _ => hθ u y
    rw [e1, ← hfr', image_image]
    refine Eq.mp (congrArg _ ?_) key
    show Prod.map _ _ '' (Prod.map _ _ '' F.surface.frames) = _
    rw [image_image]
    exact image_congr fun q _ => Prod.ext (hθt u q.1).symm (hθt u q.2).symm
  refine ⟨k, r, D, G', hFF'.trans hF'G', (H.isStandard_shift_iff P' hP').2 ?_, rfl⟩
  -- the moved standard filling is standard
  obtain ⟨hr, hDb, hDc, hDf, hDn⟩ := hG
  have hgb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      g (r • p) ∉ H i '' C := fun p hp ⟨q, hq, e⟩ => by
    have hq' := hCO hq
    refine H.notMem_ball' i q.1 q.2 (mem_ball_zero_iff.1 hq'.1).le (mem_ball_zero_iff.1 hq'.2)
      ⟨r • p, ?_, e.symm⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hp)).trans_lt hr.2
  let Bf : Fin m → ℂ → ℂ := fun j => if j = i then Bp 1 else id
  have hcore : ∀ (s : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r →
      Φ 1 (H s.1 (w, s.point)) = H s.1 (Bf s.1 w, s.point) ∧
      ∀ u z, tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ 1) (H.push s.1 (w, s.point) (u, z)) =
        H.push s.1 (Bf s.1 w, s.point) (fderiv ℝ (Bf s.1) w u, z) := by
    intro s w hw
    have hq : ((w, s.point) : ℂ × ℂ) ∈ handleDomain :=
      ⟨mem_ball_zero_iff.2 (hw.trans_lt (by linarith [hr.1])),
        mem_ball_zero_iff.2 s.norm_point_lt⟩
    by_cases hs : s.1 = i
    · have hzρ : s.point ∈ ball (0 : ℂ) ρ := by
        refine hρ ⟨((0 : ℂ), s.point), ⟨⟨mem_closedBall_self zero_le_one, hq.2⟩,
          ⟨mem_ball_self two_pos, hq.2⟩, ?_⟩, rfl⟩
        refine (hXmem 1 (right_mem_Icc.2 zero_le_one)).1 ?_
        rw [hψ.2.2.2.2.1, hDc]
        exact Or.inl ⟨s, 0, by rw [norm_zero]; linarith [hr.2], by rw [hs]⟩
      have hBf : Bf s.1 = Bp 1 := if_pos hs
      have hev : Ξ 1 =ᶠ[𝓝 (w, s.point)] fun q => (Bp 1 q.1, q.2) := by
        filter_upwards [continuous_snd.continuousAt.eventually
          (hχ1.filter_mono (nhds_le_nhdsSet (ball_subset_closedBall hzρ)))] with q hq2
        simp [Ξ, σ, hq2]
      rw [hBf, hs]
      refine ⟨by rw [hΦH 1 _ hq, hev.eq_of_nhds], fun u z => ?_⟩
      have hd : HasFDerivAt (fun q : ℂ × ℂ => (Bp 1 q.1, q.2))
          ((fderiv ℝ (Bp 1) w).prodMap (ContinuousLinearMap.id ℝ ℂ)) (w, s.point) :=
        HasFDerivAt.prodMap (p := (w, s.point))
          (((hBp.contDiff 1).differentiable (by simp) w).hasFDerivAt) (hasFDerivAt_id s.point)
      show tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ 1)
        (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) ⟨(w, s.point), (u, z)⟩) = _
      refine (hΦd 1 _ hq _).trans ?_
      rw [hev.eq_of_nhds, hev.fderiv_eq, hd.fderiv]
      rfl
    · have hBf : Bf s.1 = id := if_neg hs
      rw [hBf]
      refine ⟨hΦout 1 _ (hother _ hs _ hq), fun u z => ?_⟩
      rw [fderiv_id]
      exact tangentMap_eq_self_of_eventuallyEq (hout 1 _ (hother _ hs _ hq))
  have hBb : ∀ j, Bijective (Bf j) := fun j => by
    by_cases hj : j = i <;> simp [Bf, hj, hBp.bijective, bijective_id]
  have hBfix : ∀ j w, 1 ≤ ‖w‖ → Bf j w = w := fun j w hw => by
    by_cases hj : j = i
    · simp only [Bf, if_pos hj]
      exact hBp.eq_of_notMem 1 fun h => not_lt.2 hw (mem_ball_zero_iff.1 h)
    · simp [Bf, hj]
  have hBdet : ∀ j w, 0 < (fderiv ℝ (Bf j) w).det := fun j w => by
    by_cases hj : j = i
    · simp only [Bf, if_pos hj]
      exact hBp.det_fderiv_pos 1 w
    · simp [Bf, hj, ContinuousLinearMap.det]
  have hDfix : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ 1 (g (r • p)) = g (r • p) :=
    fun p hp => hΦout 1 _ (hgb p hp)
  have hDtan : ∀ q : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      q.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ 1) (tangentMap (𝓡 4) (𝓡∂ 4) (fun y => g (r • y)) q) =
        tangentMap (𝓡 4) (𝓡∂ 4) (fun y => g (r • y)) q := fun q hq =>
    tangentMap_eq_self_of_eventuallyEq (hout 1 _ (hgb _ hq))
  have hball' : ∀ j p, p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      (G'.ball j).toFun p = Φ 1 ((G.ball j).toFun p) := fun j p hp => by
    rw [← hG'.2.2.2.1 j p hp, ← hF'.2.2.2.1 j p hp, hθ, hψ.2.2.2.1 j p hp]
  have hcar : G'.surface.carrier = Φ 1 '' G.surface.carrier := by
    rw [← hG'.2.2.2.2.1, ← hF'.2.2.2.2.1, ← hψ.2.2.2.2.1, image_image, image_image]
    exact image_congr fun y _ => hθ 1 y
  have hfrm : G'.surface.frames = Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ 1))
      (tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ 1)) '' G.surface.frames := by
    rw [← hG'.2.2.2.2.2.1, ← hfr', ← hψ.2.2.2.2.2.1, image_image, image_image]
    exact image_congr fun q _ => Prod.ext (hθt 1 q.1) (hθt 1 q.2)
  have hnrm : G'.surface.normal = tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ 1) '' G.surface.normal := by
    rw [← hG'.2.2.2.2.2.2, ← hF'.2.2.2.2.2.2, ← hψ.2.2.2.2.2.2, image_image, image_image]
    exact image_congr fun q _ => hθt 1 q
  refine ⟨hr, fun j p hp => ?_, ?_, ?_, ?_⟩
  · rw [hball' j p hp, hDb j p hp, hDfix _ (ball_subset_closedBall
      (D.image_subset' j (mem_image_of_mem _ hp)))]
  · rw [hcar, hDc, image_union]
    congr 1
    · refine Eq.trans ?_ (H.coreCarrier_eq_moved hr.2.le hBb hBfix)
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨s, w, hw, rfl⟩, rfl⟩
        exact ⟨s, w, hw, (hcore s w hw).1⟩
      · rintro _ ⟨s, w, hw, rfl⟩
        exact ⟨_, ⟨s, w, hw, rfl⟩, (hcore s w hw).1⟩
    · rw [image_image]
      exact image_congr fun p hp => hDfix p (D.carrier_subset' hp)
  · rw [hfrm, hDf, image_union]
    congr 1
    · refine Eq.trans ?_ (H.coreFrames_eq_moved hr.2.le hBb hBfix hBdet)
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨s, w, u, v, hw, hd, rfl⟩, rfl⟩
        exact ⟨s, w, u, v, hw, hd, Prod.ext ((hcore s w hw).2 u 0) ((hcore s w hw).2 v 0)⟩
      · rintro _ ⟨s, w, u, v, hw, hd, rfl⟩
        exact ⟨_, ⟨s, w, u, v, hw, hd, rfl⟩,
          Prod.ext ((hcore s w hw).2 u 0) ((hcore s w hw).2 v 0)⟩
    · rw [image_image]
      exact image_congr fun q hq => Prod.ext
        (hDtan _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).1))
        (hDtan _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).2))
  · rw [hnrm, hDn, image_union]
    congr 1
    · refine Eq.trans ?_ (H.coreNormal_eq_moved hr.2.le hBb hBfix)
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨s, w, hw, rfl⟩, rfl⟩
        exact ⟨s, w, hw, ((hcore s w hw).2 0 Complex.I).trans (by rw [map_zero])⟩
      · rintro _ ⟨s, w, hw, rfl⟩
        exact ⟨_, ⟨s, w, hw, rfl⟩, ((hcore s w hw).2 0 Complex.I).trans (by rw [map_zero])⟩
    · rw [image_image]
      exact image_congr fun q hq =>
        hDtan _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hq))

end HandleChart

end Lasagna

end
