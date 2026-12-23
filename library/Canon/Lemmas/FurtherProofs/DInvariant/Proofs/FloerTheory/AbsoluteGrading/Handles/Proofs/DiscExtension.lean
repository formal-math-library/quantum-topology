import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.LoopDisc
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.LevelDiffeo
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Handles.Proofs.PlaneDrawing

/-!
# Extending a map over a disc

Let a map of a surface less a disc into a closed surface of the same genus be given, the disc
missing a pointed system.  The circles and the point go to a pointed system, whose plane drawing
shows that what is left out is a disc, so the map extends.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsPointedSystem.exists_extension`: the
  extension. -/

open Set Function Metric Topology Filter FloerAnalysis

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- An open, bounded, nonempty set of the plane with frontier on the unit circle is the disc. -/
theorem eq_ball_of_closure_subset {A K : Set ℂ} (hA : IsOpen A) (hne : A.Nonempty)
    (hK : IsCompact K) (hAK : A ⊆ K) (hd : Disjoint A (sphere 0 1))
    (hcl : closure A ⊆ A ∪ sphere 0 1) : A = ball 0 1 := by
  have key : ∀ C : Set ℂ, IsPreconnected C → Disjoint C (sphere 0 1) →
      (A ∩ C).Nonempty → C ⊆ A := fun C hC hdC hn =>
    hC.subset_of_closure_inter_subset hA (by rwa [inter_comm] at hn) fun x hx =>
      (hcl hx.1).resolve_right fun h => disjoint_left.1 hdC hx.2 h
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hout : ∀ x ∈ A, ‖x‖ ≤ 1 := fun x hx => by
    by_contra hgt
    rw [not_le] at hgt
    have hC : IsPreconnected ((fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioi 1 ×ˢ univ)) :=
      (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by
        simp only [circleMap]
        fun_prop)
    have hnorm : ∀ p : ℝ × ℝ, 1 < p.1 → ‖circleMap 0 p.1 p.2‖ = p.1 := fun p hp => by
      rw [norm_circleMap_zero, abs_of_pos (by linarith)]
    have hsub := key _ hC (disjoint_left.2 (by
      rintro _ ⟨p, ⟨hp, -⟩, rfl⟩ h
      rw [mem_sphere_zero_iff_norm, hnorm p hp] at h
      exact hp.ne' h)) ⟨x, hx, (‖x‖, Complex.arg x), ⟨hgt, mem_univ _⟩, by
        simp [circleMap, Complex.norm_mul_exp_arg_mul_I]⟩
    have hbig := hR (hAK (hsub ⟨(max R 1 + 1, 0),
      ⟨show 1 < max R 1 + 1 by linarith [le_max_right R 1], mem_univ _⟩, rfl⟩))
    rw [mem_closedBall_zero_iff, hnorm _ (by linarith [le_max_right R 1])] at hbig
    linarith [le_max_left R 1]
  have hsub : A ⊆ ball 0 1 := fun x hx => mem_ball_zero_iff.2
    ((hout x hx).lt_of_ne fun e => disjoint_left.1 hd hx (mem_sphere_zero_iff_norm.2 e))
  obtain ⟨x, hx⟩ := hne
  exact hsub.antisymm (key _ (convex_ball 0 1).isPreconnected
    (disjoint_left.2 fun y hy h => (mem_ball.1 hy).ne (mem_sphere.1 h)) ⟨x, hx, hsub hx⟩)

/-- Points of an open set outside a closed disc in it stay joined without the open disc. -/
theorem isPreconnected_diff_disc {X : Type*} [TopologicalSpace X] [T2Space X] {U : Set X}
    (hU : IsPreconnected U) {e : OpenPartialHomeomorph ℂ X} (he : e.source = univ)
    (hsub : e '' closedBall 0 1 ⊆ U) : IsPreconnected (U \ e '' ball 0 1) := by
  have hB : IsOpen (e '' ball 0 1) :=
    e.isOpen_image_of_subset_source isOpen_ball (he ▸ subset_univ _)
  have hD : IsClosed (e '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn
      (e.continuousOn.mono (he ▸ subset_univ _))).isClosed
  have hs : IsPreconnected (e '' sphere (0 : ℂ) 1) :=
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1).image _
      (e.continuousOn.mono (he ▸ subset_univ _))
  rw [isPreconnected_closed_iff] at hU ⊢
  intro t t' ht ht' hcov hn hn'
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hsU : e '' sphere 0 1 ⊆ U \ e '' ball 0 1 := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨hsub ⟨u, sphere_subset_closedBall hu, rfl⟩, ?_⟩
    rintro ⟨v, hv, hvu⟩
    rw [e.injOn (he ▸ mem_univ v) (he ▸ mem_univ u) hvu] at hv
    exact (mem_ball.1 hv).ne (mem_sphere.1 hu)
  have main : ∀ s s' : Set X, IsClosed s → IsClosed s' → U \ e '' ball 0 1 ⊆ s ∪ s' →
      ((U \ e '' ball 0 1) ∩ s').Nonempty → (U \ e '' ball 0 1) ∩ (s ∩ s') = ∅ →
      e '' sphere 0 1 ⊆ s → False := by
    intro s s' hsc hs'c hcov' hn1 hemp' hsph
    obtain ⟨p, hp, hps'⟩ := hn1
    obtain ⟨q, hqU, hq, hq'⟩ := hU (s ∪ e '' closedBall 0 1) (s' \ e '' ball 0 1)
      (hsc.union hD) (hs'c.sdiff hB) (fun x hx => by
        by_cases hxb : x ∈ e '' ball 0 1
        · exact Or.inl (Or.inr (image_mono ball_subset_closedBall hxb))
        · exact (hcov' ⟨hx, hxb⟩).imp Or.inl fun h => ⟨h, hxb⟩)
      ⟨e 0, hsub ⟨0, mem_closedBall_self zero_le_one, rfl⟩,
        Or.inr ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩
      ⟨p, hp.1, hps', hp.2⟩
    refine eq_empty_iff_forall_notMem.1 hemp' q ⟨⟨hqU, hq'.2⟩, hq.elim id ?_, hq'.1⟩
    rintro ⟨u, hu, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with h | h
    · exact absurd ⟨u, mem_ball_zero_iff.2 h, rfl⟩ hq'.2
    · exact hsph ⟨u, mem_sphere_zero_iff_norm.2 h, rfl⟩
  have hcase : e '' sphere 0 1 ⊆ t ∨ e '' sphere 0 1 ⊆ t' := by
    by_contra hc
    rw [not_or, not_subset, not_subset] at hc
    obtain ⟨⟨p, hp, hpt⟩, q, hq, hqt⟩ := hc
    obtain ⟨r, hr, hrt⟩ := isPreconnected_closed_iff.1 hs t t' ht ht' (hsU.trans hcov)
      ⟨q, hq, (hcov (hsU hq)).resolve_right hqt⟩ ⟨p, hp, (hcov (hsU hp)).resolve_left hpt⟩
    exact eq_empty_iff_forall_notMem.1 hemp r ⟨hsU hr, hrt⟩
  rcases hcase with h | h
  · exact main t t' ht ht' hcov hn' hemp h
  · exact main t' t ht' ht (by rwa [union_comm]) hn (by rwa [inter_comm t' t]) h

/-- The Jacobian of a diffeomorphism between open sets of the plane vanishes nowhere. -/
theorem det_fderiv_ne_zero_of_openPartialHomeomorph (H : OpenPartialHomeomorph ℂ ℂ)
    (h : ContDiffOn ℝ ∞ H H.source) (h' : ContDiffOn ℝ ∞ H.symm H.target) {u : ℂ}
    (hu : u ∈ H.source) : (fderiv ℝ H u).det ≠ 0 := by
  have h1 := ((h.contDiffAt (H.open_source.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((h'.contDiffAt (H.open_target.mem_nhds (H.map_source hu))).differentiableAt
    (by simp)).hasFDerivAt
  have h3 := (h2.comp u h1).congr_of_eventuallyEq (f₁ := id)
    (Filter.eventually_of_mem (H.open_source.mem_nhds hu) fun v hv => (H.left_inv hv).symm)
  have hd := congrArg ContinuousLinearMap.det ((hasFDerivAt_id u).unique h3)
  intro h0
  simp [ContinuousLinearMap.det, LinearMap.det_comp] at hd h0
  rw [h0, mul_zero] at hd
  exact one_ne_zero hd

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {z : S} {g : ℕ}
  {a : Fin g → Circle → S}

/-- **The extension.**  A positive map of a neighbourhood of the surface less a disc, which misses a
pointed system, into a closed surface of the same genus agrees outside the disc with a positive
diffeomorphism. -/
theorem IsPointedSystem.exists_extension {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] (ha : IsPointedSystem z a) (hS' : Surface.IsOfType S' g 0 0)
    {e : OpenPartialHomeomorph ℂ S} (he : e.source = univ)
    (hes : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (hes' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target)
    {j : OpenPartialHomeomorph S S'} (hsrc : (e '' ball 0 1)ᶜ ⊆ j.source)
    (hj : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ j j.source)
    (hj' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ j.symm j.target)
    (hjo : IsOrientationPreservingOn j j.source)
    (hz : z ∉ e '' closedBall 0 1)
    (hoff : ∀ i, Disjoint (range (a i)) (e '' closedBall 0 1)) :
    ∃ m : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S', IsOrientationPreservingOn m univ ∧
      EqOn m j (e '' ball 0 1)ᶜ := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S'
  have := ha.isOfType.compactSpace
  have := hS'.compactSpace
  have := ha.isOfType.connectedSpace
  have := hS'.connectedSpace
  have : LocallyConnectedSpace S' := ChartedSpace.locallyConnectedSpace ℂ S'
  have hinje : Injective e := fun u v h => e.injOn (he ▸ mem_univ u) (he ▸ mem_univ v) h
  have hbD : e '' ball 0 1 ⊆ e '' closedBall 0 1 := image_mono ball_subset_closedBall
  have hball : IsOpen (e '' ball 0 1) :=
    e.isOpen_image_of_subset_source isOpen_ball (he ▸ subset_univ _)
  have hDc : IsClosed (e '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hes.continuous).isClosed
  set K' : Set S' := j '' (e '' ball 0 1)ᶜ
  have hK' : IsClosed K' := (hball.isClosed_compl.isCompact.image_of_continuousOn
    (j.continuousOn.mono hsrc)).isClosed
  set W : Set S' := K'ᶜ
  have hjopen : IsOpen (j '' (e '' closedBall 0 1)ᶜ) :=
    j.isOpen_image_of_subset_source hDc.isOpen_compl ((compl_subset_compl.2 hbD).trans hsrc)
  have hclW : closure W ⊆ W ∪ j '' (e '' sphere 0 1) := fun x hx => by
    by_cases hxK : x ∈ K'
    · obtain ⟨y, hy, rfl⟩ := hxK
      by_cases hyD : y ∈ e '' closedBall 0 1
      · obtain ⟨u, hu, rfl⟩ := hyD
        refine Or.inr ⟨e u, ⟨u, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hu).eq_of_not_lt
          fun h => hy ⟨u, mem_ball_zero_iff.2 h, rfl⟩), rfl⟩, rfl⟩
      · obtain ⟨q, hqj, hqW⟩ := mem_closure_iff.1 hx _ hjopen ⟨y, hyD, rfl⟩
        exact absurd (image_mono (compl_subset_compl.2 hbD) hqj) hqW
    · exact Or.inl hxK
  have hinW : ∀ x ∈ j.source, x ∈ e '' ball 0 1 → j x ∈ W := fun x hx hxb => by
    rintro ⟨y, hy, hyx⟩
    exact hy (j.injOn (hsrc hy) hx hyx ▸ hxb)
  -- the carried system
  have hmemj : ∀ i t, a i t ∈ j.source := fun i t =>
    hsrc fun h => disjoint_left.1 (hoff i) (mem_range_self t) (hbD h)
  have hoffW : ∀ y ∉ e '' closedBall 0 1, j y ∉ closure W := fun y hy h => by
    rcases hclW h with h | ⟨v, ⟨u, hu, rfl⟩, huy⟩
    · exact h ⟨y, fun hb => hy (hbD hb), rfl⟩
    · have hu' : e u ∈ (e '' ball 0 1)ᶜ := fun ⟨w, hw, hwu⟩ =>
        (mem_ball.1 (hinje hwu ▸ hw)).ne (mem_sphere.1 hu)
      exact hy ((j.injOn (hsrc hu') (hsrc fun hb => hy (hbD hb)) huy) ▸
        ⟨u, sphere_subset_closedBall hu, rfl⟩)
  have hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (j ∘ a i) := fun i => by
    obtain ⟨h₁, h₂, h₃⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1
      (ha.isSmoothEmbedding i)
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨hj.comp_contMDiff h₁ (hmemj i), fun s t h => h₂ (j.injOn (hmemj i s) (hmemj i t) h),
        fun x => ?_⟩
    rw [mfderiv_comp x ((hj.contMDiffAt (j.open_source.mem_nhds (hmemj i x))).mdifferentiableAt
      (by simp)) (h₁.mdifferentiable (by simp) _)]
    exact ((fun (L : ℂ →L[ℝ] ℂ) (h : L.det ≠ 0) =>
      (L.toContinuousLinearEquivOfDetNeZero h).injective) _ (hjo _ (hmemj i x)).ne').comp (h₃ x)
  have hconn : IsConnected (⋃ i, range (j ∘ a i))ᶜ := by
    set O : Set S' := (⋃ i, range (j ∘ a i))ᶜ
    set V : Set S := (⋃ i, range (a i))ᶜ \ e '' ball 0 1
    have hV : IsPreconnected (j '' V) :=
      (isPreconnected_diff_disc ha.isConnected_compl.isPreconnected he fun y hy h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hoff i) hi hy).image _
        (j.continuousOn.mono fun y hy => hsrc hy.2)
    have hVO : j '' V ⊆ O := by
      rintro _ ⟨y, hy, rfl⟩ h
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
      exact hy.1 (mem_iUnion.2 ⟨i, t, j.injOn (hmemj i t) (hsrc hy.2) ht⟩)
    have hzV : z ∈ V := ⟨fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact ha.notMem i hi, fun h => hz (hbD h)⟩
    have hOo : IsOpen O := (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hemb i).isEmbedding.continuous).isClosed).isOpen_compl
    refine isConnected_iff_connectedSpace.2 ?_
    refine @ConnectedSpace.mk _ _ ?_ ⟨⟨j z, hVO ⟨z, hzV, rfl⟩⟩⟩
    refine isPreconnected_iff_preconnectedSpace.1 ?_
    refine isPreconnected_of_forall (j z) fun p hp => ⟨connectedComponentIn O p, ?_, ?_,
      mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩
    · exact connectedComponentIn_subset O p
    set C := connectedComponentIn O p
    by_cases hm : (C ∩ j '' V).Nonempty
    · obtain ⟨q, hqC, hqV⟩ := hm
      rw [show C = connectedComponentIn O q from connectedComponentIn_eq hqC]
      exact hV.subset_connectedComponentIn hqV hVO ⟨z, hzV, rfl⟩
    · have hCW : C ⊆ W := fun q hq ⟨y, hy, hyq⟩ => hm ⟨q, hq, y, ⟨fun h => by
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
        exact connectedComponentIn_subset O p hq (mem_iUnion.2 ⟨i, t, hyq⟩), hy⟩, hyq⟩
      have hCc : IsClosed C := by
        refine closure_eq_iff_isClosed.1 (subset_antisymm ?_ subset_closure)
        refine isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure (mem_connectedComponentIn hp)) fun q hq h => ?_
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
        exact hoffW _ (fun hD => disjoint_left.1 (hoff i) (mem_range_self t) hD)
          (closure_mono hCW hq)
      have huniv : C = univ := IsClopen.eq_univ ⟨hCc, hOo.connectedComponentIn⟩
        ⟨p, mem_connectedComponentIn hp⟩
      exact absurd ⟨j z, huniv ▸ mem_univ _, z, hzV, rfl⟩ hm
  have ha' : IsPointedSystem (j z) fun i => j ∘ a i :=
    { isOfType := hS'
      isSmoothEmbedding := hemb
      disjoint := fun i k hik => disjoint_left.2 <| by
        rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
        exact disjoint_left.1 (ha.disjoint hik) (mem_range_self s)
          ⟨t, j.injOn (hmemj k t) (hmemj i s) ht⟩
      notMem := fun i ⟨t, ht⟩ => ha.notMem i ⟨t, j.injOn (hmemj i t)
        (hsrc fun h => hz (hbD h)) ht⟩
      isConnected_compl := hconn }
  obtain ⟨Φ₀, hΦ₀s, hΦ₀, hΦ₀'⟩ := ha'.exists_planeDrawing
  have hWU : closure W ⊆ Φ₀.source := fun x hx => by
    rw [hΦ₀s]
    rintro (rfl | h)
    · exact hoffW z hz hx
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      exact hoffW _ (fun hD => disjoint_left.1 (hoff i) (mem_range_self t) hD) hx
  have hsphW : ∀ u ∈ sphere (0 : ℂ) 1, e u ∈ j.source ∧ j (e u) ∈ closure W := fun u hu => by
    have hmem : e u ∈ j.source := hsrc fun ⟨v, hv, hvu⟩ =>
      (mem_ball.1 (hinje hvu ▸ hv)).ne (mem_sphere.1 hu)
    refine ⟨hmem, ?_⟩
    have hcl : u ∈ closure (ball (0 : ℂ) 1 ∩ e ⁻¹' j.source) := by
      rw [inter_comm]
      refine (j.open_source.preimage hes.continuous).inter_closure ⟨hmem, ?_⟩
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact sphere_subset_closedBall hu
    refine closure_mono ?_ (mem_closure_image (f := ⇑j ∘ ⇑e)
      ((j.continuousAt hmem).comp hes.continuous.continuousAt) hcl)
    rintro _ ⟨v, ⟨hv, hvj⟩, rfl⟩
    exact hinW _ hvj ⟨v, hv, rfl⟩
  -- a drawing which is positive along the rim
  obtain ⟨Φ, hΦs, hΦ, hΦ', hpos⟩ : ∃ Φ : OpenPartialHomeomorph S' ℂ, Φ.source = Φ₀.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ.symm Φ.target ∧
      ∀ u ∈ sphere (0 : ℂ) 1, 0 < (fderiv ℝ (Φ ∘ j ∘ e) u).det := by
    set H := e.trans (j.trans Φ₀)
    have hHs : sphere (0 : ℂ) 1 ⊆ H.source := fun u hu => by
      obtain ⟨h1, h2⟩ := hsphW u hu
      exact ⟨(show u ∈ e.source by rw [he]; trivial), h1, hWU h2⟩
    have hH : ContDiffOn ℝ ∞ H H.source := contMDiffOn_iff_contDiffOn.1
      (hΦ₀.comp (hj.comp hes.contMDiffOn fun u hu => hu.2.1) fun u hu => hu.2.2)
    have hH' : ContDiffOn ℝ ∞ H.symm H.target := contMDiffOn_iff_contDiffOn.1
      (hes'.comp (hj'.comp (hΦ₀'.mono fun v hv => hv.1.1) fun v hv => hv.1.2) fun v hv => hv.2)
    have hne : ∀ u ∈ sphere (0 : ℂ) 1, (fderiv ℝ H u).det ≠ 0 := fun u hu =>
      det_fderiv_ne_zero_of_openPartialHomeomorph H hH hH' (hHs hu)
    have hc : ContinuousOn (fun u => (fderiv ℝ H u).det) (sphere (0 : ℂ) 1) :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        ((hH.continuousOn_fderiv_of_isOpen H.open_source (by simp)).mono hHs)
    have hsph : IsPreconnected (sphere (0 : ℂ) 1) :=
      isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 norm_one
    rcases lt_or_gt_of_ne (hne 1 h1) with hlt | hgt
    · set c := Complex.conjCLE.toHomeomorph
      have hcs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c := Complex.conjCLE.contDiff.contMDiff
      have hcs' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm := Complex.conjCLE.symm.contDiff.contMDiff
      refine ⟨Φ₀.transHomeomorph c, rfl, hcs.comp_contMDiffOn hΦ₀,
        hΦ₀'.comp hcs'.contMDiffOn fun v hv => hv, fun u hu => ?_⟩
      have hd : (fderiv ℝ H u).det < 0 := by
        rcases lt_or_gt_of_ne (hne u hu) with h | h
        · exact h
        · obtain ⟨w, hw, hw0⟩ := hsph.intermediate_value h1 hu hc ⟨hlt.le, h.le⟩
          exact absurd hw0 (hne w hw)
      rw [show (Φ₀.transHomeomorph c) ∘ j ∘ e = Complex.conjCLE ∘ H from rfl,
        fderiv_comp u Complex.conjCLE.differentiableAt
        ((hH.contDiffAt (H.open_source.mem_nhds (hHs hu))).differentiableAt (by simp)),
        ContinuousLinearEquiv.fderiv]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp] at hd ⊢
      rw [LinearMap.det_comp]
      exact mul_pos_of_neg_of_neg (by
        rw [show ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Complex.conjAe.toLinearMap from rfl,
          Complex.det_conjAe]
        norm_num) hd
    · refine ⟨Φ₀, rfl, hΦ₀, hΦ₀', fun u hu => ?_⟩
      rcases lt_or_gt_of_ne (hne u hu) with h | h
      · obtain ⟨w, hw, hw0⟩ := hsph.intermediate_value hu h1 hc ⟨h.le, hgt.le⟩
        exact absurd hw0 (hne w hw)
      · exact h
  rw [← hΦs] at hWU
  set h := e.trans (j.trans Φ)
  have hmem : ∀ u, u ∈ h.source ↔ e u ∈ j.source ∧ j (e u) ∈ Φ.source := fun u =>
    ⟨fun hu => hu.2, fun hu => ⟨(show u ∈ e.source by rw [he]; trivial), hu⟩⟩
  have hhs : sphere (0 : ℂ) 1 ⊆ h.source := fun u hu =>
    (hmem u).2 ⟨(hsphW u hu).1, hWU (hsphW u hu).2⟩
  have hh : ContDiffOn ℝ ∞ h h.source := contMDiffOn_iff_contDiffOn.1
    (hΦ.comp (hj.comp hes.contMDiffOn fun u hu => hu.2.1) fun u hu => hu.2.2)
  set c : ℝ → ℂ := fun t => circleMap 0 1 (2 * π * t)
  have hc : Canon.PlaneCurves.IsLoop c :=
    { contDiff := (contDiff_circleMap 0 1).comp (contDiff_const.mul contDiff_id)
      periodic := fun t => by
        simp only [c, mul_add, mul_one]
        exact periodic_circleMap 0 1 _
      inj := fun s t hst => by
        obtain ⟨m, hm⟩ := (circleMap_eq_circleMap_iff 0 one_ne_zero).1 hst
        refine ⟨-m, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) ?_⟩
        have hm' := congrArg Complex.im hm
        simp at hm'
        push_cast
        linarith
      deriv_ne := fun t => by
        have hd : HasDerivAt c _ t := (hasDerivAt_circleMap 0 1 (2 * π * t)).scomp t
          ((hasDerivAt_id' t).const_mul (2 * π))
        rw [hd.deriv]
        simp [circleMap, Real.pi_ne_zero] }
  have hrc : range c = sphere (0 : ℂ) 1 := Standardisation.range_circleMap_two_pi
  have hloop : Canon.PlaneCurves.IsLoop (h ∘ c) :=
    { contDiff := hh.comp_contDiff hc.contDiff fun t => hhs (hrc ▸ mem_range_self t)
      periodic := fun t => congrArg h (hc.periodic t)
      inj := fun s t hst => hc.inj s t
        (h.injOn (hhs (hrc ▸ mem_range_self s)) (hhs (hrc ▸ mem_range_self t)) hst)
      deriv_ne := fun t => by
        have hm : c t ∈ h.source := hhs (hrc ▸ mem_range_self t)
        rw [(((hh.contDiffAt (h.open_source.mem_nhds hm)).differentiableAt (by simp)
          ).hasFDerivAt.comp_hasDerivAt t
          (hc.contDiff.differentiable (by simp) t).hasDerivAt).deriv]
        intro h0
        exact hc.deriv_ne t (((fderiv ℝ h (c t)).toContinuousLinearEquivOfDetNeZero
          (hpos _ (hrc ▸ mem_range_self t)).ne').injective (a₂ := 0) (by
            rw [map_zero]
            exact h0)) }
  -- what is left out is drawn onto the inside of the image of the rim
  obtain ⟨D, hD⟩ := Standardisation.exists_disc_param hloop
  have himg : h '' range c = range (h ∘ c) := (range_comp h c).symm
  have hWΦ : W ⊆ Φ.source := subset_closure.trans hWU
  have hinside : Φ '' W = Jordan.inside (h '' range c) := by
    rw [himg, Standardisation.inside_range_of_param hD]
    set A : Set ℂ := D.symm '' (Φ '' W)
    have hKc : IsCompact (D.symm '' (Φ '' closure W)) :=
      (isClosed_closure.isCompact.image_of_continuousOn (Φ.continuousOn.mono hWU)).image
        D.symm.continuous
    have hA : A = ball 0 1 := by
      refine eq_ball_of_closure_subset
        (D.symm.toHomeomorph.isOpenMap _ (Φ.isOpen_image_of_subset_source hK'.isOpen_compl hWΦ))
        ?_ hKc (image_mono (image_mono subset_closure)) (disjoint_left.2 ?_) ?_
      · obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1
          (show (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) by
            rw [closure_ball (0 : ℂ) one_ne_zero]; simp)
          _ h.open_source (hhs (mem_sphere_zero_iff_norm.2 norm_one))
        exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _
          (hinW _ ((hmem u).1 hu).1 ⟨u, hu', rfl⟩))⟩
      · rintro x ⟨_, ⟨w, hw, rfl⟩, rfl⟩ hs
        have h1 : Φ w ∈ range (h ∘ c) := by
          rw [← Standardisation.image_sphere_of_param hD]
          exact ⟨_, hs, D.apply_symm_apply _⟩
        obtain ⟨t, ht⟩ := h1
        have hm := hsphW (c t) (hrc ▸ mem_range_self t)
        have := Φ.injOn (hWU hm.2) (hWΦ hw) ht
        exact hw (this ▸ ⟨e (c t), fun ⟨v, hv, hvu⟩ =>
          (mem_ball.1 (hinje hvu ▸ hv)).ne (mem_sphere.1 (hrc ▸ mem_range_self t)), rfl⟩)
      · refine (closure_minimal (image_mono (image_mono subset_closure)) hKc.isClosed).trans ?_
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        rcases hclW hw with hw | ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        · exact Or.inl (mem_image_of_mem _ (mem_image_of_mem _ hw))
        · obtain ⟨t, rfl⟩ := hrc.symm ▸ hu
          refine Or.inr ?_
          obtain ⟨v, hv, hve⟩ := (Standardisation.image_sphere_of_param hD).symm ▸
            (mem_range_self t : (h ∘ c) t ∈ range (h ∘ c))
          have : D.symm ((h ∘ c) t) = v := by rw [← hve, D.symm_apply_apply]
          exact this ▸ hv
    rw [← hA, ← image_comp]
    simp
  obtain ⟨Q, -, hQnear, hQin⟩ := Standardisation.exists_diffeomorph_near_loop hc h.open_source
    (hrc ▸ hhs) hh (h.injOn.mono (hrc ▸ hhs)) (fun u hu => hpos u (hrc ▸ hu)) fun u hu hin => by
      rw [← hinside] at hin
      obtain ⟨w, hw, hwu⟩ := hin
      have hm := (hmem u).1 hu.1
      rw [Φ.injOn (hWΦ hw) hm.2 hwu] at hw
      refine hw ⟨e u, fun ⟨v, hv, hvu⟩ => ?_, rfl⟩
      have h2 := hu.2
      rw [hrc] at h2
      rw [hinje hvu] at hv
      exact disjoint_left.1 (Jordan.disjoint_inside_outside _)
        ((Jordan.inside_sphere one_pos).symm ▸ hv) h2
  rw [← hinside, hrc, Jordan.inside_sphere one_pos] at hQin
  obtain ⟨V, hV, hsV, hQV⟩ : ∃ V : Set ℂ, IsOpen V ∧ sphere (0 : ℂ) 1 ⊆ V ∧
      ∀ u ∈ V, u ∈ h.source ∧ Q u = h u := by
    refine ⟨interior {u : ℂ | u ∈ h.source ∧ Q u = h u}, isOpen_interior, fun u hu => ?_,
      fun u hu => interior_subset (s := {u : ℂ | u ∈ h.source ∧ Q u = h u}) hu⟩
    exact mem_interior_iff_mem_nhds.2
      ((show ∀ᶠ v in 𝓝 u, v ∈ h.source from h.open_source.mem_nhds (hhs hu)).and
        (hQnear u (hrc.symm ▸ hu)))
  obtain ⟨ε, hε, hεV⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hV hsV
  have hband : ∀ u : ℂ, 1 ≤ ‖u‖ → ‖u‖ < 1 + ε → u ∈ h.source ∧ Q u = h u := fun u h1 h2 => by
    refine hQV u (hεV (mem_thickening_iff.2 ⟨(‖u‖⁻¹ : ℝ) • u, ?_, ?_⟩))
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith)]
    · rw [dist_eq_norm, show u - (‖u‖⁻¹ : ℝ) • u = (1 - ‖u‖⁻¹) • u by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ h1)),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      linarith
  have hQt : ∀ u ∈ ball (0 : ℂ) (1 + ε), Q u ∈ Φ.target := fun u hu => by
    rcases lt_or_ge ‖u‖ 1 with hlt | hge
    · obtain ⟨w, hw, hwu⟩ := hQin ▸ mem_image_of_mem Q (mem_ball_zero_iff.2 hlt)
      exact hwu ▸ Φ.map_source (hWΦ hw)
    · obtain ⟨hm, hq⟩ := hband u hge (mem_ball_zero_iff.1 hu)
      exact hq ▸ Φ.map_source ((hmem u).1 hm).2
  -- the two pieces
  set e₁ := j.restrOpen _ hDc.isOpen_compl
  set e₂ := ((e.restrOpen (ball 0 (1 + ε)) isOpen_ball).symm.trans
    (Q.toHomeomorph.toOpenPartialHomeomorph.trans Φ.symm))
  have hp1 : ∀ x, x ∈ e₁.source ↔ x ∉ e '' closedBall 0 1 := fun x =>
    ⟨fun hx => hx.2, fun hx => ⟨hsrc fun hb => hx (hbD hb), hx⟩⟩
  have hp2 : ∀ x ∈ e₂.source, ∃ u ∈ ball (0 : ℂ) (1 + ε), e u = x ∧ e₂ x = Φ.symm (Q u) :=
    fun x hx => ⟨e.symm x, hx.1.2, e.right_inv hx.1.1, rfl⟩
  have hp2' : ∀ u ∈ ball (0 : ℂ) (1 + ε), e u ∈ e₂.source ∧ e₂ (e u) = Φ.symm (Q u) :=
    fun u hu => by
      have hl : e.symm (e u) = u := e.left_inv (he ▸ mem_univ u)
      refine ⟨⟨⟨e.map_source (he ▸ mem_univ u), ?_⟩, mem_univ _, ?_⟩, congrArg (Φ.symm ∘ Q) hl⟩
      · show e.symm (e u) ∈ ball _ _
        rwa [hl]
      · show Q (e.symm (e u)) ∈ Φ.target
        rw [hl]
        exact hQt u hu
  have houter : ∀ u ∈ ball (0 : ℂ) (1 + ε), 1 ≤ ‖u‖ →
      e u ∈ j.source ∧ Φ.symm (Q u) = j (e u) := fun u hu h1 => by
    obtain ⟨hm, hq⟩ := hband u h1 (mem_ball_zero_iff.1 hu)
    exact ⟨((hmem u).1 hm).1, by rw [hq]; exact Φ.left_inv ((hmem u).1 hm).2⟩
  have : Nonempty S := ⟨z⟩
  obtain ⟨m, hms, hmt, hm1, hm2e, hmc, hmc'⟩ := Manifold.exists_openPartialHomeomorph_union
    (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (n := ∞) e₁ e₂ (hj.mono inter_subset_left)
    (hj'.mono fun y hy => hy.1)
    ((hΦ'.comp (Q.contMDiff.comp_contMDiffOn (hes'.mono fun x hx => hx.1.1))
      fun x hx => hx.2.2))
    ((hes.comp_contMDiffOn
      (Q.symm.contMDiff.comp_contMDiffOn (hΦ.mono fun y hy => hy.1.1))))
    (fun x hx1 hx2 => by
      obtain ⟨u, hu, rfl, hx⟩ := hp2 x hx2
      have h1 : 1 ≤ ‖u‖ := not_lt.1 fun hlt =>
        (hp1 _).1 hx1 ⟨u, mem_closedBall_zero_iff.2 hlt.le, rfl⟩
      exact ((houter u hu h1).2.symm.trans hx.symm))
    (fun y hy1 hy2 => by
      obtain ⟨u, hu, hux, hy⟩ := hp2 _ (e₂.map_target hy2)
      rw [e₂.right_inv hy2] at hy
      have hx := e₁.map_target hy1
      rcases lt_or_ge ‖u‖ 1 with hlt | hge
      · obtain ⟨w, hw, hwu⟩ := hQin ▸ mem_image_of_mem Q (mem_ball_zero_iff.2 hlt)
        rw [← hwu, Φ.left_inv (hWΦ hw)] at hy
        exact absurd ⟨e₁.symm y, fun hb => (hp1 _).1 hx (hbD hb), e₁.right_inv hy1⟩ (hy ▸ hw)
      · obtain ⟨hsu, hju⟩ := houter u hu hge
        have : e₁.symm y = e u := j.injOn hx.1 hsu
          ((e₁.right_inv hy1).trans (hy.trans hju))
        exact this ▸ (hp2' u hu).1)
  have hsuniv : m.source = univ := by
    rw [hms, eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ e '' closedBall 0 1
    · obtain ⟨u, hu, rfl⟩ := hx
      exact Or.inr (hp2' u (mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hu]))).1
    · exact Or.inl ((hp1 x).2 hx)
  have htuniv : m.target = univ := by
    rw [hmt, eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ K'
    · obtain ⟨x, hx, rfl⟩ := hy
      by_cases hxD : x ∈ e '' closedBall 0 1
      · obtain ⟨u, hu, rfl⟩ := hxD
        have h1 : 1 ≤ ‖u‖ := not_lt.1 fun hlt => hx ⟨u, mem_ball_zero_iff.2 hlt, rfl⟩
        have hu' : u ∈ ball (0 : ℂ) (1 + ε) :=
          mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hu])
        have := e₂.map_source (hp2' u hu').1
        rw [(hp2' u hu').2, (houter u hu' h1).2] at this
        exact Or.inr this
      · exact Or.inl (e₁.map_source ((hp1 x).2 hxD))
    · obtain ⟨u, hu, huy⟩ := hQin.symm ▸ mem_image_of_mem Φ (show y ∈ W from hy)
      have hu' : u ∈ ball (0 : ℂ) (1 + ε) :=
        ball_subset_ball (by linarith) hu
      have := e₂.map_source (hp2' u hu').1
      rw [(hp2' u hu').2, huy, Φ.left_inv (hWΦ hy)] at this
      exact Or.inr this
  let M : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S' :=
    { toFun := m
      invFun := m.symm
      left_inv := fun x => m.left_inv (hsuniv ▸ mem_univ x)
      right_inv := fun y => m.right_inv (htuniv ▸ mem_univ y)
      contMDiff_toFun := contMDiffOn_univ.1 (hmc.mono hsuniv.ge)
      contMDiff_invFun := contMDiffOn_univ.1 (hmc'.mono htuniv.ge) }
  refine ⟨M, ?_, fun x hx => ?_⟩
  · have hev : m =ᶠ[𝓝 z] j := Filter.eventually_of_mem
      (e₁.open_source.mem_nhds ((hp1 z).2 hz)) fun x hx => hm1 hx
    have := FloerAnalysis.MOV.isOrientationPreservingOn_of_isPreconnected m hmc hmc'
      (hsuniv ▸ isPreconnected_univ) (x := z) (hsuniv ▸ mem_univ z)
      (by rw [hev.mfderiv_eq]; exact hjo z (hsrc fun hb => hz (hbD hb)))
    exact hsuniv ▸ this
  · by_cases hxD : x ∈ e '' closedBall 0 1
    · obtain ⟨u, hu, rfl⟩ := hxD
      have h1 : 1 ≤ ‖u‖ := not_lt.1 fun hlt => hx ⟨u, mem_ball_zero_iff.2 hlt, rfl⟩
      have hu' : u ∈ ball (0 : ℂ) (1 + ε) :=
        mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hu])
      show m (e u) = j (e u)
      have hm2 : m (e u) = e₂ (e u) := by
        exact hm2e (hp2' u hu').1
      rw [hm2, (hp2' u hu').2, (houter u hu' h1).2]
    · exact hm1 ((hp1 x).2 hxD)

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
