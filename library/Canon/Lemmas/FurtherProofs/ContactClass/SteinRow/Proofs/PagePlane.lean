/-
A disc in a page of an open book as the unit disc of plane coordinates.
-/
import Canon.Bridge.Proofs.RogerYang.Disc.PlaneChart
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.DoubleSurface
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FrameReflection
import Canon.Lemmas.Surface.EmbeddedCircleBand

/-!
# Plane coordinates on a page

A closed disc in a page of an open book whose edge is a smooth circle is the unit disc in smooth
coordinates on a plane in the page.  On the surface of a surgery on the binding this holds for the
page off the tube and the tunnels, whose edge is the last lower circle.

## Main results

* `FurtherProofs.ContactClass.exists_pagePlane`: the coordinates.
* `FurtherProofs.ContactClass.BookFrame.exists_pagePlane`: those of the page cut by the tunnels.
-/

open Set Function Metric Topology FarFloer.LensSpace FloerAnalysis FloerAnalysis.Surgery
open HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Disc

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ}

/-- **A disc in a page** whose edge is a smooth circle is the unit disc of plane coordinates in the
page. -/
theorem exists_pagePlane [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    {T : Knot.Tube L} (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)) {δ : ℂ → M}
    (hδ : ContinuousOn δ (closedBall 0 1)) (hδi : InjOn δ (closedBall 0 1))
    (hδp : ∀ z ∈ closedBall (0 : ℂ) 1, ρ (δ z) = -1 ∧ δ z ∉ ⋃ i, range (L i)) {γ : ℝ → M}
    (hγ : Skein.KCF.IsLoop (𝓡 3) γ) (hrim : δ '' sphere 0 1 = range γ) :
    ∃ g : ℂ → M, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ g ∧ Injective g ∧
      (∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g z) ∧ ρ (g z) = -1 ∧ g z ∉ ⋃ i, range (L i)) ∧
      g '' closedBall 0 1 = δ '' closedBall 0 1 ∧ g '' sphere 0 1 = range γ := by
  obtain ⟨X, _, _, _, _, _, ι, -, -, hemb, hι, hιinj, hrange, -, -, -, -, -, hlift⟩ :=
    FarFloer.Contact.exists_doubleSurface o hsm hρ
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) X
  -- the disc and its edge on the double of the page
  have hδX : ∀ z : closedBall (0 : ℂ) 1, ∃ x, ι x = δ z := fun z =>
    hrange.ge (Or.inr (Or.inr (hδp z z.2).1))
  choose d hd using hδX
  have hdc : Continuous d := hemb.continuous_iff.2 (by
    rw [show ι ∘ d = fun z : closedBall (0 : ℂ) 1 => δ z from funext hd]
    exact hδ.domRestrict)
  have hdi : Injective d := fun a b h => Subtype.ext (hδi a.2 b.2 (by rw [← hd, ← hd, h]))
  have hγX : ∀ t, ∃ x, ι x = γ t := fun t => by
    obtain ⟨z, hz, h⟩ := hrim.ge (mem_range_self t)
    exact ⟨d ⟨z, sphere_subset_closedBall hz⟩, (hd _).trans h⟩
  choose c hc using hγX
  have hιc : ι ∘ c = γ := funext hc
  have hcs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c :=
    contMDiffOn_univ.1 (hlift (by rw [hιc]; exact hγ.contMDiff.contMDiffOn))
  have hιd : ∀ s, ι '' (d '' {z | (z : ℂ) ∈ s}) = δ '' (closedBall 0 1 ∩ s) := fun s => by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, ⟨z.2, hz⟩, (hd z).symm⟩
    · rintro ⟨z, ⟨hz, hs⟩, rfl⟩
      exact ⟨_, ⟨⟨z, hz⟩, hs, rfl⟩, hd _⟩
  obtain ⟨Ψ, hΨ, hΨs, hΨs', hΨd, hΨc, -⟩ := Skein.RogerYang.Disc.exists_planeChart
    (d := ⟨d, hdc⟩) (hdc.isClosedEmbedding hdi).isEmbedding hcs
    (fun t => hemb.injective (by rw [hc, hc, hγ.periodic]))
    (fun s t h => hγ.eq_add_int s t (by rw [← hc, ← hc, h]))
    (fun t h => hγ.mfderiv_ne_zero t (ContinuousLinearMap.ext_ring (by
      rw [← hιc]
      refine (mfderiv_comp_apply t ((hι _).mdifferentiableAt (by simp))
        ((hcs t).mdifferentiableAt (by simp)) (1 : ℝ)).trans ?_
      rw [h]
      exact map_zero _))) (hemb.injective.image_injective (by
      rw [← range_comp, hιc, ← hrim, ← inter_eq_self_of_subset_right (sphere_subset_closedBall
        (x := (0 : ℂ)) (ε := 1)), ← hιd]
      congr 2
      ext z
      simp))
  -- a plane about the disc in the page
  have hB : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  have hP : IsOpen {x | ρ (ι x) = -1 ∧ ι x ∉ ⋃ i, range (L i)} := isOpen_iff_mem_nhds.2
    fun x ⟨h1, h2⟩ => by
      have h3 : ContinuousAt (fun y => (ρ (ι y)).re) x := Complex.continuous_re.continuousAt.comp
        ((hsm _ h2).1.continuousAt.comp hemb.continuous.continuousAt)
      filter_upwards [(hB.preimage hemb.continuous).isOpen_compl.mem_nhds h2,
        h3.eventually_lt continuousAt_const (show (ρ (ι x)).re < 0 by simp [h1])] with y hy hy'
      refine ⟨((hrange.le (mem_range_self y)).resolve_left hy).resolve_left fun h => ?_, hy⟩
      rw [h, Complex.one_re] at hy'
      exact absurd hy' (by norm_num)
  obtain ⟨ε, hε, hεP⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (Ψ.isOpen_inter_preimage hP) fun z hz => ⟨hΨ hz, by
      obtain ⟨w, hw⟩ := hΨd.le (mem_image_of_mem Ψ hz)
      show ρ (ι (Ψ z)) = -1 ∧ ι (Ψ z) ∉ _
      rw [← hw]
      exact (hd w).symm ▸ hδp w w.2⟩
  rw [thickening_closedBall hε zero_le_one] at hεP
  obtain ⟨ψ, σ, hψ, hσ, hψr, hσψ, -, hψ1, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) zero_le_one (lt_add_of_pos_left 1 hε)
  have hψP : ∀ z, ψ z ∈ Ψ.source ∩ Ψ ⁻¹' {x | ρ (ι x) = -1 ∧ ι x ∉ ⋃ i, range (L i)} := fun z =>
    hεP (mem_ball_zero_iff.2 (hψr z))
  have hψi : ∀ s ⊆ closedBall (0 : ℂ) 1, ψ '' s = s := fun s hs =>
    (image_congr fun z hz => hψ1 z (mem_closedBall_zero_iff.1 (hs hz))).trans (image_id s)
  have hΨψ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (Ψ ∘ ψ) :=
    hΨs.comp_contMDiff hψ.contMDiff fun z => (hψP z).1
  have hinv : LeftInverse (σ ∘ Ψ.symm) (Ψ ∘ ψ) := fun z => by
    simp only [comp_apply, Ψ.left_inv (hψP z).1, hσψ]
  refine ⟨ι ∘ Ψ ∘ ψ, hι.comp hΨψ, hemb.injective.comp hinv.injective,
    fun z => ⟨?_, (hψP z).2⟩, ?_, ?_⟩
  · have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (σ ∘ Ψ.symm) ((Ψ ∘ ψ) z) :=
      ContDiffAt.comp_contMDiffAt (by
        rw [comp_apply, Ψ.left_inv (hψP z).1]
        exact hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψr z))))
        (hΨs'.contMDiffAt (Ψ.open_target.mem_nhds (Ψ.map_source (hψP z).1)))
    rw [mfderiv_comp z ((hι _).mdifferentiableAt (by simp)) ((hΨψ z).mdifferentiableAt (by simp))]
    exact (hιinj _).comp (Skein.RogerYang.Disc.injective_mfderiv_of_leftInverse
      ((hΨψ z).mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp)) (.of_forall hinv))
  · have h1 := hιd univ
    simp only [mem_univ, ofPred_true, image_univ, inter_univ] at h1
    rw [image_comp, image_comp, hψi _ Subset.rfl, hΨd]
    exact h1
  · rw [image_comp, image_comp, hψi _ sphere_subset_closedBall, hΨc, ← range_comp, hιc]

end Disc

section Tunnels

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M} {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ} {c : M × ℝ → M}
  {δ₀ δ₁ δ₂ : ℂ → M}

/-- The edge of the page off the tunnels is the part of the surface in the page. -/
theorem image_sphere_pageDisc (h : IsPageTunnels θ H T G)
    (hD : IsPageDiscs θ H T G Q a c δ₀ δ₁ δ₂) :
    δ₀ '' sphere 0 1 = {x ∈ frontier (tunnelBody T (pageTunnel H G)) | θ x = -1} := by
  have hφ := h.isTunnelCharts
  -- points of the page off the profiles in the surface
  have key : ∀ {q}, q ∈ cutPage θ T → q ∉ pageProfile G →
      (q ∈ frontier (tunnelBody T (pageTunnel H G)) ↔ q ∈ pageRim T ∪ pageProfileClosure G) :=
    fun {q} hq hn => by
      have h1 : pageOffset G q = 0 := le_antisymm
        (not_lt.1 fun h2 => hn ((h.pageOffset_pos_iff hq).1 h2)) (h.pageOffset_mem q).1
      have h2 := h.pageSweep_mem_frontier_iff hq (s := 0) (by simp)
      simpa [pageSweep, h1, h.isPageTurn.2.1] using h2
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 := hD.image_zero.le (mem_image_of_mem δ₀ (sphere_subset_closedBall hz))
    refine ⟨(key h1.1 h1.2).2 ?_, h1.1.1⟩
    by_contra h2
    obtain ⟨w, hw, he⟩ := hD.image_zero_ball.ge ⟨h1.1, h2⟩
    rw [hD.injOn_zero (ball_subset_closedBall hw) (sphere_subset_closedBall hz) he] at hw
    exact (mem_ball.1 hw).ne hz
  · rintro ⟨hx, hθ⟩
    have h1 : x ∈ tunnelExterior T (pageTunnel H G) :=
      (tunnelExterior_inter_tunnelBody hφ ▸ hx :).1
    rw [h.tunnelExterior_eq] at h1
    have h2 : x ∈ cutPage θ T := ⟨hθ, h1.1⟩
    have h3 : x ∉ pageProfile G := fun h3 => h1.2 (by
      obtain ⟨i, p, ⟨hp, hp'⟩, rfl⟩ := mem_iUnion.1 h3
      exact mem_iUnion.2 ⟨i, _, ⟨by simpa using hp, by simpa using hp'⟩, h.pageTunnel_flat i p⟩)
    obtain ⟨z, hz, rfl⟩ := hD.image_zero.ge ⟨h2, h3⟩
    refine ⟨z, mem_sphere.2 ((mem_closedBall.1 hz).eq_of_not_lt fun hlt => ?_), rfl⟩
    exact (hD.image_zero_ball.le (mem_image_of_mem δ₀ (mem_ball.2 hlt))).2 ((key h2 h3).1 hx)

end Tunnels

namespace BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} (B : BookFrame S)

/-- **The page off the tube and the tunnels** is the unit disc of plane coordinates in the page, in
which the last lower circle is the unit circle. -/
theorem exists_pagePlane (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ) :
    ∃ g : ℂ → X.carrier, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ g ∧ Injective g ∧
      (∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g z) ∧ ρ (g z) = -1 ∧ g z ∉ ⋃ j, range (K j)) ∧
      g '' closedBall 0 1 = cutPage ρ B.tube \ pageProfile B.strip ∧
      g '' sphere 0 1 = range (B.inclusion ∘ B.lower (Fin.last B.number)) := by
  obtain ⟨Q, a, c, δ₀, δ₁, δ₂, hD⟩ := B.exists_isPageDiscs
  have hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ B.inclusion :=
    (contMDiff_level B.isCollar.isLocalDiffeomorph).comp B.toLevel.contMDiff
  have hιi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) B.inclusion p) := fun p => by
    have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) B.inclusion p = _ :=
      ((B.isCollar.isLocalDiffeomorph.mdifferentiable (by simp)
        (B.toLevel p, 0)).hasMFDerivAt.comp p (f := fun p => (B.toLevel p, (0 : ℝ)))
          ((B.toLevel.mdifferentiable (by simp) p).hasMFDerivAt.prodMk
            (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) (0 : ℝ) p))).mfderiv
    rw [h1]
    exact Injective.comp (g := mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) B.collar (B.toLevel p, 0))
      ((B.isCollar.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1 fun v w h =>
        ((B.toLevel.isLocalDiffeomorph p).bijective_mfderiv (by simp)).1 (congrArg Prod.fst h)
  set c₀ := B.lower (Fin.last B.number)
  have hl : Skein.KCF.IsLoop 𝓘(ℝ, ℂ) (Surface.EmbeddedCircle.unitCurve c₀) :=
    Surface.EmbeddedCircle.isLoop_unitCurve
      ((B.isUpperBands.isRadialBands.isRadial (Fin.last _)).isSmoothEmbedding (some (Fin.last _)))
  have hr : range (B.inclusion ∘ Surface.EmbeddedCircle.unitCurve c₀) =
      range (B.inclusion ∘ c₀) := by
    rw [range_comp, Surface.EmbeddedCircle.range_unitCurve, range_comp]
  have h := ContactClass.exists_pagePlane X.orientation hB.1
    (fun i => Subsingleton.elim i 0 ▸ B.isPageTunnels.angle_tube)
    hD.continuousOn_zero hD.injOn_zero (fun z hz => ?_)
    (γ := B.inclusion ∘ Surface.EmbeddedCircle.unitCurve c₀)
    ⟨hι.comp hl.contMDiff, fun t => congrArg B.inclusion (hl.periodic t), fun t ht => ?_,
      fun t t' h => hl.eq_add_int t t' (B.injective_inclusion h),
      fun _ => BoundarylessManifold.isInteriorPoint⟩ ?_
  · rwa [hD.image_zero, hr] at h
  · have h1 := (hD.image_zero.le (mem_image_of_mem δ₀ hz)).1
    exact ⟨h1.1, notMem_binding h1.2⟩
  · refine hl.mfderiv_ne_zero t (ContinuousLinearMap.ext_ring (hιi _ ?_))
    rw [mfderiv_comp t ((hι _).mdifferentiableAt (by simp))
      ((hl.contMDiff t).mdifferentiableAt (by simp))] at ht
    exact (DFunLike.congr_fun ht (1 : ℝ)).trans (map_zero _).symm
  · have h1 := B.isCollar.range_level
    rw [tunnelBody, closedTube_backTube, ← B.toLevel.surjective.range_comp] at h1
    rw [image_sphere_pageDisc B.isPageTunnels hD, hr, tunnelBody, ← h1]
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨⟨p, rfl⟩, hp⟩
      obtain ⟨u, rfl⟩ := (B.isUpperBands.mem_last_iff p).2 hp
      exact mem_range_self u
    · rintro ⟨u, rfl⟩
      exact ⟨mem_range_self (c₀ u), (B.isUpperBands.mem_last_iff _).1 (mem_range_self u)⟩

end BookFrame

end FurtherProofs.ContactClass
