/-
Positive bases of collared surfaces with the same points near a sphere.
-/
import Canon.Lemmas.FloerLinks.Ball.CompositeReading.Frames

/-!
# Positive bases near a common boundary

Two oriented surfaces in a linked ball with the same points near one of their points, at which they
share a positive basis, have the same positive bases near by.  So two surfaces that are collared in
the same way at a sphere have the same positive bases near it as soon as they have the same points
there.

## Main results

* `FurtherNotions.CollaredSurfaceGerm.eventually_mem_frames_iff`: the local statement.
* `FurtherNotions.CollaredSurfaceGerm.exists_frames_inter_eq`: the statement at a sphere.
-/

open FoamCat Set Function Filter Metric Module Manifold
open FloerLinks.LinkedBall FloerLinks.Ball
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.CollaredSurfaceGerm

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The plane `ℝ²`. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

variable {W : BallLink} {S S' : OrientedSurface (𝓡∂ 4) W.space}

/-- **Equal positive bases near a common point.** -/
theorem eventually_mem_frames_iff {O : Set W.space} (hO : IsOpen O)
    (hc : S.carrier ∩ O = S'.carrier ∩ O)
    {p : TangentBundle (𝓡∂ 4) W.space × TangentBundle (𝓡∂ 4) W.space} (hp : p ∈ S.frames)
    (hp' : p ∈ S'.frames) (hpO : p.1.proj ∈ O) :
    ∀ᶠ y in 𝓝 p.1.proj, ∀ q : TangentBundle (𝓡∂ 4) W.space × TangentBundle (𝓡∂ 4) W.space,
      q.1.proj = y → (q ∈ S.frames ↔ q ∈ S'.frames) := by
  obtain ⟨κ⟩ := nonempty_unitCoordinates W
  obtain ⟨T, _, _, _, _, _, oS, ι, hι, hιi, hιd, hSc, hSb, hSf⟩ := S.exists_parametrization'
  obtain ⟨T', _, _, _, _, _, oS', ι', hι', hιi', hιd', hSc', -, hSf'⟩ := S'.exists_parametrization'
  obtain ⟨s₀, hs₀⟩ : p.1.proj ∈ range ι := hSc ▸ (UnitCoordinates.proj_eq_of_mem_frames hp).1
  obtain ⟨D, e, q₀, hq₀, hq₀0, he, hpar⟩ := exists_param_of_surface oS (κ.contMDiff.comp hι)
    (κ.injective.comp hιi) (κ.injective_mfderiv_comp hι hιd) s₀
  rw [range_comp, ← hSc, image_comp, ← hSb, ← κ.image_coordPair oS hι, ← hSf] at hpar
  replace he : e q₀ = κ.toFun p.1.proj := by rw [he, comp_apply, hs₀]
  have : CompactSpace W.space := κ.compactSpace
  obtain ⟨UO, hUO, hUOe⟩ := (κ.contMDiff.continuous.isClosedEmbedding
    κ.injective).isInducing.isOpen_iff.1 hO
  have hOmem : ∀ z, κ.toFun z ∈ UO ↔ z ∈ O := fun z => by rw [← hUOe, mem_preimage]
  have hq₀O : e q₀ ∈ UO := he ▸ (hOmem _).2 hpO
  have hecont : ContinuousAt e q₀ :=
    hpar.contDiffOn.continuousOn.continuousAt (hpar.isOpen.mem_nhds hq₀)
  set H : Set E2 := {q | 0 ≤ q 0} with hH
  have hpairs' := κ.image_coordPair oS' hι'
  rw [← hSf'] at hpairs'
  have hcoord : ∀ q : TangentBundle (𝓡∂ 4) W.space × TangentBundle (𝓡∂ 4) W.space, ∀ z : E2,
      e z = κ.toFun q.1.proj → κ.coordPair q = (e z, (κ.coordPair q).2.1, (κ.coordPair q).2.2) :=
    fun q z h => Prod.ext h.symm rfl
  -- the second surface in the coordinates of the first
  have hev := eventually_mem_positivePairs_iff oS' (κ.contMDiff.comp hι') (κ.injective.comp hιi')
    (κ.injective_mfderiv_comp hι' hιd') hpar.isOpen hq₀ hpar.contDiffOn (hpar.injective q₀ hq₀)
    (H := H) hq₀0 (by
      obtain ⟨U, -, hUe⟩ := hpar.image D subset_rfl hpar.isOpen
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hpar.isOpen.mem_nhds hq₀),
        nhdsWithin_le_nhds (hecont.preimage_mem_nhds (hUO.mem_nhds hq₀O))] with q hqH hqD hqU
      obtain ⟨z, hz, hze⟩ := (hUe.le ⟨q, ⟨hqD, hqH⟩, rfl⟩).1
      obtain ⟨t, rfl⟩ := hSc'.le (hc.le ⟨hz, (hOmem z).1 (hze ▸ hqU)⟩).1
      exact ⟨t, hze⟩)
    (fun D' hD' hqD' => by
      obtain ⟨U, hU, hUe⟩ := hpar.image (D' ∩ D) inter_subset_right (hD'.inter hpar.isOpen)
      filter_upwards [hU.mem_nhds (hUe.le ⟨q₀, ⟨⟨hqD', hq₀⟩, hq₀0⟩, rfl⟩).2, hUO.mem_nhds hq₀O]
      rintro x hxU hxO ⟨t, rfl⟩
      obtain ⟨q, hq, hqe⟩ := hUe.ge
        ⟨⟨ι' t, (hc.ge ⟨hSc'.ge ⟨t, rfl⟩, (hOmem _).1 hxO⟩).1, rfl⟩, hxU⟩
      exact ⟨q, ⟨hq.1.1, hq.2⟩, hqe⟩)
    (by
      obtain ⟨a, b, hdet, ha, hb⟩ := (hpar.mem_pairs q₀ hq₀ hq₀0 _ _).1
        (hcoord p q₀ he ▸ mem_image_of_mem κ.coordPair hp)
      refine ⟨a, b, hdet, ?_⟩
      rw [← ha, ← hb, ← hcoord p q₀ he, ← hpairs']
      exact mem_image_of_mem _ hp')
  obtain ⟨D₂, hD₂, hqD₂, hD₂e⟩ := mem_nhdsWithin.1 hev
  obtain ⟨U, hU, hUe⟩ := hpar.image (D₂ ∩ D) inter_subset_right (hD₂.inter hpar.isOpen)
  have hpU : κ.toFun p.1.proj ∈ U := he ▸ (hUe.le ⟨q₀, ⟨⟨hqD₂, hq₀⟩, hq₀0⟩, rfl⟩).2
  filter_upwards [κ.contMDiff.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hpU),
    hO.mem_nhds hpO]
  rintro y hyU hyO q rfl
  have key : q.1.proj ∈ S.carrier → q.1.proj = q.2.proj → (q ∈ S.frames ↔ q ∈ S'.frames) := by
    intro hy hq
    obtain ⟨z, hz, hze⟩ := hUe.ge ⟨mem_image_of_mem _ hy, hyU⟩
    have h1 := hpar.mem_pairs z hz.1.2 hz.2 (κ.coordPair q).2.1 (κ.coordPair q).2.2
    have h2 := hD₂e ⟨hz.1.1, hz.2⟩ (κ.coordPair q).2.1 (κ.coordPair q).2.2
    rw [← hcoord q z hze] at h1 h2
    rw [← hpairs'] at h2
    have h3 : ∀ A : OrientedSurface (𝓡∂ 4) W.space,
        κ.coordPair q ∈ κ.coordPair '' A.frames ↔ q ∈ A.frames := fun A =>
      ⟨fun ⟨r, hr, hre⟩ => κ.coordPair_inj (UnitCoordinates.proj_eq_of_mem_frames hr).2 hq hre ▸ hr,
        mem_image_of_mem _⟩
    rw [← h3 S, ← h3 S', h1, h2]
  constructor
  · intro hq
    obtain ⟨h1, h2⟩ := UnitCoordinates.proj_eq_of_mem_frames hq
    exact (key h1 h2).1 hq
  · intro hq
    obtain ⟨h1, h2⟩ := UnitCoordinates.proj_eq_of_mem_frames hq
    exact (key (hc.ge ⟨h1, hyO⟩).1 h2).2 hq

/-- **Collared surfaces with the same points near a sphere.**  If two surfaces are collared at a
sphere over the same curves with the same sign and have the same points near the sphere, then they
have the same positive bases near it. -/
theorem exists_frames_inter_eq {A A' bd : Set W.space} {n : ℕ} {γ : Fin n → ℝ → W.space} {s : ℝ}
    (h : IsCollaredAlong A bd γ s S) (h' : IsCollaredAlong A' bd γ s S')
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (γ i)) (hS : ∀ i t, γ i t ∈ S.boundary)
    (hS' : ∀ i t, γ i t ∈ S'.boundary) (hbd : ∀ i t, γ i t ∈ bd) {O : Set W.space} (hO : IsOpen O)
    (hbO : bd ⊆ O) (hc : S.carrier ∩ O = S'.carrier ∩ O) :
    ∃ O' : Set W.space, IsOpen O' ∧ bd ⊆ O' ∧
      S.frames ∩ {p | p.1.proj ∈ O'} = S'.frames ∩ {p | p.1.proj ∈ O'} := by
  set B : Set W.space := {y | ∀ q : TangentBundle (𝓡∂ 4) W.space × TangentBundle (𝓡∂ 4) W.space,
    q.1.proj = y → (q ∈ S.frames ↔ q ∈ S'.frames)}
  refine ⟨interior B, isOpen_interior, fun x hx => mem_interior_iff_mem_nhds.2 ?_,
    Set.ext fun p => and_congr_left fun hp => interior_subset (s := B) hp p rfl⟩
  by_cases hxS : x ∈ S'.carrier
  · have h'' := h'
    obtain ⟨ε, c, hε, h1, h2, h3, h4, -, -, h7, -⟩ := h'
    obtain ⟨⟨p, r⟩, ⟨-, hr⟩, rfl⟩ := h4.ge hx
    obtain rfl : r = 0 := hr
    have hp0 : (p, (0 : ℝ)) ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 ε :=
      ⟨mem_univ _, le_rfl, hε⟩
    obtain ⟨q, ⟨hq, i, t, hit⟩, hqe⟩ := h7.le ⟨hxS, _, hp0, rfl⟩
    obtain rfl := h2 hq hp0 hqe
    -- a shorter collar, in which the line over the point stays where the surfaces agree
    obtain ⟨δ, hδ, hδε, hδO⟩ : ∃ δ > 0, δ ≤ ε ∧ ∀ τ ∈ Ico 0 δ, c (p, τ) ∈ O := by
      have hline : ContinuousWithinAt (fun τ : ℝ => c (p, τ)) (Ico 0 ε) 0 :=
        (h1.continuousOn _ hp0).comp (by fun_prop) fun τ hτ => ⟨mem_univ _, hτ⟩
      obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhdsWithin_iff.1
        (hline.preimage_mem_nhdsWithin (hO.mem_nhds (hbO hx)))
      refine ⟨min δ ε, lt_min hδ hε, min_le_right _ _, fun τ hτ => hδb ⟨?_, hτ.1,
        hτ.2.trans_le (min_le_right _ _)⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
      exact hτ.2.trans_le (min_le_left _ _)
    have hsub : (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 δ ⊆ univ ×ˢ Ico 0 ε :=
      prod_mono_right (Ico_subset_Ico_right hδε)
    have hd : ∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 δ,
        Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c (univ ×ˢ Ico 0 δ) q) :=
      fun q hq => by
        rw [mfderivWithin_subset hsub ((uniqueMDiffWithinAt_univ _).prod
          (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Ico 0 δ q.2 hq.2)))
          ((h1 q (hsub hq)).mdifferentiableWithinAt (by simp))]
        exact h3 q (hsub hq)
    have hmem : ∀ τ ∈ Ico 0 δ, c (p, τ) ∈ S'.carrier := fun τ hτ =>
      (h7.ge ⟨(p, τ), ⟨hsub ⟨mem_univ _, hτ⟩, i, t, hit⟩, rfl⟩).1
    have e := mem_frames_of_product h hγ hS hbd hδ (h1.mono hsub) (h2.mono hsub) hd h4.ge hit
      fun τ hτ => (hc.ge ⟨hmem τ hτ, hδO τ hτ⟩).1
    have e' := mem_frames_of_product h'' hγ hS' hbd hδ (h1.mono hsub) (h2.mono hsub) hd h4.ge hit
      hmem
    exact hit ▸ eventually_mem_frames_iff hO hc e e' (hbO (hbd i t))
  · have hclosed : IsClosed S'.carrier := by
      obtain ⟨T, _, _, _, _, _, -, ι, hι, -, -, hSc, -⟩ := S'.exists_parametrization'
      exact hSc ▸ (isCompact_range hι.continuous).isClosed
    filter_upwards [hclosed.isOpen_compl.mem_nhds hxS, hO.mem_nhds (hbO hx)]
    rintro y hy hyO q rfl
    refine iff_of_false (fun hq => hy ?_) fun hq => hy ?_
    · exact (hc.le ⟨(UnitCoordinates.proj_eq_of_mem_frames hq).1, hyO⟩).1
    · exact (UnitCoordinates.proj_eq_of_mem_frames hq).1

end FurtherNotions.CollaredSurfaceGerm

end
