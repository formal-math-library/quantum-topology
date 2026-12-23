/-
Capping off a closed Riemann surface at finitely many points.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Velocity
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarTestPoints
import Canon.Lemmas.Surface.CapOff.Connected

/-!
# Capping a closed surface at points

A closed connected Riemann surface without finitely many points is capped off around a compact
set that misses them, and the result is read as a map of an open part of the closed surface that
misses the points.  Circles in this part stay embedded and transverse in the capped surface, and
a component of the complement of a closed set in the part reaches the cap once it holds one of
the points.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.exists_capping`: the capped surface.
* `FloerTheory.BorderedUniqueness.Extend.mem_connectedComponentIn_capping`: components reach the
  cap.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function TopologicalSpace HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

omit [RiemannSurface S] in
/-- An open part of a compact surface that caps off, read in the surface. -/
theorem isCapOff_opens {U : Opens S} (hU : Nonempty U) {Y : Type} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] {K : Set U} {ι : OpenPartialHomeomorph U Y}
    (hι : Surface.CapOff.IsCapOff K ι) :
    Surface.CapOff.IsCapOff (Subtype.val '' K) ((U.openPartialHomeomorphSubtypeCoe hU).symm ≫ₕ ι) ∧
      ((U.openPartialHomeomorphSubtypeCoe hU).symm ≫ₕ ι).source ⊆ U := by
  set v := U.openPartialHomeomorphSubtypeCoe hU with hv
  have hvs : v.symm.source = U := U.openPartialHomeomorphSubtypeCoe_target hU
  have hvv : ∀ u : U, v.symm (u : S) = u := fun u => v.left_inv (by simp [hv])
  have hsub : (v.symm ≫ₕ ι).source ⊆ U := fun x hx => hvs.subset hx.1
  have htgt : (v.symm ≫ₕ ι).target = ι.target := by simp [hv]
  refine ⟨⟨?_, isClosed_closure.isCompact, fun x hx => ?_, ?_, htgt ▸ hι.isConnected_compl,
    htgt ▸ hι.interior_compl_nonempty⟩, hsub⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨hvs.symm.subset u.2, show v.symm (u : S) ∈ ι.source from
      (hvv u).symm ▸ hι.subset_source hu⟩
  · have hev : Subtype.val ∘ v.symm =ᶠ[nhds x] id := by
      filter_upwards [U.2.mem_nhds (hsub hx)] with z hz
      exact v.right_inv (hvs.symm.subset hz)
    exact ((hι.mdifferentiableOn.mdifferentiableAt (ι.open_source.mem_nhds hx.2)).comp x
      (Surface.CapOff.mdifferentiableAt_of_comp_val
        (mdifferentiableAt_id.congr_of_eventuallyEq hev))).mdifferentiableWithinAt
  · rw [htgt]
    exact fun y hy => (((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).comp y
      (hι.mdifferentiableOn_symm.mdifferentiableAt
        (ι.open_target.mem_nhds hy))).mdifferentiableWithinAt

/-- **Capping at points.** Around a closed set that misses finitely many points the closed surface
has an open part without these points that caps off. -/
theorem exists_capping [ConnectedSpace S] {Z : Set S} (hZ : Z.Finite) (hne : Z.Nonempty)
    {K : Set S} (hK : IsClosed K) (hKZ : Disjoint K Z) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : RiemannSurface Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (ι : OpenPartialHomeomorph S Y),
      Surface.CapOff.IsCapOff K ι ∧ Disjoint ι.source Z := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  have := ChartedSpace.locallyCompactSpace ℂ S
  set U : Opens S := ⟨Zᶜ, hZ.isClosed.isOpen_compl⟩
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  obtain ⟨x₀, hx₀, -⟩ :=
    (StableMappingClass.Moduli.dense_compl_of_finite hZ).exists_mem_open isOpen_univ univ_nonempty
  have hUne : Nonempty U := ⟨⟨x₀, hx₀⟩⟩
  have hUc : IsPreconnected (U : Set S) := by
    have h := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hrank isOpen_univ
      isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint) hZ
    rwa [← compl_eq_univ_sdiff] at h
  have : ConnectedSpace U := Subtype.connectedSpace ⟨⟨x₀, hx₀⟩, hUc⟩
  have : NoncompactSpace U := ⟨fun hc => by
    have hclosed : IsClosed (U : Set S) :=
      (show IsCompact (U : Set S) by simpa using Subtype.isCompact_iff.1 hc).isClosed
    rcases isClopen_iff.1 ⟨hclosed, U.2⟩ with h | h
    · exact h.subset hx₀
    · obtain ⟨z, hz⟩ := hne
      exact h.symm.subset (mem_univ z) hz⟩
  have : LocallyCompactSpace U := U.2.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hKU : Subtype.val '' (Subtype.val ⁻¹' K : Set U) = K := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left]
    exact fun x hx => disjoint_left.1 hKZ hx
  obtain ⟨Y, _, _, _, _, _, ι₀, hι⟩ := Surface.CapOff.exists_capOff_of_connectedSpace
    (S := U) (K := Subtype.val ⁻¹' K) (Subtype.isCompact_iff.2 (hKU.symm ▸ hK.isCompact))
  obtain ⟨h₁, h₂⟩ := isCapOff_opens hUne hι
  exact ⟨Y, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, _, hKU ▸ h₁, disjoint_left.2 fun x hx hZx => h₂ hx hZx⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
  {K : Set S} {ι : OpenPartialHomeomorph S Y}

omit [CompactSpace S] [CompactSpace Y] in
/-- A circle in the part that caps off is one of the capped surface. -/
theorem isSmoothEmbedding_capping (hι : Surface.CapOff.IsCapOff K ι) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hK : range c ⊆ K) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (ι ∘ c) := by
  have hs : ∀ t, c t ∈ ι.source := fun t => hι.subset_source (hK (mem_range_self t))
  refine FloerAnalysis.Stab.isSmoothEmbedding_comp_piece ι
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn ι.open_source
      hι.mdifferentiableOn)
    hs hc.isEmbedding.injective (hc.comp_circleExp (by simp)).1 fun t => ?_
  obtain ⟨a, ha, hm⟩ := BorderedFloer.Gluing.exists_mul_velocity_comp ι hι.mdifferentiableOn
    hι.mdifferentiableOn_symm (hs t)
  rw [hm c t rfl (hc.contMDiff t)]
  exact mul_ne_zero ha (BorderedFloer.DomainFiniteness.velocity_ne_zero hc t)

omit [RiemannSurface S] [RiemannSurface Y] [CompactSpace S] [CompactSpace Y] in
/-- Transverse circles in the part that caps off are transverse in the capped surface. -/
theorem transverse_capping (hι : Surface.CapOff.IsCapOff K ι) {a b : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) (haK : range a ⊆ K) (hbK : range b ⊆ K)
    {s t : Circle} (he : ι (a s) = ι (b t))
    (h : a s = b t → (conj (velocity a s) * velocity b t).im ≠ 0) :
    (conj (velocity (ι ∘ a) s) * velocity (ι ∘ b) t).im ≠ 0 := by
  have hab : a s = b t := ι.injOn (hι.subset_source (haK (mem_range_self s)))
    (hι.subset_source (hbK (mem_range_self t))) he
  obtain ⟨m, hm, hmul⟩ := BorderedFloer.Gluing.exists_mul_velocity_comp ι hι.mdifferentiableOn
    hι.mdifferentiableOn_symm (hι.subset_source (haK (mem_range_self s)))
  rw [hmul a s rfl (ha.contMDiff s), hmul b t hab.symm (hb.contMDiff t), map_mul,
    show conj m * conj (velocity a s) * (m * velocity b t) =
      ((Complex.normSq m : ℝ) : ℂ) * (conj (velocity a s) * velocity b t) by
        rw [Complex.normSq_eq_conj_mul_self]; ring, Complex.im_ofReal_mul]
  exact mul_ne_zero (Complex.normSq_pos.2 hm).ne' (h hab)

/-- **Components reach the cap** when those of the closed surface hold a point outside the part
that caps off. -/
theorem mem_connectedComponentIn_capping (hι : Surface.CapOff.IsCapOff K ι) {T : Set S}
    (hT : IsClosed T) (hTs : T ⊆ ι.source)
    (hreach : ∀ x ∈ ι.source, x ∉ T → ∃ z ∈ connectedComponentIn Tᶜ x, z ∉ ι.source)
    {w : Y} (hw : w ∉ ι.target) {p : Y} (hp : p ∉ ι '' T) :
    w ∈ connectedComponentIn (ι '' T)ᶜ p := by
  by_cases hpt : p ∈ ι.target
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ ι.source, ι x = p :=
      ⟨ι.symm p, ι.map_target hpt, ι.right_inv hpt⟩
    obtain ⟨z, hz, hzs⟩ := hreach x hx fun h => hp ⟨x, h, rfl⟩
    exact hι.subset_connectedComponentIn hT.isCompact hTs hx (fun h => hp ⟨x, h, rfl⟩)
      (fun h => hzs (h hz)) hw
  · exact hι.isConnected_compl.isPreconnected.subset_connectedComponentIn hpt
      (compl_subset_compl.2 (image_subset_iff.2 fun q hq => ι.map_source (hTs hq))) hw

end FloerTheory.BorderedUniqueness.Extend

end
