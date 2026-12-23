/-
A connected closed surface around a compact part of the double of a surface with collars.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.FirstStageData
import Canon.Lemmas.Surface.CapOff.Sewn

/-!
# A connected surface around a part of the double

When no component of a surface is compact, every component of its double along collars contains
a whole band.  So without one point of each band the double has no compact component, and a
closed set avoiding these points lies in a connected closed surface.

## Main results

* `FarFloer.Sutured.exists_connectedClosure`.
-/

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate

namespace FarFloer.Sutured

/-- **A connected closure.**  A closed subset of the double missing a point at depth `-3/4` in
each band lies in a compact connected surface. -/
theorem exists_connectedClosure {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {ι : Type} [Finite ι] {K : Surface.EndCollars S ι} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
    (d : DoubledCollars K Y) (hS : ∀ p : S, ¬ IsCompact (connectedComponent p)) (free : ι → ℝ)
    {Q : Set Y} (hQ : IsClosed Q)
    (hfree : ∀ i, d.band i ((-(3 / 4) : ℝ) + (free i : ℂ) * Complex.I) ∉ Q) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace ℂ Z) (_ : RiemannSurface Z)
      (_ : CompactSpace Z) (_ : PreconnectedSpace Z) (κ : OpenPartialHomeomorph Y Z),
      Nonempty Y → Surface.CapOff.IsCapOff Q κ := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨subsingleton_of_subsingleton.isPreconnected⟩, OpenPartialHomeomorph.refl Y,
      fun ⟨y⟩ => isEmptyElim y⟩
  set q : ι → Y := fun i => d.band i ((-(3 / 4) : ℝ) + (free i : ℂ) * Complex.I)
  have hq : ∀ i, ((-(3 / 4) : ℝ) + (free i : ℂ) * Complex.I) ∈ bandStrip := fun i => by
    show |_| < (1 : ℝ)
    norm_num
  -- a clopen part meets the chosen points
  have hband : ∀ A : Set Y, IsClopen A → ∀ i, ∀ z ∈ bandStrip, d.band i z ∈ A → q i ∈ A := by
    intro A hA i z hz hzA
    have hc : IsPreconnected bandStrip := by
      have : bandStrip = Complex.re ⁻¹' Ioo (-1 : ℝ) 1 := Set.ext fun w => by simp [bandStrip, abs_lt]
      rw [this]
      exact ((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.reLm).isPreconnected
    exact (hc.image _ (d.contMDiffOn_band i).continuousOn).subset_isClopen hA
      ⟨d.band i z, mem_image_of_mem _ hz, hzA⟩ (mem_image_of_mem _ (hq i))
  have hright : ∀ A : Set Y, IsClopen A → ∀ p, d.j p ∈ A →
      ∃ i, ∃ z ∈ Surface.collarStrip, d.band i z ∈ A := by
    intro A hA p hp
    by_contra! hne
    refine hS p ((K.isCompact_compl 1 ⟨one_pos, le_rfl⟩).of_isClosed_subset
      isClosed_connectedComponent fun x hx hxb => ?_)
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hxb
    refine hne i z hz ?_
    rw [d.band_eq i z hz]
    exact (isPreconnected_connectedComponent.subset_isClopen
      (hA.preimage d.isOpenEmbedding.continuous) ⟨p, mem_connectedComponent, hp⟩ hx :)
  have hmeet : ∀ A : Set Y, IsClopen A → A.Nonempty → ∃ i, q i ∈ A := by
    rintro A hA ⟨y, hy⟩
    rcases d.cover y with ⟨p, rfl⟩ | ⟨p, hp⟩ | ⟨i, θ, rfl⟩
    · obtain ⟨i, z, hz, hzA⟩ := hright A hA p hy
      exact ⟨i, hband A hA i z (collarStrip_subset_bandStrip hz) hzA⟩
    · obtain ⟨i, z, hz, hzA⟩ := hright _ (hA.preimage d.contMDiff_τ.continuous) p (by
        rw [mem_preimage, hp, d.involutive y]
        exact hy)
      rw [mem_preimage, d.τ_band i z (collarStrip_subset_bandStrip hz)] at hzA
      refine ⟨i, hband A hA i _ ?_ hzA⟩
      show |(-conj z).re| < 1
      rw [Complex.neg_re, Complex.conj_re, abs_neg]
      exact collarStrip_subset_bandStrip hz
    · exact ⟨i, hband A hA i _ (by show |_| < (1 : ℝ); simp) hy⟩
  -- the surface without the chosen points
  set U : Opens Y := ⟨(range q)ᶜ, (finite_range q).isClosed.isOpen_compl⟩
  have hne : Nonempty U := by
    obtain ⟨i, -⟩ := hmeet univ isClopen_univ univ_nonempty
    refine ⟨⟨d.band i 0, ?_⟩⟩
    rintro ⟨k, hk⟩
    have := ((d.band_eq_iff k i _ (hq k) 0 (by show |_| < (1 : ℝ); simp)).1 hk).2.1
    norm_num at this
  have : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact ℂ Y
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace ℂ U
  have : SigmaCompactSpace U := inferInstance
  have : LocallyConnectedSpace U := ChartedSpace.locallyConnectedSpace ℂ U
  have hU : ∀ u : U, ¬ IsCompact (connectedComponent u) := by
    intro u hu
    obtain ⟨i, x, -, hx⟩ := hmeet (Subtype.val '' connectedComponent u)
      ⟨(hu.image continuous_subtype_val).isClosed,
        U.2.isOpenMap_subtype_val _ isOpen_connectedComponent⟩
      ⟨u, u, mem_connectedComponent, rfl⟩
    exact x.2 ⟨i, hx.symm⟩
  have hQU : Q ⊆ (U : Set Y) := by
    rintro _ hy ⟨i, rfl⟩
    exact hfree i hy
  obtain ⟨Z, _, _, _, _, _, ι, hι⟩ := Surface.CapOff.exists_capOff (S := U) hU
    (K := Subtype.val ⁻¹' Q) (IsInducing.subtypeVal.isCompact_preimage' hQ.isCompact
      (by rw [Subtype.range_coe_subtype]; exact hQU))
  set v := U.openPartialHomeomorphSubtypeCoe hne
  have hv : ∀ u : U, v.symm u.1 = u := fun u => v.left_inv (mem_univ u)
  have hsrc : (v.symm ≫ₕ ι).source = Subtype.val '' ι.source := by
    ext y
    constructor
    · rintro ⟨hy, hy'⟩
      exact ⟨_, hy', v.right_inv hy⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨v.map_source (mem_univ u), ?_⟩
      show v.symm u.1 ∈ ι.source
      rwa [hv]
  have htgt : (v.symm ≫ₕ ι).target = ι.target := by
    rw [OpenPartialHomeomorph.trans_target]
    simp [v]
  refine ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    v.symm ≫ₕ ι, fun _ => ⟨?_, isClosed_closure.isCompact, fun y hy => ?_, fun w hw => ?_,
      by rw [htgt]; exact hι.isConnected_compl,
      by rw [htgt]; exact hι.interior_compl_nonempty⟩⟩
  · rw [hsrc]
    exact fun y hy => ⟨⟨y, hQU hy⟩, hι.subset_source hy, rfl⟩
  · have hy' : y ∈ U := by rw [hsrc] at hy; obtain ⟨u, -, rfl⟩ := hy; exact u.2
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    refine ((hι.mdifferentiableOn _ hy.2).mdifferentiableAt
      (ι.open_source.mem_nhds hy.2)).comp y (Surface.CapOff.mdifferentiableAt_of_comp_val ?_)
    refine (mdifferentiableAt_id (I := 𝓘(ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [U.2.mem_nhds hy'] with r hr
    exact congrArg Subtype.val (hv ⟨r, hr⟩)
  · rw [htgt] at hw
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    exact (((contMDiff_subtype_val (I := 𝓘(ℂ)) (n := ω) (ι.symm w)).mdifferentiableAt
      (by simp)).comp w ((hι.mdifferentiableOn_symm w hw).mdifferentiableAt
        (ι.open_target.mem_nhds hw)) :)

end FarFloer.Sutured

end
