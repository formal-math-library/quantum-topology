/-
A boundary circle of a bordered surface has a collar with a band, which misses a given framed link.
-/
import Canon.Bridge.Proofs.Surface.CappedExtension
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.QuantumRep.TorusBands
import Canon.Lemmas.Skein.InteriorModule

/-!
# Collars that miss a framed link

A framed link of a thickened surface lies above the interior of the surface.  So every boundary
circle has a collar above which there is no point of the link, and the band over the inner circle
of the collar can be added to the link.

## Main results

* `FurtherNotions.CappedBoundary.exists_collar_disjoint`: the collar, and the link with the band.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open QuantumRep

noncomputable section

namespace FurtherNotions.CappedBoundary

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T2Space X] {n : ℕ}
  (κ : Capping S X n)

omit [T2Space X] in
/-- The radial points outside the open disc belong to the bordered surface. -/
theorem exists_map_eq_disc (i : Fin n) {w : EuclideanSpace ℝ (Fin 2)} (hw : 1 ≤ ‖w‖) :
    ∃ x, κ.map x = κ.disc i w := by
  refine (κ.exists_eq_map_or_disc (κ.disc i w)).resolve_right ?_
  rintro ⟨j, z, hz, h⟩
  obtain ⟨rfl, rfl⟩ := κ.eq_of_disc_eq h
  exact absurd hz (not_lt.2 hw)

omit [T2Space X] in
/-- A point of the bordered surface outside the closed disc is an interior point. -/
theorem isInteriorPoint_of_map_eq {i : Fin n} {w : EuclideanSpace ℝ (Fin 2)} (hw : 1 < ‖w‖)
    {x : S} (hx : κ.map x = κ.disc i w) : (𝓡∂ 2).IsInteriorPoint x := by
  refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => ?_
  obtain ⟨j, z, hz, hzx⟩ := mem_iUnion.1 (κ.image_boundary.subset (mem_image_of_mem _ h))
  obtain ⟨rfl, rfl⟩ := κ.eq_of_disc_eq (hzx.trans hx)
  exact hw.ne' (mem_sphere_zero_iff_norm.1 hz)

variable [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] [CompactSpace S] [T2Space S]

/-- **A collar that misses a framed link.**  Let no marked point of a bordered surface lie in the
planes about the discs of a capping.  Let `L` be a framed link of the thickened surface without the
marked points and `b` a boundary component, the boundary circle of the disc `i`.  Then `b` has a
closed collar without marked points and with no point of `L` above it, and `L` together with the
band over the inner circle of the collar is a framed link. -/
theorem exists_collar_disjoint {C : Set S} (hC : ∀ x ∈ closure C, ∀ i, κ.map x ∉ range (κ.disc i))
    {b : ConnectedComponents ((𝓡∂ 2).boundary S)} {i : Fin n}
    (hi : κ.map '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) = κ.disc i '' sphere 0 1)
    (L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured C × ℝ)) :
    ∃ (e : Circle × ℝ → S) (L' : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured C × ℝ)),
      ContinuousOn e (univ ×ˢ Icc 0 1) ∧ InjOn e (univ ×ˢ Icc 0 1) ∧
      e '' (univ ×ˢ {0}) = Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) ∧
      Disjoint (e '' (univ ×ˢ Icc 0 1)) (closure C) ∧
      Disjoint (shadow L) ((e '' (univ ×ˢ Icc 0 1)) ×ˢ univ) ∧
      shadow L' = shadow L ∪ (e '' (univ ×ˢ {1})) ×ˢ Icc (-1) 1 := by
  -- the part of the disc which misses the link
  set K : Set X := κ.map '' (Prod.fst '' shadow L) with hK
  have hKc : IsCompact K := ((L.isCompact_coe.image
    (continuous_subtype_val.prodMap continuous_id)).image continuous_fst).image
      κ.contMDiff_map.continuous
  have hU : IsOpen (κ.disc i ⁻¹' Kᶜ) :=
    hKc.isClosed.isOpen_compl.preimage (κ.contMDiff_disc i).continuous
  have hint : ∀ q ∈ shadow L, q.1 ∉ (𝓡∂ 2).boundary S := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 := L.coe_subset_interior hq
    rw [ModelWithCorners.interior_prod] at h1
    rw [← ModelWithCorners.compl_interior, notMem_compl_iff]
    exact ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.1 h1.1
  have hsub : closedBall 0 1 ⊆ κ.disc i ⁻¹' Kᶜ := by
    rintro w hw ⟨_, ⟨q, hq, rfl⟩, hqw⟩
    have h1 : ‖w‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 hw) (κ.one_le_norm_of_eq hqw)
    obtain ⟨x, hx, hxq⟩ := κ.image_boundary.superset
      (mem_iUnion.2 ⟨i, w, mem_sphere_zero_iff_norm.2 h1, rfl⟩)
    exact hint q hq (κ.injective_map (hxq.trans hqw.symm) ▸ hx)
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall 0 1).exists_cthickening_subset_open hU hsub
  rw [cthickening_closedBall hδ.le zero_le_one] at hδU
  -- the collar
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let β : Circle × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => (1 + |p.2| * δ) • ι p.1
  have hβn : ∀ p, ‖β p‖ = 1 + |p.2| * δ := fun p => by
    rw [norm_smul, ι.norm_map, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by positivity)]
  have hβ1 : ∀ p, 1 ≤ ‖β p‖ := fun p => by
    rw [hβn]
    exact le_add_of_nonneg_right (by positivity)
  choose e he using fun p : Circle × ℝ => exists_map_eq_disc κ i (hβ1 p)
  have hec : Continuous e := by
    rw [κ.isClosedEmbedding_map.isInducing.continuous_iff, show κ.map ∘ e = κ.disc i ∘ β from
      funext he]
    exact (κ.contMDiff_disc i).continuous.comp (by fun_prop)
  have hei : InjOn e (univ ×ˢ Icc 0 1) := by
    rintro ⟨θ, s⟩ ⟨-, hs, -⟩ ⟨θ', s'⟩ ⟨-, hs', -⟩ h
    have h1 : β (θ, s) = β (θ', s') := κ.injective_disc i (by rw [← he, ← he, h])
    have h2 := congrArg norm h1
    rw [hβn, hβn, abs_of_nonneg hs, abs_of_nonneg hs'] at h2
    obtain rfl : s = s' := mul_right_cancel₀ hδ.ne' (add_left_cancel h2)
    have h3 : (1 + |s| * δ) ≠ 0 := by positivity
    exact Prod.ext (Circle.ext (ι.injective (smul_right_injective _ h3 h1))) rfl
  have himage : ∀ s, κ.map '' (e '' (univ ×ˢ {s})) = κ.disc i '' sphere 0 (1 + |s| * δ) := by
    intro s
    ext x
    constructor
    · rintro ⟨_, ⟨⟨θ, t⟩, ⟨-, rfl : t = s⟩, rfl⟩, rfl⟩
      exact ⟨β (θ, t), mem_sphere_zero_iff_norm.2 (hβn _), (he _).symm⟩
    · rintro ⟨w, hw, rfl⟩
      have h3 : 0 < 1 + |s| * δ := by positivity
      refine ⟨e (⟨ι.symm ((1 + |s| * δ)⁻¹ • w), mem_sphere_zero_iff_norm.2 ?_⟩, s),
        ⟨_, ⟨trivial, mem_singleton s⟩, rfl⟩, ?_⟩
      · rw [ι.symm.norm_map, norm_smul, mem_sphere_zero_iff_norm.1 hw, norm_inv,
          Real.norm_of_nonneg h3.le, inv_mul_cancel₀ h3.ne']
      · rw [he]
        refine congrArg (κ.disc i) ?_
        show (1 + |s| * δ) • ι (ι.symm ((1 + |s| * δ)⁻¹ • w)) = w
        rw [ι.apply_symm_apply, smul_inv_smul₀ h3.ne']
  have he0 : e '' (univ ×ˢ {0}) = Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) := by
    refine κ.injective_map.image_injective ?_
    rw [himage, hi, abs_zero, zero_mul, add_zero]
  have hLe : Disjoint (shadow L) ((e '' (univ ×ˢ Icc 0 1)) ×ˢ univ) := by
    rw [disjoint_left]
    rintro q hq ⟨⟨⟨θ, s⟩, ⟨-, hs0, hs1⟩, hqe⟩, -⟩
    have h1 : β (θ, s) ∈ closedBall 0 (δ + 1) := by
      rw [mem_closedBall_zero_iff, hβn, abs_of_nonneg hs0]
      nlinarith
    exact hδU h1 ⟨_, mem_image_of_mem _ hq, by rw [← hqe, he]⟩
  -- the inner circle of the collar
  let θ : ℝ → Circle := fun t =>
    ⟨Skein.CircleBand.curve t, mem_sphere_zero_iff_norm.2 (Skein.CircleBand.norm_curve t)⟩
  have hθc : Continuous θ := Skein.CircleBand.contDiff_curve.continuous.subtype_mk _
  let γ : ℝ → S := fun t => e (θ t, 1)
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => (1 + δ) • ι (Skein.CircleBand.curve t)
  have hg : ContDiff ℝ ∞ g :=
    (ι.contDiff.comp Skein.CircleBand.contDiff_curve).const_smul (1 + δ)
  have hγg : κ.map ∘ γ = κ.disc i ∘ g := funext fun t => by
    rw [comp_apply, he]
    simp [β, g, θ]
  have hγi : ∀ t, (𝓡∂ 2).IsInteriorPoint (γ t) := fun t => by
    refine isInteriorPoint_of_map_eq κ (i := i) (w := β (θ t, 1)) ?_ (he _)
    rw [hβn, abs_one, one_mul]
    exact lt_add_of_pos_right _ hδ
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ := fun t => by
    have hl : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ κ.map (γ t) :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hγi t)
        (Filter.Eventually.of_forall fun w => κ.contMDiff_map w) (κ.bijective_mfderiv_map _)
    refine (hl.contMDiffAt_comp_iff_left
      (hec.comp (hθc.prodMk continuous_const)).continuousAt).1 ?_
    rw [hγg]
    exact ((κ.contMDiff_disc i).comp hg.contMDiff) t
  have hγ0 : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t ≠ 0 := by
    intro t h0
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (κ.disc i ∘ g) t = 0 := by
      rw [← hγg, mfderiv_comp t (κ.contMDiff_map.mdifferentiableAt hn)
        (hγs.mdifferentiableAt hn), h0]
      exact ContinuousLinearMap.comp_zero _
    rw [mfderiv_comp t ((κ.contMDiff_disc i).mdifferentiableAt hn)
      (hg.contMDiff.mdifferentiableAt hn)] at h1
    have h2 : fderiv ℝ g t = 0 := mfderiv_eq_fderiv.symm.trans (ContinuousLinearMap.ext fun v =>
      (κ.bijective_mfderiv_disc i (g t)).1 ((DFunLike.congr_fun h1 v).trans (map_zero _).symm))
    have h3 : Skein.CircleBand.curve = fun t => (1 + δ)⁻¹ • ι.symm (g t) := funext fun t => by
      rw [← map_smul, inv_smul_smul₀ (by positivity), ι.symm_apply_apply]
    refine Skein.CircleBand.mfderiv_curve_ne_zero t ?_
    rw [mfderiv_eq_fderiv, h3]
    have h4 := ((ι.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt
      (x := g t)).comp t (hg.differentiable hn t).hasFDerivAt
    rw [h2, ContinuousLinearMap.comp_zero] at h4
    exact ((h4.const_smul (1 + δ)⁻¹).congr_fderiv (smul_zero _)).fderiv
  have heC : ∀ p, e p ∉ closure C := fun p hp => hC _ hp i ⟨_, (he p).symm⟩
  obtain ⟨K', hK'⟩ := exists_framedLink_shadow_eq_prod_Icc (P := C) hγs
    (fun t => congrArg (fun z => e (z, 1)) (Circle.ext (Skein.CircleBand.periodic_curve t))) hγ0
    (fun t t' h => Skein.CircleBand.curve_eq_imp (congrArg (fun p : Circle × ℝ => (p.1 : ℂ))
      (hei ⟨trivial, zero_le_one, le_rfl⟩ ⟨trivial, zero_le_one, le_rfl⟩ h))) hγi
    (fun t => mem_punctured.2 (heC _)) (a := -1) (b := 1) (by norm_num)
  have hr : range γ = e '' (univ ×ˢ {1}) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨trivial, mem_singleton 1⟩, rfl⟩
    · rintro ⟨⟨z, s⟩, ⟨-, rfl : s = 1⟩, rfl⟩
      obtain ⟨t, ht⟩ := Skein.CircleBand.range_curve.superset (Circle.norm_coe z)
      exact ⟨t, congrArg (fun z => e (z, 1)) (Circle.ext ht)⟩
  rw [hr] at hK'
  have hdisj : Disjoint (L : Set (punctured C × ℝ)) K' := by
    rw [disjoint_left]
    intro q hq hq'
    have h := hK'.subset (mem_image_of_mem (Prod.map Subtype.val id) hq')
    exact disjoint_left.1 hLe (mem_image_of_mem _ hq)
      ⟨image_mono (prod_mono_right (singleton_subset_iff.2 (by simp))) h.1, trivial⟩
  refine ⟨e, L.union K', hec.continuousOn, hei, he0, ?_, hLe, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨p, -, rfl⟩
    exact heC p
  rw [← hK', shadow, Skein.FramedLink.coe_union hdisj, image_union]
  rfl

end FurtherNotions.CappedBoundary
