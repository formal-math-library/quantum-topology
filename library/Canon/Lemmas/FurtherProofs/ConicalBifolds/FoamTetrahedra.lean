/-
Tetrahedral points of the completed cobordism of a foam.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.ConicalIso
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamBifold
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamCorners
import Canon.Lemmas.FurtherProofs.ConicalBifolds.TetrahedralFunctor
import Canon.Lemmas.FurtherProofs.ConicalBifolds.TetrahedralPoint

/-!
# Tetrahedral points of completed cobordisms

The completed cobordism of a foam has the tetrahedral points of the foam.  So they correspond under
diffeomorphisms, and the Riemannian bifold of a foam may be carried along these.

## Main results

* `FoamBifolds.hasTetrahedralModel_iff`: tetrahedral points.
* `FoamBifolds.exists_mem_tetrahedralPoints`: tetrahedral points under local diffeomorphisms.
* `FoamBifolds.IsFoamMetric.of_isIsometryAt`: bifolds carried along diffeomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb FurtherProofs.FoamMaps FurtherNotions.FoamSeams

noncomputable section

namespace FoamBifolds

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ : ℝ} {ρ : ℝ → ℝ}

/-- The corners of the completed cobordism of a foam are on the foam. -/
theorem mem_carrier_of_mem_corners (hρ : IsBallPath F r₀ r₁ ρ) {q : SpaceTime}
    (hq : q ∈ corners (toCylinder ⁻¹' foamSharpSet F ρ)) : q ∈ F.carrier ∧ q.1 ∈ Ioo 0 1 := by
  have h2 : q.2 ∈ foamSlice F q.1 :=
    by_contra fun h2 => hq.2.1 (isSurfaceAt_of_notMem_foamSlice hρ hq.1 h2)
  have h3 := eventually_toCylinder_mem_iff hρ h2
  have key {K : Web} (h4 : ∀ᶠ r : SpaceTime in 𝓝 q, foamSlice F r.1 = K.carrier) : False := by
    obtain h5 | ⟨d, hd, hd', h5⟩ := isSurfaceAt_or_seamModel_of_web (K := K) hq.1 (by
      filter_upwards [h3, h4] with r h5 h6
      rw [mem_preimage, h5, h6])
    exacts [hq.2.1 h5, hq.2.2 (isSeamAt_of_seamModel hd hd' h5)]
  obtain ⟨ε, hε, h₀, h₁⟩ := exists_foamSlice_eq F
  have h4 : q.1 ∈ Ioo 0 1 := by
    constructor <;> by_contra! h4
    · exact key (mem_of_superset (continuousAt_fst (Iio_mem_nhds (h4.trans_lt hε)))
        fun r hr => h₀ _ hr)
    · exact key (mem_of_superset (continuousAt_fst (Ioi_mem_nhds ((sub_lt_self 1 hε).trans_le h4)))
        fun r hr => h₁ _ hr)
  rw [foamSlice_of_mem (Ioo_subset_Icc_self h4)] at h2
  exact ⟨h2, h4⟩

/-- The points of a foam have the same local models in its completed cobordism. -/
theorem hasLocalModel_preimage_toCylinder_iff (hρ : IsBallPath F r₀ r₁ ρ) {q : SpaceTime}
    (hq : q ∈ F.carrier) (hq1 : q.1 ∈ Ioo 0 1) {X : Set SpaceTime} :
    HasLocalModel (toCylinder ⁻¹' foamSharpSet F ρ) q X ↔ HasLocalModel F.carrier q X := by
  obtain ⟨V, hV, hVo, hqV⟩ := mem_nhds_iff.1 (inter_mem
    (eventually_toCylinder_mem_iff (F := F) hρ (.inl hq))
    (continuousAt_fst (Icc_mem_nhds hq1.1 hq1.2)))
  have h (r) (hr : r ∈ V) : r ∈ toCylinder ⁻¹' foamSharpSet F ρ ↔ r ∈ F.carrier := by
    refine Iff.trans (hV hr).1 ?_
    rw [foamSlice_of_mem (hV hr).2]
    rfl
  exact ⟨fun h' => h'.congr hVo hqV h, fun h' => h'.congr hVo hqV fun r hr => (h r hr).symm⟩

/-- The completed cobordism of a foam has the tetrahedral points of the foam. -/
theorem hasTetrahedralModel_iff (hρ : IsBallPath F r₀ r₁ ρ) {q : SpaceTime} :
    HasTetrahedralModel (toCylinder ⁻¹' foamSharpSet F ρ) q ↔ q ∈ F.tetrahedralPoints := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, v, mid, hv, h⟩ =>
    ⟨v, mid, hv, (hasLocalModel_preimage_toCylinder_iff hρ h1 h2).2 h⟩⟩
  obtain ⟨h1, h2⟩ := mem_carrier_of_mem_corners hρ ⟨h.mem, h.not_isSurfaceAt, h.not_isSeamAt⟩
  obtain ⟨v, mid, hv, h⟩ := h
  exact ⟨h1, h2, v, mid, hv, (hasLocalModel_preimage_toCylinder_iff hρ h1 h2).1 h⟩

variable {K₀' K₁' : Web} {F' : Foam K₀' K₁'} {r₀' r₁' : ℝ} {ρ' : ℝ → ℝ}

/-- **Tetrahedral points correspond** under local diffeomorphisms, and so do the regular ones. -/
theorem exists_mem_tetrahedralPoints (hρ : IsBallPath F r₀ r₁ ρ) (hρ' : IsBallPath F' r₀' r₁' ρ')
    {θ : CylinderSpace → CylinderSpace} {p : CylinderSpace}
    (hθ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ θ p)
    (hS : ∀ᶠ r in 𝓝 p, θ r ∈ foamSharpSet F' ρ' ↔ r ∈ foamSharpSet F ρ) {q : SpaceTime}
    (hq : q ∈ F'.tetrahedralPoints) (hqp : toCylinder q = θ p) :
    ∃ r ∈ F.tetrahedralPoints, toCylinder r = p ∧
      (q ∈ F'.regularTetrahedralPoints → r ∈ F.regularTetrahedralPoints) := by
  have hp : p ∈ foamSharpSet F ρ :=
    hS.self_of_nhds.1 (hqp ▸ ((hasTetrahedralModel_iff hρ').2 hq).mem)
  obtain ⟨r, rfl⟩ := (mem_range_toCylinder_or (F := F) hρ.2.1 p).resolve_right fun h => h.2 hp
  have hi := isLocalDiffeomorph_toCylinder q
  have hi' := hi.localInverse_isLocalDiffeomorphAt
  have hi'' := hi.localInverse_eventuallyEq_right
  have h1 : hi.localInverse (toCylinder q) = q :=
    hi.localInverse_left_inv hi.localInverse_mem_target
  rw [hqp] at hi' hi'' h1
  have h2 := (isLocalDiffeomorph_toCylinder r).comp (g := θ) _ _ hθ
  have key {X} (h : HasLocalModel F'.carrier q X) :
      HasLocalModel (toCylinder ⁻¹' foamSharpSet F ρ) r X := by
    refine hasLocalModel_comap (f := hi.localInverse ∘ θ ∘ toCylinder)
      (Y := toCylinder ⁻¹' foamSharpSet F' ρ') (h2.comp (g := hi.localInverse) _ _ hi') ?_ ?_
    · filter_upwards [h2.contMDiffAt.continuousAt.eventually hi'',
        (isLocalDiffeomorph_toCylinder r).contMDiffAt.continuousAt.eventually hS] with s h3 h4
      rw [mem_preimage, mem_preimage, ← h4]
      exact iff_of_eq (congrArg (· ∈ foamSharpSet F' ρ') h3.symm)
    · rw [Function.comp_apply, Function.comp_apply, h1]
      exact (hasLocalModel_preimage_toCylinder_iff hρ' hq.1 hq.2.1).2 h
  obtain ⟨-, -, v, mid, hv, hm⟩ := hq
  have hr := (hasTetrahedralModel_iff hρ).1 ⟨v, mid, hv, key hm⟩
  exact ⟨r, hr, rfl, fun h => ⟨hr.1, hr.2.1,
    (hasLocalModel_preimage_toCylinder_iff hρ hr.1 hr.2.1).1 (key h.2.2)⟩⟩

/-- Points correspond to tetrahedral points just if they are tetrahedral. -/
theorem mem_image_tetrahedralPoints_iff (hρ : IsBallPath F r₀ r₁ ρ)
    (hρ' : IsBallPath F' r₀' r₁' ρ') {θ : CylinderSpace → CylinderSpace} {p : CylinderSpace}
    (hθ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ θ p)
    (hS : ∀ᶠ r in 𝓝 p, θ r ∈ foamSharpSet F' ρ' ↔ r ∈ foamSharpSet F ρ) :
    θ p ∈ toCylinder '' F'.tetrahedralPoints ↔ p ∈ toCylinder '' F.tetrahedralPoints := by
  refine ⟨fun ⟨q, hq, h⟩ => ?_, fun ⟨q, hq, h⟩ => ?_⟩
  · obtain ⟨r, hr, h, -⟩ := exists_mem_tetrahedralPoints hρ hρ' hθ hS hq h
    exact ⟨r, hr, h⟩
  · have h1 := hθ.localInverse_left_inv hθ.localInverse_mem_target
    have h2 := hθ.localInverse_contMDiffAt.continuousAt.tendsto
    rw [h1] at h2
    obtain ⟨r, hr, h, -⟩ := exists_mem_tetrahedralPoints hρ' hρ
      hθ.localInverse_isLocalDiffeomorphAt (by
        filter_upwards [h2.eventually hS, hθ.localInverse_eventuallyEq_right] with s h3 h4
        rw [← h3]
        exact iff_of_eq (congrArg (· ∈ foamSharpSet F' ρ') h4)) hq (h.trans h1.symm)
    exact ⟨r, hr, h⟩

variable {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)}
  {g : BifoldMetric A}

/-- **The Riemannian bifold of a foam is carried along diffeomorphisms.** -/
theorem IsFoamMetric.of_isIsometryAt (hρ : IsBallPath F r₀ r₁ ρ) (hρ' : IsBallPath F' r₀' r₁' ρ')
    {A' : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F' ρ')}
    {g' : BifoldMetric A'} (hg : IsFoamMetric g)
    {Θ : CylinderSpace ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ CylinderSpace}
    (hΘ : ∀ p, Θ p ∈ foamSharpSet F' ρ' ↔ p ∈ foamSharpSet F ρ)
    (hi : ∀ p, g.IsIsometryAt g' Θ p) : IsFoamMetric g' := by
  refine ⟨fun p hp hp' => ?_, fun q hq => ?_⟩
  · obtain ⟨p, rfl⟩ := Θ.surjective p
    exact (hi p).isIsoAt.isConicalAt (Θ.isLocalDiffeomorph p) ((hΘ p).1 hp) (hg.1 p ((hΘ p).1 hp)
      (mt (mem_image_tetrahedralPoints_iff hρ hρ' (Θ.isLocalDiffeomorph p) (.of_forall hΘ)).2 hp'))
  · obtain ⟨p, hp⟩ := Θ.surjective (toCylinder q)
    obtain ⟨r, hr, rfl, -⟩ := exists_mem_tetrahedralPoints hρ hρ' (Θ.isLocalDiffeomorph p)
      (.of_forall hΘ) hq hp.symm
    obtain ⟨ψ, h0, h⟩ := hg.2 r hr
    exact ⟨Θ ∘ ψ, (congrArg Θ h0).trans hp, h.trans (h0 ▸ hi _)⟩

end FoamBifolds
