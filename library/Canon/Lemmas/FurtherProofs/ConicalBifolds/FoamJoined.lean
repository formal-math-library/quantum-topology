/-
Two bifolds along one foam are joined.
-/
import Canon.Lemmas.InstantonFloer.Webs.StandardPosition
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamExists

/-!
# Joined bifolds

Two bifolds along a foam, in normal coordinates off its tetrahedral points, are joined to one: it is
the first near a closed set that surrounds the tetrahedral points and the ends, and the second near
another closed set.

## Main result

* `FoamBifolds.exists_joined`
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb FurtherProofs.FoamMaps StatementNotions.ConicalBifold

noncomputable section

namespace FoamBifolds

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ δ : ℝ} {ρ : ℝ → ℝ}
  {A A' : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)}
  {C C' : Set CylinderSpace}

/-- Off its tetrahedral points and its ends the completed foam consists of facets and seams. -/
private theorem isSurfaceAt_or_seamModel (hρ : IsBallPath F r₀ r₁ ρ) {q : SpaceTime}
    (hq : toCylinder q ∈ foamSharpSet F ρ) (hq1 : q.1 ∈ Ioo 0 1) (hqT : q ∉ F.tetrahedralPoints) :
    IsSurfaceAt (toCylinder ⁻¹' foamSharpSet F ρ) q ∨ ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧
      (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
        HasLocalModel (toCylinder ⁻¹' foamSharpSet F ρ) q (seamModel d) := by
  by_cases hqF : q.2 ∈ foamSlice F q.1
  swap
  · exact .inl (isSurfaceAt_of_notMem_foamSlice hρ hq hqF)
  have h1 : ∀ᶠ r in 𝓝 q, r ∈ F.carrier ↔ r ∈ toCylinder ⁻¹' foamSharpSet F ρ := by
    filter_upwards [eventually_toCylinder_mem_iff hρ hqF,
      continuous_fst.continuousAt (Icc_mem_nhds hq1.1 hq1.2)] with r h2 h3
    rw [mem_preimage, h2, foamSlice_of_mem h3]
    rfl
  obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 h1
  have hqC := (hV q hqV).2 hq
  obtain h2 | ⟨d, hd, hd', h2⟩ | h2 := F.model q hqC hq1.1 hq1.2
  exacts [.inl (isSurfaceAt_of_facetModel (h2.congr hVo hqV hV)),
    .inr ⟨d, hd, hd', h2.congr hVo hqV hV⟩, (hqT ⟨hqC, hq1, h2⟩).elim]

/-- **Bifolds along a foam may be prescribed** near two closed sets, if the tetrahedral points and
the ends are inside the first. -/
theorem exists_joined (hρ : IsBallPath F r₀ r₁ ρ)
    (hA : ∀ p ∈ foamSharpSet F ρ, p ∉ toCylinder '' F.tetrahedralPoints → A.IsConicalAt p)
    (hA' : ∀ p ∈ foamSharpSet F ρ, p ∉ toCylinder '' F.tetrahedralPoints → A'.IsConicalAt p)
    (hC : IsClosed C) (hC' : IsClosed C') (hd : Disjoint C C') (hδ : 0 < δ)
    (hCδ : ∀ p : CylinderSpace, p ∉ C → p.1 ∈ Icc δ (1 - δ))
    (hT : ∀ q ∈ F.tetrahedralPoints, toCylinder q ∈ interior C) :
    ∃ B : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ),
      (∀ p ∈ C, A.IsIsoAt B id p) ∧ (∀ p ∈ C', A'.IsIsoAt B id p) ∧
        ∀ p ∈ foamSharpSet F ρ, p ∉ toCylinder '' F.tetrahedralPoints → B.IsConicalAt p := by
  have ht := isLocalDiffeomorph_toCylinder.contMDiff.continuous
  have hX := isClosed_foamSharpSet (F := F) hρ.1 hρ.2.1
  -- the two bifolds in space-time
  let A₂ (b : Bool) := cond b A A'
  let C₂ (b : Bool) := cond b C C'
  have hA₂ : ∀ b, ∀ p ∈ foamSharpSet F ρ, p ∉ toCylinder '' F.tetrahedralPoints →
    (A₂ b).IsConicalAt p := Bool.forall_bool.2 ⟨hA', hA⟩
  have hC₂ : ∀ b, IsClosed (C₂ b) := Bool.forall_bool.2 ⟨hC', hC⟩
  choose B hB using fun b => exists_restrict (A₂ b) isLocalDiffeomorph_toCylinder
    injective_toCylinder
  -- the part of the foam off the closed sets
  set Z := closure (toCylinder ⁻¹' foamSharpSet F ρ \ ⋃ b, toCylinder ⁻¹' C₂ b)
  have hZ : Z ⊆ toCylinder ⁻¹' foamSharpSet F ρ ∩ {q | q.1 ∈ Icc δ (1 - δ)} := by
    refine closure_minimal (fun r hr => ⟨hr.1, hCδ (toCylinder r) fun h => hr.2 ?_⟩)
      ((hX.preimage ht).inter (isClosed_Icc.preimage continuous_fst))
    exact mem_iUnion.2 ⟨true, h⟩
  have hZT : ∀ q ∈ Z, q ∉ F.tetrahedralPoints := fun q hq h2 => by
    obtain ⟨r, hr, hr'⟩ := mem_closure_iff_nhds.1 hq _
      (ht.continuousAt (isOpen_interior.mem_nhds (hT q h2)))
    exact hr'.2 (mem_iUnion.2 ⟨true, interior_subset (s := C) hr⟩)
  have hd₂ : Pairwise fun b b' => Disjoint (toCylinder ⁻¹' C₂ b) (toCylinder ⁻¹' C₂ b') := by
    rintro (_ | _) (_ | _) h
    exacts [(h rfl).elim, hd.symm.preimage _, hd.preimage _, (h rfl).elim]
  have hT' : ∀ q, q ∉ F.tetrahedralPoints → toCylinder q ∉ toCylinder '' F.tetrahedralPoints :=
    fun q hq h => hq (injective_toCylinder.mem_set_image.1 h)
  obtain ⟨D, hD, hD'⟩ := exists_bifoldAtlas_isConicalAt B (hX.preimage ht)
    (fun b => (hC₂ b).preimage ht) hd₂ (fun _ _ _ => .of_forall fun _ => .rfl)
    ((isCompact_preimage_foamSharpSet hρ).of_isClosed_subset isClosed_closure hZ)
    (fun b p hp => by
      filter_upwards [(StandardPosition.finite_tetrahedralPoints F).isClosed.isOpen_compl.mem_nhds
        (hZT p hp.2)] with q hq hqX using (hB b q).2 (hA₂ b _ hqX (hT' q hq)))
    fun p hp => isSurfaceAt_or_seamModel hρ (hZ hp).1
      ⟨hδ.trans_le (hZ hp).2.1, (hZ hp).2.2.trans_lt (by linarith)⟩ (hZT p hp)
  obtain ⟨E, hE⟩ := exists_extend isLocalDiffeomorph_toCylinder injective_toCylinder
    (f := fromLinks ρ ∘ timeEquiv.symm)
    (fun z => (timeEquiv.symm.toDiffeomorph.isLocalDiffeomorph z).comp _ _
      (isLocalDiffeomorph_fromLinks hρ.1 hρ.2.1 _))
    ((injective_fromLinks hρ.2.1).comp timeEquiv.symm.injective) hX
    (fun p => (mem_range_toCylinder_or hρ.2.1 p).imp_right fun h => ⟨by
      rw [timeEquiv.symm.surjective.range_comp]
      exact h.1, h.2⟩) D
  have hE₂ (b : Bool) (p) (hp : p ∈ C₂ b) : (A₂ b).IsIsoAt E id p := by
    obtain ⟨q, rfl⟩ | ⟨-, h2⟩ := mem_range_toCylinder_or (F := F) hρ.2.1 p
    · have h1 := Function.leftInverse_invFun injective_toCylinder
      refine (((hB b q).1.symm (.of_forall h1)).trans
        (by rw [h1]; exact (hD b q hp).trans (hE q).1)).congr ?_
      filter_upwards [isLocalDiffeomorph_toCylinder.isOpen_range.mem_nhds ⟨q, rfl⟩] with r hr
      exact (Function.invFun_eq hr).symm
    · exact (BifoldAtlas.isIsoAt_iff_of_notMem h2 h2).2
        ((Diffeomorph.refl _ _ _).isLocalDiffeomorph p)
  refine ⟨E, hE₂ true, hE₂ false, fun p hp hpT => ?_⟩
  by_cases h : ∃ b, p ∈ C₂ b
  · obtain ⟨b, hb⟩ := h
    exact (hE₂ b p hb).isConicalAt ((Diffeomorph.refl _ _ _).isLocalDiffeomorph p) hp
      (hA₂ b p hp hpT)
  · obtain ⟨q, rfl⟩ := (mem_range_toCylinder_or hρ.2.1 p).resolve_right fun h => h.2 hp
    exact (hE q).2 (hD' q hp fun b hb => h ⟨b, hb⟩)

end FoamBifolds
