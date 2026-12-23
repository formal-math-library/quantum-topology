/-
Doubles of regions in a space over a closed four-manifold.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.TurnImmersion
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.SquareRootDouble.Orientation

/-!
# Doubles of regions in a space over a closed four-manifold

Let `π : C → M` be a local homeomorphism to a closed oriented four-manifold, and `u` a smooth
function on `M` with the regular value `0`, such that the region `0 ≤ u` of `C` is compact.  The
double of the region is a closed oriented four-manifold, with a map to `M` which on one sheet is
`π`.  It is immersed in the product of `M` with the line, so that turns bound in it only if turns
bound in `M`.

## Main results

* `HandleCalculus.Gompf.exists_closedFour_component`: components of closed manifolds.
* `HandleCalculus.Gompf.exists_etaleDouble`: the component of the double with a given connected part
  of the sheet.
-/

open Set Function Topology
open HandleCalculus.Wall (ClosedFour TurnBounds)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- **The components** of a closed oriented four-manifold. -/
theorem exists_closedFour_component {D : Type} [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D] [IsManifold (𝓡 4) ∞ D]
    (R : Manifold.Orientation (𝓡 4) D) (y₀ : D) :
    ∃ (Z : ClosedFour) (i : C(Z.carrier, D)), ConnectedSpace Z.carrier ∧ IsOpenEmbedding i ∧
      range i = connectedComponent y₀ ∧ IsLocalDiffeomorph (𝓡∂ 4) (𝓡 4) ∞ i ∧
      Z.orientation.Preserves R i := by
  have : LocallyConnectedSpace D := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) D
  let W : TopologicalSpace.Opens D := ⟨connectedComponent y₀, isOpen_connectedComponent⟩
  have : CompactSpace W := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace W := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  let Φ := Manifold.OverHalfSpace.diffeomorph 4 W ∞
  have hl : IsLocalDiffeomorph (𝓡∂ 4) (𝓡 4) ∞ fun z => (Φ.symm z : D) := fun z =>
    IsLocalDiffeomorphAt.comp (f := Φ.symm) _ _ (Φ.symm.isLocalDiffeomorph z)
      (Manifold.isLocalDiffeomorph_subtype_val W _)
  have ho : (Manifold.OverHalfSpace.orientation 4 (R.restrictOpens W)).Preserves R
      fun z => (Φ.symm z : D) := fun z =>
    Manifold.Orientation.PreservesAt.comp (f := Φ.symm) (R.restrictOpens_preserves W _)
      (Manifold.ModelChange.preserves_equiv_symm _ _ (R.restrictOpens W) z)
      ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) W _).mdifferentiableAt one_ne_zero)
      (Φ.symm.contMDiff.mdifferentiableAt (by simp))
  exact ⟨BordismB.ofClosed (Manifold.OverHalfSpace 4 W)
    (Manifold.OverHalfSpace.orientation 4 (R.restrictOpens W)), ⟨_, hl.contMDiff.continuous⟩,
    (inferInstance : ConnectedSpace W), W.isOpen.isOpenEmbedding_subtypeVal, Subtype.range_val,
    hl, ho⟩

/-- **The double of a compact region** of a space over a closed four-manifold `M`: a connected part
`A` of the interior of the region lies in an open part of a connected closed four-manifold, which
has a map to `M`. -/
theorem exists_etaleDouble {M : ClosedFour} {C : Type} [TopologicalSpace C] [T2Space C]
    {π : C → M.carrier} (hπ : IsLocalHomeomorph π) {u : M.carrier → ℝ}
    (hu : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ u)
    (hr : ∀ x, u x = 0 → Surjective (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) u x))
    (hc : IsCompact {q | 0 ≤ u (π q)}) {A : Set C} (hA : IsConnected A)
    (hAu : ∀ q ∈ A, 0 < u (π q)) :
    ∃ (Z : ClosedFour) (p : C(Z.carrier, M.carrier)) (B : TopologicalSpace.Opens C)
      (j : B → Z.carrier), ConnectedSpace Z.carrier ∧ A ⊆ B ∧ IsOpenEmbedding j ∧
        (∀ b, p (j b) = π b) ∧ (∀ b, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ p (j b)) ∧
        (∀ b, Z.orientation.PreservesAt M.orientation p (j b)) ∧
        ((∃ z : Z.carrier, TurnBounds univ z) → ∃ x : M.carrier, TurnBounds univ x) := by
  let δ := Manifold.OverEuclidean.diffeomorph 4 M.carrier ∞
  have h1 : IsLocalHomeomorph (δ ∘ π) := δ.toHomeomorph.isLocalHomeomorph.comp hπ
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) C := h1.pullbackChartedSpace
  have : IsManifold (𝓡 4) ∞ C := h1.isManifold_pullbackChartedSpace (𝓡 4) ∞
  have hd : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ π := fun q =>
    IsLocalDiffeomorphAt.comp (f := δ ∘ π) (g := δ.symm) _ _
      (h1.isLocalDiffeomorph_pullbackChartedSpace (𝓡 4) ∞ q) (δ.symm.isLocalDiffeomorph _)
  have hb : ∀ q, Bijective (mfderiv (𝓡 4) (𝓡∂ 4) π q) := fun q =>
    ((hd q).mfderivToContinuousLinearEquiv (by simp)).bijective
  have h : Manifold.RegularZero 4 (u ∘ π) := by
    refine ⟨hu.comp hd.contMDiff, fun q hq h0 => ?_⟩
    obtain ⟨w, hw⟩ := hr _ hq 1
    obtain ⟨v, rfl⟩ := (hb q).2 w
    have h2 := (mvfderiv_comp_apply (g := u) (f := π) q (hu.mdifferentiableAt (by simp))
      ((hd q).mdifferentiableAt (by simp)) v).trans hw
    rw [h0] at h2
    exact zero_ne_one (α := ℝ) h2
  let oC := M.orientation.comap π (hd.contMDiff.of_le (by simp)) hb
  have hoC : oC.Preserves M.orientation π :=
    M.orientation.preserves_comap π (hd.contMDiff.of_le (by simp)) hb
  obtain ⟨R, hR, -⟩ := h.exists_orientation oC
  have : CompactSpace h.Double := h.compactSpace hc
  obtain ⟨q₀, hq₀⟩ := hA.nonempty
  obtain ⟨Z, i, hZ, hi, hir, hil, hio⟩ :=
    exists_closedFour_component R (h.sheet ⟨q₀, hAu q₀ hq₀⟩)
  let e := hi.isEmbedding.toHomeomorph
  let B : TopologicalSpace.Opens C := ⟨Subtype.val '' (h.sheet ⁻¹' range i),
    h.posRegion.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      (hi.isOpen_range.preimage h.contMDiff_sheet.continuous)⟩
  have hB : ∀ b : B, ∃ hb : b.1 ∈ h.posRegion, h.sheet ⟨b, hb⟩ ∈ range i := by
    rintro ⟨_, y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  choose hBu hBi using hB
  let j : B → Z.carrier := fun b => e.symm ⟨h.sheet ⟨b, hBu b⟩, hBi b⟩
  have hij : ∀ b, i (j b) = h.sheet ⟨b, hBu b⟩ := fun b =>
    congrArg Subtype.val (e.apply_symm_apply ⟨h.sheet ⟨b, hBu b⟩, hBi b⟩)
  have hjc : Continuous j := e.symm.continuous.comp (Continuous.subtype_mk
    (h.contMDiff_sheet.continuous.comp (continuous_subtype_val.subtype_mk _)) _)
  have hpc : Continuous fun z => π (h.proj (i z)) :=
    hπ.continuous.comp (h.contMDiff_proj.continuous.comp i.continuous)
  have hpos : ∀ b, 0 < h.height (i (j b)) := fun b => by
    rw [hij]
    exact Real.sqrt_pos.2 (hBu b)
  refine ⟨Z, ⟨_, hpc⟩, B, j, hZ, fun q hq => ⟨⟨q, hAu q hq⟩, ?_, rfl⟩, ⟨?_, ?_⟩, fun b => ?_,
    fun b => ?_, fun b => ?_, ?_⟩
  · have h2 : IsPreconnected ((↑) ⁻¹' A : Set h.posRegion) :=
      hA.isPreconnected.preimage_of_isOpenMap Subtype.val_injective
        h.posRegion.isOpen.isOpenMap_subtype_val fun q hq => ⟨⟨q, hAu q hq⟩, rfl⟩
    show _ ∈ range i
    rw [hir]
    exact (h2.image h.sheet h.contMDiff_sheet.continuous.continuousOn).subset_connectedComponent
      ⟨_, hq₀, rfl⟩ ⟨_, hq, rfl⟩
  · refine .of_comp hjc (h.contMDiff_proj.continuous.comp i.continuous) ?_
    have h2 : (h.proj ∘ i) ∘ j = Subtype.val := funext fun b => congrArg h.proj (hij b)
    exact h2 ▸ IsEmbedding.subtypeVal
  · have h2 : range j = i ⁻¹' h.upperSheet := by
      refine subset_antisymm (range_subset_iff.2 hpos) fun z hz => ?_
      refine ⟨⟨h.proj (i z), ⟨h.proj (i z), h.proj_mem_posRegion (ne_of_gt hz)⟩, ?_, rfl⟩,
        hi.injective ((hij _).trans (h.sheet_proj hz))⟩
      exact ⟨z, (h.sheet_proj hz).symm⟩
    exact h2 ▸ h.upperSheet.isOpen.preimage i.continuous
  · exact congrArg (π ∘ h.proj) (hij b)
  · exact IsLocalDiffeomorphAt.comp (f := i) _ _ (hil _) (IsLocalDiffeomorphAt.comp (f := h.proj)
      _ _ (h.isLocalDiffeomorphAt_proj (hpos b).ne') (hd _))
  · exact Manifold.Orientation.PreservesAt.comp (f := i) (g := π ∘ h.proj)
      ((hoC _).comp (hR _ (hpos b)) ((hd _).mdifferentiableAt (by simp))
        (h.contMDiff_proj.mdifferentiableAt (by simp))) (hio _) ((hd.contMDiff.comp
          h.contMDiff_proj).mdifferentiableAt (by simp)) ((hil _).mdifferentiableAt (by simp))
  · rintro ⟨z, hz⟩
    refine HandleCalculus.Wall.exists_turnBounds_of_immersion (s := h.height ∘ i)
      (((hd.contMDiff.comp h.contMDiff_proj).comp hil.contMDiff).of_le (by simp))
      ((h.contMDiff_height.comp hil.contMDiff).of_le (by simp)) (fun z v h0 h1 => ?_) hz
    let w := mfderiv (𝓡∂ 4) (𝓡 4) i z v
    have hi1 : MDifferentiableAt (𝓡∂ 4) (𝓡 4) i z := (hil z).mdifferentiableAt (by simp)
    have hp1 : MDifferentiableAt (𝓡 4) (𝓡 4) h.proj (i z) :=
      h.contMDiff_proj.mdifferentiableAt (by simp)
    have h2 : mfderiv (𝓡 4) (𝓡 4) h.proj (i z) w = 0 := (hb _).1 <| by
      rw [map_zero]
      refine Eq.trans ?_ h0
      have h3 := mfderiv_comp_apply (g := π) (f := h.proj ∘ i) z
        ((hd _).mdifferentiableAt (by simp)) (hp1.comp z hi1) v
      rw [mfderiv_comp_apply z hp1 hi1] at h3
      exact h3.symm
    have h3 : mvfderiv (𝓡 4) h.height (i z) w = 0 :=
      (mvfderiv_comp_apply z (h.contMDiff_height.mdifferentiableAt (by simp)) hi1 v).symm.trans h1
    have h4 : w = 0 := h.injective_mfderiv_incl (i z) <| by
      rw [map_zero]
      exact (h.mfderiv_incl_apply (i z) w).trans (Prod.ext h2 h3)
    exact ((hil z).mfderivToContinuousLinearEquiv (by simp)).injective (h4.trans (map_zero _).symm)

end HandleCalculus.Gompf
