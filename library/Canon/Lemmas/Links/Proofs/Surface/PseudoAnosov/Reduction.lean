import Canon.Bridge.Proofs.Surface.HomotopicallyAperiodic.SmoothReducible
import Canon.Lemmas.Checks.Surface.EssentialCurve
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.Multicurve

/-!
# Reductions by isotopies with compact support

A diffeomorphism of a punctured surface whose mapping class is reducible is carried to one that
maps a system of smooth essential curves onto itself by an isotopy with compact support. So the
isotopy extends over the punctures.

## Main result

* `Published.Links.PseudoAnosov.exists_isIsotopicToIdIn_image_eq`
-/

noncomputable section

open Set Function Topology TopologicalSpace Surface
open scoped Manifold ContDiff

namespace Published.Links.PseudoAnosov

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N] {U : Opens N}

/-- **Reduction with compact support.** -/
theorem exists_isIsotopicToIdIn_image_eq (oU : Manifold.Orientation (𝓡 2) U)
    (ψ : diffeoGroup oU (∅ : Set U)) (h : IsReducibleClass (toHomeoMod oU (QuotientGroup.mk ψ))) :
    ∃ (C : Set U) (k : U → U), IsEssentialCurveSystem (𝓡 2) (∅ : Set U) C ∧
      Canon.IsIsotopicToIdIn (𝓡 2) univ k ∧ k '' ((ψ : U ≃ₜ U) '' C) = C := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) N
  obtain ⟨φ, hφ, 𝒞, ⟨hne, hfin, hess, hpw⟩, hiso⟩ := h
  rw [toHomeoMod_mk] at hφ
  have hhom : (φ.1 : C(U, U)).Homotopic ((ψ : U ≃ₜ U) : C(U, U)) :=
    (HomeoMod.mk_eq_mk_iff.1 hφ).homotopic
  -- the curves, numbered
  obtain ⟨m, e, heinj, rfl⟩ : ∃ (m : ℕ) (e : Fin m → Set U), Injective e ∧ range e = 𝒞 := by
    have := hfin.to_subtype
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin 𝒞
    exact ⟨m, Subtype.val ∘ e.symm, Subtype.val_injective.comp e.symm.injective, by
      rw [range_comp, e.symm.range_eq_univ, image_univ, Subtype.range_coe]⟩
  have hm : m ≠ 0 := by
    rintro rfl
    exact hne.ne_empty (range_eq_empty e)
  have hCe : ∀ i, IsEssentialCurve (e i) := fun i => hess _ (mem_range_self i)
  have hd : Pairwise (Disjoint on e) := fun i j hij =>
    (hpw (mem_range_self i) (mem_range_self j) (heinj.ne hij)).1
  rw [sUnion_range] at hiso
  obtain ⟨τ, hτ⟩ := exists_perm_curveHomotopic_of_isotopicB (fun i => (hCe i).1) hd φ.1 hiso
  -- smooth curves in their classes
  obtain ⟨x, G, hG, hG0, hx⟩ := exists_smooth_family U (fun i => (hCe i).1) hd
  have hxe : ∀ i, IsEssentialCurve (x i).range := fun i => hx i ▸ (hCe i).image (G 1)
  have hxd : Pairwise fun i j => Disjoint (x i).range (x j).range := fun i j hij => by
    show Disjoint (x i).range (x j).range
    rw [← hx i, ← hx j]
    exact (disjoint_image_iff (G 1).injective).2 (hd hij)
  have hxC : ∀ i, CurveHomotopic (e i) (x i).range := fun i =>
    hx i ▸ CurveHomotopic.of_isotopy hG hG0 (hCe i).1
  have hmove : ∀ i, CurveHomotopic ((ψ : U ≃ₜ U) '' (x i).range) (x (τ i)).range := fun i =>
    ((hxC i).image (ψ : U ≃ₜ U).isEmbedding).symm.trans
      (((CurveHomotopic.image_of_homotopic (hCe i).1 hhom).symm.trans (hτ i)).trans (hxC (τ i)))
  have hnc : ∀ i, ¬ IsContractibleCurve (x i).range := fun i hc => (hxe i).2.1
    (hc.boundsDisk_of_hasPlaneCharts
      (Checks.EssentialCurve.hasPlaneCharts_of_isOpenEmbedding U.2.isOpenEmbedding_subtypeVal))
  -- the isotopy
  let ψd : U ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U :=
    { toEquiv := (ψ : U ≃ₜ U).toEquiv
      contMDiff_toFun := contMDiff_of_mem_diffeoGroup ψ.2
      contMDiff_invFun := contMDiff_symm_of_mem_diffeoGroup ψ.2 }
  have hψr : ∀ i, ((x i).mapDiffeomorph ψd).range = (ψ : U ≃ₜ U) '' (x i).range := fun i =>
    Canon.SimpleClosedCurve.range_mapDiffeomorph _ _
  choose c hc hcr hct using fun i => exists_circleParam (x i)
  have hhx : ∀ i, FurtherProofs.CurveIsotopy.IsHomotopicTo ((x i).mapDiffeomorph ψd)
      (x (τ i)) := fun i => by
    obtain ⟨ε, hε, hH⟩ := exists_loopHomotopic_of_curveHomotopic (hmove i)
      (c := ((ψ : U ≃ₜ U) : C(U, U)).comp (c i)) (d := c (τ i))
      ((ψ : U ≃ₜ U).isEmbedding.comp (hc i))
      (by rw [ContinuousMap.coe_comp, range_comp, hcr]; rfl) (hc _) (hcr _)
    refine ⟨ε, hε, ?_⟩
    simp only [ContinuousMap.comp_apply, hct] at hH
    exact hH
  have hnull : ∀ i z, ¬ LoopHomotopic ((x i).mapDiffeomorph ψd).toFun fun _ => z :=
    fun i z hz => hnc i ⟨c i, hc i, hcr i, (ψ : U ≃ₜ U).symm z, by
      refine (hz.comp (ψ : U ≃ₜ U).symm.continuous).homotopic
        (c := c i) (c' := ContinuousMap.const _ _) (fun s => ?_) fun s => rfl
      rw [hct]
      exact ((ψ : U ≃ₜ U).symm_apply_apply _).symm⟩
  obtain ⟨k, hk, hkx⟩ := FurtherProofs.CurveIsotopy.exists_isotopy_iUnion oU.toOther
    (x := fun i => (x i).mapDiffeomorph ψd) (y := fun i => x (τ i))
    (fun i j hij => by
      show Disjoint ((x i).mapDiffeomorph ψd).range ((x j).mapDiffeomorph ψd).range
      rw [hψr, hψr]
      exact (disjoint_image_iff (ψ : U ≃ₜ U).injective).2 (hxd hij))
    (fun i j hij => hxd (τ.injective.ne hij)) hhx hnull
  refine ⟨⋃ i, (x i).range, k, ?_, hk, ?_⟩
  · have hint : (𝓡 2).interior U = univ := ModelWithCorners.interior_eq_univ
    let j : U ≃ₜ ↥((𝓡 2).interior U \ (∅ : Set U)) :=
      ((Homeomorph.setCongr (by rw [hint, sdiff_empty])).trans (Homeomorph.Set.univ U)).symm
    have hj : ∀ s : Set U,
        ((↑) ⁻¹' s : Set ↥((𝓡 2).interior U \ (∅ : Set U))) = j '' s := fun s => by
      ext z
      exact ⟨fun hz => ⟨z.1, hz, Subtype.ext rfl⟩, fun ⟨w, hw, hwz⟩ => hwz ▸ hw⟩
    refine isEssentialCurveSystem_iUnion hm (fun i => (x i).range) (fun i => ?_)
      (fun i => by simp [hint]) hxd
    rw [hj]
    exact ⟨(isSimpleClosedCurve_image_homeomorph j _).2 (hxe i).1,
      fun hh => hnc i ((CurveSystem.isContractibleCurve_image_homeomorph_iff j _).1 hh),
      fun hh => (hxe i).2.2 ((EssentialCurve.isPeripheralLoop_image_homeomorph_iff j _).1 hh)⟩
  · rw [image_iUnion, ← iUnion_congr hψr, hkx]
    exact τ.surjective.iUnion_comp fun i => (x i).range

end Published.Links.PseudoAnosov
