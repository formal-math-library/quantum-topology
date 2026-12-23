/-
Families of cuts that represent one cut system.
-/
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Surface.PlanarPieces
import Canon.Surface.ESurfaceCutSystem

/-!
# Families of cuts in one class

Two families of cuts that represent one cut system are carried onto each other by an isotopy, cut by
cut.

## Main results

* `FurtherNotions.CutComplex.exists_homeomorph_of_mk_eq`
* `FurtherNotions.CutComplex.ncard_eq_of_mk_eq`: the number of cuts depends on the cut system alone.
* `FurtherNotions.CutComplex.isCutSystem_insert`: disjoint curves may be added to a cut system.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherNotions.CutComplex

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C D : Set (Set S)} {c d : Set S}

/-- A simple closed curve in the union of a cut system is one of the cuts. -/
theorem mem_of_subset_sUnion (hD : X.IsCutSystem D) {c : Set S} (hc : IsSimpleClosedCurve c)
    (h : c ⊆ ⋃₀ D) : c ∈ D := by
  have := X.t2Space
  have hcl : ∀ d ∈ D, IsClosed d := fun d hd => by
    obtain ⟨θ, hθ, rfl⟩ := hD.isSimpleClosedCurve d hd
    exact (isCompact_range hθ.continuous).isClosed
  obtain ⟨γ, hγ, rfl⟩ := id hc
  obtain ⟨d, hd, hxd⟩ := h (mem_range_self 1)
  have hrest : IsClosed (⋃₀ (D \ {d})) := by
    rw [sUnion_eq_biUnion]
    exact (hD.finite.subset sdiff_subset).isClosed_biUnion fun e he => hcl e he.1
  have hsplit : ⋃₀ D = d ∪ ⋃₀ (D \ {d}) := by
    rw [← sUnion_insert, insert_sdiff_singleton, insert_eq_of_mem hd]
  have hdis : Disjoint d (⋃₀ (D \ {d})) := disjoint_sUnion_right.2 fun e he =>
    hD.pairwise_disjoint hd he.1 fun h => he.2 h.symm
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (isConnected_range hγ.continuous).isPreconnected d _ (hcl d hd) hrest (hsplit ▸ h)
      (by rw [hdis.inter_eq, inter_empty]) with hs | hs
  · exact Annulus.eq_of_subset (hD.isSimpleClosedCurve d hd) hc hs ▸ hd
  · exact (disjoint_left.1 hdis hxd (hs (mem_range_self 1))).elim

/-- An isotopy between two families of one class carries cuts to cuts. -/
theorem exists_homeomorph_of_mk_eq {hC : X.IsCutSystem C} {hD : X.IsCutSystem D}
    (h : ESurface.CutSystem.mk C hC = ESurface.CutSystem.mk D hD) :
    ∃ k : S ≃ₜ S, (∀ A, IsotopicWithCompactSupport A (k '' A)) ∧ (fun c => k '' c) '' C = D := by
  obtain ⟨k, hk, hk0, hK, hkC⟩ : IsotopicWithCompactSupport (⋃₀ C) (⋃₀ D) := Quotient.exact h
  refine ⟨k 1, fun A => ⟨k, hk, hk0, hK, rfl⟩, Subset.antisymm ?_ fun d hd => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact mem_of_subset_sUnion hD ((hC.isSimpleClosedCurve c hc).image (k 1).isEmbedding)
      (hkC ▸ image_mono (subset_sUnion_of_mem hc))
  · refine ⟨(k 1).symm '' d, mem_of_subset_sUnion hC
      ((hD.isSimpleClosedCurve d hd).image (k 1).symm.isEmbedding) ?_, by simp [image_image]⟩
    rw [image_subset_iff, ← (k 1).image_eq_preimage_symm, hkC]
    exact subset_sUnion_of_mem hd

/-- The number of cuts of a cut system. -/
theorem ncard_eq_of_mk_eq {hC : X.IsCutSystem C} {hD : X.IsCutSystem D}
    (h : ESurface.CutSystem.mk C hC = ESurface.CutSystem.mk D hD) : C.ncard = D.ncard := by
  obtain ⟨k, -, rfl⟩ := exists_homeomorph_of_mk_eq h
  exact (ncard_image_of_injective _ k.injective.image_injective).symm

/-- A curve of the interior that misses the cuts of a cut system may be added. -/
theorem isCutSystem_insert (hC : X.IsCutSystem C) (hc : IsSimpleClosedCurve c)
    (hb : Disjoint c (I.boundary S)) (hd : ∀ d ∈ C, Disjoint c d) : X.IsCutSystem (insert c C) where
  finite := hC.finite.insert c
  isSimpleClosedCurve := forall_mem_insert.2 ⟨hc, hC.isSimpleClosedCurve⟩
  disjoint_boundary := forall_mem_insert.2 ⟨hb, hC.disjoint_boundary⟩
  pairwise_disjoint := hC.pairwise_disjoint.insert fun d hdC _ => ⟨hd d hdC, (hd d hdC).symm⟩
  planar x hx := by
    have h : (⋃₀ insert c C)ᶜ ⊆ (⋃₀ C)ᶜ := compl_subset_compl.2 (sUnion_mono (subset_insert c C))
    exact exists_isEmbedding_sphere_mono (connectedComponentIn_mono x h) (hC.planar x (h hx))

omit [ChartedSpace H S] [IsManifold I ∞ S] in
/-- A curve that misses all curves of a family is none of them. -/
theorem notMem_of_disjoint (hc : IsSimpleClosedCurve c) (hd : ∀ d ∈ C, Disjoint c d) : c ∉ C :=
  fun h => hc.isConnected.nonempty.ne_empty (disjoint_self.1 (hd c h))

/-- The union of some cuts is closed. -/
theorem isClosed_sUnion (hC : X.IsCutSystem C) (h : D ⊆ C) : IsClosed (⋃₀ D) := by
  have := X.t2Space
  rw [sUnion_eq_biUnion]
  exact (hC.finite.subset h).isClosed_biUnion fun c hc =>
    (hC.isSimpleClosedCurve c (h hc)).isCompact.isClosed

/-- A curve that crosses a cut once is no cut of the same system. -/
theorem notMem_of_crossOnce (h : X.IsCutSystem (insert d D)) (hcd : CrossOnce c d) : c ∉ D :=
  fun hc => not_crossOnce_of_disjoint (h.pairwise_disjoint (mem_insert_of_mem d hc) (mem_insert d D)
    fun e => not_crossOnce_self c (e ▸ hcd)) hcd

end FurtherNotions.CutComplex
