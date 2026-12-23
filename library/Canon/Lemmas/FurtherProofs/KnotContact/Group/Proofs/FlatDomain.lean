/-
Flat domains of a space immersed in Euclidean space.
-/
import Canon.Bridge.Proofs.Manifold3.CoverIrreducible
import Canon.Lemmas.TopManifold.FlatSide

/-!
# Flat domains of immersed 3-manifolds

A compact domain with flat boundary in a space with a local homeomorphism to `ℝ³` is an orientable
manifold, whose charts are restrictions of the local homeomorphism.

## Main results

* `Manifold3.isLocalHomeomorphOn_val`: an inclusion is a local homeomorphism on the interior.
* `Manifold3.isOrientableManifold_of_isFlatSideAt`: the domain is an orientable manifold.
* `Manifold3.not_compactSpace_of_isLocalHomeomorph`: a compact space is not immersed.
-/

open Set Topology Filter TopManifold

namespace Manifold3

/-- The inclusion of a set is a local homeomorphism on the interior of the set. -/
theorem isLocalHomeomorphOn_val {M : Type*} [TopologicalSpace M] (P : Set M) :
    IsLocalHomeomorphOn (Subtype.val : P → M) (Subtype.val ⁻¹' interior P) := by
  refine (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2 fun x hx =>
    ⟨Subtype.val ⁻¹' interior P, (isOpen_interior.preimage continuous_subtype_val).mem_nhds hx,
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
  rw [range_domRestrict, Subtype.image_preimage_coe, inter_eq_right.2 interior_subset]
  exact isOpen_interior

variable {M : Type*} [TopologicalSpace M] {δ : M → EuclideanSpace ℝ (Fin 3)}

/-- A compact domain with flat boundary in a space immersed in `ℝ³` is an orientable manifold. -/
theorem isOrientableManifold_of_isFlatSideAt [T2Space M] (hδ : IsLocalHomeomorph δ) {P : Set M}
    (hP : IsCompact P) (h : ∀ x ∈ frontier P, IsFlatSideAt 2 P x) :
    Canon.IsOrientableManifold 3 P := by
  have := isCompact_iff_compactSpace.1 hP
  have hM : ∀ x : M, ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (2 + 1))),
      x ∈ φ.source := fun x => (hδ x).imp fun _ h => h.1
  have hPm : IsTopologicalManifold 3 P := isTopologicalManifold_of_compactSpace fun x => by
    by_cases hx : (x : M) ∈ frontier P
    · exact ((h x hx).exists_halfSpace_chart x.2).imp fun _ h => h.1
    · obtain ⟨φ, hφ⟩ := exists_chart_of_notMem_frontier (n := 2) hM hx
      exact ⟨φ.trans (EuclideanHalfSpace.expChart 3), by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨hφ, mem_univ _⟩⟩
  refine ⟨hPm.toOther, {e | ∀ x ∈ e.source, e x = δ x}, fun x hx => ?_,
    fun e he e' he' x hx => ?_⟩
  · have hi : x ∈ (Subtype.val ⁻¹' interior P : Set P) := by
      by_contra hi
      have hb : x ∈ boundary 3 P := (boundary_of_flatSide (n := 2) hM h).ge
        ⟨subset_closure x.2, hi⟩
      exact (hPm.compl_boundary_eq_other ▸ hx : x ∈ (boundary 3 P)ᶜ) hb
    obtain ⟨e, hxe, he⟩ := hδ.isLocalHomeomorphOn.comp (isLocalHomeomorphOn_val P)
      (mapsTo_univ _ _) x hi
    exact ⟨e, fun y _ => (congrFun he y).symm, hxe⟩
  · have hid : ∀ᶠ y in 𝓝 (e x), (e' ∘ e.symm) y = y := by
      have hs : ∀ᶠ y in 𝓝 (e x), y ∈ e.target ∩ e.symm ⁻¹' e'.source :=
        (e.symm.isOpen_inter_preimage e'.open_source).mem_nhds
          ⟨e.map_source hx.1, by simpa [e.left_inv hx.1] using hx.2⟩
      refine hs.mono fun y hy => ?_
      rw [Function.comp_apply, he' _ hy.2, ← he _ (e.map_target hy.1), e.right_inv hy.1]
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hid
    filter_upwards [Canon.isOrientationPreservingAt_id (e x), Ioo_mem_nhdsGT hε]
      with r ⟨F, hF, hFh⟩ hr
    refine ⟨F, fun u => (hF u).trans ?_, hFh⟩
    rw [hb (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2), hid.self_of_nhds]
    rfl

/-- A non-empty compact space has no local homeomorphism to Euclidean space. -/
theorem not_compactSpace_of_isLocalHomeomorph [Nonempty M] (hδ : IsLocalHomeomorph δ) :
    ¬ CompactSpace M := fun _ => by
  have h := IsClopen.eq_univ ⟨(isCompact_range hδ.continuous).isClosed, hδ.isOpenMap.isOpen_range⟩
    (range_nonempty δ)
  exact noncompact_univ (EuclideanSpace ℝ (Fin 3)) (h ▸ isCompact_range hδ.continuous)

end Manifold3
