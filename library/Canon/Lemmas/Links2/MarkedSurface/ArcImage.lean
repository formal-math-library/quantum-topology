import Canon.Lemmas.Manifold.MobiusBand
import Canon.Published2.MarkedSurface.IdealArc
import Canon.Published2.MarkedSurface.Iso

/-!
# Isomorphisms of marked surfaces carry ideal arcs to ideal arcs

A path of a marked surface is an ideal arc, an interior arc or a boundary segment exactly when its
composite with an isomorphism of marked surfaces is one. Composites of smooth ideal arcs with
isomorphisms, and smooth ideal arcs run backwards, are smooth ideal arcs.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published2.MarkedSurface.Iso

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {M : Set S} {o' : Manifold.Orientation I' S'} {M' : Set S'}
  (f : Iso o M o' M') {γ : C(unitInterval, S)}

/-- An isomorphism maps exactly the marked points to marked points. -/
theorem apply_mem_iff (x : S) : f.toDiffeomorph x ∈ M' ↔ x ∈ M :=
  (Set.ext_iff.1 f.image_eq _).symm.trans f.toDiffeomorph.injective.mem_set_image

variable {f} in
/-- The composite of an ideal arc with an isomorphism is an ideal arc. -/
theorem isIdealArc_comp (h : IsIdealArc M γ) :
    IsIdealArc M' ((f.toDiffeomorph.toHomeomorph : C(S, S')).comp γ) where
  zero_mem := (f.apply_mem_iff _).2 h.zero_mem
  one_mem := (f.apply_mem_iff _).2 h.one_mem
  notMem t ht h' := h.notMem t ht ((f.apply_mem_iff _).1 h')
  isEmbedding := f.toDiffeomorph.toHomeomorph.isEmbedding.comp h.isEmbedding

variable {f} in
/-- The composite of a smooth ideal arc with an isomorphism is a smooth ideal arc. -/
theorem isSmoothIdealArc_comp (h : IsSmoothIdealArc I M γ) :
    IsSmoothIdealArc I' M' ((f.toDiffeomorph.toHomeomorph : C(S, S')).comp γ) := by
  refine ⟨isIdealArc_comp h.1, f.toDiffeomorph.contMDiff.comp_contMDiffOn h.2.1, fun t ht => ?_⟩
  have hγ : MDifferentiableAt (𝓡∂ 1) I γ t :=
    ((h.2.1 t ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
  change Function.Injective (mfderiv (𝓡∂ 1) I' (f.toDiffeomorph ∘ γ) t)
  rw [mfderiv_comp t ((f.toDiffeomorph.contMDiff _).mdifferentiableAt (by simp)) hγ]
  exact (f.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (h.2.2 t ht)

/-- A path is an ideal arc exactly when its composite with an isomorphism is one. -/
theorem isIdealArc_comp_iff :
    IsIdealArc M' ((f.toDiffeomorph.toHomeomorph : C(S, S')).comp γ) ↔ IsIdealArc M γ := by
  refine ⟨fun h => ?_, isIdealArc_comp⟩
  have e : (f.symm.toDiffeomorph.toHomeomorph : C(S', S)).comp
      ((f.toDiffeomorph.toHomeomorph : C(S, S')).comp γ) = γ :=
    ContinuousMap.ext fun t => f.toDiffeomorph.symm_apply_apply (γ t)
  exact e ▸ isIdealArc_comp (f := f.symm) h

/-- An isomorphism maps exactly the boundary points to boundary points. -/
theorem apply_mem_boundary_iff (x : S) : f.toDiffeomorph x ∈ I'.boundary S' ↔ x ∈ I.boundary S :=
  Set.ext_iff.1 (f.toDiffeomorph.isLocalDiffeomorph.preimage_boundary (by simp)) x

/-- A path is an interior ideal arc exactly when its composite with an isomorphism is one. -/
theorem isInteriorArc_comp_iff :
    IsInteriorArc I' M' ((f.toDiffeomorph.toHomeomorph : C(S, S')).comp γ) ↔
      IsInteriorArc I M γ :=
  and_congr f.isIdealArc_comp_iff <| forall₂_congr fun t _ => by
    rw [← I.compl_boundary, ← I'.compl_boundary]
    exact not_congr (f.apply_mem_boundary_iff (γ t))

/-- A path is a boundary segment exactly when its composite with an isomorphism is one. -/
theorem isBoundarySegment_comp_iff :
    IsBoundarySegment I' M' ((f.toDiffeomorph.toHomeomorph : C(S, S')).comp γ) ↔
      IsBoundarySegment I M γ :=
  and_congr f.isIdealArc_comp_iff (forall_congr' fun t => f.apply_mem_boundary_iff (γ t))

omit [IsManifold I ∞ S] in
/-- A smooth ideal arc run backwards is a smooth ideal arc. -/
theorem _root_.Published2.MarkedSurface.isSmoothIdealArc_symm (h : IsSmoothIdealArc I M γ) :
    IsSmoothIdealArc I M (γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) := by
  have hs : ∀ t ∈ Ioo (0 : unitInterval) 1, unitInterval.symm t ∈ Ioo (0 : unitInterval) 1 :=
    fun t ht => ⟨by simpa using unitInterval.symm_lt_symm.2 ht.2,
      by simpa using unitInterval.symm_lt_symm.2 ht.1⟩
  have hd : MDifferentiable (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm :=
    unitInterval.contMDiff_symm.mdifferentiable (by simp)
  refine ⟨⟨?_, ?_, fun t ht => h.1.notMem _ (hs t ht), ?_⟩,
    h.2.1.comp unitInterval.contMDiff_symm.contMDiffOn hs, fun t ht => ?_⟩
  · simpa using h.1.one_mem
  · simpa using h.1.zero_mem
  · exact h.1.isEmbedding.comp
      ((unitInterval.symmHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _
        fun t => hs t t.2)
  · have hγ : MDifferentiableAt (𝓡∂ 1) I γ (unitInterval.symm t) :=
      ((h.2.1 _ (hs t ht)).contMDiffAt (isOpen_Ioo.mem_nhds (hs t ht))).mdifferentiableAt (by simp)
    change Function.Injective (mfderiv (𝓡∂ 1) I (γ ∘ unitInterval.symm) t)
    rw [mfderiv_comp t hγ (hd t)]
    have e : mfderiv (𝓡∂ 1) (𝓡∂ 1) (unitInterval.symm ∘ unitInterval.symm) t =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 1) t) := by
      rw [show unitInterval.symm ∘ unitInterval.symm = id from funext unitInterval.symm_symm]
      exact mfderiv_id
    rw [mfderiv_comp t (hd _) (hd t)] at e
    refine (h.2.2 _ (hs t ht)).comp (Function.Injective.of_comp
      (f := mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (unitInterval.symm t)) ?_)
    exact fun v w hvw => (DFunLike.congr_fun e v).symm.trans (hvw.trans (DFunLike.congr_fun e w))

end Published2.MarkedSurface.Iso
