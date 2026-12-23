/-
Contact forms and second open books for the twisted open book.
-/
import Canon.Lemmas.FloerAnalysis.ISO.PathDrag
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Proofs.FibreGenus
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Homology
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.ConnectedBinding
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.ExplicitPage
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.MovedBook

/-!
# The twisted open book and its rivals

An open book gives one with one more twist along the boundary, of a manifold with first homology of
the same order.  It supports a contact structure, which is also supported by open books with
connected binding of any large genus, off a given point.

## Main results

* `FurtherProofs.ContactClass.exists_supportingOpenBook_off`: the open books of large genus.
* `FurtherProofs.ContactClass.exists_twistedBook`: the twisted open book.
-/

open Set Function FloerAnalysis HeegaardFloer Knot.Tube Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Open books of large genus off a point.**  Every contact structure is supported by open books
with connected binding of any large genus whose bindings avoid a given point. -/
theorem exists_supportingOpenBook_off {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm o α) (n : ℕ) (w : M) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (π : M → ℂ) (g : ℕ), IsSupportingOpenBook o α K π ∧ n ≤ g ∧
      Surface.IsOfType ↥({q | π q = 1} \ range (K 0)) g 0 1 ∧ w ∉ range (K 0) := by
  obtain ⟨K, π, g, hK, hg, hP⟩ := HalfTwist.exists_supportingOpenBook_genus_ge hα n
  obtain ⟨T, -, -⟩ := hK.2.1.2.2
  have hq : T 0 (0, 1) ∉ range (K 0) := fun h => one_ne_zero (T.apply_mem_range_core_iff.1 h)
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨F⟩ := Isotopy.exists_drag (I := 𝓡 3) isOpen_univ
    (PathConnectedSpace.somePath (T 0 (0, 1)) w) fun _ => mem_univ _
  have hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) F.map :=
    ⟨F.contMDiff_map, Diffeomorph.ext F.map_zero, univ, isCompact_univ,
      fun _ _ h => (h trivial).elim⟩
  have hmem : ∀ y, y ∈ range (K.mapDiffeo (F.map 1) 0) ↔ (F.map 1).symm y ∈ range (K 0) := by
    intro y
    rw [← iUnion_range_knot, ← iUnion_range_knot, mem_iUnion_range_mapDiffeo]
  refine ⟨K.mapDiffeo (F.map 1), π ∘ (F.map 1).symm, g, isSupportingOpenBook_mapDiffeo hψ hK, hg,
    hP.of_homeomorph ((F.map 1).toHomeomorph.subtype fun x => ?_), fun h => hq ?_⟩
  · refine and_congr ?_ (not_congr ?_)
    · show π x = 1 ↔ π ((F.map 1).symm (F.map 1 x)) = 1
      rw [(F.map 1).symm_apply_apply]
    · show x ∈ _ ↔ F.map 1 x ∈ _
      rw [hmem, (F.map 1).symm_apply_apply]
  · rwa [hmem, show (F.map 1).symm w = T 0 (0, 1) from
      (F.map 1).toEquiv.symm_apply_eq.2 F.map_one.symm] at h

variable {N : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} {π : N.carrier → ℂ}

/-- The page of the twisted open book is that of the old one. -/
theorem isOfType_backTurn {X : BasedThreeManifold} {T : Knot.Tube K}
    (D : DualTube N X (backTurn T)) {g : ℕ}
    (hg : Surface.IsOfType ↥({q | π q = 1} \ range (K 0)) g 0 1) :
    Surface.IsOfType ↥({q | (π ∘ D.toBase) q = 1} \ range (D.knot 0)) g 0 1 := by
  refine hg.of_homeomorph ((Homeomorph.setCongr (by rw [range_reverse])).trans
    ((pageHomeomorph D π).trans (Homeomorph.setCongr ?_)))
  ext y
  refine and_congr_left fun hy => ?_
  show dualAngle D π y = 1 ↔ _
  rw [dualAngle_of_notMem D hy]
  rfl

/-- **The twisted open book.** -/
theorem exists_twistedBook (hB : IsSupportingOpenBook.IsOpenBook N.orientation K π) {g : ℕ}
    (hg : Surface.IsOfType ↥({q | π q = 1} \ range (K 0)) g 0 1) (hw : N.basepoint ∉ range (K 0)) :
    ∃ (T : Knot.Tube K) (X X₀ : BasedThreeManifold) (D : DualTube N X (backTurn T))
      (_ : DualTube X X₀ D.tube)
      (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      T.PreservesOrientation N.orientation ∧ IsPageFramed K π T ∧ N.basepoint ∉ T.closedTube ∧
        firstHomologyOrder X.carrier = firstHomologyOrder N.carrier ∧
        IsContactForm X.orientation α ∧
        IsSupportingOpenBook X.orientation α D.knot (π ∘ D.toBase) ∧
        Surface.IsOfType ↥({q | (π ∘ D.toBase) q = 1} \ range (D.knot 0)) g 0 1 ∧
        X.basepoint ∉ range (D.knot 0) := by
  obtain ⟨T₀, hT₀, hπ₀⟩ := hB.2.2
  obtain ⟨c, hc, hwc⟩ := exists_notMem_closedTube_scale T₀ hw
  have hT := Knot.Tube.scale_preservesOrientation hT₀ hc
  have hπ : IsPageFramed K π (T₀.scale c hc.ne') := isPageFramed_scale hπ₀ hc
  obtain ⟨X, ⟨D⟩⟩ := exists_dualTube (backTurn _) (preservesOrientation_backTurn hT)
    (by rwa [range_reverse])
  have hX : X.basepoint ∉ range (D.knot 0) := by
    rwa [← D.toBase_mem_core_iff, D.toBase_basepoint, range_reverse]
  obtain ⟨X₀, ⟨D₀⟩⟩ := exists_dualTube D.tube D.preservesOrientation hX
  have hB' := isOpenBook_backTurn D hπ hB
  obtain ⟨α, hα, hα'⟩ := _root_.ContactClass.exists_isContactForm_isAdapted hB' one_pos
  exact ⟨_, X, X₀, D, D₀, α, hT, hπ, hwc, firstHomologyOrder_backTurn D hπ hB, hα,
    ⟨one_pos, hB', α, ⟨inferInstance, inferInstance, fun _ => α, fun x =>
      (hα.1 x).comp contDiffOn_snd fun _ hp => hp.2, fun _ => hα, rfl, rfl⟩, hα'⟩,
    isOfType_backTurn D hg, hX⟩

end FurtherProofs.ContactClass

end
