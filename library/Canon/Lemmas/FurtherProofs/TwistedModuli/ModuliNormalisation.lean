/-
The normalisation of a variety whose points are the classes of flat connections.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.FiniteOverProjectiveSpace
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.FurtherProofs.TwistedModuli.NormalisationStructure

/-!
# The normalisation of a variety of flat connections

Let the space of complex points of an integral proper complex scheme `Z` be the moduli space of flat
connections, with a given complex structure over the irreducible classes. Then the normalisation of
`Z` has these properties too. For the singularities of the moduli space are cones, so that its small
open sets contain open sets whose irreducible classes are connected.

## Main results

* `TwistedModuli.isProjectiveOverComplex_of_isFinite`: schemes finite over projective ones.
* `TwistedModuli.exists_normalisation_moduli`
-/

open CategoryTheory AlgebraicGeometry Set Filter Topology StatementNotions SchemePoints FlatConnection
open QuantumRep.SUn FurtherTheory.Faithful
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace TwistedModuli

/-- Near a point with a conical chart the regular points are connected. -/
theorem exists_isPreconnected_of_hasConeChart {R M : Type*} [TopologicalSpace M] {q : R → M}
    {S : (ℝ → R) → Prop} {I : Set M} (hI : IsOpen I) [LocallyConnectedSpace I] {m : M}
    (h : Tip.HasConeChart q S I m) {N : Set M} (hN : N ∈ 𝓝 m) :
    ∃ V ⊆ N, IsOpen V ∧ m ∈ V ∧ IsPreconnected ((↑) ⁻¹' V : Set I) := by
  obtain ⟨W, _, _, _, K, r, G, h⟩ := h
  obtain ⟨r, h, hr⟩ := h.exists_mono (interior_mem_nhds.2 hN)
  -- the classes of the points of the cone
  let T : Set I := (↑) ⁻¹' ((fun y => q (G y)) '' (K ∩ Metric.ball 0 r))
  have hT : IsPreconnected T := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2]
    · exact (h.smoothCone.isPreconnected_inter_ball h.pos).image _
        (h.continuousOn.mono (inter_subset_inter_left _ subset_closure))
    · rintro _ ⟨y, hy, rfl⟩
      exact (h.mem_iff y ⟨subset_closure hy.1, hy.2⟩).2 hy.1
  have hTN : T ⊆ (↑) ⁻¹' interior N := by
    rintro x ⟨y, hy, hyx : q (G y) = x⟩
    exact mem_preimage.2 (hyx ▸ hr y ⟨subset_closure hy.1, hy.2⟩)
  obtain ⟨V, hV, hVI⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (h.nhdsWithin_le (image_mem_map (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : W) h.pos)))))
  -- a connected neighbourhood of these classes
  have := h.neBot
  obtain ⟨y, hy⟩ : (K ∩ Metric.ball (0 : W) r).Nonempty := Filter.nonempty_of_mem
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ h.pos)))
  let t : I := ⟨q (G y), (h.mem_iff y ⟨subset_closure hy.1, hy.2⟩).2 hy.1⟩
  let O : Set I := connectedComponentIn ((↑) ⁻¹' interior N) t
  have hTO : T ⊆ O := hT.subset_connectedComponentIn ⟨y, hy, rfl⟩ hTN
  have hO : IsOpen ((↑) '' O : Set M) := hI.isOpenMap_subtype_val _
    (isOpen_interior.preimage continuous_subtype_val).connectedComponentIn
  refine ⟨interior V ∩ interior N ∪ (↑) '' O, ?_, (isOpen_interior.inter isOpen_interior).union hO,
    .inl ⟨mem_interior_iff_mem_nhds.2 hV, mem_interior_iff_mem_nhds.2 hN⟩, ?_⟩
  · refine union_subset (inter_subset_right.trans interior_subset) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact interior_subset (connectedComponentIn_subset ((↑) ⁻¹' interior N) t hx)
  · convert isPreconnected_connectedComponentIn using 1
    rw [preimage_union, preimage_image_eq _ Subtype.val_injective]
    exact union_eq_right.2 fun x hx => hTO (hVI ⟨interior_subset hx.1, x.2⟩)

/-- A scheme that is finite over a projective one is projective. -/
theorem isProjectiveOverComplex_of_isFinite {X Z : Over (Spec (CommRingCat.of ℂ))} (ν : X ⟶ Z)
    [IsFinite ν.left] (hZ : IsProjectiveOverComplex Z.hom) : IsProjectiveOverComplex X.hom := by
  obtain ⟨m, i, hi, hiZ⟩ : ∃ (m : ℕ) (i : Z.left ⟶ projectiveSpaceRing m ℂ),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceToBase m ℂ = Z.hom := hZ
  have h : (ν.left ≫ i) ≫ projectiveSpaceToBase m ℂ = X.hom :=
    (Category.assoc _ _ _).trans ((congrArg (ν.left ≫ ·) hiZ).trans (Over.w ν))
  have : IsProper X.hom := h ▸ inferInstance
  exact exists_isClosedImmersion_of_isFinite X.hom (ν.left ≫ i) h

variable {g n : ℕ} {d : ZMod n}

/-- **The normalisation of a variety whose points are the classes of flat connections** has the same
points, with the same complex structure over the irreducible classes. -/
theorem exists_normalisation_moduli (Q : QuantumModuli g n d)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    {Z : Over (Spec (CommRingCat.of ℂ))} [IsProper Z.hom] [IsIntegral Z.left]
    (Ψ : SpecialUnitaryModuli g n d ≃ₜ analyticPoints Z)
    (hΨ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Ψ m.1) (Q.J h hh)) :
    ∃ (X : Over (Spec (CommRingCat.of ℂ))) (ν : X ⟶ Z)
      (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d), IsFinite ν.left ∧
        Function.Surjective ν.left ∧ IsIntegral X.left ∧
          (∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x)) ∧
            (∀ x, Ψ (Φ x) = FurtherTheory.AnalyticPoints.map ν x) ∧
              letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
                (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh) := by
  let _ := Q.charted
  have := Q.isManifold
  have hS := LaszloCone.hasConeCharts (d := d) Q.two_le_genus Q.rank_pos
  have : LocallyConnectedSpace (irreducibleModuli g n d) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) _
  exact exists_normalisation_homeomorph Ψ hS.dense.denseRange_val
    (fun m N hN => exists_isPreconnected_of_hasConeChart isOpen_irreducibleModuli (hS m) hN) hΨ

end TwistedModuli
