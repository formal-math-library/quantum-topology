/-
The tetrahedra of a triangulated three-manifold are determined by its triangles.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Centre

/-!
# The tetrahedra between given triangles

The open tetrahedra of a triangulated three-manifold are the components of the complement of its
triangles.  Two triangulations with one complex that agree on the triangles therefore have the same
tetrahedra.

## Main results

* `FurtherNotions.DualGraph.simplex_ofHomeomorph`: another parametrisation of the complex that agrees
  with the first one on all triangles has the same tetrahedra.
-/

open Set AbstractSimplicialComplex FieldTheoryResults.Orbifold.Dual
open scoped Manifold

noncomputable section

namespace FurtherNotions.DualGraph

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M}

/-- The parametrisation of a tetrahedron is continuous. -/
theorem continuousOn_cellPoint (s : T.Simplex 3) : ContinuousOn (cellPoint T s) closedCell := by
  rw [continuousOn_iff_continuous_domRestrict, show closedCell.domRestrict (cellPoint T s) =
    fun z : closedCell => s.toSingular ⟨bary z, bary_mem_stdSimplex z.2⟩ from
      funext fun z => congrArg s.toSingular (dif_pos z.2)]
  exact s.toSingular.continuous.comp ((continuous_bary.comp continuous_subtype_val).subtype_mk _)

/-- Segments from the centre of the tetrahedron to its points are open inside. -/
theorem openSegment_subset_openCell {z z' : ℝ × ℝ × ℝ} (hz : z ∈ openCell) (hz' : z' ∈ closedCell) :
    openSegment ℝ z z' ⊆ openCell := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩ j
  rw [bary_combination _ _ hab]
  exact add_pos_of_pos_of_nonneg (mul_pos ha (hz j)) (mul_nonneg hb.le (hz' j))

variable [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [T2Space M] [CompactSpace M]

/-- The open tetrahedron is parametrised by the open one. -/
theorem image_openCell (s : T.Simplex 3) : cellPoint T s '' openCell = cellInterior s :=
  Subset.antisymm (image_subset_iff.2 fun _ hz => cellPoint_mem_cellInterior s hz) fun _ hx =>
    ⟨_, cellCoord_mem_openCell hx, cellPoint_cellCoord (cellInterior_subset s hx)⟩

/-- The open tetrahedron is connected. -/
theorem isPreconnected_cellInterior (s : T.Simplex 3) : IsPreconnected (cellInterior s) := by
  rw [← image_openCell]
  exact (convex_iff_openSegment_subset.2 fun z hz z' hz' =>
    openSegment_subset_openCell hz (openCell_subset hz')).isPreconnected.image _
      ((continuousOn_cellPoint s).mono openCell_subset)

/-- The points of a tetrahedron are limits of points inside it. -/
theorem simplex_subset_closure (s : T.Simplex 3) : T.simplex s.1 ⊆ closure (cellInterior s) := by
  intro x hx
  rw [← cellPoint_cellCoord hx, ← image_openCell]
  exact ((continuousOn_cellPoint s) _ (cellCoord_mem hx)).mono openCell_subset |>.mem_closure_image
    (closure_mono (openSegment_subset_openCell centre_mem_openCell (cellCoord_mem hx))
      (segment_subset_closure_openSegment (right_mem_segment ℝ _ _)))

/-- A homeomorphism that moves only points inside the tetrahedra keeps every tetrahedron. -/
theorem image_simplex_subset (g : M ≃ₜ M)
    (hg : ∀ x, (∀ s : T.Simplex 3, x ∉ cellInterior s) → g x = x) (s : T.Simplex 3) :
    g '' T.simplex s.1 ⊆ T.simplex s.1 := by
  -- the open tetrahedron goes into an open tetrahedron
  have hU : ∀ x ∈ cellInterior s, ∃ s' : T.Simplex 3, g x ∈ cellInterior s' := fun x hx => by
    by_contra! h
    exact h s (by rwa [g.injective (hg _ h)])
  have h₀ : cellPoint T s centre ∈ cellInterior s :=
    cellPoint_mem_cellInterior s centre_mem_openCell
  obtain ⟨s', hs'⟩ := hU _ h₀
  have h₁ : g '' cellInterior s ⊆ cellInterior s' := by
    refine ((isPreconnected_cellInterior s).image g
      g.continuous.continuousOn).subset_left_of_subset_union (isOpen_cellInterior s')
        (isOpen_biUnion (s := {s'' | s'' ≠ s'}) fun s'' _ => isOpen_cellInterior s'') ?_ ?_
        ⟨_, mem_image_of_mem g h₀, hs'⟩
    · exact disjoint_iUnion₂_right.2 fun s'' h => disjoint_left.2 fun x hx hx' =>
        h (eq_of_mem_cellInterior hx' (cellInterior_subset s' hx))
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s'', h⟩ := hU x hx
      by_cases e : s'' = s'
      · exact .inl (e ▸ h)
      · exact .inr (mem_iUnion₂.2 ⟨s'', e, h⟩)
  have h₂ : g '' T.simplex s.1 ⊆ T.simplex s'.1 :=
    (image_mono (simplex_subset_closure s)).trans
      ((image_closure_subset_closure_image g.continuous).trans
        (closure_minimal (h₁.trans (cellInterior_subset s')) (EulerVect.isClosed_simplex _)))
  -- it is the same one, as the vertices stay
  suffices h : s = s' from h ▸ h₂
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_)
    (le_of_eq (s'.2.2.trans s.2.2.symm)))
  obtain ⟨j, rfl⟩ : v ∈ range s.vertex := by
    show v ∈ range (s.1.orderEmbOfFin s.2.2)
    rw [Finset.range_orderEmbOfFin]
    exact hv
  have hz : bary (lastThree (Pi.single j 1)) = Pi.single j 1 := bary_lastThree (by simp)
  have hzc : lastThree (Pi.single j 1) ∈ closedCell := fun i =>
    (Pi.single_nonneg.2 zero_le_one i).trans_eq (congrFun hz i).symm
  have hc := fun i => (coordinates_cellPoint s hzc i).trans (congrFun hz i)
  have hp := hg (cellPoint T s (lastThree (Pi.single j 1))) fun s'' h => by
    obtain rfl := eq_of_mem_cellInterior h (cellPoint_mem s _)
    obtain ⟨i, hi⟩ := exists_ne j
    exact ((h i).trans_eq ((hc i).trans (Pi.single_eq_of_ne hi _))).false
  refine EulerVect.mem_simplex_iff_carrier_subset.1 (h₂ ⟨_, cellPoint_mem s _, hp⟩)
    (EulerVect.mem_carrier.2 ?_)
  exact ne_of_eq_of_ne ((hc j).trans (Pi.single_eq_same _ _)) one_ne_zero

/-- **The tetrahedra are determined by the triangles.** -/
theorem simplex_ofHomeomorph (φ : T.complex.stdRealization ≃ₜ M)
    (hφ : ∀ (F : T.Simplex 2) (y : T.complex.stdRealization),
      (y : Fin T.numVertices → ℝ) ∈ closedFace F.1 → φ y = T.toHomeomorph y) (s : T.Simplex 3) :
    (TriangulationB.ofHomeomorph T.complex φ).simplex s.1 = T.simplex s.1 := by
  have hfix : ∀ x, (∀ s : T.Simplex 3, x ∉ cellInterior s) →
      T.toHomeomorph.symm.trans φ x = x := fun x hx => by
    obtain ⟨s, hs⟩ := exists_mem_simplex T x
    obtain ⟨j, hj⟩ := not_forall.1 (hx s)
    refine (hφ (s.face j) _ (EulerVect.carrier_subset_iff.1 (Finset.subset_erase.2
      ⟨EulerVect.mem_simplex_iff_carrier_subset.1 hs, fun h =>
        hj (EulerVect.mem_carrier_iff_pos.1 h)⟩))).trans (T.toHomeomorph.apply_symm_apply x)
  have key : (TriangulationB.ofHomeomorph T.complex φ).simplex s.1 =
      T.toHomeomorph.symm.trans φ '' T.simplex s.1 := by
    simp only [TriangulationB.simplex, image_image, Homeomorph.trans_apply,
      Homeomorph.symm_apply_apply]
  refine key.trans (Subset.antisymm (image_simplex_subset _ hfix s) fun x hx => ?_)
  refine ⟨(T.toHomeomorph.symm.trans φ).symm x, image_simplex_subset _ (fun y hy =>
    (Homeomorph.symm_apply_eq _).2 (hfix y hy).symm) s (mem_image_of_mem _ hx),
    Homeomorph.apply_symm_apply _ x⟩

end FurtherNotions.DualGraph

end
