/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.DualReps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.BackwardsCycle
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Change
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Glue

/-!
# State sums of regions with triangles read backwards

The state sum of a region does not change if all triangles are read with their vertices in the
opposite order and the representatives are replaced by their duals.

## Main definitions

* `FurtherTheorems.GraphHQFT.backwards`: a triangle read backwards.

## Main results

* `FurtherTheorems.GraphHQFT.Region.IsRegular.backwards`: the region stays regular.
* `FurtherTheorems.GraphHQFT.Region.sum_backwards`: the state sum does not change.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface AlgebraicTopology
open FieldTheoryResults.Orbifold (freeFaces faceMapping)
open scoped Manifold ContDiff

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Triangle

variable {Y : Type} [TopologicalSpace Y] (f : C(stdSimplex ℝ (Fin 3), Y))

/-- A triangle read backwards. -/
def backwards : C(stdSimplex ℝ (Fin 3), Y) :=
  f.comp ⟨stdSimplex.map Fin.rev, stdSimplex.continuous_map _⟩

/-- A point of a triangle read backwards. -/
theorem backwards_apply (q : stdSimplex ℝ (Fin 3)) : backwards f q = f (stdSimplex.map Fin.rev q) :=
  rfl

/-- The middle of a side of a triangle read backwards. -/
theorem map_rev_sideMiddlePoint (m : Fin 3) :
    stdSimplex.map Fin.rev (sideMiddlePoint m) = sideMiddlePoint m.rev :=
  stdSimplex.ext (funext fun i => by
    rw [map_rev_apply]
    show (if i.rev = m then (0 : ℝ) else 2⁻¹) = if i = m.rev then 0 else 2⁻¹
    simp only [Fin.rev_eq_iff])

/-- A triangle read backwards has the same points. -/
theorem range_backwards : range (backwards f) = range f := by
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨q, rfl⟩
  · exact ⟨stdSimplex.map Fin.rev q, rfl⟩
  · exact ⟨stdSimplex.map Fin.rev q, congrArg f (map_rev_map_rev q)⟩

end Triangle

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} (P : Region X x)

/-- Triangles read backwards cover the same set. -/
theorem rim_backwards : (P.withTriangles fun i => backwards (P.face i)).rim = P.rim :=
  iUnion_congr fun i => range_backwards (P.face i)

variable {P}

/-- **The region with its triangles read backwards is regular.** -/
theorem IsRegular.backwards (hP : P.IsRegular) :
    (P.withTriangles fun i => backwards (P.face i)).IsRegular where
  nonempty_model := hP.nonempty_model.map fun D => ⟨D.cob, D.isEmpty_out, D.place,
    D.injective_place, D.range_place, D.image_boundary.trans P.rim_backwards.symm,
    D.isLocalCycleAt_iff⟩
  isClosedPattern := by
    obtain ⟨n, e, positive, mate, h⟩ := hP.isClosedPattern
    have hedge : ∀ z z', EdgeStep mate z z' → EdgeStep
        (fun a => ((mate (a.1, a.2.rev)).1, (mate (a.1, a.2.rev)).2.rev))
        (z.1, stdSimplex.map Fin.rev z.2) (z'.1, stdSimplex.map Fin.rev z'.2) := by
      rintro z _ ⟨k, q, hz, rfl⟩
      refine ⟨k.rev, stdSimplex.map Fin.rev q, (congrArg _ hz).trans (map_rev_succAbove k q), ?_⟩
      simp only [Fin.rev_rev]
      exact Prod.ext rfl (map_rev_succAbove _ q)
    have key : ∀ z z', Relation.EqvGen (EdgeStep mate) z z' → Relation.EqvGen (EdgeStep
        fun a => ((mate (a.1, a.2.rev)).1, (mate (a.1, a.2.rev)).2.rev))
        (z.1, stdSimplex.map Fin.rev z.2) (z'.1, stdSimplex.map Fin.rev z'.2) := by
      intro z z' h
      induction h with
      | rel z z' h => exact .rel _ _ (hedge z z' h)
      | refl z => exact .refl _
      | symm z z' _ ih => exact ih.symm
      | trans z z' z'' _ _ ih ih' => exact ih.trans _ _ _ ih'
    refine ⟨n, e, positive, fun a => ((mate (a.1, a.2.rev)).1, (mate (a.1, a.2.rev)).2.rev),
      ⟨fun a => ?_, fun a ha => ?_, fun a q => ?_, fun a => ?_, fun z z' hz => ?_, fun p => ?_⟩⟩
    · simp [h.mate_mate]
    · have h₁ : (mate (a.1, a.2.rev)).1 = a.1 := (Prod.ext_iff.1 ha).1
      have h₂ : (mate (a.1, a.2.rev)).2.rev = a.2 := (Prod.ext_iff.1 ha).2
      exact h.mate_ne (a.1, a.2.rev) (Prod.ext h₁ (Fin.rev_eq_iff.1 h₂))
    · refine Subtype.ext ?_
      have := congrArg Subtype.val (h.tri_edge (a.1, a.2.rev) (stdSimplex.map Fin.rev q))
      show P.face _ (stdSimplex.map Fin.rev _) = P.face _ (stdSimplex.map Fin.rev _)
      rw [map_rev_succAbove, map_rev_succAbove, Fin.rev_rev]
      exact this
    · have hd : ∀ j : Fin 3, decide (j.rev = 1) = decide (j = 1) := by decide
      have := h.direction (a.1, a.2.rev)
      simp only [hd] at this ⊢
      exact this
    · have hz' : P.face (e z.1) (stdSimplex.map Fin.rev z.2) =
          P.face (e z'.1) (stdSimplex.map Fin.rev z'.2) := congrArg Subtype.val hz
      have := key _ _ (h.glued (z.1, stdSimplex.map Fin.rev z.2) (z'.1, stdSimplex.map Fin.rev z'.2)
        (Subtype.ext hz'))
      simpa using this
    · obtain ⟨i, y, hy⟩ := h.surjective ⟨p.1, P.rim_backwards ▸ p.2⟩
      exact ⟨i, stdSimplex.map Fin.rev y, Subtype.ext ((congrArg (P.face (e i))
        (map_rev_map_rev y)).trans (congrArg Subtype.val hy))⟩
  inner_subset := by
    rw [rim_backwards]
    exact hP.inner_subset
  isOpen_inner := by
    rw [rim_backwards]
    exact hP.isOpen_inner
  graph_inter_subset := by
    rw [rim_backwards]
    exact hP.graph_inter_subset
  vertex_notMem i l := by
    show P.face i (stdSimplex.map Fin.rev (stdSimplex.vertex l)) ∉ P.graph
    rw [stdSimplex.map_vertex]
    exact hP.vertex_notMem i l.rev

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

/-- The chain of a system read backwards is a local cycle as well. -/
theorem System.isLocalCycleAt_backwards (hP : P.IsRegular) (S : P.System φ) {z : S.Space}
    (hz : S.place z ∉ P.rim) : Manifold.IsLocalCycleAt P.around.orientation.toOrientation
      (singularChainPush 3 S.place S.system.backwards.chain) (S.place z) := by
  have : LocallyConnectedSpace P.around.W :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) P.around.W
  set Ω : Set P.around.W := connectedComponentIn (P.carrier \ P.rim) (S.place z)
  have hΩ : IsOpen Ω := hP.isOpen_inner.connectedComponentIn
  have hzΩ : S.place z ∈ Ω := mem_connectedComponentIn ⟨S.place_mem z, hz⟩
  obtain ⟨t, y, hy, hyΩ⟩ := exists_inner_mem S.system S.place hΩ hzΩ
  refine Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin hΩ
    isPreconnected_connectedComponentIn
    (fun w hw => hP.inner_subset (connectedComponentIn_subset _ _ hw)) ?_ hyΩ hzΩ ?_
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ S.place (T := Ωᶜ)
      (fun w hw hwΩ => (connectedComponentIn_subset _ _ hwΩ).2 hw)
      (S.system.backwards.boundary_chain_mem (hP.isClosed_rim.preimage S.place.continuous))
  · have h := (homologousRel_chain_backwards S.system t hy).singularChainPush_compl
      S.isEmbedding.injective
    rw [image_singleton] at h
    exact (S.isLocalCycleAt _ (S.place_cell_notMem hy)).of_homologousRel h

/-- **A system read backwards**, in the region with the triangles read backwards. -/
def System.backwards (hP : P.IsRegular) (S : P.System φ) :
    (P.withTriangles fun i => backwards (P.face i)).System φ where
  Space := S.Space
  place := S.place
  isEmbedding := S.isEmbedding
  range_place := S.range_place
  system := { S.system.backwards with
    mem_boundary := by
      rw [rim_backwards]
      exact S.system.backwards.mem_boundary }
  isGlued := isGlued_backwards S.system S.isGlued
  isLocalCycleAt z hz := S.isLocalCycleAt_backwards hP (P.rim_backwards ▸ hz)
  mem_freeFaces f := by
    have h : f ∈ freeFaces S.system.backwards ↔ (fun q => f (stdSimplex.map Fin.rev q)) ∈
        freeFaces S.system := by
      have hface : ∀ a q, faceMapping S.system.backwards a q =
          faceMapping S.system (a.1, a.2.rev) (stdSimplex.map Fin.rev q) := fun a q =>
        congrArg (S.system.cell a.1) (map_rev_succAbove a.2 q)
      refine ⟨fun ⟨a, ha, e⟩ => ⟨(a.1, a.2.rev), ?_, funext fun q => ?_⟩,
        fun ⟨a, ha, e⟩ => ⟨(a.1, a.2.rev), ?_, funext fun q => ?_⟩⟩
      · simpa [TetraSystem.backwards] using ha
      · rw [← e, hface, map_rev_map_rev]
      · simpa [TetraSystem.backwards] using ha
      · rw [hface, Fin.rev_rev]
        exact (congrFun e _).trans (congrArg f (map_rev_map_rev q))
    refine h.trans ((S.mem_freeFaces _).trans
      (exists_congr fun i => ⟨fun hi q => ?_, fun hi q => ?_⟩))
    · have := hi (stdSimplex.map Fin.rev q)
      rwa [map_rev_map_rev] at this
    · exact (hi _).trans (congrArg (P.face i) (map_rev_map_rev q))
  degree := S.degree
  gauge := S.gauge
  gauge_vertex z i l h := S.gauge_vertex z i l.rev (h.trans (congrArg (P.face i)
    (stdSimplex.map_vertex _ _)))
  degree_free := S.degree_free

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} {R R' : Reps k γ}
  [Nonempty R.Label] [Nonempty R'.Label] {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k}

/-- **The state sum with triangles read backwards**: it does not change if the representatives are
replaced by their duals. -/
theorem sum_backwards (D : R.Dual R') (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (hΨ : P.IsWeight R Ψ) :
    (P.withTriangles fun i => backwards (P.face i)).sum φ R' (fun χ s => Ψ (D.label ∘ χ) s) =
      P.sum φ R Ψ := by
  obtain ⟨S⟩ := hP.exists_system φ
  have hi := S.isEmbedding.injective
  have hmem : ∀ i q, ∃ z, S.place z = P.face i q := fun i q =>
    S.range_place.ge (hP.isProper.face_mem i q)
  have hΨ' : (P.withTriangles fun i => GraphHQFT.backwards (P.face i)).IsWeight R'
      fun χ s => Ψ (D.label ∘ χ) s := fun χ χ' s s' hχ hs => by
    refine hΨ (fun i m => congrArg D.label ?_) fun i => ?_
    · have e : GraphHQFT.backwards (P.face i) (sideMiddlePoint m.rev) =
          P.face i (sideMiddlePoint m) := congrArg (P.face i)
        ((map_rev_sideMiddlePoint m.rev).trans (congrArg sideMiddlePoint m.rev_rev))
      exact (congrArg χ e).symm.trans ((hχ i m.rev).trans (congrArg χ' e))
    · have e : GraphHQFT.backwards (P.face i) stdSimplex.barycenter =
          P.face i stdSimplex.barycenter := congrArg (P.face i) map_rev_barycenter
      exact (congrArg s e).symm.trans ((hs i).trans (congrArg s' e))
  rw [sum_eq_value hP hγ hc S hΨ, sum_eq_value hP.backwards hγ (D.categoryDim_eq ▸ hc)
    (S.backwards hP) hΨ']
  have key := systemSumWith_backwards S.degree S.isGlued (ℓ := D.label)
    (st := fun a b e => Finset.range (R.rank a b e))
    (st' := fun a b e => Finset.range (R'.rank a b e)) D.labelsOfDegree_inv D.weight_label
    (fun a b c => congrArg Finset.range (D.rank_label a b c)) D.gp_eq D.gn_eq
    (PivotalCategoryB.categoryDim k (R.S 1))
    (Φ := fun χ s => Ψ (extend S.place χ fun _ => Classical.arbitrary R.Label)
      (extend S.place s fun _ => 0)) fun χ χ' s s' hχ hs => S.weight_congr hP.isProper hΨ hχ hs _ _
  refine Eq.trans ?_ key
  rw [D.categoryDim_eq]
  refine congrArg (systemSumWith S.degree S.system.backwards R'.gp R'.gn R'.labelsOfDegree
    (fun a b e => Finset.range (R'.rank a b e)) R'.weight
    (PivotalCategoryB.categoryDim k (R'.S 1))) (funext₂ fun χ s => hΨ (fun i m => ?_) fun i => rfl)
  obtain ⟨z, hz⟩ := hmem i (sideMiddlePoint m)
  rw [← hz, hi.extend_apply]
  exact congrArg D.label (hi.extend_apply χ _ z)

end Region

end FurtherTheorems.GraphHQFT

end
