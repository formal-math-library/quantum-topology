/-
Circles round disjoint discs of a closed surface.
-/
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.Surface.TypeCompact

/-!
# Circles round discs

Disjoint closed discs `D i '' closedBall 0 1` of a closed surface leave a surface of the same genus
with one hole for each disc, and this is a component of what their rims `D i '' sphere 0 1` leave.

## Main results

* `FurtherNotions.CutComplex.isOfType_compl_closedDiscs`: the type of the complement of the discs.
* `FurtherNotions.CutComplex.connectedComponentIn_compl_rims`: it is a component of the complement of
  the rims.
* `FurtherNotions.CutComplex.exists_disc_off_curves`: finitely many curves leave room for a disc.
-/

open Set Metric Topology Surface

namespace FurtherNotions.CutComplex

variable {S ι : Type*} [TopologicalSpace S] [Finite ι] {g : ℕ}
  {D : ι → EuclideanSpace ℝ (Fin 2) → S}

/-- What disjoint closed discs leave of a closed surface has one puncture for each disc. -/
theorem isOfType_compl_closedDiscs (hS : IsOfType S g 0 0) (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) :
    IsOfType ↥(⋃ i, D i '' closedBall 0 1)ᶜ g 0 (Nat.card ι) := by
  classical
  have := hS.t2Space
  have := Fintype.ofFinite ι
  obtain ⟨φ⟩ := nonempty_homeomorph_compl_closedDiscs D ∅ hD hdisj finite_empty (by simp)
  have hinj : Function.Injective fun i => D i 0 := fun i j hij => by
    by_contra hne
    have h0 : ∀ i, D i 0 ∈ D i '' closedBall 0 1 := fun i => mem_image_of_mem _ (by simp)
    exact disjoint_left.1 (hdisj hne) (h0 i) ((show D i 0 = D j 0 from hij) ▸ h0 j)
  have h := hS.compl_finset_of_closed (Finset.univ.image fun i => D i 0)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  exact h.of_homeomorph (((Homeomorph.refl S).subtype fun x => by simp).trans
    (φ.symm.trans (Homeomorph.setCongr (by simp))))

/-- What disjoint closed discs leave of a closed surface is a component of what their rims leave. -/
theorem connectedComponentIn_compl_rims (hS : IsOfType S g 0 0) (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) {x : S}
    (hx : x ∉ ⋃ i, D i '' closedBall 0 1) :
    connectedComponentIn (⋃ i, D i '' sphere 0 1)ᶜ x = (⋃ i, D i '' closedBall 0 1)ᶜ := by
  have := hS.t2Space
  have := (isOfType_compl_closedDiscs hS hD hdisj).connectedSpace
  have hsub : (⋃ i, D i '' closedBall 0 1)ᶜ ⊆ (⋃ i, D i '' sphere 0 1)ᶜ :=
    compl_subset_compl.2 (iUnion_mono fun i => image_mono sphere_subset_closedBall)
  refine (isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (isClosed_iUnion_of_finite fun i =>
      ((isCompact_closedBall 0 1).image (hD i).continuous).isClosed).isOpen_compl
    (isOpen_iUnion fun i => (hD i).isOpenMap (ball 0 1) isOpen_ball) ?_ ?_
    ⟨x, mem_connectedComponentIn (hsub hx), hx⟩).antisymm
    ((isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_connectedComponentIn hx hsub)
  · exact disjoint_compl_left.mono_right (iUnion_mono fun i => image_mono ball_subset_closedBall)
  · refine (connectedComponentIn_subset _ _).trans fun y hy => ?_
    by_cases h : y ∈ ⋃ i, D i '' closedBall 0 1
    · obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 h
      refine Or.inr (mem_iUnion.2 ⟨i, v, ?_, rfl⟩)
      rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hlt | heq
      · exact mem_ball_zero_iff.2 hlt
      · exact (hy (mem_iUnion.2 ⟨i, v, mem_sphere_zero_iff_norm.2 heq, rfl⟩)).elim
    · exact Or.inl h

/-- The rim of a disc is a simple closed curve. -/
theorem isSimpleClosedCurve_rim {e : EuclideanSpace ℝ (Fin 2) → S} (he : IsOpenEmbedding e) :
    IsSimpleClosedCurve (e '' sphere 0 1) := by
  let L := Complex.orthonormalBasisOneI.repr
  have h := (isSimpleClosedCurve_unit_circle.image L.toHomeomorph.isEmbedding).image he.isEmbedding
  rwa [show L.toHomeomorph '' sphere 0 1 = sphere 0 1 by simp] at h

/-- The rim of a disc bounds the outside too. -/
theorem image_sphere_subset_closure {e : EuclideanSpace ℝ (Fin 2) → S} (he : IsOpenEmbedding e) :
    e '' sphere 0 1 ⊆ closure (e '' closedBall 0 1)ᶜ := by
  refine Subset.trans ?_ ((image_closure_subset_closure_image he.continuous).trans
    (closure_mono (image_compl_subset he.injective)))
  refine image_mono fun v hv => ?_
  rw [closure_compl, interior_closedBall _ one_ne_zero]
  exact fun h => (mem_ball.1 h).ne (mem_sphere.1 hv)

/-- Finitely many simple closed curves of a closed surface leave room for a disc. -/
theorem exists_disc_off_curves (hS : IsOfType S g 0 0) {c : ι → Set S}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) :
    ∃ e : EuclideanSpace ℝ (Fin 2) → S, IsOpenEmbedding e ∧ ∀ i, Disjoint (c i) (range e) := by
  have := hS.t2Space
  have := hS.connectedSpace
  have hcl : ∀ i, IsClosed (c i) ∧ interior (c i) = ∅ := fun i => by
    obtain ⟨γ, hγ, hr⟩ := hc i
    refine hr ▸ ⟨(isCompact_range hγ.continuous).isClosed, eq_empty_of_forall_notMem fun p hp => ?_⟩
    exact (hS.isPlanarAt_of_closed p).not_subset_range (mem_interior_iff_mem_nhds.1 hp) hγ
      Subset.rfl
  have hint : ∀ s : Set ι, IsClosed (⋃ j ∈ s, c j) ∧ interior (⋃ j ∈ s, c j) = ∅ := by
    intro s
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => simp
    | @insert a s _ _ ih =>
      rw [biUnion_insert]
      refine ⟨(hcl a).1.union ih.1, ?_⟩
      rw [interior_union_isClosed_of_interior_empty (hcl a).1 ih.2, (hcl a).2]
  have h := hint univ
  rw [biUnion_univ] at h
  obtain ⟨x, hx⟩ : (⋃ j, c j)ᶜ.Nonempty := nonempty_compl.2 fun hu => by
    simp [hu] at h
  obtain ⟨e, he, -, hr⟩ :=
    (hS.isPlanarAt_of_closed x).exists_isOpenEmbedding_subset (h.1.isOpen_compl.mem_nhds hx)
  exact ⟨e, he, fun i => (disjoint_compl_right_iff_subset.2 (subset_iUnion c i)).mono_right hr⟩

end FurtherNotions.CutComplex
