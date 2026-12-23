/-
Changing a marking of an e-surface component by component.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Glue

/-!
# Component by component

A marking of an e-surface is determined by its restrictions to the components.  So one gets from
one marking to another by replacing the first by the second in one component after the other.

## Main results

* `FurtherTheorems.MaximalMarkings.restrict_glue`, `FurtherTheorems.MaximalMarkings.glue_restrict`
* `FurtherTheorems.MaximalMarkings.ext_restrict`
* `FurtherTheorems.MaximalMarkings.rel_of_components`
-/

open scoped Manifold ContDiff
open Set TopologicalSpace FurtherTheory
open Surface hiding Marking

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {K K' : Opens S} (hK : IsClosed (K : Set S)) (hK' : IsClosed (K' : Set S)) (M M' : Marking X)

/-- The curves, the edges and the distinguished edges of a marking are not empty. -/
theorem nonempty_of_mem {A : Set S} (hA : A ∈ M.curves ∨ A ∈ M.edges ∨ A ∈ M.distinguished) :
    A.Nonempty := by
  rcases hA with h | h | h
  · obtain ⟨γ, -, rfl⟩ := M.isSimpleClosedCurve A h
    exact range_nonempty γ
  · exact (M.edge_meets A h).mono inter_subset_left
  · exact (M.edge_meets A (M.distinguished_subset h)).mono inter_subset_left

/-- In the part the glued marking is the marking of the part. -/
theorem restrict_glue (R : Marking (part X K hK)) : restrict hK (glue hK M R) = R := by
  refine Marking.ext ?_ ?_ ?_ ?_
  · exact inPart_join fun A hA => nonempty_of_mem M (.inl hA)
  · ext y
    constructor
    · rintro (⟨-, hy⟩ | ⟨z, hz, e⟩)
      · exact absurd y.2 hy
      · exact Subtype.val_injective e ▸ hz
    · exact fun hy => .inr (mem_image_of_mem _ hy)
  · exact inPart_join fun A hA => nonempty_of_mem M (.inr (.inl hA))
  · exact inPart_join fun A hA => nonempty_of_mem M (.inr (.inr hA))

/-- Outside the part the glued marking is the marking of the surface. -/
theorem restrict_glue_of_disjoint (R : Marking (part X K hK)) (h : Disjoint (K' : Set S) K) :
    restrict hK' (glue hK M R) = restrict hK' M := by
  have hd : ∀ A : Set K', Disjoint (Subtype.val '' A : Set S) K := fun A =>
    h.mono_left (by rintro _ ⟨y, -, rfl⟩; exact y.2)
  have hj : ∀ (F : Set (Set S)) (G : Set (Set K)), (∀ A ∈ F, A.Nonempty) → (∀ A ∈ G, A.Nonempty) →
      inPart K' (join K F G) = inPart K' F := by
    intro F G hF hG
    ext A
    refine ⟨?_, fun hA => .inl ⟨hA, hd A⟩⟩
    rintro (hA | ⟨B, hB, e⟩)
    · exact hA.1
    · obtain ⟨x, hx⟩ := hG B hB
      exact absurd x.2 (disjoint_left.1 (hd A) (e ▸ mem_image_of_mem Subtype.val hx))
  refine Marking.ext ?_ ?_ ?_ ?_
  · exact hj _ _ (fun A hA => nonempty_of_mem M (.inl hA)) fun A hA => nonempty_of_mem R (.inl hA)
  · ext y
    refine ⟨?_, fun hy => .inl ⟨hy, disjoint_left.1 h y.2⟩⟩
    rintro (hy | ⟨z, hz, e⟩)
    · exact hy.1
    · exact absurd (e ▸ z.2) (disjoint_left.1 h y.2)
  · exact hj _ _ (fun A hA => nonempty_of_mem M (.inr (.inl hA))) fun A hA =>
      nonempty_of_mem R (.inr (.inl hA))
  · exact hj _ _ (fun A hA => nonempty_of_mem M (.inr (.inr hA))) fun A hA =>
      nonempty_of_mem R (.inr (.inr hA))

/-- Families of nonempty connected sets with the same members in each part of a cover by open and
closed parts are equal. -/
theorem eq_of_inPart {F F' : Set (Set S)} (hF : ∀ A ∈ F ∪ F', A.Nonempty ∧ IsPreconnected A)
    (h : ∀ x : S, ∃ K : Opens S, IsClosed (K : Set S) ∧ x ∈ K ∧ inPart K F = inPart K F') :
    F = F' := by
  have key : ∀ A ∈ F ∪ F', A ∈ F ↔ A ∈ F' := by
    intro A hA
    obtain ⟨⟨x, hx⟩, hc⟩ := hF A hA
    obtain ⟨K, hK, hxK, e⟩ := h x
    have hAK : Subtype.val '' (Subtype.val ⁻¹' A : Set K) = A := by
      refine image_preimage_eq_of_subset ?_
      rw [Subtype.range_coe]
      exact subset_of_isPreconnected hK hc ⟨x, hx, hxK⟩
    have : Subtype.val '' (Subtype.val ⁻¹' A : Set K) ∈ F ↔ Subtype.val '' _ ∈ F' :=
      Set.ext_iff.1 e (Subtype.val ⁻¹' A)
    rwa [hAK] at this
  exact Subset.antisymm (fun A hA => (key A (.inl hA)).1 hA) fun A hA => (key A (.inr hA)).2 hA

variable {M M'}

/-- Markings with the same restrictions to the parts of a cover by open and closed parts are
equal. -/
theorem ext_restrict (h : ∀ x : S, ∃ (K : Opens S) (hK : IsClosed (K : Set S)), x ∈ K ∧
    restrict hK M = restrict hK M') : M = M' := by
  refine Marking.ext ?_ ?_ ?_ ?_
  · refine eq_of_inPart ?_ fun x => ?_
    · rintro A (hA | hA)
      · exact ⟨nonempty_of_mem M (.inl hA), isPreconnected_curve M hA⟩
      · exact ⟨nonempty_of_mem M' (.inl hA), isPreconnected_curve M' hA⟩
    · obtain ⟨K, hK, hx, e⟩ := h x
      exact ⟨K, hK, hx, congrArg FurtherTheory.Marking.curves e⟩
  · ext x
    obtain ⟨K, hK, hxK, e⟩ := h x
    exact Set.ext_iff.1 (congrArg FurtherTheory.Marking.points e) ⟨x, hxK⟩
  · refine eq_of_inPart ?_ fun x => ?_
    · rintro A (hA | hA)
      · exact ⟨nonempty_of_mem M (.inr (.inl hA)), isPreconnected_edge M hA⟩
      · exact ⟨nonempty_of_mem M' (.inr (.inl hA)), isPreconnected_edge M' hA⟩
    · obtain ⟨K, hK, hx, e⟩ := h x
      exact ⟨K, hK, hx, congrArg FurtherTheory.Marking.edges e⟩
  · refine eq_of_inPart ?_ fun x => ?_
    · rintro A (hA | hA)
      · exact ⟨nonempty_of_mem M (.inr (.inr hA)),
          isPreconnected_edge M (M.distinguished_subset hA)⟩
      · exact ⟨nonempty_of_mem M' (.inr (.inr hA)),
          isPreconnected_edge M' (M'.distinguished_subset hA)⟩
    · obtain ⟨K, hK, hx, e⟩ := h x
      exact ⟨K, hK, hx, congrArg FurtherTheory.Marking.distinguished e⟩

variable (M) in
/-- A marking is glued from its restriction and itself. -/
theorem glue_restrict : glue hK M (restrict hK M) = M := by
  refine ext_restrict fun x => ?_
  by_cases hx : x ∈ K
  · exact ⟨K, hK, hx, restrict_glue hK M _⟩
  · exact ⟨⟨(K : Set S)ᶜ, hK.isOpen_compl⟩, K.isOpen.isClosed_compl, hx,
      restrict_glue_of_disjoint hK _ M _ disjoint_compl_left⟩

/-- **Component by component.**  A reflexive and transitive relation holds between all markings
with a property, if it holds whenever one marking is replaced by another in one component, and if
the property is kept then. -/
theorem rel_of_components {P : Marking X → Prop} {r : Marking X → Marking X → Prop}
    (hrefl : ∀ M, r M M) (htrans : ∀ M N L, r M N → r N L → r M L)
    (h : ∀ (K : Opens S) (hK : IsClosed (K : Set S)), IsConnected (K : Set S) → ∀ N L, P N → P L →
      P (glue hK N (restrict hK L)) ∧ r N (glue hK N (restrict hK L)))
    (hM : P M) (hM' : P M') : r M M' := by
  have := X.compactSpace
  have := BordismPresentation.Markings.locallyConnectedSpace I S
  let C : S → Opens S := fun x => ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hC : ∀ x, IsClosed (C x : Set S) := fun x => isClosed_connectedComponent
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => (C x : Set S))
    fun x _ => (C x).isOpen.mem_nhds mem_connectedComponent
  have key : ∀ (t : Finset S) (N : Marking X), P N →
      (∀ y, y ∉ ⋃ x ∈ t, (C x : Set S) → restrict (hC y) N = restrict (hC y) M') → r N M' := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro N _ hN
      exact (ext_restrict fun y => ⟨C y, hC y, mem_connectedComponent, hN y (by simp)⟩ : N = M') ▸
        hrefl N
    | insert x t _ ih =>
      intro N hPN hN
      obtain ⟨hP, hr⟩ := h (C x) (hC x) isConnected_connectedComponent N M' hPN hM'
      refine htrans _ _ _ hr (ih _ hP fun y hy => ?_)
      by_cases hyx : y ∈ connectedComponent x
      · have e : C x = C y := Opens.ext (connectedComponent_eq hyx)
        have : ∀ (K : Opens S) (hK : IsClosed (K : Set S)), C x = K →
            restrict hK (glue (hC x) N (restrict (hC x) M')) = restrict hK M' := by
          rintro _ _ rfl
          exact restrict_glue _ _ _
        exact this _ _ e
      · refine (restrict_glue_of_disjoint _ _ _ _ (connectedComponent_disjoint fun e =>
          hyx (e ▸ mem_connectedComponent))).trans (hN y ?_)
        rw [Finset.set_biUnion_insert]
        exact fun h => h.elim hyx hy
  exact key t M hM fun y hy => absurd (ht (mem_univ y)) hy

end FurtherTheorems.MaximalMarkings
