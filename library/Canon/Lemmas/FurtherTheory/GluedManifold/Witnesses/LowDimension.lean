import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Examples
import Canon.Lemmas.Topology.LineOrCircle

/-!
# Spaces of dimension zero and one glued from disks

In the dimensions zero and one the spaces glued from disks by collar-gluings are the manifolds with
a finite good cover: the finite sets of points, and the finite disjoint unions of lines and circles.

## Main results

* `FurtherTheory.GluedManifold.IsGluedClass.iff_isFinitaryManifold_zero`
* `FurtherTheory.GluedManifold.IsGluedClass.iff_isFinitaryManifold_one`
-/

universe u

open FactorizationHomology Set Topology

namespace FurtherTheory.GluedManifold

variable {P : ∀ (M : Type u) [TopologicalSpace M], Prop} {M : Type u} [TopologicalSpace M]

/-- The connected components of a topological manifold of dimension one are open, and each of them
is a line or a circle. -/
theorem isOpen_component_and_line_or_circle (hM : IsCollarGluing.IsManifold 1 M)
    (c : ConnectedComponents M) : IsOpen ((↑) ⁻¹' {c} : Set M) ∧
      (Nonempty (((↑) ⁻¹' {c} : Set M) ≃ₜ ℝ) ∨ Nonempty (((↑) ⁻¹' {c} : Set M) ≃ₜ Circle)) := by
  obtain ⟨_, _, ⟨_⟩⟩ := id hM
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) M
  obtain ⟨r, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton]
  have : ConnectedSpace (connectedComponent r) :=
    Subtype.connectedSpace isConnected_connectedComponent
  refine ⟨isOpen_connectedComponent, OpenArc.nonempty_homeomorph_real_or_circle fun x => ?_⟩
  obtain ⟨χ, hχ, h0⟩ := exists_isOpenEmbedding_euclidean hM (x : M)
  obtain ⟨e⟩ := nonempty_homeomorph_euclidean_one (Homeomorph.refl ℝ)
  have hsub t : χ (e t) ∈ connectedComponent r := by
    rw [connectedComponent_eq x.2]
    exact (isPreconnected_range hχ.continuous).subset_connectedComponent ⟨0, h0⟩ ⟨_, rfl⟩
  exact ⟨fun t => ⟨χ (e t), hsub t⟩, .of_comp _ isOpen_connectedComponent.isOpenEmbedding_subtypeVal
    (hχ.comp e.isOpenEmbedding), e.symm 0, Subtype.ext (by simp [h0])⟩

namespace IsGluedClass

/-- **In dimension zero** the spaces glued from disks are those with a finite good cover, the
finite discrete ones. -/
theorem iff_isFinitaryManifold_zero (hP : IsGluedClass 0 P) : P M ↔ IsFinitaryManifold 0 M := by
  refine ⟨fun h => hP.least (fun M _ => IsFinitaryManifold 0 M)
    (fun _ _ k e => (isFinitaryManifold_fin_prod_euclidean k 0).of_homeomorph e.symm)
    (fun M _ f hf h₁ h₂ _ => ?_) M h, fun h => ?_⟩
  · have := (isFinitaryManifold_zero_iff.1 h₁).1
    have := (isFinitaryManifold_zero_iff.1 h₂).1
    refine isFinitaryManifold_zero_iff.2 ⟨?_, (IsCollarGluing.isManifold_zero_iff.1 hf.1).1⟩
    exact finite_univ_iff.1 (hf.preimage_Ico_union_preimage_Ioc ▸
      (toFinite (f ⁻¹' Ico (-1 : ℝ) 1)).union (toFinite (f ⁻¹' Ioc (-1 : ℝ) 1)))
  · obtain ⟨_, _⟩ := isFinitaryManifold_zero_iff.1 h
    exact hP.of_finite

/-- **In dimension one** the spaces glued from disks are those with a finite good cover, the finite
disjoint unions of lines and circles. -/
theorem iff_isFinitaryManifold_one (hP : IsGluedClass 1 P) : P M ↔ IsFinitaryManifold 1 M := by
  have hd (M : Type u) [TopologicalSpace M] :
      Pairwise (Function.onFun Disjoint fun c : ConnectedComponents M => ((↑) ⁻¹' {c} : Set M)) :=
    fun _ _ h => (disjoint_singleton.2 h).preimage _
  have hc (M : Type u) [TopologicalSpace M] :
      ⋃ c : ConnectedComponents M, ((↑) ⁻¹' {c} : Set M) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, rfl⟩
  refine ⟨fun h => hP.least (fun M _ => IsFinitaryManifold 1 M)
    (fun _ _ k e => (isFinitaryManifold_fin_prod_euclidean k 1).of_homeomorph e.symm)
    (fun M _ f hf h₁ h₂ _ => ?_) M h, fun h => ?_⟩
  · have := h₁.finite_connectedComponents
    have := h₂.finite_connectedComponents
    have : Finite (ConnectedComponents M) := by
      refine Finite.of_surjective (Sum.elim
        (continuous_subtype_val (p := (· ∈ f ⁻¹' Ico (-1 : ℝ) 1))).connectedComponentsMap
        (continuous_subtype_val (p := (· ∈ f ⁻¹' Ioc (-1 : ℝ) 1))).connectedComponentsMap)
        fun c => ?_
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rcases hf.preimage_Ico_union_preimage_Ioc.ge (mem_univ x) with h | h
      · exact ⟨.inl (ConnectedComponents.mk ⟨x, h⟩), rfl⟩
      · exact ⟨.inr (ConnectedComponents.mk ⟨x, h⟩), rfl⟩
    have hM := isOpen_component_and_line_or_circle hf.1
    have := hf.1.1
    refine isFinitaryManifold_of_disjoint_cover _ (fun c => (hM c).1) (hd M) (hc M) fun c => ?_
    rcases (hM c).2 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact (isFinitaryManifold_euclidean 1).of_homeomorph
        (nonempty_homeomorph_euclidean_one e).some.symm
    · exact isFinitaryManifold_addCircle.of_homeomorph
        ((AddCircle.homeomorphCircle one_ne_zero).trans e.symm)
  · have := h.finite_connectedComponents
    have hM := isOpen_component_and_line_or_circle h.isManifold
    refine hP.of_disjoint_cover _ (fun c => (hM c).1) (hd M) (hc M) fun c => ?_
    rcases (hM c).2 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact hP.disks _ 1 ((nonempty_homeomorph_euclidean_one e).some.trans
        (Homeomorph.uniqueProd _ _).symm)
    · exact hP.of_homeomorph_torus (e.trans (Homeomorph.funUnique (Fin 1) Circle).symm)

end IsGluedClass

end FurtherTheory.GluedManifold
