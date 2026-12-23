import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FilteredExtensionExists
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.ClosedValue
import Canon.Lemmas.InfinityCat.BarRealization.BarConstruction
import Canon.Lemmas.InfinityCat.Generation.LegImages
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FreeCocompletion

/-!
# Universal functors generate

If the functors out of an infinity-category that keep small colimits are the functors of some kind
out of another one, by restriction along a functor, then the values of this functor generate the
infinity-category under small colimits.

## Main results

* `InfinityCat.Generation.mem_smallColimitClosure_range`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat.Generation

variable {C X E : SSet.{u}} [Quasicategory C] [Quasicategory E] {i : X ⟶ C}
  {c : Set (((ihom X).obj E) _⦋0⦌)}

omit [Quasicategory C] [Quasicategory E] in
/-- Functors of the given kind extend. -/
theorem exists_extension_of_isEquivalenceBetween
    (h : IsEquivalenceBetween ((pre i).app E) (cocontinuousMaps.{w} C E) c) {f : X ⟶ E}
    (hf : diagramVertex f ∈ c) :
    ∃ F : C ⟶ E, PreservesSmallColimits.{w} F ∧ NatEquiv (i ≫ F) f := by
  obtain ⟨G, hG, hGe⟩ := h
  obtain ⟨a, ha⟩ := IsEquivalence.exists_vertexIso_app hGe
    ⟨diagramVertex f, (vertex_mem_fullSubcomplex_iff _).2 hf⟩
  refine ⟨homOfVertex a.1, (vertex_mem_fullSubcomplex_iff _).1 a.2, ?_⟩
  rw [natEquiv_iff_vertexIso, ← pre_app_diagramVertex, SSet.diagramVertex_homOfVertex_eq]
  have e : (G.app _ a).1 = ((pre i).app E).app _ a.1 := congrArg (fun k => k.app (op ⦋0⦌) a) hG
  rw [← e]
  exact nonempty_hoIso_map (InfinityCat.fullSubcomplex _ c).ι ha

omit [Quasicategory C] in
/-- Functors that keep small colimits agree if their restrictions do. -/
theorem natEquiv_of_isEquivalenceBetween
    (h : IsEquivalenceBetween ((pre i).app E) (cocontinuousMaps.{w} C E) c) {F F' : C ⟶ E}
    (hF : PreservesSmallColimits.{w} F) (hF' : PreservesSmallColimits.{w} F')
    (hi : NatEquiv (i ≫ F) (i ≫ F')) : NatEquiv F F' := by
  obtain ⟨G, hG, hGe⟩ := h
  have hv (H : C ⟶ E) (hH : PreservesSmallColimits.{w} H) : diagramVertex H ∈
      (InfinityCat.fullSubcomplex ((ihom C).obj E) (cocontinuousMaps.{w} C E)).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 (show PreservesSmallColimits.{w} (homOfVertex _) by
      rwa [SSet.homOfVertex_diagramVertex_eq])
  have e (H : C ⟶ E) (hH : PreservesSmallColimits.{w} H) :
      (G.app (op ⦋0⦌) ⟨diagramVertex H, hv H hH⟩).1 = diagramVertex (i ≫ H) :=
    (congrArg (fun k => k.app (op ⦋0⦌) ⟨diagramVertex H, hv H hH⟩) hG).trans
      (SSet.pre_app_diagramVertex i H)
  have := quasicategory_fullSubcomplex (X := (ihom X).obj E) c
  refine (natEquiv_iff_vertexIso F F').2 (nonempty_hoIso_map
    (InfinityCat.fullSubcomplex ((ihom C).obj E) (cocontinuousMaps.{w} C E)).ι
    (IsEquivalence.vertexIso_of_map hGe (c := ⟨_, hv F hF⟩) (c' := ⟨_, hv F' hF'⟩)
      (vertexIso_fullSubcomplex
        ((congrArg₂ ((ihom X).obj E).VertexIso (e F hF) (e F' hF')).mpr hi))))

/-- **Universal functors generate.** -/
theorem mem_smallColimitClosure_range (hC : HasSmallColimits.{w} C)
    (c : ∀ E : SSet.{u}, Set (((ihom X).obj E) _⦋0⦌))
    (h : ∀ E : SSet.{u}, BarRealization.IsCocompleteCategory.{w} E →
      IsEquivalenceBetween ((pre i).app E) (cocontinuousMaps.{w} C E) (c E))
    (hc : ∀ (P : Set (C _⦋0⦌)) (j : X ⟶ (InfinityCat.fullSubcomplex C P : SSet.{u})),
      diagramVertex (j ≫ (InfinityCat.fullSubcomplex C P).ι) ∈ c C → diagramVertex j ∈ c _)
    (x : C _⦋0⦌) : x ∈ smallColimitClosure.{w} C (Set.range (i.app (op ⦋0⦌))) := by
  let P := smallColimitClosure.{w} C (Set.range (i.app (op ⦋0⦌)))
  have hP : IsClosedUnderSmallColimits.{w} C P := isClosedUnderSmallColimits_smallColimitClosure
  have := quasicategory_fullSubcomplex P
  let ι := (InfinityCat.fullSubcomplex C P).ι
  have hE : HasSmallColimits.{w} (InfinityCat.fullSubcomplex C P : SSet.{u}) := fun K hK p =>
    (hP.exists_isColimitCocone hC K hK p).imp fun _ h => h.1
  have hι : PreservesSmallColimits.{w} ι := hP.preservesSmallColimits_ι hC
  obtain ⟨j, hj⟩ := (isFullInclusion_infinityCat_fullSubcomplex P).exists_lift i fun v =>
    ⟨⟨i.app _ v, (vertex_mem_fullSubcomplex_iff _).2 (subset_smallColimitClosure ⟨v, rfl⟩)⟩, rfl⟩
  have hi : diagramVertex i ∈ c C := by
    obtain ⟨G, hG, -⟩ := h C ⟨‹_›, hC⟩
    have hid : diagramVertex (𝟙 C) ∈
        (InfinityCat.fullSubcomplex ((ihom C).obj C) (cocontinuousMaps.{w} C C)).obj (op ⦋0⦌) :=
      (vertex_mem_fullSubcomplex_iff _).2 (show PreservesSmallColimits.{w} (homOfVertex _) by
        rw [SSet.homOfVertex_diagramVertex_eq]
        exact PresentableObj.preservesSmallColimits_id C)
    have e : (G.app _ ⟨_, hid⟩).1 = ((pre i).app C).app _ (diagramVertex (𝟙 C)) :=
      congrArg (fun k => k.app (op ⦋0⦌) ⟨_, hid⟩) hG
    rw [pre_app_diagramVertex, Category.comp_id] at e
    exact e ▸ (vertex_mem_fullSubcomplex_iff _).1 (G.app _ ⟨_, hid⟩).2
  obtain ⟨F, hF, eF⟩ := exists_extension_of_isEquivalenceBetween (h _ ⟨‹_›, hE⟩)
    (hc P j (hj.symm ▸ hi))
  have e : NatEquiv (F ≫ ι) (𝟙 C) := natEquiv_of_isEquivalenceBetween (h _ ⟨‹_›, hC⟩)
    (PresentableObj.preservesSmallColimits_comp hF hι)
    (PresentableObj.preservesSmallColimits_id C) (by
      have h := natEquiv_comp_right eF ι
      rwa [hj, Category.assoc, ← Category.comp_id i, Category.assoc, Category.id_comp] at h)
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_of_natEquiv e
  exact isReplete_smallColimitClosure (MapEdge.component H h₀ h₁ x)
    (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))) rfl (hH x))
    ((vertex_mem_fullSubcomplex_iff _).1 (F.app _ x).2)

end InfinityCat.Generation

end
