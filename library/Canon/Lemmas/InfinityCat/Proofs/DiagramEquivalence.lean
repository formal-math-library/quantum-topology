import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization.CoreEquivalence
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.Supplements.CobordismAction.ComponentEquivalence

/-!
# Equivalences detected on diagrams

Let `f : A ⟶ B` be a map of quasicategories and `P` a set of objects of `B`.  If every diagram of
objects of `P` comes from a diagram in `A`, which is unique up to natural equivalence, then `f` is
an equivalence onto the full subcategory on `P`, and on cores it is an equivalence onto the path
components of the objects of `P`.

## Main results

* `InfinityCat.exists_isEquivalence_of_diagrams`
* `InfinityCat.isComponentEquivalence_coreMap_of_diagrams`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {A B : SSet.{u}} {P : Set (B _⦋0⦌)}

/-- The core of a full subcategory that is closed under equivalence is a union of path components
of the core. -/
theorem isPathComponentInclusion_coreMap_ι
    (hP : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → (a ∈ P ↔ b ∈ P)) :
    CobordismLurie.IsPathComponentInclusion (coreMap (fullSubcomplex B P).ι) := by
  refine ⟨fun _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x => x.1) h)), fun s v hv => ?_⟩
  obtain ⟨x, hx⟩ := hv
  have hs : s.1 ∈ (fullSubcomplex B P).obj _ :=
    FoundationalLemmas.PrL.mem_fullSubcomplex_of_mem_core hP s.2
      (congrArg Subtype.val hx ▸ (vertex_mem_fullSubcomplex_iff _).1 x.1.2)
  exact ⟨⟨⟨s.1, hs⟩, fun e => isInvertibleEdge_fullSubcomplex _ (s.2 e)⟩, rfl⟩

variable [Quasicategory A] [Quasicategory B] {f : A ⟶ B} (hf : ∀ x, f.app _ x ∈ P)
  (hE : ∀ (K : SSet.{u}) (m : K ⟶ B), (∀ x, m.app _ x ∈ P) →
    ∃ a : K ⟶ A, AreNaturallyEquivalent (a ≫ f) m)
  (hU : ∀ (K : SSet.{u}) (a b : K ⟶ A), AreNaturallyEquivalent (a ≫ f) (b ≫ f) →
    AreNaturallyEquivalent a b)

include hf hE hU

/-- A map is an equivalence onto the full subcategory on `P` if every diagram of objects of `P`
comes from a diagram, unique up to natural equivalence. -/
theorem exists_isEquivalence_of_diagrams :
    ∃ f' : A ⟶ (fullSubcomplex B P : SSet.{u}),
      f' ≫ (fullSubcomplex B P).ι = f ∧ IsEquivalence f' := by
  let f' : A ⟶ (fullSubcomplex B P : SSet.{u}) :=
    Subcomplex.lift f (range_le_fullSubcomplex f hf)
  obtain ⟨g, hg⟩ := hE _ (fullSubcomplex B P).ι fun x => (vertex_mem_fullSubcomplex_iff _).1 x.2
  refine ⟨f', Subcomplex.lift_ι _ _, inferInstance, quasicategory_fullSubcomplex _, g,
    hU _ _ _ ?_, areNaturallyEquivalent_of_comp_ι ?_⟩
  · rw [Category.assoc]
    exact (hg.comp_left f').symm
  · rwa [Category.assoc, Subcomplex.lift_ι, Category.id_comp]

/-- On cores such a map is an equivalence onto the path components of the objects of `P`. -/
theorem isComponentEquivalence_coreMap_of_diagrams
    (hP : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → (a ∈ P ↔ b ∈ P)) :
    Supplements.IsComponentEquivalence (coreMap f) ∧
      ∀ v, π₀.mk v ∈ Set.range (mapπ₀ (coreMap f)) ↔ v.1 ∈ P := by
  obtain ⟨f', rfl, h⟩ := exists_isEquivalence_of_diagrams hf hE hU
  have hw : HigherCat.IsWeakEquivalence (coreMap f') :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_coreMap_of_isEquivalence h)
  refine ⟨⟨_, coreMap f', coreMap (fullSubcomplex B P).ι, (coreMap_comp _ _).symm, hw,
    isPathComponentInclusion_coreMap_ι hP⟩, fun v => ⟨?_, fun hv => ?_⟩⟩
  · rintro ⟨x, hx⟩
    induction x with | mk a
    exact cast (congrArg (π₀.lift (X := core B) (fun a => a.1 ∈ P) fun _ _ e => propext
      (hP (e.map (core B).ι) (isInvertibleEdge_of_edge_eq (Functor.map_id_apply _ _ _)
        (e.edge.2 (𝟙 _))))) hx) (hf a.1)
  · obtain ⟨x, hx⟩ := hw.bijective_mapπ₀.2 (.mk ⟨⟨v.1, (vertex_mem_fullSubcomplex_iff _).2 hv⟩,
      fun e => isInvertibleEdge_fullSubcomplex _ (v.2 e)⟩)
    exact ⟨x, by rw [coreMap_comp, mapπ₀_comp_apply, hx]; rfl⟩

end InfinityCat
