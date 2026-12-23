/-
Equivalences onto full parts of ∞-categories.
-/
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.FurtherNotions.OverLink.NerveEquivalence

/-!
# Equivalences onto full parts

A monomorphism of Kan complexes whose target deforms into the source, while the source stays in
itself, has a retraction that is a homotopy inverse: the homotopy extension property corrects the
end of the deformation.  A simplicial functor with such retractions on the mapping objects is an
equivalence onto the full part of the coherent nerve on its values.  The full part of an ∞-category
on some vertices is equivalent to every larger one whose vertices are equivalent to these.

## Main results

* `RefinedNotions.exists_retraction_of_deformation`: the retraction.
* `RefinedNotions.isEquivalence_lift_mapOfEnriched`: the equivalence onto the full part.
* `RefinedNotions.isEquivalence_homOfLE_fullSubcomplex`: full parts with equivalent vertices.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SimplicialCategory MorphismProperty InfinityCat CoherentNerve CoherentNerve.Paths FurtherNotions

noncomputable section

namespace RefinedNotions

/-- Maps to a Kan complex that are joined by a homotopy are naturally equivalent. -/
theorem areNaturallyEquivalent_of_homotopy {A B : SSet.{v}} [KanComplex B] {f g : A ⟶ B}
    (H : A ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) : AreNaturallyEquivalent f g :=
  ⟨H, h₀, h₁, fun _ => isInvertibleEdge_of_kanComplex _⟩

/-- **A deformation gives a retraction.**  Let `i` be a monomorphism of Kan complexes, `g` a map
back, `K` a homotopy from the identity to `g ≫ i`, and `L` a homotopy from the identity to `i ≫ g`,
which `i` carries to `K`.  Then `i` has a retraction that is a homotopy inverse. -/
theorem exists_retraction_of_deformation {A B : SSet.{v}} [KanComplex A] [KanComplex B] (i : A ⟶ B)
    [Mono i] (g : B ⟶ A) (L : A ⊗ Δ[1] ⟶ A) (K : B ⊗ Δ[1] ⟶ B) (hL₀ : ι₀ ≫ L = 𝟙 A)
    (hL₁ : ι₁ ≫ L = i ≫ g) (hK₀ : ι₀ ≫ K = 𝟙 B) (hK₁ : ι₁ ≫ K = g ≫ i) :
    ∃ (ψ : B ⟶ A) (H : B ⊗ Δ[1] ⟶ B), i ≫ ψ = 𝟙 A ∧ ι₀ ≫ H = 𝟙 B ∧ ι₁ ≫ H = ψ ≫ i := by
  obtain ⟨M, hM, hM₁⟩ := HigherCat.exists_cylinder_of_mono i L 1 g hL₁.symm
  change ι₁ ≫ M = g at hM₁
  have h₁ : AreNaturallyEquivalent (𝟙 B) (g ≫ i) := areNaturallyEquivalent_of_homotopy K hK₀ hK₁
  have h₂ : AreNaturallyEquivalent ((ι₀ ≫ M) ≫ i) (g ≫ i) :=
    areNaturallyEquivalent_of_homotopy (M ≫ i) (Category.assoc _ _ _).symm
      (by rw [← Category.assoc, hM₁])
  obtain ⟨H, hH₀, hH₁, -⟩ := h₁.trans h₂.symm
  exact ⟨ι₀ ≫ M, H, by rw [← ι₀_comp_assoc, hM, hL₀], hH₀, hH₁⟩

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D)

/-- **A simplicial functor with retractions is an equivalence onto the full part** of the coherent
nerve on its values. -/
theorem isEquivalence_lift_mapOfEnriched [∀ X Y : C, KanComplex (sHom X Y)]
    [∀ X Y : D, KanComplex (sHom X Y)]
    (h : ∀ X Y : C, ∃ (ψ : sHom (G.obj X) (G.obj Y) ⟶ sHom X Y)
      (K : sHom (G.obj X) (G.obj Y) ⊗ Δ[1] ⟶ sHom (G.obj X) (G.obj Y)),
      G.map X Y ≫ ψ = 𝟙 _ ∧ ι₀ ≫ K = 𝟙 _ ∧ ι₁ ≫ K = ψ ≫ G.map X Y) :
    IsEquivalence (Subcomplex.lift (mapOfEnriched G) (range_mapOfEnriched_le G)) := by
  have h₀ := rlp_monomorphisms_mapOfEnriched (source G) (fun X => ⟨⟨X⟩, rfl⟩)
    rlp_monomorphisms_source
  have h₁ := rlp_monomorphisms_lift (target G) fun X Y =>
    rlp_monomorphisms_target X Y (h X.obj Y.obj)
  have : Quasicategory (SimplicialNerve (Paths G)) := quasicategory_of_trivialFibrations h₀
  have h₃ : IsEquivalence (mapOfEnriched (source G)) :=
    isEquivalence_of_trivialFibration _ fun n => h₀ _ (monomorphisms.infer_property _)
  have h₂ : ∀ (P : Set (SimplicialNerve D _⦋0⦌)) (_ : values (target G) = P)
      (hP : Subcomplex.range (mapOfEnriched (target G)) ≤
        InfinityCat.fullSubcomplex (SimplicialNerve D) P),
      IsEquivalence (Subcomplex.lift (mapOfEnriched (target G)) hP) := by
    rintro _ rfl hP
    exact isEquivalence_of_trivialFibration _ fun n => h₁ _ (monomorphisms.infer_property _)
  have hv : values (target G) = values G :=
    Set.Subset.antisymm (Set.range_subset_iff.2 fun X => ⟨X.obj, rfl⟩)
      (Set.range_subset_iff.2 fun X => ⟨⟨X⟩, rfl⟩)
  have h₄ : IsEquivalence (mapOfEnriched (constant G)) := by
    refine h₃.of_comp_right ?_
    rw [← mapOfEnriched_comp, constant_comp_source, mapOfEnriched_id]
    exact isEquivalence_of_isIso _
  have h₅ := h₄.comp (h₂ _ hv (hv ▸ range_mapOfEnriched_le (target G)))
  convert h₅ using 1
  rw [← cancel_mono (InfinityCat.fullSubcomplex (SimplicialNerve D) (values G)).ι, Category.assoc,
    Subcomplex.lift_ι, Subcomplex.lift_ι, ← mapOfEnriched_comp, constant_comp_target]

/-- **Full parts with equivalent vertices are equivalent**: the inclusion of the full part on `P` in
the full part on `Q` is an equivalence if every vertex in `Q` is equivalent to one in `P`. -/
theorem isEquivalence_homOfLE_fullSubcomplex {X : SSet.{u}} [Quasicategory X] {P Q : Set (X _⦋0⦌)}
    (h : InfinityCat.fullSubcomplex X P ≤ InfinityCat.fullSubcomplex X Q)
    (hP : ∀ x ∈ Q, ∃ y ∈ P, ∃ e : Edge y x, IsInvertibleEdge e) :
    IsEquivalence (Subcomplex.homOfLE h) := by
  choose y hy e he using fun x : (InfinityCat.fullSubcomplex X Q : SSet.{u}) _⦋0⦌ =>
    hP x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2)
  obtain ⟨w, hw, hwι⟩ := exists_areNaturallyEquivalent_of_vertices
    (InfinityCat.fullSubcomplex X Q).ι y e he
  let r : (InfinityCat.fullSubcomplex X Q : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex X P : SSet.{u}) :=
    Subcomplex.lift w (range_le_fullSubcomplex _ fun x => (hw x).symm ▸ hy x)
  have hr : r ≫ (InfinityCat.fullSubcomplex X P).ι = w := Subcomplex.lift_ι _ _
  refine ⟨inferInstance, inferInstance, r, areNaturallyEquivalent_of_comp_ι ?_,
    areNaturallyEquivalent_of_comp_ι ?_⟩
  · rw [Category.id_comp, Category.assoc, hr]
    exact (hwι.comp_left (Subcomplex.homOfLE h)).symm
  · rw [Category.id_comp, Category.assoc, Subcomplex.homOfLE_ι, hr]
    exact hwι

end RefinedNotions
