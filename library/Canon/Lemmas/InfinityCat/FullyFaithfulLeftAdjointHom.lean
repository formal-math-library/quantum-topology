import Canon.Lemmas.InfinityCat.FullyFaithfulLeftAdjointValues

/-!
# Morphisms out of the image of a fully faithful left adjoint

If `G` has a fully faithful left adjoint `L`, every object is equivalent to the image under `G` of
one in the essential image of `L`, and `G` is bijective on morphisms of homotopy categories out of
these objects.

## Main results

* `InfinityCat.IsLeftAdjoint.exists_app_iso`: the essential surjectivity.
* `InfinityCat.IsLeftAdjoint.bijective_map_of_mem_essentialImage`: the bijections.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {L : C ⟶ D} {G : D ⟶ C}

/-- The functors on homotopy categories of an adjunction with fully faithful left adjoint, with
invertible unit. -/
theorem IsLeftAdjoint.exists_adjunction_isIso_unit (h : IsLeftAdjoint L G)
    (hff : IsFullyFaithful L) :
    ∃ A : Truncated.mapHomotopyCategory ((truncation 2).map L) ⊣
      Truncated.mapHomotopyCategory ((truncation 2).map G), IsIso A.unit := by
  let C₁ : SSet.QCat.{u} := ⟨C, inferInstance⟩
  let D₁ : SSet.QCat.{u} := ⟨D, inferInstance⟩
  let F₁ : C₁ ⟶ D₁ := ObjectProperty.homMk L
  let G₁ : D₁ ⟶ C₁ := ObjectProperty.homMk G
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := F₁) (G := G₁) h
  let A := adj.homotopyCategoryAdjunction
  have : (HoCat.functor F₁).Full := ⟨fun {X Y} f => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective Y
    exact (MappingClass.bijective_map_of_isHomotopyEquivalence L (isFullyFaithful_iff.1 hff x y)).2
      f⟩
  have : (HoCat.functor F₁).Faithful := ⟨fun {X Y} => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective Y
    exact (MappingClass.bijective_map_of_isHomotopyEquivalence L (isFullyFaithful_iff.1 hff x y)).1⟩
  exact ⟨A, A.unit_isIso_of_L_fully_faithful⟩

/-- Every object is equivalent to the image of one in the essential image of a fully faithful left
adjoint. -/
theorem IsLeftAdjoint.exists_app_iso (h : IsLeftAdjoint L G) (hff : IsFullyFaithful L)
    (c : C _⦋0⦌) :
    ∃ d ∈ (essentialImage L).obj (op ⦋0⦌),
      Nonempty (HomotopyCategory.mk (V := (truncation 2).obj C) (G.app _ d) ≅
        HomotopyCategory.mk c) := by
  obtain ⟨A, hA⟩ := h.exists_adjunction_isIso_unit hff
  exact ⟨L.app _ c, (vertex_mem_fullSubcomplex_iff _).2
      ⟨c, Edge.id _, isInvertibleEdge_id _⟩,
    ⟨((asIso A.unit).app (HomotopyCategory.mk c)).symm⟩⟩

/-- A right adjoint of a fully faithful functor is bijective on morphisms out of its essential
image. -/
theorem IsLeftAdjoint.bijective_map_of_mem_essentialImage (h : IsLeftAdjoint L G)
    (hff : IsFullyFaithful L) {d : D _⦋0⦌} (hd : d ∈ (essentialImage L).obj (op ⦋0⦌))
    (X : ((truncation 2).obj D).HomotopyCategory) :
    Function.Bijective fun φ : HomotopyCategory.mk (V := (truncation 2).obj D) d ⟶ X =>
      (Truncated.mapHomotopyCategory ((truncation 2).map G)).map φ := by
  obtain ⟨w, a, ha⟩ := (vertex_mem_fullSubcomplex_iff _).1 hd
  let i := @asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class a).1 ha)
  obtain ⟨A, hA⟩ := h.exists_adjunction_isIso_unit hff
  let Λ := Truncated.mapHomotopyCategory ((truncation 2).map L)
  let Γ := Truncated.mapHomotopyCategory ((truncation 2).map G)
  let i' : Λ.obj (HomotopyCategory.mk w) ≅ HomotopyCategory.mk d := i
  have hu : IsIso (A.unit.app (HomotopyCategory.mk w)) := inferInstance
  have hw : Function.Bijective fun φ : Λ.obj (HomotopyCategory.mk w) ⟶ X => Γ.map φ := by
    have e : (fun φ : Λ.obj (HomotopyCategory.mk w) ⟶ X => Γ.map φ) =
        (asIso (A.unit.app (HomotopyCategory.mk w))).symm.homFromEquiv.symm ∘
          A.homEquiv (HomotopyCategory.mk w) X := funext fun φ => by
      simp [Adjunction.homEquiv_unit, Γ]
    rw [e]
    exact (Equiv.bijective _).comp (Equiv.bijective _)
  have e : (fun φ : HomotopyCategory.mk (V := (truncation 2).obj D) d ⟶ X => Γ.map φ) =
      (Γ.mapIso i').homFromEquiv ∘ (fun φ => Γ.map φ) ∘ i'.homFromEquiv.symm := funext fun φ => by
    simp [← Functor.map_comp]
  show Function.Bijective fun φ : HomotopyCategory.mk (V := (truncation 2).obj D) d ⟶ X => Γ.map φ
  rw [e]
  exact (Equiv.bijective _).comp (hw.comp (Equiv.bijective _))

end InfinityCat

end
