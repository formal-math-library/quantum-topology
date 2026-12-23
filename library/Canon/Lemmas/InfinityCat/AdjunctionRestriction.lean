import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Adjunctions restrict to equivalences where the unit and the counit are invertible

If two maps between quasicategories carry two sets of objects into each other and are related
by transformations `𝟭 ⟶ F ≫ G` and `G ≫ F ⟶ 𝟭` that are invertible at those objects, then `F`
restricts to an equivalence of the full subcategories they span. Invertibility is tested in
the homotopy categories, so this carries an equivalence between bounded below objects, proved
for homotopy categories, to quasicategories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {F : X ⟶ Y} {G : Y ⟶ X}
  {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)}

/-- `F` restricts to an equivalence between the full subcategories on `P` and `Q` if `F` and
`G` carry them into each other and the unit and counit are invertible at their objects. -/
theorem exists_isEquivalence_restrict_fullSubcomplex (η : X ⊗ Δ[1] ⟶ X) (ε : Y ⊗ Δ[1] ⟶ Y)
    (η₀ : ι₀ ≫ η = 𝟙 X) (η₁ : ι₁ ≫ η = F ≫ G) (ε₀ : ι₀ ≫ ε = G ≫ F) (ε₁ : ι₁ ≫ ε = 𝟙 Y)
    (hF : ∀ x ∈ P, F.app _ x ∈ Q) (hG : ∀ y ∈ Q, G.app _ y ∈ P)
    (hη : ∀ x ∈ P, IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η))))
    (hε : ∀ y ∈ Q, IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ ε)))) :
    ∃ F' : (fullSubcomplex X P : SSet.{u}) ⟶ (fullSubcomplex Y Q : SSet.{u}),
      F' ≫ (fullSubcomplex Y Q).ι = (fullSubcomplex X P).ι ≫ F ∧ IsEquivalence F' := by
  let iP := (fullSubcomplex X P).ι
  let iQ := (fullSubcomplex Y Q).ι
  let F' := Subcomplex.lift (iP ≫ F) (range_le_fullSubcomplex _ fun x =>
    hF _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  let G' := Subcomplex.lift (iQ ≫ G) (range_le_fullSubcomplex _ fun y =>
    hG _ ((vertex_mem_fullSubcomplex_iff _).1 y.2))
  have hF' : F' ≫ iQ = iP ≫ F := Subcomplex.lift_ι _ _
  have hG' : G' ≫ iP = iQ ≫ G := Subcomplex.lift_ι _ _
  refine ⟨F', hF', inferInstance, inferInstance, G',
    areNaturallyEquivalent_of_comp_ι ⟨iP ▷ Δ[1] ≫ η, ?_, ?_, fun x => ?_⟩,
    areNaturallyEquivalent_of_comp_ι ⟨iQ ▷ Δ[1] ≫ ε, ?_, ?_, fun y => ?_⟩⟩
  · change ι₀ ≫ iP ▷ Δ[1] ≫ η = 𝟙 _ ≫ iP
    rw [ι₀_comp_assoc, η₀, Category.comp_id, Category.id_comp]
  · change ι₁ ≫ iP ▷ Δ[1] ≫ η = (F' ≫ G') ≫ iP
    rw [ι₁_comp_assoc, η₁, Category.assoc, hG', ← Category.assoc F', hF', Category.assoc]
  · exact hη x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2)
  · change ι₀ ≫ iQ ▷ Δ[1] ≫ ε = (G' ≫ F') ≫ iQ
    rw [ι₀_comp_assoc, ε₀, Category.assoc, hF', ← Category.assoc G', hG', Category.assoc]
  · change ι₁ ≫ iQ ▷ Δ[1] ≫ ε = 𝟙 _ ≫ iQ
    rw [ι₁_comp_assoc, ε₁, Category.comp_id, Category.id_comp]
  · exact hε y.1 ((vertex_mem_fullSubcomplex_iff _).1 y.2)

/-- An adjunction of quasicategories restricts to an equivalence between full subcategories
carried into each other on which the unit and the counit are invertible. -/
theorem Adjunction.exists_isEquivalence_restrict {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G) (P : Set (C.obj _⦋0⦌)) (Q : Set (D.obj _⦋0⦌))
    (hF : ∀ x ∈ P, F.hom.app _ x ∈ Q) (hG : ∀ y ∈ Q, G.hom.app _ y ∈ P)
    (hη : ∀ x ∈ P, IsInvertibleEdge
      (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ adj.unit))))
    (hε : ∀ y ∈ Q, IsInvertibleEdge
      (Edge.mk' (yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ adj.counit)))) :
    ∃ F' : (fullSubcomplex C.obj P : SSet.{u}) ⟶ (fullSubcomplex D.obj Q : SSet.{u}),
      F' ≫ (fullSubcomplex D.obj Q).ι = (fullSubcomplex C.obj P).ι ≫ F.hom ∧
        IsEquivalence F' :=
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  exists_isEquivalence_restrict_fullSubcomplex adj.unit adj.counit adj.ι₀_unit adj.ι₁_unit
    adj.ι₀_counit adj.ι₁_counit hF hG hη hε

end InfinityCat
