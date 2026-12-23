import Canon.Lemmas.InfinityCat.AdjunctionRestriction
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SpacesComponentsAdjunction
import Canon.Lemmas.InfinityCat.SpacesInvertible

/-!
# Invertibility of the homotopies between spaces and their components

The homotopy to components is invertible at homotopy discrete spaces, also on functors; and
transformations invertible at the objects of full subcategories restrict both functors to
equivalences.

## Main results

* `InfinityCat.isInvertibleEdge_componentsTransformation`
* `InfinityCat.isInvertibleEdge_postcompTransformation`
* `InfinityCat.exists_isEquivalence_restrict_fullSubcomplex_right`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet CoherentNerve

noncomputable section

namespace InfinityCat

/-- An edge with an inverse in the sense of Mathlib is invertible. -/
theorem isInvertibleEdge_mk'_of_isInvertibleEdge {X : SSet.{u}} {e : X _⦋1⦌}
    (h : X.IsInvertibleEdge e) : IsInvertibleEdge (Edge.mk' e) := by
  obtain ⟨I⟩ := h
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- The component of an induced transformation at a vertex of a functor quasicategory is the
transformation restricted along the functor of that vertex. -/
theorem lift_const_comp_postcompTransformation {K X Y S : SSet.{u}} (h : X ⊗ S ⟶ Y)
    (v : ((ihom K).obj X) _⦋0⦌) :
    lift (SSet.const v) (𝟙 S) ≫ postcompTransformation K h =
      curry (SSet.homOfVertex v ▷ S ≫ h) := by
  have e : SSet.homOfVertex v = lift (𝟙 K) (SSet.const v) ≫ (ihom.ev K).app X := by
    rw [SSet.homOfVertex, uncurry_eq, yonedaEquiv_symm_zero, lift_whiskerLeft_assoc, comp_const]
  have e' : K ◁ lift (SSet.const v) (𝟙 S) ≫ (α_ K _ S).inv =
      lift (𝟙 K) (SSet.const v) ▷ S := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  rw [postcompTransformation, ← curry_natural_left, reassoc_of% e', e, comp_whiskerRight_assoc]

/-- An induced transformation is invertible at a vertex at all whose values the transformation is
invertible. -/
theorem isInvertibleEdge_postcompTransformation {K X Y : SSet.{u}} [Quasicategory Y]
    (h : X ⊗ Δ[1] ⟶ Y) (v : ((ihom K).obj X) _⦋0⦌)
    (hv : ∀ a : K _⦋0⦌, Y.IsInvertibleEdge
      (yonedaEquiv (lift (SSet.const ((SSet.homOfVertex v).app _ a)) (𝟙 Δ[1]) ≫ h))) :
    ((ihom K).obj Y).IsInvertibleEdge
      (yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ postcompTransformation K h)) := by
  rw [lift_const_comp_postcompTransformation]
  refine isInvertibleEdge_curry_of_components _ fun a => ?_
  rw [lift_whiskerRight_assoc, const_comp]
  exact hv a

/-- The homotopy to components is invertible at a space that is homotopy discrete. -/
theorem isInvertibleEdge_componentsTransformation
    (x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌)
    (hx : IsHomotopyEquivalence (componentsUnit
      ((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) Kan.{u} from
        x).obj ⟨⟨0⟩⟩)).hom) :
    SSet.IsInvertibleEdge SSet.infinityCategoryOfSpaces.{u}
      (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ componentsTransformation)) := by
  refine Eq.subst (motive := fun z => SSet.IsInvertibleEdge _ z) ?_
    (isInvertibleEdge_ofNerve _ hx)
  refine ((TwoCells.component_eq_app componentsTransformation x).trans ?_).symm
  refine Eq.trans ?_ (transformation_app_edge (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u})
    (F₁ := discreteComponents.{u}) componentsUnit isNatural_componentsUnit
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) Kan.{u} from x))
  refine congrArg (componentsTransformation.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
  · exact congrArg (fun φ => SSet.infinityCategoryOfSpaces.{u}.map φ x)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  · apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl

/-- The counit of components and discrete spaces is invertible. -/
theorem isInvertibleEdge_componentsCounit (T : (nerve (Type u) : SSet.{u + 1}) _⦋0⦌) :
    (nerve (Type u) : SSet.{u + 1}).IsInvertibleEdge
      (yonedaEquiv (lift (SSet.const T) (𝟙 Δ[1]) ≫
        nerveHomotopy componentsConstantIso.hom)) := by
  obtain ⟨I⟩ := ((isInvertibleTransformation_nerveHomotopy_iff componentsConstantIso.hom).2
    (fun j => inferInstance) T).nonempty_invStruct
  exact ⟨I.ofEq rfl⟩

/-- The nerve of an equivalence of categories is an equivalence. -/
theorem isEquivalence_nerveMap_of_isEquivalence {C D : Type (u + 1)} [Category.{u} C]
    [Category.{u} D]
    (F : C ⥤ D) [F.IsEquivalence] : IsEquivalence (nerveMap F) := by
  let e := F.asEquivalence
  refine ⟨inferInstance, inferInstance, nerveMap e.inverse,
    ⟨nerveHomotopy e.unit, ι₀_nerveHomotopy _, ι₁_nerveHomotopy _,
      (isInvertibleTransformation_nerveHomotopy_iff _).2 fun j => inferInstance⟩,
    ⟨nerveHomotopy e.counit, ι₀_nerveHomotopy _, ι₁_nerveHomotopy _,
      (isInvertibleTransformation_nerveHomotopy_iff _).2 fun j => inferInstance⟩⟩

/-- The second functor restricts to an equivalence between full subcategories carried into each
other on which the two transformations are invertible. -/
theorem exists_isEquivalence_restrict_fullSubcomplex_right {X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] {F : X ⟶ Y} {G : Y ⟶ X} {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)}
    (η : X ⊗ Δ[1] ⟶ X) (ε : Y ⊗ Δ[1] ⟶ Y)
    (η₀ : ι₀ ≫ η = 𝟙 X) (η₁ : ι₁ ≫ η = F ≫ G)
    (ε₀ : ι₀ ≫ ε = G ≫ F) (ε₁ : ι₁ ≫ ε = 𝟙 Y)
    (hF : ∀ x ∈ P, F.app _ x ∈ Q) (hG : ∀ y ∈ Q, G.app _ y ∈ P)
    (hη : ∀ x ∈ P,
      IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η))))
    (hε : ∀ y ∈ Q,
      IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ ε)))) :
    ∃ G' : (fullSubcomplex Y Q : SSet.{u}) ⟶ (fullSubcomplex X P : SSet.{u}),
      G' ≫ (fullSubcomplex X P).ι = (fullSubcomplex Y Q).ι ≫ G ∧ IsEquivalence G' := by
  obtain ⟨F', hF', heF⟩ :=
    exists_isEquivalence_restrict_fullSubcomplex η ε η₀ η₁ ε₀ ε₁ hF hG
      hη hε
  let iQ := (fullSubcomplex Y Q).ι
  let G' := Subcomplex.lift (iQ ≫ G) (range_le_fullSubcomplex _ fun y =>
    hG _ ((vertex_mem_fullSubcomplex_iff _).1 y.2))
  have hG' : G' ≫ (fullSubcomplex X P).ι = iQ ≫ G := Subcomplex.lift_ι _ _
  refine ⟨G', hG', heF.of_comp_right ?_⟩
  have h : AreNaturallyEquivalent (G' ≫ F') (𝟙 (fullSubcomplex Y Q : SSet.{u})) := by
    refine areNaturallyEquivalent_of_comp_ι ⟨iQ ▷ Δ[1] ≫ ε, ?_, ?_, fun y => ?_⟩
    · change ι₀ ≫ iQ ▷ Δ[1] ≫ ε = (G' ≫ F') ≫ iQ
      rw [ι₀_comp_assoc, ε₀, Category.assoc, hF', ← Category.assoc G', hG', Category.assoc]
    · change ι₁ ≫ iQ ▷ Δ[1] ≫ ε = 𝟙 _ ≫ iQ
      rw [ι₁_comp_assoc, ε₁, Category.comp_id, Category.id_comp]
    · exact hε y.1 ((vertex_mem_fullSubcomplex_iff _).1 y.2)
  have hQ : Quasicategory (fullSubcomplex Y Q : SSet.{u}) := quasicategory_fullSubcomplex Q
  have hid : IsEquivalence (𝟙 (fullSubcomplex Y Q : SSet.{u})) :=
    ⟨hQ, hQ, 𝟙 _, by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _,
      by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _⟩
  exact hid.of_areNaturallyEquivalent h.symm

end InfinityCat

end
