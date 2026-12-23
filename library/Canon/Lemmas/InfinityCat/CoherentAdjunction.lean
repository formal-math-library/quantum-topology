import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoherentTransformationSimplex

/-!
# Adjunctions of coherent nerves from adjoint simplicial functors

Simplicial functors between simplicial categories whose mapping objects are Kan complexes, with a
unit and a counit natural for all simplices of the mapping objects and satisfying the triangle
equalities, give adjoint functors between the coherent nerves.

## Main results

* `CoherentNerve.whiskerRight_comp_transformation`,
  `CoherentNerve.transformation_comp_mapOfEnriched`:
  whiskering of homotopies of transformations.
* `CoherentNerve.exists_adjunction`: the adjunction.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)

namespace CoherentNerve

variable {A B C D : Type u} [Category.{v} A] [SimplicialCategory A] [Category.{v} B]
  [SimplicialCategory B] [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D]

/-- The map of a composite is the composite of the maps. -/
theorem mapOfEnriched_comp (F : EnrichedFunctor SSet.{v} A B) (G : EnrichedFunctor SSet.{v} B C) :
    mapOfEnriched (F.comp SSet G) = mapOfEnriched F ≫ mapOfEnriched G := by
  ext d S
  exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

/-- The map of the identity functor is the identity. -/
theorem mapOfEnriched_id : mapOfEnriched (EnrichedFunctor.id SSet.{v} A) = 𝟙 _ := by
  ext d S
  exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

section Whisker

variable {F₀ F₁ : EnrichedFunctor SSet.{v} B C} {η : ∀ X : B, F₀.obj X ⟶ F₁.obj X}

/-- Morphisms natural for two functors are natural for their composites with a functor before. -/
theorem IsNatural.precomp (hη : IsNatural η) (H : EnrichedFunctor SSet.{v} A B) :
    IsNatural (F₀ := H.comp SSet F₀) (F₁ := H.comp SSet F₁) fun X => η (H.obj X) :=
  fun X Y d x => hη (H.obj X) (H.obj Y) d ((H.map X Y).app d x)

/-- Morphisms natural for two functors are natural for their composites with a functor after. -/
theorem IsNatural.postcomp (hη : IsNatural η) (H : EnrichedFunctor SSet.{v} C D) :
    IsNatural (F₀ := F₀.comp SSet H) (F₁ := F₁.comp SSet H)
      fun X => (underlying H).map (η X) := fun X Y d x =>
  (congrArg (fun z => sComp z _) (map_app_constSimplex H (η X) d).symm).trans
    ((map_app_sComp H _ _).symm.trans ((congrArg ((H.map _ _).app d) (hη X Y d x)).trans
      ((map_app_sComp H _ _).trans (congrArg (sComp _) (map_app_constSimplex H (η Y) d)))))

/-- A homotopy of a transformation after the map of a functor. -/
theorem whiskerRight_comp_transformation (hη : IsNatural η) (H : EnrichedFunctor SSet.{v} A B) :
    mapOfEnriched H ▷ Δ[1] ≫ transformation η hη =
      transformation (F₀ := H.comp SSet F₀) (F₁ := H.comp SSet F₁) (fun X => η (H.obj X))
        (hη.precomp H) := by
  ext d ⟨S, t⟩
  refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
  let τ := stdSimplex.asOrderHom t
  have key : ∀ (a b : Fin 2) (hab : a ≤ b) {X Y : A} (x : (sHom X Y).obj e),
      (⟨_, _, endApp η a b hab ((H.map X Y).app e x)⟩ : Σ P Q : C, (sHom P Q).obj e) =
      ⟨_, _, endApp (F₀ := H.comp SSet F₀) (F₁ := H.comp SSet F₁) (fun X => η (H.obj X)) a b
        hab x⟩ := by
    intro a b hab X Y x
    match a, b, hab with
    | 0, 0, _ => rfl
    | 0, 1, _ => rfl
    | 1, 0, h => exact absurd h (by decide)
    | 1, 1, _ => rfl
  exact key (τ i.as.down) (τ j.as.down)
    (τ.monotone (Chains.le_of_chain (show (Chains i.as j.as).obj e from s) : i.as ≤ j.as))
    ((S.map i j).app e s)

/-- A homotopy of a transformation followed by the map of a functor. -/
theorem transformation_comp_mapOfEnriched (hη : IsNatural η) (H : EnrichedFunctor SSet.{v} C D) :
    transformation η hη ≫ mapOfEnriched H =
      transformation (F₀ := F₀.comp SSet H) (F₁ := F₁.comp SSet H)
        (fun X => (underlying H).map (η X)) (hη.postcomp H) := by
  ext d ⟨S, t⟩
  refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
  let τ := stdSimplex.asOrderHom t
  have key : ∀ (a b : Fin 2) (hab : a ≤ b) {X Y : B} (x : (sHom X Y).obj e),
      (⟨_, _, (H.map _ _).app e (endApp η a b hab x)⟩ : Σ P Q : D, (sHom P Q).obj e) =
      ⟨_, _, endApp (F₀ := F₀.comp SSet H) (F₁ := F₁.comp SSet H)
        (fun X => (underlying H).map (η X)) a b hab x⟩ := by
    intro a b hab X Y x
    match a, b, hab with
    | 0, 0, _ => rfl
    | 0, 1, _ =>
      refine congrArg (fun q => (⟨_, _, q⟩ : Σ P Q : D, (sHom P Q).obj e)) ?_
      exact (map_app_sComp H _ _).trans (congrArg (sComp _) (map_app_constSimplex H (η Y) e))
    | 1, 0, h => exact absurd h (by decide)
    | 1, 1, _ => rfl
  exact key (τ i.as.down) (τ j.as.down)
    (τ.monotone (Chains.le_of_chain (show (Chains i.as j.as).obj e from s) : i.as ≤ j.as))
    ((S.map i j).app e s)

end Whisker

/-- Identities are natural. -/
theorem isNatural_id (F : EnrichedFunctor SSet.{v} A B) :
    IsNatural (F₀ := F) (F₁ := F) fun _ => 𝟙 _ := fun _ _ _ _ =>
  (congrArg (fun z => sComp z _) (constSimplex_id _ _)).trans
    ((sId_comp _).trans ((sComp_id _).symm.trans (congrArg (sComp _) (constSimplex_id _ _).symm)))

/-- The chain of two natural transformations. -/
noncomputable def chainTwo {F₀ F₁ F₂ : EnrichedFunctor SSet.{v} A B}
    (η : ∀ X : A, F₀.obj X ⟶ F₁.obj X) (hη : IsNatural η)
    (η' : ∀ X : A, F₁.obj X ⟶ F₂.obj X) (hη' : IsNatural η') : TransformationChain 2 A B where
  functor := ![F₀, F₁, F₂]
  hom s t h :=
    match s, t, h with
    | 0, 0, _ => fun _ => 𝟙 _
    | 1, 1, _ => fun _ => 𝟙 _
    | 2, 2, _ => fun _ => 𝟙 _
    | 0, 1, _ => η
    | 1, 2, _ => η'
    | 0, 2, _ => fun X => η X ≫ η' X
    | 1, 0, h => absurd h (by decide)
    | 2, 0, h => absurd h (by decide)
    | 2, 1, h => absurd h (by decide)
  hom_self s X := by fin_cases s <;> rfl
  hom_comp r s t hrs hst X := by
    fin_cases r <;> fin_cases s <;> fin_cases t <;>
      first
      | exact absurd hrs (by decide)
      | exact absurd hst (by decide)
      | exact (Category.id_comp _).symm
      | exact (Category.comp_id _).symm
      | rfl
  isNatural s t h := by
    fin_cases s <;> fin_cases t <;>
      first
      | exact absurd h (by decide)
      | exact hη
      | exact hη'
      | exact isNatural_id _
      | exact fun X Y d x => ((congrArg (fun z => sComp z _)
          (sComp_constSimplex (η X) (η' X) d).symm).trans ((sComp_assoc _ _ _).trans
            ((congrArg (sComp _) (hη' X Y d x)).trans ((sComp_assoc _ _ _).symm.trans
              ((congrArg (fun z => sComp z _) (hη X Y d x)).trans ((sComp_assoc _ _ _).trans
                (congrArg (sComp _) (sComp_constSimplex (η Y) (η' Y) d))))))))

/-- The homotopy of the composite of two transformations is the composite of their homotopies. -/
theorem exists_prism {F₀ F₁ F₂ : EnrichedFunctor SSet.{v} A B}
    (η : ∀ X : A, F₀.obj X ⟶ F₁.obj X) (hη : IsNatural η)
    (η' : ∀ X : A, F₁.obj X ⟶ F₂.obj X) (hη' : IsNatural η')
    (h : IsNatural (F₀ := F₀) (F₁ := F₂) fun X => η X ≫ η' X) :
    ∃ σ : SimplicialNerve A ⊗ Δ[2] ⟶ SimplicialNerve B,
      SimplicialNerve A ◁ stdSimplex.δ 2 ≫ σ = transformation η hη ∧
      SimplicialNerve A ◁ stdSimplex.δ 0 ≫ σ = transformation η' hη' ∧
      SimplicialNerve A ◁ stdSimplex.δ 1 ≫ σ =
        transformation (F₀ := F₀) (F₁ := F₂) (fun X => η X ≫ η' X) h :=
  ⟨(chainTwo η hη η' hη').simplex,
    (chainTwo η hη η' hη').whiskerLeft_comp_simplex (SimplexCategory.δ 2),
    (chainTwo η hη η' hη').whiskerLeft_comp_simplex (SimplexCategory.δ 0),
    (chainTwo η hη η' hη').whiskerLeft_comp_simplex (SimplexCategory.δ 1)⟩

/-- The homotopy of an identity transformation is constant. -/
theorem transformation_id (F : EnrichedFunctor SSet.{v} A B)
    (h : IsNatural (F₀ := F) (F₁ := F) fun _ => 𝟙 _) :
    transformation (F₀ := F) (F₁ := F) (fun _ => 𝟙 _) h =
      fst _ _ ≫ mapOfEnriched F := by
  ext d ⟨S, t⟩
  refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
  let τ := stdSimplex.asOrderHom t
  have key : ∀ (a b : Fin 2) (hab : a ≤ b) {X Y : A} (x : (sHom X Y).obj e),
      (⟨_, _, endApp (F₀ := F) (F₁ := F) (fun _ => 𝟙 _) a b hab x⟩ :
        Σ P Q : B, (sHom P Q).obj e) = ⟨F.obj X, F.obj Y, (F.map X Y).app e x⟩ := by
    intro a b hab X Y x
    match a, b, hab with
    | 0, 0, _ => rfl
    | 0, 1, _ =>
      refine congrArg (fun q => (⟨_, _, q⟩ : Σ P Q : B, (sHom P Q).obj e)) ?_
      exact (congrArg (sComp _) (constSimplex_id _ e)).trans (sComp_id _)
    | 1, 0, h => exact absurd h (by decide)
    | 1, 1, _ => rfl
  exact key (τ i.as.down) (τ j.as.down)
    (τ.monotone (Chains.le_of_chain (show (Chains i.as j.as).obj e from s) : i.as ≤ j.as))
    ((S.map i j).app e s)

/-- The homotopy of a transformation by identities is constant. -/
theorem transformation_eq_fst_of_eq_id (F : EnrichedFunctor SSet.{v} A B)
    (θ : ∀ X : A, F.obj X ⟶ F.obj X) (h : IsNatural (F₀ := F) (F₁ := F) θ)
    (hθ : θ = fun _ => 𝟙 _) :
    transformation (F₀ := F) (F₁ := F) θ h = fst _ _ ≫ mapOfEnriched F := by
  subst hθ
  exact transformation_id F h

/-- The coherent nerve of a simplicial category with Kan mapping objects, as a quasicategory. -/
noncomputable abbrev qcat (A : Type u) [Category.{v} A] [SimplicialCategory A]
    [∀ X Y : A, KanComplex (sHom X Y)] : SSet.QCat.{max u v} :=
  ⟨SimplicialNerve A, quasicategory_simplicialNerve⟩

variable [∀ X Y : A, KanComplex (sHom X Y)] [∀ X Y : B, KanComplex (sHom X Y)]

/-- Simplicial functors with a natural unit and a natural counit satisfying the triangle
equalities give adjoint functors of coherent nerves, with the transformation of the unit as
unit. -/
theorem exists_adjunction_unit (F : EnrichedFunctor SSet.{v} A B) (G : EnrichedFunctor SSet.{v} B A)
    (η : ∀ X : A, X ⟶ G.obj (F.obj X))
    (hη : IsNatural (F₀ := EnrichedFunctor.id SSet.{v} A) (F₁ := F.comp SSet G) η)
    (ε : ∀ Y : B, F.obj (G.obj Y) ⟶ Y)
    (hε : IsNatural (F₀ := G.comp SSet F) (F₁ := EnrichedFunctor.id SSet.{v} B) ε)
    (hl : ∀ X : A, (underlying F).map (η X) ≫ ε (F.obj X) = 𝟙 _)
    (hr : ∀ Y : B, η (G.obj Y) ≫ (underlying G).map (ε Y) = 𝟙 _) :
    ∃ adj : InfinityCat.Adjunction (C := qcat A) (D := qcat B)
        (ObjectProperty.homMk (mapOfEnriched F)) (ObjectProperty.homMk (mapOfEnriched G)),
      adj.unit = transformation (F₀ := EnrichedFunctor.id SSet.{v} A) (F₁ := F.comp SSet G) η hη := by
  let u : SimplicialNerve A ⊗ Δ[1] ⟶ SimplicialNerve A :=
    transformation (F₀ := EnrichedFunctor.id SSet.{v} A) (F₁ := F.comp SSet G) η hη
  let c : SimplicialNerve B ⊗ Δ[1] ⟶ SimplicialNerve B :=
    transformation (F₀ := G.comp SSet F) (F₁ := EnrichedFunctor.id SSet.{v} B) ε hε
  have hu₀ : ι₀ ≫ u = 𝟙 (SimplicialNerve A) :=
    Eq.trans (ι₀_comp_transformation (F₀ := EnrichedFunctor.id SSet.{v} A) (F₁ := F.comp SSet G)
      η hη) mapOfEnriched_id
  have hu₁ : ι₁ ≫ u = mapOfEnriched F ≫ mapOfEnriched G :=
    Eq.trans (ι₁_comp_transformation (F₀ := EnrichedFunctor.id SSet.{v} A) (F₁ := F.comp SSet G)
      η hη) (mapOfEnriched_comp F G)
  have hc₀ : ι₀ ≫ c = mapOfEnriched G ≫ mapOfEnriched F :=
    Eq.trans (ι₀_comp_transformation (F₀ := G.comp SSet F) (F₁ := EnrichedFunctor.id SSet.{v} B)
      ε hε) (mapOfEnriched_comp G F)
  have hc₁ : ι₁ ≫ c = 𝟙 (SimplicialNerve B) :=
    Eq.trans (ι₁_comp_transformation (F₀ := G.comp SSet F) (F₁ := EnrichedFunctor.id SSet.{v} B)
      ε hε) mapOfEnriched_id
  refine ⟨{ unit := u
            counit := c
            ι₀_unit := hu₀
            ι₁_unit := hu₁
            ι₀_counit := hc₀
            ι₁_counit := hc₁
            left_triangle := ?_
            right_triangle := ?_ }, rfl⟩
  · have e : (fun X => (underlying F).map (η X) ≫ ε (F.obj X)) = fun X => 𝟙 (F.obj X) :=
      funext fun X => hl X
    have h₀₂ : IsNatural (F₀ := F) (F₁ := F)
        fun X => (underlying F).map (η X) ≫ ε (F.obj X) := e ▸ isNatural_id F
    obtain ⟨σ, h₂, h₀, h₁⟩ := exists_prism (F₀ := F) (F₂ := F) _ (hη.postcomp F) _
      (hε.precomp F) h₀₂
    refine ⟨σ, h₂.trans ?_, h₀.trans ?_, h₁.trans ?_⟩
    · exact (transformation_comp_mapOfEnriched hη F).symm
    · exact (whiskerRight_comp_transformation hε F).symm
    · exact transformation_eq_fst_of_eq_id F _ h₀₂ e
  · have e : (fun Y => η (G.obj Y) ≫ (underlying G).map (ε Y)) = fun Y => 𝟙 (G.obj Y) :=
      funext fun Y => hr Y
    have h₀₂ : IsNatural (F₀ := G) (F₁ := G)
        fun Y => η (G.obj Y) ≫ (underlying G).map (ε Y) := e ▸ isNatural_id G
    obtain ⟨σ, h₂, h₀, h₁⟩ := exists_prism (F₀ := G) (F₂ := G) _ (hη.precomp G) _
      (hε.postcomp G) h₀₂
    refine ⟨σ, h₂.trans ?_, h₀.trans ?_, h₁.trans ?_⟩
    · exact (whiskerRight_comp_transformation hη G).symm
    · exact (transformation_comp_mapOfEnriched hε G).symm
    · exact transformation_eq_fst_of_eq_id G _ h₀₂ e

/-- Simplicial functors with a natural unit and a natural counit satisfying the triangle
equalities give adjoint functors of coherent nerves. -/
theorem exists_adjunction (F : EnrichedFunctor SSet.{v} A B) (G : EnrichedFunctor SSet.{v} B A)
    (η : ∀ X : A, X ⟶ G.obj (F.obj X))
    (hη : IsNatural (F₀ := EnrichedFunctor.id SSet.{v} A) (F₁ := F.comp SSet G) η)
    (ε : ∀ Y : B, F.obj (G.obj Y) ⟶ Y)
    (hε : IsNatural (F₀ := G.comp SSet F) (F₁ := EnrichedFunctor.id SSet.{v} B) ε)
    (hl : ∀ X : A, (underlying F).map (η X) ≫ ε (F.obj X) = 𝟙 _)
    (hr : ∀ Y : B, η (G.obj Y) ≫ (underlying G).map (ε Y) = 𝟙 _) :
    Nonempty (InfinityCat.Adjunction (C := qcat A) (D := qcat B)
      (ObjectProperty.homMk (mapOfEnriched F)) (ObjectProperty.homMk (mapOfEnriched G))) :=
  let ⟨adj, _⟩ := exists_adjunction_unit F G η hη ε hε hl hr
  ⟨adj⟩

end CoherentNerve
