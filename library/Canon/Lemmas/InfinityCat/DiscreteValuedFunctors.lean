import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.SpacesComponentsAdjunction
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Maps into functors with discrete values

In the homotopy category of functors to spaces, the maps into a functor with discrete values are
the natural maps of the components.  For triangles of such functors they are the maps of triangles
of components, so they are determined at the three vertices.

## Main results

* `InfinityCat.bijective_indexFunctor_components`: maps into a discrete functor.
* `InfinityCat.hom_ext_triangle_components`, `InfinityCat.exists_edge_triangle_components`: maps
  into a triangle of discrete functors.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

/-- A left adjoint of a fully faithful functor is bijective on the maps into its image. -/
theorem bijective_map_left {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) [R.Full] [R.Faithful] (x : C) (y : D) :
    Function.Bijective (L.map : (x ⟶ R.obj y) → _) := by
  have e : (L.map : (x ⟶ R.obj y) → _) =
      (fun g => g ≫ inv (adj.counit.app y)) ∘ (adj.homEquiv x y).symm := by
    funext f
    simp [adj.homEquiv_counit]
  rw [e]
  have hinv : Function.Bijective fun g : L.obj x ⟶ y => g ≫ inv (adj.counit.app y) :=
    ⟨fun a b h => (cancel_mono _).1 h, fun g => ⟨g ≫ adj.counit.app y, by simp⟩⟩
  exact hinv.comp (adj.homEquiv x y).symm.bijective

section index

variable {B : Type u} [Category.{v} B] {X : SSet.{max u v}}

/-- An isomorphism to a nerve is bijective on the maps of homotopy categories. -/
theorem bijective_indexFunctor [Quasicategory X] (φ : X ⟶ nerve B) [IsIso φ] (a b : X _⦋0⦌) :
    Function.Bijective ((indexFunctor φ).map :
      (HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) → _) := by
  have hinj : ∀ {n : SimplexCategoryᵒᵖ}, Function.Injective (φ.app n) := fun {n} =>
    ((isIso_iff_bijective (φ.app n)).1 inferInstance).1
  refine ⟨fun g g' h => ?_, fun f => ?_⟩
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g'
    rw [indexFunctor_map, indexFunctor_map] at h
    have h' : φ.app _ e.edge = φ.app _ e'.edge := by
      rw [← mk₁_arrowBelow, ← mk₁_arrowBelow, h]
    rw [Edge.ext (hinj h')]
  · let c : Edge (φ.app _ a) (φ.app _ b) := nerve.homEquiv.symm f
    obtain ⟨t, ht⟩ := ((isIso_iff_bijective (φ.app (op ⦋1⦌))).1 inferInstance).2 c.edge
    let e : Edge a b := Edge.mk t
      (hinj ((NatTrans.naturality_apply φ _ t).trans ((congrArg _ ht).trans c.src_eq)))
      (hinj ((NatTrans.naturality_apply φ _ t).trans ((congrArg _ ht).trans c.tgt_eq)))
    refine ⟨HomotopyCategory.homMk e.toTruncated, ?_⟩
    rw [indexFunctor_map]
    refine nerve.homEquiv.symm.injective (Edge.ext ?_)
    exact (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply (e.map φ))).trans ht

/-- A left adjoint with invertible counit, followed by an isomorphism to a nerve, is bijective
on the maps into the image of the right adjoint. -/
theorem bijective_indexFunctor_of_adjunction {C D : SSet.QCat.{max u v}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) (h : IsInvertibleTransformation adj.counit)
    (φ : D.obj ⟶ nerve B) [IsIso φ] (x : C.obj _⦋0⦌) (y : D.obj _⦋0⦌) :
    Function.Bijective ((indexFunctor (F.hom ≫ φ)).map :
      (HomotopyCategory.mk x ⟶ HomotopyCategory.mk (G.hom.app _ y)) → _) := by
  obtain ⟨ff⟩ := adj.isInvertibleTransformation_counit_iff_fullyFaithful.1 h
  have := ff.full
  have := ff.faithful
  have := D.property
  have h₁ := bijective_map_left adj.homotopyCategoryAdjunction (HomotopyCategory.mk x)
    (HomotopyCategory.mk y)
  have h₂ := (bijective_indexFunctor φ (F.hom.app _ x) (F.hom.app _ (G.hom.app _ y))).comp h₁
  rw [← mapHomotopyCategory_comp_indexFunctor φ F.hom]
  exact h₂

/-- Edges with the same class have the same image in a nerve. -/
theorem app_edge_eq_of_homMk_eq (p : X ⟶ nerve B) {x y : X _⦋0⦌} {e e' : Edge x y}
    (h : HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated) :
    p.app _ e.edge = p.app _ e'.edge := by
  rw [← mk₁_arrowBelow, ← mk₁_arrowBelow, ← indexFunctor_map, ← indexFunctor_map, h]

end index

/-- The counit of components and discrete spaces is invertible. -/
theorem isInvertibleTransformation_componentsAdjunction_counit :
    IsInvertibleTransformation componentsAdjunction.{u}.counit :=
  (isInvertibleTransformation_nerveHomotopy_iff _).2 fun _ => inferInstance

section components

variable (A : Type) [Category.{u} A]

/-- Components of values, as a map to the nerve of the functors to sets. -/
def valueComponents : (ihom (FunctorNerve.smallNerve.{u} A)).obj
    SSet.infinityCategoryOfSpaces.{u} ⟶ (nerve (A ⥤ Type u) : SSet.{u + 1}) :=
  (ihom (FunctorNerve.smallNerve.{u} A)).map componentsMap ≫
    FunctorNerve.toFunctorNerve A (Type u)

/-- Discrete values, as a map from the nerve of the functors to sets. -/
def valueDiscrete : (nerve (A ⥤ Type u) : SSet.{u + 1}) ⟶
    (ihom (FunctorNerve.smallNerve.{u} A)).obj SSet.infinityCategoryOfSpaces.{u} :=
  FunctorNerve.ofFunctorNerve A (Type u) ≫
    (ihom (FunctorNerve.smallNerve.{u} A)).map discreteMap

instance isIso_toFunctorNerve : IsIso (FunctorNerve.toFunctorNerve.{u} A (Type u)) :=
  ⟨FunctorNerve.ofFunctorNerve A (Type u), FunctorNerve.toFunctorNerve_ofFunctorNerve,
    FunctorNerve.ofFunctorNerve_toFunctorNerve⟩

/-- The maps into a discrete functor are the natural maps of components. -/
theorem bijective_indexFunctor_components
    (x : ((ihom (FunctorNerve.smallNerve.{u} A)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌)
    (w : (nerve (A ⥤ Type u) : SSet.{u + 1}) _⦋0⦌) :
    Function.Bijective ((indexFunctor (valueComponents A)).map :
      (HomotopyCategory.mk x ⟶ HomotopyCategory.mk ((valueDiscrete A).app _ w)) → _) :=
  have : IsIso (show (funQCat (FunctorNerve.smallNerve.{u} A) (nerveQCat (Type u))).obj ⟶
      (nerve (A ⥤ Type u) : SSet.{u + 1}) from FunctorNerve.toFunctorNerve A (Type u)) :=
    isIso_toFunctorNerve A
  bijective_indexFunctor_of_adjunction
    (componentsAdjunction.{u}.funQCat (FunctorNerve.smallNerve.{u} A))
    (componentsAdjunction.isInvertibleTransformation_counit_funQCat _
      isInvertibleTransformation_componentsAdjunction_counit)
    (FunctorNerve.toFunctorNerve A (Type u)) x
      ((FunctorNerve.ofFunctorNerve A (Type u)).app _ w)

end components

/-- Induced functors of homotopy categories compose. -/
theorem mapHomotopyCategory_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapHomotopyCategory ((truncation 2).map (f ≫ g)) =
      mapHomotopyCategory ((truncation 2).map f) ⋙ mapHomotopyCategory ((truncation 2).map g) :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

/-- Composing with an isomorphism keeps bijectivity on maps of homotopy categories. -/
theorem bijective_mapHomotopyCategory_comp_iso {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIso g] (x y : X _⦋0⦌)
    (h : Function.Bijective ((mapHomotopyCategory ((truncation 2).map f)).map :
      (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) → _)) :
    Function.Bijective ((mapHomotopyCategory ((truncation 2).map (f ≫ g))).map :
      (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) → _) := by
  have hT : (mapHomotopyCategory ((truncation 2).map g)).FullyFaithful :=
    (Cat.equivOfIso (SSet.hoFunctor.mapIso (asIso g))).fullyFaithfulFunctor
  rw [mapHomotopyCategory_comp]
  exact (hT.map_bijective _ _).comp h

section triangle

variable {B : Type u} [Category.{v} B]

/-- The map of a natural transformation of triangles. -/
def triangleTransformation {s t : ComposableArrows B 2} (α : s ⟶ t) :
    (Δ[2] : SSet.{max u v}) ⊗ Δ[1] ⟶ nerve B where
  app _ := ↾fun p =>
    (((stdSimplex.asOrderHom p.2).monotone.functor).prod'
      (stdSimplex.asOrderHom p.1).monotone.functor) ⋙
        CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ α)
  naturality _ _ _ := rfl

theorem ι₀_triangleTransformation {s t : ComposableArrows B 2} (α : s ⟶ t) :
    ι₀ ≫ triangleTransformation α = SSet.yonedaEquiv.symm s := by
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_ <;>
    exact ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

theorem ι₁_triangleTransformation {s t : ComposableArrows B 2} (α : s ⟶ t) :
    ι₁ ≫ triangleTransformation α = SSet.yonedaEquiv.symm t := by
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_ <;>
    exact ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The value of the map at a vertex of the triangle is the component there. -/
theorem triangleTransformation_edge {s t : ComposableArrows B 2} (α : s ⟶ t) (i : Fin 3) :
    SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫
      triangleTransformation α) = ComposableArrows.mk₁ (α.app i) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (α.app i ≫ ·) (t.map_id i)).trans (Category.comp_id _)

end triangle

/-- The value of an edge of functors at a vertex. -/
theorem app_degenerate_uncurry {K X : SSet.{u}} (e : ((ihom K).obj X) _⦋1⦌) (x : K _⦋0⦌) :
    (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e)).app _
        (K.σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) =
      (SSet.evalAt X x).app _ e := by
  have h := congrArg SSet.yonedaEquiv (comp_evalAt (SSet.yonedaEquiv.symm e) x)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  refine Eq.trans ?_ h.symm
  refine congrArg ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e)).app (op ⦋1⦌))
    (Prod.ext ?_ rfl)
  exact congrArg (fun φ => K.map φ x) (Quiver.Hom.unop_inj
    (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The value of a family of functors at a vertex. -/
theorem lift_const_uncurry_app {K T X : SSet.{u}} (c : T ⟶ (ihom K).obj X) (v : T _⦋0⦌) :
    lift (𝟙 K) (SSet.const v) ≫ MonoidalClosed.uncurry c = SSet.homOfVertex (c.app _ v) := by
  rw [SSet.homOfVertex, SSet.yonedaEquiv_symm_zero, ← const_comp v c, uncurry_natural_left,
    lift_whiskerLeft_assoc, comp_const]

section functors

variable (A : Type) [Category.{u} A]

/-- The functors to spaces out of a small category. -/
abbrev valueFunctors : SSet.{u + 1} :=
  (ihom (FunctorNerve.smallNerve.{u} A)).obj SSet.infinityCategoryOfSpaces.{u}

/-- Triangles of functors to spaces. -/
abbrev triangleFunctors : SSet.{u + 1} := (ihom (Δ[2] : SSet.{u + 1})).obj (valueFunctors.{u} A)

/-- The components of a triangle of functors at a vertex. -/
abbrev triangleComponents (i : Fin 3) :
    triangleFunctors.{u} A ⟶ (nerve (A ⥤ Type u) : SSet.{u + 1}) :=
  SSet.evalAt (valueFunctors.{u} A) (stdSimplex.obj₀Equiv.symm i) ≫ valueComponents A

/-- The triangle of discrete functors of a triangle of functors to sets. -/
def triangleDiscrete (s : ComposableArrows (A ⥤ Type u) 2) :
    (triangleFunctors.{u} A) _⦋0⦌ :=
  ((ihom (Δ[2] : SSet.{u + 1})).map (valueDiscrete A)).app _
    (SSet.diagramVertex (SSet.yonedaEquiv.symm
      (show (nerve (A ⥤ Type u) : SSet.{u + 1}) _⦋2⦌ from s)))

variable {A}

/-- Components of triangles are bijective on maps into triangles of discrete functors. -/
theorem bijective_triangle_components (U : (triangleFunctors.{u} A) _⦋0⦌)
    (s : ComposableArrows (A ⥤ Type u) 2) :
    Function.Bijective ((mapHomotopyCategory ((truncation 2).map
        ((ihom (Δ[2] : SSet.{u + 1})).map (valueComponents A)))).map :
      (HomotopyCategory.mk U ⟶ HomotopyCategory.mk (triangleDiscrete A s)) → _) := by
  let K := FunctorNerve.smallNerve.{u} A
  let adj := (componentsAdjunction.{u}.funQCat K).funQCat (Δ[2] : SSet.{u + 1})
  have hc : IsInvertibleTransformation adj.counit :=
    Adjunction.isInvertibleTransformation_counit_funQCat _ _
      (componentsAdjunction.isInvertibleTransformation_counit_funQCat _
        isInvertibleTransformation_componentsAdjunction_counit)
  obtain ⟨ff⟩ := adj.isInvertibleTransformation_counit_iff_fullyFaithful.1 hc
  have := ff.full
  have := ff.faithful
  let w := SSet.diagramVertex (SSet.yonedaEquiv.symm
    (show (nerve (A ⥤ Type u) : SSet.{u + 1}) _⦋2⦌ from s))
  let y := ((ihom (Δ[2] : SSet.{u + 1})).map (FunctorNerve.ofFunctorNerve A (Type u))).app _ w
  have hy : triangleDiscrete A s = (funQCatMap (Δ[2] : SSet.{u + 1})
      (funQCatMap K discreteQCat.{u})).hom.app _ y := by
    change ((ihom (Δ[2] : SSet.{u + 1})).map (FunctorNerve.ofFunctorNerve A (Type u) ≫
      (ihom K).map discreteMap)).app _ w = _
    rw [CategoryTheory.Functor.map_comp]
    rfl
  rw [hy]
  have h₁ := bijective_map_left adj.homotopyCategoryAdjunction (HomotopyCategory.mk U)
    (HomotopyCategory.mk y)
  have h₂ := bijective_mapHomotopyCategory_comp_iso
    ((ihom (Δ[2] : SSet.{u + 1})).map ((ihom K).map componentsMap))
    ((ihom (Δ[2] : SSet.{u + 1})).map (FunctorNerve.toFunctorNerve.{u} A (Type u))) _ _ h₁
  rw [valueComponents, CategoryTheory.Functor.map_comp]
  exact h₂

/-- Maps into a triangle of discrete functors with the same components at the vertices are
equal. -/
theorem hom_ext_triangle_components {U : (triangleFunctors.{u} A) _⦋0⦌}
    {s : ComposableArrows (A ⥤ Type u) 2}
    {g g' : HomotopyCategory.mk (V := (truncation 2).obj (triangleFunctors.{u} A)) U ⟶
      HomotopyCategory.mk (triangleDiscrete A s)}
    (h : ∀ i : Fin 3, (indexFunctor (triangleComponents.{u} A i)).map g =
      (indexFunctor (triangleComponents.{u} A i)).map g') : g = g' := by
  have : Quasicategory (triangleFunctors.{u} A) :=
    (funQCat (Δ[2] : SSet.{u + 1}) (funQCat (FunctorNerve.smallNerve.{u} A) spacesQCat.{u})).property
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (E := triangleFunctors.{u} A) g
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (E := triangleFunctors.{u} A) g'
  subst ha hb
  apply (bijective_triangle_components U s).1
  let Q := (ihom (Δ[2] : SSet.{u + 1})).map (valueComponents.{u} A)
  have hab : (a.map Q).edge = (b.map Q).edge := by
    refine SSet.yonedaEquiv.symm.injective (uncurry_injective
      (cylinder_hom_ext ?_ ?_ fun x => ?_))
    · refine (lift_const_uncurry_app _ _).trans (Eq.trans ?_ (lift_const_uncurry_app _ _).symm)
      rw [yonedaEquiv_symm_app_vertex_zero, yonedaEquiv_symm_app_vertex_zero]
      exact congrArg SSet.homOfVertex ((a.map Q).src_eq.trans (b.map Q).src_eq.symm)
    · refine (lift_const_uncurry_app _ _).trans (Eq.trans ?_ (lift_const_uncurry_app _ _).symm)
      rw [yonedaEquiv_symm_app_vertex_one, yonedaEquiv_symm_app_vertex_one]
      exact congrArg SSet.homOfVertex ((a.map Q).tgt_eq.trans (b.map Q).tgt_eq.symm)
    · rw [app_degenerate_uncurry, app_degenerate_uncurry]
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      have hi := h i
      rw [indexFunctor_map, indexFunctor_map] at hi
      have hi' := congrArg ComposableArrows.mk₁ hi
      rw [mk₁_arrowBelow, mk₁_arrowBelow] at hi'
      have hn : (ihom (Δ[2] : SSet.{u + 1})).map (valueComponents.{u} A) ≫
          SSet.evalAt _ (stdSimplex.obj₀Equiv.symm i) = triangleComponents A i := by
        rw [comp_evalAt, ← Category.id_comp ((ihom Δ[2]).map _), uncurry_natural_right,
          uncurry_id_eq_ev, ← Category.assoc]
        rfl
      exact (congrArg (fun φ => φ.app (op ⦋1⦌) a.edge) hn).trans
        (hi'.trans (congrArg (fun φ => φ.app (op ⦋1⦌) b.edge) hn).symm)
  refine (Truncated.mapHomotopyCategory_homMk _ _).trans (Eq.trans ?_
    (Truncated.mapHomotopyCategory_homMk _ _).symm)
  exact congrArg HomotopyCategory.homMk (Truncated.Edge.ext hab)

/-- The triangle of components of a triangle of functors. -/
def componentsTriangle (V : (triangleFunctors.{u} A) _⦋0⦌) : ComposableArrows (A ⥤ Type u) 2 :=
  SSet.yonedaEquiv (SSet.homOfVertex V ≫ valueComponents.{u} A)

/-- A map of triangles of components into those of a triangle of discrete functors comes from a
map of triangles of functors. -/
theorem exists_edge_triangle_components (U : (triangleFunctors.{u} A) _⦋0⦌)
    (s : ComposableArrows (A ⥤ Type u) 2)
    (α : componentsTriangle U ⟶ componentsTriangle (triangleDiscrete A s)) :
    ∃ a : Edge U (triangleDiscrete A s), ∀ i : Fin 3,
      (triangleComponents.{u} A i).app _ a.edge = ComposableArrows.mk₁ (α.app i) := by
  have : Quasicategory (triangleFunctors.{u} A) :=
    (funQCat (Δ[2] : SSet.{u + 1}) (funQCat (FunctorNerve.smallNerve.{u} A) spacesQCat.{u})).property
  let Q := (ihom (Δ[2] : SSet.{u + 1})).map (valueComponents.{u} A)
  let c := SSet.yonedaEquiv (MonoidalClosed.curry (triangleTransformation α))
  have hQ : ∀ V : (triangleFunctors.{u} A) _⦋0⦌, Q.app _ V =
      SSet.diagramVertex (SSet.yonedaEquiv.symm (componentsTriangle V)) := fun V => by
    rw [componentsTriangle, Equiv.symm_apply_apply, ← homOfVertex_map,
      diagramVertex_homOfVertex_eq]
  have hv : ∀ j : Fin 2, (MonoidalClosed.curry (triangleTransformation α)).app _
      (stdSimplex.obj₀Equiv.symm j) = SSet.diagramVertex (lift (𝟙 _)
        (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ triangleTransformation α) := fun j => by
    conv_lhs => rw [← diagramVertex_homOfVertex_eq
      ((MonoidalClosed.curry (triangleTransformation α)).app _ (stdSimplex.obj₀Equiv.symm j))]
    rw [← lift_const_uncurry_app, uncurry_curry]
  let e : Edge (Q.app _ U) (Q.app _ (triangleDiscrete A s)) :=
    Edge.mk c
      ((yonedaEquiv_symm_app_vertex_zero c).symm.trans (by
        rw [Equiv.symm_apply_apply, hv, hQ, ← ι₀_triangleTransformation α]
        rfl))
      ((yonedaEquiv_symm_app_vertex_one c).symm.trans (by
        rw [Equiv.symm_apply_apply, hv, hQ, ← ι₁_triangleTransformation α]
        rfl))
  obtain ⟨g, hg⟩ := (bijective_triangle_components U s).2 (HomotopyCategory.homMk e.toTruncated)
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (E := triangleFunctors.{u} A) g
  refine ⟨a, fun i => ?_⟩
  let ev := SSet.evalAt (nerve (A ⥤ Type u) : SSet.{u + 1}) (stdSimplex.obj₀Equiv.symm i)
  subst ha
  have h' : ev.app _ (Q.app _ a.edge) = ev.app _ c :=
    app_edge_eq_of_homMk_eq (e := a.map Q) (e' := e) ev
      ((Truncated.mapHomotopyCategory_homMk _ _).symm.trans hg)
  have hn : Q ≫ ev = triangleComponents.{u} A i := by
    rw [comp_evalAt, ← Category.id_comp Q, uncurry_natural_right,
      uncurry_id_eq_ev, ← Category.assoc]
    rfl
  refine (congrArg (fun φ => φ.app (op ⦋1⦌) a.edge) hn).symm.trans (h'.trans ?_)
  rw [← SSet.yonedaEquiv_comp, comp_evalAt, uncurry_curry]
  exact triangleTransformation_edge α i

end functors

end InfinityCat
