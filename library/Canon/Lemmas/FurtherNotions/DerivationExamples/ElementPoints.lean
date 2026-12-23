/-
Elements of presheaves of sets as points.
-/
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteDerivation
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.Representable

/-!
# Elements of presheaves of sets as points

An element of a presheaf of sets is an edge from the one-point space to the value of its discrete
functor.  If the element represents the presheaf, the edge is universal for evaluation.

## Main definitions and results

* `DerivedGeometry.elementSimplex`: the edge of an element.
* `DerivedGeometry.isUniversalArrow_elementSimplex`: universality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat InfinityCat.FunctorNerve FurtherTheory.AnimatedEquivalence

noncomputable section

namespace DerivedGeometry

/-- The space with one element. -/
def oneElement : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ :=
  discreteMap.app (op ⦋0⦌) (ComposableArrows.mk₀ PUnit.{u + 1})

/-- An element of a set, as an edge of spaces from the space with one element. -/
def elementSimplex {T : Type u} (t : T) : SSet.infinityCategoryOfSpaces.{u} _⦋1⦌ :=
  discreteMap.app (op ⦋1⦌) (ComposableArrows.mk₁ (↾fun _ : PUnit.{u + 1} => t))

/-- Maps of sets move the edges of elements as they move the elements. -/
theorem nonempty_compStruct_elementSimplex {T T' : Type u} (f : T ⟶ T') (t : T)
    {x y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} {e₁ : SSet.Edge oneElement.{u} x}
    {e₂ : SSet.Edge x y} {e₃ : SSet.Edge oneElement.{u} y} (h₁ : e₁.edge = elementSimplex t)
    (h₂ : e₂.edge = discreteMap.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (h₃ : e₃.edge = elementSimplex (f t)) : Nonempty (SSet.Edge.CompStruct e₁ e₂ e₃) := by
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff (↾fun _ : PUnit.{u + 1} => t) f
    (↾fun _ : PUnit.{u + 1} => f t)).2 rfl
  let s' := s.map discreteMap.{u}
  exact ⟨SSet.Edge.CompStruct.mk s'.simplex (s'.d₂.trans h₁.symm) (s'.d₀.trans h₂.symm)
    (s'.d₁.trans h₃.symm)⟩

variable {C : Type} [Category.{u} C]

/-- Evaluation of discrete functors is evaluation of presheaves. -/
theorem discretePresheaves_comp_evalAt (a : C) :
    discretePresheaves C ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a) =
      nerveMap ((evaluation Cᵒᵖ (Type u)).obj (op a)) ≫ discreteMap := by
  rw [discretePresheaves, comp_evalAt, ofFunctorNerve, ← curry_natural_right, uncurry_curry,
    ← Category.assoc]
  refine congrArg (· ≫ discreteMap) (NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun x => ?_))
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
    ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))

/-- A natural map, as an edge of discrete functors, has its components as values. -/
theorem evalAt_app_discretePresheaves_edge {G G' : Cᵒᵖ ⥤ Type u} (τ : G ⟶ G') (a : C) :
    (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)).app (op ⦋1⦌)
        ((discretePresheaves C).app (op ⦋1⦌) (ComposableArrows.mk₁ τ)) =
      discreteMap.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app (op a))) := by
  refine ((NatTrans.comp_app_apply _ _ _ _).symm.trans
    (congrArg (fun φ : (nerve (Cᵒᵖ ⥤ Type u) : SSet.{u + 1}) ⟶ _ =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ τ)) (discretePresheaves_comp_evalAt a))).trans ?_
  exact congrArg (discreteMap.{u}.app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- An edge named by a natural map begins at the discrete functor of its source. -/
theorem eq_of_edge_eq_discretePresheaves {G G' : Cᵒᵖ ⥤ Type u} (τ : G ⟶ G')
    {x y : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌} (q : SSet.Edge x y)
    (hq : q.edge = (discretePresheaves C).app (op ⦋1⦌) (ComposableArrows.mk₁ τ)) :
    x = SSet.diagramVertex (spacesOfFunctor (G ⋙ discreteKanComplex)) := by
  refine q.src_eq.symm.trans ((congrArg (((ihom (opIndex C)).obj
    SSet.infinityCategoryOfSpaces.{u}).δ (1 : Fin 2)) hq).trans ?_)
  refine (SSet.δ_naturality_apply (discretePresheaves C) _ _).symm.trans
    (Eq.trans (congrArg ((discretePresheaves C).app (op ⦋0⦌))
      (?_ : _ = ComposableArrows.mk₀ G)) (discretePresheaves_vertex _ _))
  exact ComposableArrows.ext₀ rfl

/-- An element of a presheaf of sets is a point of the value of its discrete functor. -/
theorem exists_edge_elementSimplex (G : Cᵒᵖ ⥤ Type u) (a : C) (t : G.obj (op a))
    {x : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
    (hx : x = SSet.diagramVertex (spacesOfFunctor (G ⋙ discreteKanComplex))) :
    ∃ e : SSet.Edge oneElement.{u}
      ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)).app _ x),
      e.edge = elementSimplex t := by
  have h : (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)).app _ x =
      discreteMap.app (op ⦋0⦌) (ComposableArrows.mk₀ (G.obj (op a))) := by
    rw [hx, ← discretePresheaves_vertex]
    refine ((NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun φ : (nerve (Cᵒᵖ ⥤ Type u) : SSet.{u + 1}) ⟶ _ =>
        φ.app (op ⦋0⦌) (ComposableArrows.mk₀ G)) (discretePresheaves_comp_evalAt a))).trans ?_
    exact congrArg (discreteMap.{u}.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  exact ⟨((nerve.edgeMk (↾fun _ : PUnit.{u + 1} => t)).map discreteMap.{u}).ofEq rfl h.symm, rfl⟩

/-- **A representing element is universal** for evaluation. -/
theorem isUniversalArrow_elementSimplex [SSet.Quasicategory SSet.infinityCategoryOfSpaces.{u}]
    (G : Cᵒᵖ ⥤ Type u) (a : C) (ha : ∀ b : C, Nonempty (b ⟶ a)) (t : G.obj (op a))
    (h : ∀ y : Cᵒᵖ, Function.Bijective fun g : op a ⟶ y => G.map g t)
    {x : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
    (hx : x = SSet.diagramVertex (spacesOfFunctor (G ⋙ discreteKanComplex)))
    (e : SSet.Edge oneElement.{u}
      ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)).app _ x))
    (he : e.edge = elementSimplex t) :
    IsUniversalArrow (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)) e := by
  subst hx
  let J := AsSmall.{u + 1} Cᵒᵖ
  have : ∀ b : J, Nonempty (AsSmall.up.obj (op a) ⟶ b) := fun b =>
    (ha (AsSmall.down.obj b).unop).map fun f => AsSmall.up.map f.op
  have : ∀ c : SimplexCategoryᵒᵖ,
      Unique ((discreteKanComplex.obj PUnit.{u + 1}).obj.obj c) := fun c =>
    inferInstanceAs (Unique PUnit.{u + 1})
  have hb : ∀ (b : J) (c : SimplexCategoryᵒᵖ), Function.Bijective
      fun f : AsSmall.up.obj (op a) ⟶ b =>
        (discreteKanComplex.map (↾fun _ : PUnit.{u + 1} => t) ≫
          (AsSmall.down ⋙ G ⋙ discreteKanComplex).map f).hom.app c default := by
    intro b c
    refine ⟨fun f g hfg => ?_, fun z => ?_⟩
    · exact ULift.ext f g ((h (AsSmall.down.obj b)).1 hfg)
    · obtain ⟨g, hg⟩ := (h (AsSmall.down.obj b)).2 z
      exact ⟨AsSmall.up.map g, hg⟩
  exact isUniversalArrow_valueAt (a := AsSmall.up.obj (op a))
    (AsSmall.down ⋙ G ⋙ discreteKanComplex)
    (discreteKanComplex.map (↾fun _ : PUnit.{u + 1} => t)) hb e (he.trans
      (congrArg ((CoherentNerve.ofNerve KanComplexes.{u}).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)))

end DerivedGeometry
