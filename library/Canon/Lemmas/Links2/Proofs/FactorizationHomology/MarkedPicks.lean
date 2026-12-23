import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Elements
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPairing
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.NerveSubcomplex

/-!
# The functors to the members of a family of marked surfaces

A functor `F` on objects and isotopies has a category of elements, and the nerve of the functor
from the elements to their objects is a coCartesian fibration over the objects on which `F` is
defined.  Its fibres are the values of `F`, and the functors associated to the edge of a morphism
are exactly those isomorphic to the functor that `F` gives to the morphism.

For the reading of a map out of the marked surfaces, this says that the functors from the value at
a family to the values at its members, which `FactorizationHomology.Bridge.markedPicks` takes
together, are those associated to the morphisms that keep one member, as in the Segal condition of
a symmetric monoidal infinity-category.

* `isAssociatedFunctor_iff`: the statement for every functor on objects and isotopies.
* `isAssociatedFunctor_markedPicks_iff`: the statement for families of marked surfaces.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat FactorizationHomology
  FactorizationHomology.Bridge FactorizationHomology.Bridge.DiskFunctor

noncomputable section

namespace Published2.Links.FactorizationHomology

universe v u vC uC

section Elements

variable {C : Type (max u uC)} [Category.{max v vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{v, u} hC P)

/-- The functor that takes an element to its object. -/
def toObject : F.Elements ⥤ C where
  obj x := x.base.1
  map m := Elements.Hom.base m

/-- A map whose part in the value of the target is invertible is coCartesian. -/
theorem isCoCartesianEdge_of_isIso {x y : F.Elements} (m : x ⟶ y)
    [IsIso (Elements.Hom.fibre m)] :
    IsCoCartesianEdge (nerveMap (toObject F)) (ComposableArrows.mk₁ m) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff _ m).2 fun _ n g hg =>
    ⟨Elements.fac m n g hg, ⟨rfl, Elements.comp_fac m n g hg⟩, fun _ h =>
      Elements.eq_of_comp_eq m h.1 (h.2.trans (Elements.comp_fac m n g hg).symm)⟩

variable (X Y : {D : C // P D})

attribute [local instance] uliftCategory

/-- The value at an object, in the universes of the category of elements. -/
abbrev Value : Type (max u uC) :=
  ULiftHom.{max v vC} (ULift.{max u uC} (F.obj X))

/-- The objects of the value at an object are elements. -/
def incl : Value.{v, u, vC, uC} F X ⥤ F.Elements where
  obj x := ⟨X, x.objDown.down⟩
  map φ := Elements.lift φ.down
  map_id x := Elements.lift_id x.objDown.down
  map_comp φ ψ := (Elements.lift_comp_lift φ.down ψ.down).symm

instance : (incl F X).Faithful where
  map_injective h :=
    ULift.ext _ _ ((((F.mapId X).app _).cancel_iso_hom_left _ _).1
      (eq_of_heq (Elements.Hom.mk.inj h).2))

/-- The values are the fibres over their objects. -/
theorem isIso_lift_incl (hX : Subcomplex.range (nerveMap (incl F X)) ≤
      fibre (nerveMap (toObject F)) (nerveEquiv.symm X.1)) :
    IsIso (Subcomplex.lift (nerveMap (incl F X)) hX) := by
  refine isIso_lift_nerveMap (incl F X) (fun x y h => ?_) _ hX (fun y hy => ?_) fun y hy => ?_
  · exact ULiftHom.objEquiv.symm.injective (ULift.ext _ _ (eq_of_heq (Elements.mk.inj h).2))
  · obtain ⟨⟨⟨D, hD⟩, a⟩, rfl⟩ := ComposableArrows.mk₀_surjective y
    obtain rfl : D = X.1 := congrArg (fun s : ComposableArrows C 0 => s.obj 0)
      ((vertex_mem_fibre_iff _ _ _).1 hy)
    exact ⟨ComposableArrows.mk₀ (ULiftHom.objUp ⟨a⟩), nerveMap_app_mk₀ _ _⟩
  · obtain ⟨⟨⟨D, hD⟩, a⟩, ⟨⟨D', hD'⟩, a'⟩, ⟨g, φ⟩, rfl⟩ := ComposableArrows.mk₁_surjective y
    have h := congrArg (fun s => s.app (op ⦋1⦌) ⟨_, hy⟩)
      (fibre_ι_comp (nerveMap (toObject F)) (nerveEquiv.symm X.1))
    obtain ⟨h₁, h₂, h₃⟩ := (mk₁_eq_mk₁_iff _ _).1
      ((nerveMap_app_mk₁ (toObject F) _).symm.trans (h.trans (const_app_one_eq_mk₁_id X.1 _)))
    obtain rfl : D = X.1 := h₁
    obtain rfl : D' = X.1 := h₂
    obtain rfl : g = 𝟙 X.1 := h₃.trans ((Category.id_comp _).trans (Category.id_comp _))
    refine ⟨ComposableArrows.mk₁ (X₀ := ULiftHom.objUp ⟨a⟩) (X₁ := ULiftHom.objUp ⟨a'⟩)
      ⟨(F.mapId X).inv.app a ≫ φ⟩, (nerveMap_app_mk₁ _ _).trans ?_⟩
    exact congrArg ComposableArrows.mk₁ (congrArg
      (Elements.Hom.mk (X := (⟨X, a⟩ : F.Elements)) (Y := ⟨X, a'⟩) (𝟙 X.1))
        (Iso.hom_inv_id_app_assoc (F.mapId X) a φ))

/-- The value at an object is the fibre over the object. -/
def fibreIso : nerve (Value.{v, u, vC, uC} F X) ≅
    (fibre (nerveMap (toObject F)) (nerveEquiv.symm X.1) : SSet) :=
  haveI := isIso_lift_incl F X (range_le_fibre _ _ _ (nerveMap_const X.1))
  asIso (Subcomplex.lift (nerveMap (incl F X)) (range_le_fibre _ _ _ (nerveMap_const X.1)))

variable {X Y}

/-- A functor between values, in the universes of the category of elements. -/
def lifted (K : F.obj X ⥤ F.obj Y) : Value.{v, u, vC, uC} F X ⥤ Value.{v, u, vC, uC} F Y :=
  ULiftHom.down ⋙ ULift.downFunctor ⋙ K ⋙ ULift.upFunctor ⋙ ULiftHom.up

/-- A functor between values as a map between fibres. -/
def onFibres (K : F.obj X ⥤ F.obj Y) :
    (fibre (nerveMap (toObject F)) (nerveEquiv.symm X.1) : SSet) ⟶
      fibre (nerveMap (toObject F)) (nerveEquiv.symm Y.1) :=
  (fibreIso F X).inv ≫ nerveMap (lifted F K) ≫ (fibreIso F Y).hom

/-- The map from an object of a value to its image, followed by a transformation. -/
def toImageHom {f : X.1 ⟶ Y.1} {K : F.obj X ⥤ F.obj Y} (α : F.app f ⟶ K) (x : F.obj X) :
    (⟨X, x⟩ : F.Elements) ⟶ ⟨Y, K.obj x⟩ :=
  ⟨f, α.app x⟩

/-- These maps as a transformation. -/
def toImage {f : X.1 ⟶ Y.1} {K : F.obj X ⥤ F.obj Y} (α : F.app f ⟶ K) :
    incl F X ⟶ lifted F K ⋙ incl F Y where
  app x := toImageHom F α (ULiftHom.objDown x).down
  naturality x y φ := (Elements.lift_comp φ.down (toImageHom F α _)).trans
    ((congrArg (Elements.Hom.mk (X := (incl F X).obj x)
        (Y := ⟨Y, K.obj (ULiftHom.objDown y).down⟩) f) (α.naturality φ.down)).trans
      (Elements.comp_lift (toImageHom F α _) (K.map φ.down)).symm)

/-- The transformation lies over the morphism. -/
theorem transformationFunctor_toImage {f : X.1 ⟶ Y.1} {K : F.obj X ⥤ F.obj Y}
    (α : F.app f ⟶ K) : transformationFunctor (toImage F α) ⋙ toObject F =
      CategoryTheory.Prod.fst (Fin 2) _ ⋙ ComposableArrows.mk₁ f := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨k, x⟩
    fin_cases k <;> rfl
  · rintro ⟨k, x⟩ ⟨l, y⟩ ⟨g, φ⟩
    fin_cases k <;> fin_cases l
    · exact heq_of_eq (Category.id_comp (𝟙 X.1))
    · exact heq_of_eq (Category.comp_id f)
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g) (by decide)
    · exact heq_of_eq (Category.id_comp (𝟙 Y.1))

/-- If `F` is defined on all objects, then the elements are coCartesian over the objects. -/
theorem isCoCartesianFibration_toObject (hP : ∀ D, P D) :
    IsCoCartesianFibration (nerveMap (toObject F)) := by
  refine ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨c, b, f, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : c = x.base.1 := congrArg (fun s : ComposableArrows C 0 => s.obj 0) hxf
  exact ⟨ComposableArrows.mk₁ (toImageHom F (Y := ⟨b, hP b⟩) (𝟙 (F.app f)) x.fibre),
    ComposableArrows.ext₀ rfl, nerveMap_app_mk₁ _ _,
    @isCoCartesianEdge_of_isIso _ _ _ _ _ F _ _ _ (inferInstanceAs (IsIso (𝟙 _)))⟩

/-- A functor isomorphic to that of a morphism is associated to its edge. -/
theorem isAssociatedFunctor_onFibres {f : X.1 ⟶ Y.1} {K : F.obj X ⥤ F.obj Y} (e : F.app f ≅ K) :
    IsAssociatedFunctor (nerveMap (toObject F)) (nerve.edgeMk f) (onFibres F K) :=
  isAssociatedFunctor_of_transformation (toObject F) f (lifted F K) (toImage F e.hom)
    (fibreIso F X) rfl (fibreIso F Y) rfl (transformationFunctor_toImage F e.hom) fun x =>
      @isCoCartesianEdge_of_isIso _ _ _ _ _ F _ _ _
        (inferInstanceAs (IsIso (e.hom.app (ULiftHom.objDown x).down)))

/-- The functors associated to the edge of a morphism, in the fibration of the elements, are those
isomorphic to the functor that `F` gives to the morphism. -/
theorem isAssociatedFunctor_iff (f : X.1 ⟶ Y.1)
    (G : (fibre (nerveMap (toObject F)) (nerveEquiv.symm X.1) : SSet) ⟶
      fibre (nerveMap (toObject F)) (nerveEquiv.symm Y.1)) :
    IsAssociatedFunctor (nerveMap (toObject F)) (nerve.edgeMk f) G ↔
      ∃ K : F.obj X ⥤ F.obj Y, Nonempty (K ≅ F.app f) ∧ G = onFibres F K := by
  refine ⟨fun hG => ?_, fun ⟨K, ⟨e⟩, hK⟩ => hK ▸ isAssociatedFunctor_onFibres F e.symm⟩
  obtain ⟨K, ⟨e⟩, rfl⟩ := exists_iso_of_isAssociatedFunctor (toObject F) f (lifted F (F.app f))
    (toImage F (𝟙 _)) (fibreIso F X) rfl (fibreIso F Y) rfl (transformationFunctor_toImage F _)
    (fun x => @isCoCartesianEdge_of_isIso _ _ _ _ _ F _ _ _
      (inferInstanceAs (IsIso (𝟙 _)))) hG
  exact ⟨ULift.upFunctor ⋙ ULiftHom.up ⋙ K ⋙ ULiftHom.down ⋙ ULift.downFunctor,
    ⟨Functor.isoWhiskerLeft (ULift.upFunctor ⋙ ULiftHom.up)
      (Functor.isoWhiskerRight e (ULiftHom.down ⋙ ULift.downFunctor))⟩, rfl⟩

end Elements

section MarkedPicks

universe w

variable {k : Type w} [Field k] (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k)

/-- The functor to a member of a family of marked surfaces, which is one of the functors that
`FactorizationHomology.Bridge.markedPicks` takes together, is the functor associated, in the sense
of `InfinityCat.IsAssociatedFunctor`, to the edge of the morphism that keeps this member: a map
between the fibres is associated to that edge exactly when it comes from a functor isomorphic to
this one.  This holds for every map out of the marked surfaces, every family and every member. -/
theorem isAssociatedFunctor_markedPicks_iff
    (Y : {_X : coveringClass.{w + 1}.Wide // True}) (i : Fin Y.1.fam.1)
    (G : (fibre (nerveMap (toObject.{w, w + 1, w + 1, w + 2} (markedReading 𝔾)))
        (nerveEquiv.symm Y.1) : SSet) ⟶
      fibre (nerveMap (toObject (markedReading 𝔾))) (nerveEquiv.symm (memberSingle Y i).1)) :
    IsAssociatedFunctor (nerveMap (toObject.{w, w + 1, w + 1, w + 2} (markedReading 𝔾)))
        (nerve.edgeMk (inertTo Y.1 i)) G ↔
      ∃ K : (markedReading 𝔾).obj Y ⥤ (markedReading 𝔾).obj (memberSingle Y i),
        Nonempty (K ≅ markedPicks 𝔾 Y ⋙ Pi.eval _ i) ∧ G = onFibres (markedReading 𝔾) K :=
  isAssociatedFunctor_iff (markedReading 𝔾) (X := Y) (Y := memberSingle Y i) (inertTo Y.1 i) G

end MarkedPicks

end Published2.Links.FactorizationHomology

end
