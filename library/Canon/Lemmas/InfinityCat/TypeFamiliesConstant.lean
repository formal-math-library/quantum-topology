/-
Constant families of types along a functor to pointed finite sets.
-/
import Canon.Lemmas.InfinityCat.TypeFamiliesRelativeTensor
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Constant families in the types with disjoint union

In a pullback of the symmetric monoidal infinity-category of finite families of types along
the nerve of a functor `Φ` to pointed finite sets, a type `W` gives a constant map over the
nerve of every functor to the base: an object goes to the family with one copy of `W` for each
point.  It sends to coCartesian edges the morphisms that `Φ` sends to maps under which every
point has exactly one preimage.  Pushed forward along a cocone of the base whose vertex has
one point, it gives the diagram of the disjoint unions of the copies of `W`; the colimit of
this diagram is `W` as soon as the points are connected by the morphisms of the diagram.  So
the tensor product of copies of `W` over `W` is `W`, where the plain tensor product is the
disjoint union of the copies.

## Main definitions and results

* `InfinityCat.TypeFam.constFam`, `InfinityCat.TypeFam.constMap`: the constant family and the
  constant map at a type.
* `InfinityCat.TypeFam.isCoCartesianEdge_constMap`: the coCartesian edges of a constant map.
* `InfinityCat.TypeFam.exists_prism_constFam`: the pushforward of a constant map along a
  cocone and its colimit.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace TypeFam

section Const

variable {B : Type 1} [Category.{0} B] (Φ : B ⥤ FinPtd.{1}) (W : Type)

/-- The constant family at a type `W` along a functor `Φ` to pointed finite sets: an object
`b` goes to the family with one copy of `W` for each point of `Φ b`, and a morphism `f` to the
partial map that sends the copy of index `i` identically to the copy of index `Φ f i`. -/
def constFam : B ⥤ TypeFam where
  obj b := ⟨(Φ.obj b).card, fun _ => W⟩
  map f := ⟨(Φ.map f, fun x => (Φ.map f x.1).map fun i => ⟨i, x.2⟩), fun x => by
    rw [Option.map_map]
    exact Option.map_id'⟩
  map_id b := hom_ext (Φ.map_id b) (funext fun x => by
    change ((Φ.map (𝟙 b)) x.1).map _ = some x
    rw [Φ.map_id]
    rfl)
  map_comp f g := hom_ext (Φ.map_comp f g) (funext fun x => by
    change ((Φ.map (f ≫ g)) x.1).map _ =
      ((Φ.map f x.1).map fun i => (⟨i, x.2⟩ : Σ _ : Fin (Φ.obj _).card, W)).bind
        fun y => (Φ.map g y.1).map fun i => (⟨i, y.2⟩ : Σ _ : Fin (Φ.obj _).card, W)
    rw [Φ.map_comp]
    change ((Φ.map f x.1).bind (Φ.map g)).map _ = _
    cases Φ.map f x.1 <;> rfl)

end Const

section Lift

variable {B : Type 1} [Category.{0} B] {Φ : B ⥤ FinPtd.{1}} {C : SSet.{1}}
  {t : C ⟶ nerve TypeFam} {p : C ⟶ nerve B} (sq : IsPullback t p proj (nerveMap Φ)) (W : Type)
  {J : Type 1} [Category.{0} J] (U : J ⥤ B)

/-- The constant map at a type `W` into a pullback of the finite families of types along the
nerve of `Φ`, over the nerve of a functor `U`: it sends an object `j` to the family with one
copy of `W` for each point of `Φ (U j)`. -/
noncomputable def constMap : nerve J ⟶ C :=
  sq.lift (nerveMap (U ⋙ constFam Φ W)) (nerveMap U) rfl

/-- The constant map, followed by the projection to the finite families of types, is the nerve
of the constant family. -/
theorem constMap_fst : constMap sq W U ≫ t = nerveMap (U ⋙ constFam Φ W) :=
  sq.lift_fst _ _ _

/-- The constant map lies over the nerve of `U`. -/
theorem constMap_snd : constMap sq W U ≫ p = nerveMap U :=
  sq.lift_snd _ _ _

/-- The constant map sends the edge of a morphism `f` to a coCartesian edge as soon as every
point of the target of `Φ (U f)` is the image of exactly one point. -/
theorem isCoCartesianEdge_constMap {j j' : J} (f : j ⟶ j')
    (hf : ∀ y : Fin (Φ.obj (U.obj j')).card, ∃! x, Φ.map (U.map f) x = some y) :
    IsCoCartesianEdge p ((constMap sq W U).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  apply IsCoCartesianEdge.of_isPullback sq
  have h1 : t.app _ ((constMap sq W U).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((constFam Φ W).map (U.map f)) :=
    (congrArg (fun φ : nerve J ⟶ nerve TypeFam => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
      (constMap_fst sq W U)).trans (nerveMap_app_mk₁ (U ⋙ constFam Φ W) f)
  rw [h1]
  refine isCoCartesianEdge_of_bijective _ fun y => ?_
  obtain ⟨i', w⟩ := y
  obtain ⟨i, hi, hi'⟩ := hf i'
  refine ⟨⟨i, w⟩, ?_, ?_⟩
  · change (Φ.map (U.map f) i).map _ = _
    rw [hi]
    rfl
  · rintro ⟨i₂, w₂⟩ h
    change (Φ.map (U.map f) i₂).map (fun i' => (⟨i', w₂⟩ : Σ _ : Fin (Φ.obj _).card, W)) =
      some ⟨i', w⟩ at h
    cases h2 : Φ.map (U.map f) i₂ with
    | none =>
      rw [h2] at h
      exact absurd h (by simp)
    | some i₃ =>
      rw [h2] at h
      have h3 := Option.some.inj h
      obtain rfl : i₃ = i' := congrArg Sigma.fst h3
      obtain rfl : w₂ = w := eq_of_heq (Sigma.mk.inj h3).2
      rw [hi' i₂ h2]

/-- The constant map sends the vertex of an object `j` to the constant family at `U j`. -/
theorem constMap_app_symm (j : J) :
    t.app (op ⦋0⦌) ((constMap sq W U).app (op ⦋0⦌) (nerveEquiv.symm j)) =
      nerveEquiv.symm ((constFam Φ W).obj (U.obj j)) :=
  (congrArg (fun φ : nerve J ⟶ nerve TypeFam => φ.app (op ⦋0⦌) (nerveEquiv.symm j))
    (constMap_fst sq W U)).trans (nerveMap_app_mk₀ (U ⋙ constFam Φ W) j)

/-- The constant map over `U`, restricted along the nerve of a functor `V`, is the constant
map over the composite of `V` and `U`. -/
theorem nerveMap_comp_constMap {J' : Type 1} [Category.{0} J'] (V : J' ⥤ J) :
    nerveMap V ≫ constMap sq W U = constMap sq W (V ⋙ U) := by
  apply sq.hom_ext
  · rw [Category.assoc, constMap_fst, constMap_fst]
    rfl
  · rw [Category.assoc, constMap_snd, constMap_snd]
    rfl

end Lift

section Prism

variable {B : Type 1} [Category.{0} B] {Φ : B ⥤ FinPtd.{1}} (W : Type)
  {J : Type 1} [Category.{0} J] {F : J ⥤ B} (c : Cocone F)
  (htot : ∀ j x, (Φ.map (c.ι.app j) x).isSome)

include htot in
/-- If `Φ` sends the legs of a cocone to maps that keep all points, it sends the morphisms of
the diagram to maps that keep all points. -/
theorem isSome_map_of_forall_isSome {j j' : J} (f : j ⟶ j') (x : Fin (Φ.obj (F.obj j)).card) :
    (Φ.map (F.map f) x).isSome := by
  have h := htot j x
  rw [← c.w f, Φ.map_comp] at h
  change ((Φ.map (F.map f) x).bind _).isSome at h
  cases hx : Φ.map (F.map f) x with
  | none =>
    rw [hx] at h
    exact absurd h (by simp)
  | some y => rfl

/-- The functor of the points of the values of `Φ` on a diagram all of whose morphisms go to
maps that keep all points. -/
def points : J ⥤ Type where
  obj j := Fin (Φ.obj (F.obj j)).card
  map f := ↾fun x => (Φ.map (F.map f) x).get (isSome_map_of_forall_isSome c htot f x)
  map_id j := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply Option.some_injective
    change some ((Φ.map (F.map (𝟙 j)) x).get _) = some x
    rw [Option.some_get, F.map_id, Φ.map_id]
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply Option.some_injective
    change some ((Φ.map (F.map (f ≫ g)) x).get _) =
      some ((Φ.map (F.map g) ((Φ.map (F.map f) x).get _)).get _)
    rw [Option.some_get, Option.some_get, F.map_comp, Φ.map_comp]
    change (Φ.map (F.map f) x).bind (Φ.map (F.map g)) = _
    conv_lhs => rw [← Option.some_get (isSome_map_of_forall_isSome c htot f x)]
    rfl

/-- The value of `Φ` at a morphism of the diagram is given by the functor of points. -/
theorem map_eq_some_points {j j' : J} (f : j ⟶ j') (x : Fin (Φ.obj (F.obj j)).card) :
    Φ.map (F.map f) x = some ((points c htot).map f x) :=
  (Option.some_get _).symm

/-- The diagram of tuples of types whose members at `j` are all the product of the set of
points of `Φ (F j)` with `W`: the disjoint union of the copies of `W` in the constant family
at `j`. -/
def pointsFam : J ⥤ (Fin (Φ.obj c.pt).card → Type) where
  obj j := fun _ => (points c htot).obj j × W
  map f := fun _ => ↾(Prod.map ((points c htot).map f) id)
  map_id j := by
    funext i
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change Prod.map ((points c htot).map (𝟙 j)) id x = x
    rw [(points c htot).map_id]
    rfl
  map_comp f g := by
    funext i
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change Prod.map ((points c htot).map (f ≫ g)) id x =
      Prod.map ((points c htot).map g) id (Prod.map ((points c htot).map f) id x)
    rw [(points c htot).map_comp]
    rfl

/-- The cocone under the diagram of the disjoint unions of copies of `W` with vertex the
tuple constant at `W`: its legs forget the points. -/
def pointsCocone : Cocone (pointsFam W c htot) where
  pt := fun _ => W
  ι :=
    { app := fun j _ => ↾Prod.snd
      naturality := fun j j' f => by
        funext i
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        rfl }

/-- The cocone of the disjoint unions of copies of `W` is a colimit cocone as soon as any two
points of the values of `Φ` on the diagram are related by a chain of morphisms of the
diagram. -/
def isColimitPointsCocone (j₀ : J) (x₀ : Fin (Φ.obj (F.obj j₀)).card)
    (hconn : ∀ y : Σ j, Fin (Φ.obj (F.obj j)).card,
      Relation.EqvGen (fun y z : Σ j, Fin (Φ.obj (F.obj j)).card =>
        ∃ f : y.1 ⟶ z.1, Φ.map (F.map f) y.2 = some z.2) y ⟨j₀, x₀⟩) :
    IsColimit (pointsCocone W c htot) where
  desc s := fun i => ↾fun w => s.ι.app j₀ i (x₀, w)
  fac s j := by
    funext i
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨x, w⟩ := x
    change s.ι.app j₀ i (x₀, w) = s.ι.app j i (x, w)
    have key : ∀ y z : Σ j, Fin (Φ.obj (F.obj j)).card,
        Relation.EqvGen (fun y z : Σ j, Fin (Φ.obj (F.obj j)).card =>
          ∃ f : y.1 ⟶ z.1, Φ.map (F.map f) y.2 = some z.2) y z →
        s.ι.app y.1 i (y.2, w) = s.ι.app z.1 i (z.2, w) := by
      intro y z h
      induction h with
      | rel y z h =>
        obtain ⟨f, hf⟩ := h
        have h1 : (points c htot).map f y.2 = z.2 :=
          Option.some_injective _ ((map_eq_some_points c htot f y.2).symm.trans hf)
        have h2 : ((pointsFam W c htot).map f i ≫ s.ι.app z.1 i :
            (points c htot).obj y.1 × W ⟶ s.pt i) = s.ι.app y.1 i :=
          (congrFun (s.ι.naturality f) i).trans (congrFun (Category.comp_id (s.ι.app y.1)) i)
        have h3 := ConcreteCategory.congr_hom h2 ((y.2, w) : (points c htot).obj y.1 × W)
        change s.ι.app z.1 i ((points c htot).map f y.2, w) = s.ι.app y.1 i (y.2, w) at h3
        rw [← h3, h1]
      | refl y => rfl
      | symm y z _ ih => exact ih.symm
      | trans y z u _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (key ⟨j, x⟩ ⟨j₀, x₀⟩ (hconn ⟨j, x⟩)).symm
  uniq s m hm := by
    funext i
    refine ConcreteCategory.hom_ext _ _ fun (w : W) => ?_
    have h2 : ((pointsCocone W c htot).ι.app j₀ i ≫ m i :
        (points c htot).obj j₀ × W ⟶ s.pt i) = s.ι.app j₀ i := congrFun (hm j₀) i
    exact ConcreteCategory.congr_hom h2 ((x₀, w) : (points c htot).obj j₀ × W)

/-- The morphism from the constant family at `j` to the family of its disjoint unions, over
the image under `Φ` of the leg of the cocone at `j`: a point of the copy of `W` of index `x`
goes to itself, marked by `x`. -/
def toPointsHom (j : J) :
    (F ⋙ constFam Φ W).obj j ⟶ (pointsFam W c htot ⋙ fam (Φ.obj c.pt).card).obj j :=
  ⟨(Φ.map (c.ι.app j), fun y => (Φ.map (c.ι.app j) y.1).map fun i => ⟨i, (y.1, y.2)⟩),
    fun y => by
      change ((Φ.map (c.ι.app j) y.1).map _).map Sigma.fst = Φ.map (c.ι.app j) y.1
      cases Φ.map (c.ι.app j) y.1 <;> rfl⟩

/-- The morphisms from the constant families to the families of their disjoint unions form a
natural transformation. -/
def toPoints : F ⋙ constFam Φ W ⟶ pointsFam W c htot ⋙ fam (Φ.obj c.pt).card where
  app j := toPointsHom W c htot j
  naturality j j' f := by
    have hw : ∀ x, Φ.map (c.ι.app j) x = Φ.map (c.ι.app j') ((points c htot).map f x) := by
      intro x
      rw [← c.w f, Φ.map_comp]
      change (Φ.map (F.map f) x).bind (Φ.map (c.ι.app j')) = _
      rw [map_eq_some_points c htot f x]
      rfl
    refine hom_ext (funext fun x => ?_) (funext fun y => ?_)
    · change (Φ.map (F.map f) x).bind (Φ.map (c.ι.app j')) = (Φ.map (c.ι.app j) x).bind some
      rw [map_eq_some_points c htot f x, hw x, Option.bind_fun_some]
      rfl
    · obtain ⟨x, w⟩ := y
      change Fin (Φ.obj (F.obj j)).card at x
      change W at w
      change ((Φ.map (F.map f) x).map fun i => (⟨i, w⟩ : Σ _ : Fin (Φ.obj _).card, W)).bind
          (fun y => (Φ.map (c.ι.app j') y.1).map fun i =>
            (⟨i, (y.1, y.2)⟩ : Σ _ : Fin (Φ.obj c.pt).card, (points c htot).obj j' × W)) =
        ((Φ.map (c.ι.app j) x).map fun i =>
            (⟨i, (x, w)⟩ : Σ _ : Fin (Φ.obj c.pt).card, (points c htot).obj j × W)).bind
          fun z => some ⟨z.1, ((points c htot).map f z.2.1, z.2.2)⟩
      rw [map_eq_some_points c htot f x, hw x]
      change (Φ.map (c.ι.app j') ((points c htot).map f x)).map (fun i =>
        (⟨i, ((points c htot).map f x, w)⟩ :
          Σ _ : Fin (Φ.obj c.pt).card, (points c htot).obj j' × W)) = _
      cases Φ.map (c.ι.app j') ((points c htot).map f x) <;> rfl

/-- The partial map of the morphism from the constant family at `j` to the family of its
disjoint unions is a bijection onto the disjoint union of the target, when `Φ` sends the
vertex of the cocone to `⟨1⟩`. -/
theorem existsUnique_toPointsHom (h₁ : (Φ.obj c.pt).card = 1) (j : J)
    (z : ((pointsFam W c htot ⋙ fam (Φ.obj c.pt).card).obj j).total) :
    ∃! y, (toPointsHom W c htot j).1.2 y = some z := by
  obtain ⟨i, x, w⟩ := z
  change Fin (Φ.obj c.pt).card at i
  change Fin (Φ.obj (F.obj j)).card at x
  change W at w
  have hsub : ∀ i' : Fin (Φ.obj c.pt).card, i' = i := fun i' =>
    Fin.ext (by have := i'.2; have := i.2; omega)
  refine ⟨⟨x, w⟩, ?_, ?_⟩
  · obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.1 (htot j x)
    change (Φ.map (c.ι.app j) x).map _ = _
    rw [hi', hsub i']
    rfl
  · rintro ⟨x', w'⟩ h
    change Fin (Φ.obj (F.obj j)).card at x'
    change W at w'
    change (Φ.map (c.ι.app j) x').map (fun i =>
      (⟨i, (x', w')⟩ : Σ _ : Fin (Φ.obj c.pt).card, (points c htot).obj j × W)) =
        some ⟨i, (x, w)⟩ at h
    cases h2 : Φ.map (c.ι.app j) x' with
    | none =>
      rw [h2] at h
      exact absurd h (by simp)
    | some i₃ =>
      rw [h2] at h
      have h3 := eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      rfl

/-- The prism of the morphisms to the families of disjoint unions and of the legs of their
cocone lies over the image under `Φ` of the prism of the legs of `c` and the identity. -/
theorem prismFunctor_toPoints_comp_index :
    prismFunctor (toPoints W c htot)
        ((fam (Φ.obj c.pt).card).mapCocone (pointsCocone W c htot)).ι ⋙ index =
      prismFunctor c.ι (𝟙 ((Functor.const J).obj c.pt)) ⋙ Φ := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases i <;> rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
    have hid : (some : Fin (Φ.obj c.pt).card → Option (Fin (Φ.obj c.pt).card)) =
        Φ.map (𝟙 c.pt ≫ 𝟙 c.pt) := by
      rw [Category.comp_id, Φ.map_id]
      rfl
    fin_cases i <;> fin_cases i'
    · refine heq_of_eq ?_
      change Φ.map (F.map g) = Φ.map (𝟙 (F.obj j) ≫ F.map g)
      rw [Category.id_comp]
    · refine heq_of_eq ?_
      change (fun i => (Φ.map (c.ι.app j) i).bind some) = Φ.map (c.ι.app j ≫ 𝟙 c.pt)
      exact (funext fun i => Option.bind_fun_some _).trans
        (congrArg (fun φ : F.obj j ⟶ c.pt => Φ.map φ) (Category.comp_id (c.ι.app j)).symm)
    · refine heq_of_eq ?_
      change (fun i => ((Φ.map (c.ι.app j) i).bind some).bind some) =
        Φ.map ((c.ι.app j ≫ 𝟙 c.pt) ≫ 𝟙 c.pt)
      exact (funext fun i => (Option.bind_fun_some _).trans (Option.bind_fun_some _)).trans
        (congrArg (fun φ : F.obj j ⟶ c.pt => Φ.map φ)
          ((Category.comp_id _).trans (Category.comp_id (c.ι.app j))).symm)
    · exact absurd (show (1 : Fin 3) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq hid
    · exact heq_of_eq hid
    · exact absurd (show (2 : Fin 3) ≤ 0 from leOfHom f) (by decide)
    · exact absurd (show (2 : Fin 3) ≤ 1 from leOfHom f) (by decide)
    · exact heq_of_eq hid

end Prism

section Main

variable {B : Type 1} [Category.{0} B] {Φ : B ⥤ FinPtd.{1}} {C : SSet.{1}}
  {t : C ⟶ nerve TypeFam} {p : C ⟶ nerve B} (sq : IsPullback t p proj (nerveMap Φ)) (W : Type)
  {J : Type 1} [Category.{0} J] {F : J ⥤ B} (c : Cocone F)
  (htot : ∀ j x, (Φ.map (c.ι.app j) x).isSome)

/-- The morphisms to the families of disjoint unions followed by the legs of their cocone are
the images of the legs of `c` under the constant family. -/
theorem toPoints_comp_mapCocone_ι :
    toPoints W c htot ≫ ((fam (Φ.obj c.pt).card).mapCocone (pointsCocone W c htot)).ι =
      ((constFam Φ W).mapCocone c).ι := by
  ext j
  refine hom_ext (funext fun x => ?_) (funext fun y => ?_)
  · exact Option.bind_fun_some _
  · obtain ⟨x, w⟩ := y
    change Fin (Φ.obj (F.obj j)).card at x
    change W at w
    change ((Φ.map (c.ι.app j) x).map fun i =>
        (⟨i, (x, w)⟩ : Σ _ : Fin (Φ.obj c.pt).card, (points c htot).obj j × W)).bind
      (fun z => some (⟨z.1, z.2.2⟩ : Σ _ : Fin (Φ.obj c.pt).card, W)) =
      (Φ.map (c.ι.app j) x).map fun i => ⟨i, w⟩
    cases Φ.map (c.ι.app j) x <;> rfl

/-- The functor of the identity transformation of a constant functor is constant. -/
theorem transformationFunctor_id_const (b : B) :
    transformationFunctor (𝟙 ((Functor.const J).obj b)) = (Functor.const (Fin 2 × J)).obj b := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases i <;> rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases i'
    · exact heq_of_eq (Category.comp_id _)
    · exact heq_of_eq (Category.comp_id _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq (Category.comp_id _)

/-- The map of the identity transformation of a constant functor is constant. -/
theorem nerveHomotopy_id_const (b : B) :
    nerveHomotopy (𝟙 ((Functor.const J).obj b)) = SSet.const (nerveEquiv.symm b) :=
  (congrArg (prismMap J 1 ≫ ·) ((congrArg nerveMap (transformationFunctor_id_const b)).trans
    (nerveMap_const b))).trans (comp_const _ _)

/-- The nerve of `Φ` sends the vertex of an object `b` to the vertex of `Φ b`. -/
theorem nerveMap_app_symm (b : B) :
    (nerveMap Φ).app (op ⦋0⦌) (nerveEquiv.symm b) = NFin.pt (Φ.obj b).card := by
  unfold NFin.pt
  erw [nerveMap_app_mk₀]
  rfl

include sq in
/-- **The constant algebra at a type, pushed forward along a cocone.**  In a pullback of the
finite families of types along the nerve of `Φ`, let `c` be a cocone in the base whose vertex
`Φ` sends to `⟨1⟩` and whose legs `Φ` sends to maps that keep all points.  Then there is a map
`G` on the product with `Δ[2]` whose face opposite to the vertex `1` is the image of the cocone
under the constant family at `W`, whose face opposite to the vertex `2` consists of coCartesian
edges over the legs of `c`, and whose face opposite to the vertex `0` is a cocone `h` in the
fibre over the vertex of `c`: the cocone of the disjoint unions of the copies of `W`, with
vertex `W`.  If any two points of the values of `Φ` on the diagram are related by a chain of
morphisms of the diagram, `h` is a colimit cocone. -/
theorem exists_prism_constFam (h₁ : (Φ.obj c.pt).card = 1) (j₀ : J)
    (x₀ : Fin (Φ.obj (F.obj j₀)).card)
    (hconn : ∀ y : Σ j, Fin (Φ.obj (F.obj j)).card,
      Relation.EqvGen (fun y z : Σ j, Fin (Φ.obj (F.obj j)).card =>
        ∃ f : y.1 ⟶ z.1, Φ.map (F.map f) y.2 = some z.2) y ⟨j₀, x₀⟩) :
    ∃ (G : nerve J ⊗ Δ[2] ⟶ C)
      (h : nerve J ⊗ Δ[1] ⟶ (fibre p (nerveEquiv.symm c.pt) : SSet.{1}))
      (x : (fibre p (nerveEquiv.symm c.pt) : SSet.{1}) _⦋0⦌),
      (nerve J ◁ stdSimplex.δ 1) ≫ G ≫ t = nerveCocone ((constFam Φ W).mapCocone c) ∧
      (nerve J ◁ stdSimplex.δ 1) ≫ G ≫ p = nerveCocone c ∧
      (∀ j, IsCoCartesianEdge p (yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
          (nerve J ◁ stdSimplex.δ 2) ≫ G)) ∧
        p.app _ (yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
          (nerve J ◁ stdSimplex.δ 2) ≫ G)) = ComposableArrows.mk₁ (c.ι.app j)) ∧
      (nerve J ◁ stdSimplex.δ 0) ≫ G = h ≫ (fibre p (nerveEquiv.symm c.pt)).ι ∧
      h ≫ (fibre p (nerveEquiv.symm c.pt)).ι ≫ t =
        nerveCocone ((fam (Φ.obj c.pt).card).mapCocone (pointsCocone W c htot)) ∧
      IsColimitCocone h x ∧
      t.app (op ⦋0⦌) x.1 = nerveEquiv.symm ((fam (Φ.obj c.pt).card).obj fun _ => W) := by
  let G : nerve J ⊗ Δ[2] ⟶ C := sq.lift
    (nervePrism (toPoints W c htot)
      ((fam (Φ.obj c.pt).card).mapCocone (pointsCocone W c htot)).ι)
    (nervePrism c.ι (𝟙 ((Functor.const J).obj c.pt)))
    (congrArg (fun X => prismMap J 2 ≫ nerveMap X) (prismFunctor_toPoints_comp_index W c htot))
  have hGt : G ≫ t = nervePrism (toPoints W c htot)
      ((fam (Φ.obj c.pt).card).mapCocone (pointsCocone W c htot)).ι := sq.lift_fst _ _ _
  have hGp : G ≫ p = nervePrism c.ι (𝟙 ((Functor.const J).obj c.pt)) := sq.lift_snd _ _ _
  have h0p : ((nerve J ◁ stdSimplex.δ 0) ≫ G) ≫ p = const (nerveEquiv.symm c.pt) := by
    rw [Category.assoc, hGp, δ_zero_nervePrism]
    exact nerveHomotopy_id_const c.pt
  have h0t : ((nerve J ◁ stdSimplex.δ 0) ≫ G) ≫ t =
      nerveCocone ((fam (Φ.obj c.pt).card).mapCocone (pointsCocone W c htot)) := by
    rw [Category.assoc, hGt, δ_zero_nervePrism]
    rfl
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (nerveMap_app_symm c.pt)
  let h : nerve J ⊗ Δ[1] ⟶ (fibre p (nerveEquiv.symm c.pt) : SSet.{1}) :=
    Subcomplex.lift ((nerve J ◁ stdSimplex.δ 0) ≫ G) (range_le_fibre p _ _ h0p)
  have hh : h ≫ (fibre p (nerveEquiv.symm c.pt)).ι = (nerve J ◁ stdSimplex.δ 0) ≫ G :=
    Subcomplex.lift_ι _ _
  have hhe : h ≫ e.hom =
      nerveCocone (pointsCocone W c htot) ≫ (fibreIso (Φ.obj c.pt).card).hom := by
    rw [← cancel_mono (fibre proj (NFin.pt (Φ.obj c.pt).card)).ι, Category.assoc, he,
      ← Category.assoc, hh, h0t, Category.assoc, fibreIso_hom_ι, nerveCocone_comp_nerveMap]
  have hcol := ((isColimitCocone_nerveCocone_iff (pointsCocone W c htot)).2
    ⟨isColimitPointsCocone W c htot j₀ x₀ hconn⟩).comp_iso (fibreIso (Φ.obj c.pt).card)
  rw [← hhe] at hcol
  have hcol' := hcol.comp_iso e.symm
  have e1 : (h ≫ e.hom) ≫ e.symm.hom = h := by simp
  rw [e1] at hcol'
  have hht : h ≫ (fibre p (nerveEquiv.symm c.pt)).ι ≫ t =
      nerveCocone ((fam (Φ.obj c.pt).card).mapCocone (pointsCocone W c htot)) := by
    rw [← Category.assoc, hh, h0t]
  obtain ⟨hx, -⟩ := id hcol'
  have hval := congrArg (fun φ : nerve J ⟶ nerve TypeFam => φ.app (op ⦋0⦌) (nerveEquiv.symm j₀))
    ((congrArg (· ≫ (fibre p (nerveEquiv.symm c.pt)).ι ≫ t) hx).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hht).trans (ι₁_nerveCocone _))))
  refine ⟨G, h, _, ?_, ?_, fun j => ⟨?_, ?_⟩, hh.symm, hht, hcol', ?_⟩
  · rw [hGt, δ_one_nervePrism, toPoints_comp_mapCocone_ι]
    rfl
  · rw [hGp, δ_one_nervePrism, Category.comp_id]
    rfl
  · apply IsCoCartesianEdge.of_isPullback sq
    have h2t : (nerve J ◁ stdSimplex.δ 2) ≫ G ≫ t = nerveHomotopy (toPoints W c htot) := by
      rw [hGt, δ_two_nervePrism]
    have ht : t.app (op ⦋1⦌) (SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
        (nerve J ◁ stdSimplex.δ 2) ≫ G)) = ComposableArrows.mk₁ ((toPoints W c htot).app j) := by
      rw [← component_nerveHomotopy (toPoints W c htot) j, ← h2t]
      rfl
    rw [ht]
    exact isCoCartesianEdge_of_bijective _ (existsUnique_toPointsHom W c htot h₁ j)
  · have h2p : (nerve J ◁ stdSimplex.δ 2) ≫ G ≫ p = nerveHomotopy c.ι := by
      rw [hGp, δ_two_nervePrism]
    rw [← component_nerveHomotopy c.ι j, ← h2p]
    rfl
  · exact ((const_app_vertex (X := nerve J) _ (nerveEquiv.symm j₀)).symm.trans
      ((congrArg (fun φ : nerve J ⟶ nerve TypeFam => φ.app (op ⦋0⦌) (nerveEquiv.symm j₀))
        (const_comp _ _)).symm.trans hval)).trans
      (const_app_vertex (X := nerve J) _ (nerveEquiv.symm j₀))

end Main

end TypeFam

end InfinityCat
