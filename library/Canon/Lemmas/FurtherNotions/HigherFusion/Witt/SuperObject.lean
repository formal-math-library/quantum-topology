import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.ChosenObjects
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.MoritaSimplex

/-!
# The objects of `Witt(sVect)` after univalification

The objects of the Morita 4-category of braided multifusion categories are, after univalification,
the linear 3-categories that each of their objects generates.  With an identification of `sVect`
with the Müger centre they form a category, and its classifying space is the realisation of the
simplicial category `Witt(sVect)`.

## Main definitions

* `HigherFusion.WittObject k`: the linear 3-categories with the identification.

## Main results

* `HigherFusion.WittContext.hasRealisation_wittObject`: the realisation of `Witt(sVect)` is their
  classifying space.
-/

universe w u v₁ u₁

open CategoryTheory HigherCat TensorCat FurtherNotions.MugerFibre
open CobordismProgram.Bisimplicial (diag isWeakEquivalence_diag_map)

namespace HigherFusion

/-- The linear 3-categories that each of their objects generates, with an identification of `sVect`
with their Müger centre: linear Gray categories on a nonempty set of objects, all of whose
1-morphisms are invertible, with a central functor from `sVect`. -/
structure WittObject (k : Type w) [Field k] where
  /-- The set of objects. -/
  index : Type
  /-- There are objects. -/
  nonempty : Nonempty index
  /-- The linear Gray category and its central functor. -/
  toCentralCat : CentralCat.{w, u} k index (SuperVec k).1
  /-- Each object generates the others, by invertible 1-morphisms. -/
  isMoritaSimplex : IsMoritaSimplex toCentralCat.toGrayCat
  /-- The central functor identifies `sVect` with the Müger centre. -/
  isNondegenerateOver (i : index) : IsNondegenerateOver k (toCentralCat.central.fn i)

namespace WittObject

variable {k : Type w} [Field k]

/-- The equivalences of these linear 3-categories: functors over `sVect` that are equivalences on
the braided categories of all objects, with any map of the sets of objects. -/
@[ext]
structure Hom (X Y : WittObject.{w, u} k) where
  /-- The map of the sets of objects. -/
  onIndex : X.index → Y.index
  /-- The functor over `sVect`. -/
  toHom : X.toCentralCat ⟶ Y.toCentralCat.reindex onIndex
  /-- It is a weak equivalence. -/
  isWeakEquivalence : CentralCat.weakEquivalences toHom

instance : Category (WittObject.{w, u} k) where
  Hom := Hom
  id X := ⟨id, 𝟙 X.toCentralCat, CentralCat.weakEquivalences.id_mem _⟩
  comp f g := ⟨g.onIndex ∘ f.onIndex, f.toHom ≫ CentralCat.reindexHom f.onIndex g.toHom,
    CentralCat.weakEquivalences.comp_mem _ _ f.isWeakEquivalence
      fun i => g.isWeakEquivalence (f.onIndex i)⟩
  id_comp f := Hom.ext rfl (heq_of_eq (Category.id_comp f.toHom))
  comp_id f := Hom.ext rfl (heq_of_eq (Category.comp_id f.toHom))
  assoc f _ _ := Hom.ext rfl (heq_of_eq (Category.assoc f.toHom _ _))

variable (k) in
/-- The set of objects. -/
def objects : WittObject.{w, u} k ⥤ Type where
  obj X := X.index
  map f := ↾f.onIndex

variable {n : ℕ} {X Y Z : WittObject.{w, u} k} {a : Fin (n + 1) → X.index}
  {b : Fin (n + 1) → Y.index} {c : Fin (n + 1) → Z.index}

/-- The restriction to finitely many objects is a simplex. -/
def restrict (a : Fin (n + 1) → X.index) : WittContext.{w, u} k n :=
  ⟨X.toCentralCat.reindex a, by
    obtain ⟨Y, hY⟩ := (exists_contextOver_iff (X.toCentralCat.reindex a)).2
      ⟨{ generates_unit i := X.isMoritaSimplex.generates_unit (a i)
         nonempty i j := X.isMoritaSimplex.nonempty (a i) (a j)
         isFiniteSemisimple := X.isMoritaSimplex.isFiniteSemisimple
         hasAdjoints := X.isMoritaSimplex.hasAdjoints
         hasDuals x := X.isMoritaSimplex.hasDuals x
         two_faithful := X.isMoritaSimplex.two_faithful
         two_dominant := X.isMoritaSimplex.two_dominant }, fun i => X.isNondegenerateOver (a i)⟩
    exact hY ▸ Y.2⟩

/-- The restriction of an equivalence to finitely many objects. -/
def restrictHom (f : X ⟶ Y) (h : f.onIndex ∘ a = b) : restrict a ⟶ restrict b :=
  match b, h with
  | _, rfl => ⟨CentralCat.reindexHom a f.toHom, fun i => f.isWeakEquivalence (a i)⟩

theorem restrictHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) (h : f.onIndex ∘ a = b) (h' : g.onIndex ∘ b = c)
    (h'' : (f ≫ g).onIndex ∘ a = c) :
    restrictHom (f ≫ g) h'' = restrictHom f h ≫ restrictHom g h' := by
  subst h h'
  rfl

variable (k) in
/-- The restriction to chosen objects. -/
def restrictChosen (n : ℕ) :
    Chosen (objects.{w, u} k) (Fin (n + 1)) ⥤ WittContext.{w, u} k n where
  obj X := restrict X.element
  map f := restrictHom f.1 (funext f.2)
  map_id _ := rfl
  map_comp f g := restrictHom_comp f.1 g.1 _ _ _

variable (k) in
/-- A simplex with all its objects. -/
def chooseAll (n : ℕ) : WittContext.{w, u} k n ⥤ Chosen (objects.{w, u} k) (Fin (n + 1)) where
  obj X :=
    have h := (exists_contextOver_iff X.1).1 ⟨X, rfl⟩
    ⟨⟨Fin (n + 1), ⟨0⟩, X.1, h.1, h.2⟩, id⟩
  map Φ := ⟨⟨id, Φ.1, Φ.2⟩, fun _ => rfl⟩

/-- Restriction to chosen objects is right adjoint to the choice of all objects. -/
def chooseAllAdjunction (n : ℕ) : chooseAll.{w, u} k n ⊣ restrictChosen k n :=
  .mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := restrictHom f.1 (funext f.2)
          invFun Φ := ⟨⟨Y.element, Φ.1, Φ.2⟩, fun _ => rfl⟩
          left_inv f := by
            obtain ⟨Y, b⟩ := Y
            obtain ⟨f, hf⟩ := f
            change ((chooseAll k n).obj X).base ⟶ Y at f
            obtain rfl : f.onIndex ∘ id = b := funext hf
            rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right f g := restrictHom_comp f.1 g.1 _ _ _ }

end WittObject

/-- The realisation of a simplicial category is weakly equivalent to `S`. -/
def SimplicialCat.HasRealisation (X : SimplicialCat.{v₁, u₁}) (S : SSet.{max v₁ u₁}) : Prop :=
  ∃ (Z : SSet) (p : Z ⟶ diag.obj (X ⋙ nerveFunctor)) (q : Z ⟶ S),
    IsWeakEquivalence p ∧ IsWeakEquivalence q

namespace WittContext

variable (k : Type u) [Field k]

/-- The restriction of linear 3-categories to chosen objects, on spaces. -/
def restrictNerve :
    chosenNerve (WittObject.objects.{u, u} k) ⟶ WittContext.{u, u} k ⋙ nerveFunctor where
  app n := nerveMap (WittObject.restrictChosen k n.unop.len)
  naturality _ _ φ := by
    have h : Chosen.reindex φ.unop.toOrderHom ⋙ WittObject.restrictChosen k _ =
        WittObject.restrictChosen k _ ⋙ reindex φ.unop.toOrderHom :=
      CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => by
        obtain ⟨Y, b⟩ := Y
        obtain ⟨f, hf⟩ := f
        change X.base ⟶ Y at f
        obtain rfl : f.onIndex ∘ X.element = b := funext hf
        rfl
    exact congrArg nerveMap h

/-- **The objects of `Witt(sVect)` after univalification**: the realisation of the simplicial
category is the classifying space of the linear 3-categories that each of their objects generates,
with an identification of `sVect` with the Müger centre. -/
theorem hasRealisation_wittObject :
    (WittContext.{u, u} k).HasRealisation (nerve (WittObject.{u, u} k)) :=
  ⟨_, diag.map (restrictNerve k), diagTo (forgetChosen (WittObject.objects k)),
    isWeakEquivalence_diag_map _ fun n =>
      isWeakEquivalence_nerveMap_of_rightAdjoint (WittObject.chooseAllAdjunction n.unop.len),
    isWeakEquivalence_forgetChosen fun X => X.nonempty⟩

end WittContext

end HigherFusion
