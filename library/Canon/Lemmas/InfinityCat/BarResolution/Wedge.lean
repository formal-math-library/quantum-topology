/-
The wedge of an interval with an order that has a least element.
-/
import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.LeftModuleObject
import Canon.InfinityCat.SplitSimplicialObject
import Mathlib.CategoryTheory.Widesubcategory

/-!
# The indexing of the bar resolution

An interval `[n]` and an order `[k]` with least element `0` have a wedge `[n + k]`, glued at `n`
and `0`, in which `[n]` is an initial interval.  It is functorial in both when the maps of the
second variable send only the least element to the least element; for a fixed `[n]` it is
functorial in all maps that keep the least element.  The first kind of map makes `BotDelta` the
augmented simplex category, so a module `G` gives an augmented simplicial family
`(n, k) ↦ G [n + k]` which splits for fixed `n` (compare Lurie, *Higher algebra*, Example 4.7.3.5
and Proposition 4.7.3.14).

## Main definitions

* `InfinityCat.AugBotDelta`: the maps of `BotDelta` that send only the least element to it, with
  `InfinityCat.AugBotDelta.ofDelta`, `InfinityCat.AugBotDelta.augmentation`.
* `InfinityCat.BarWedge.functor`, `InfinityCat.BarWedge.toFst`: the wedge and the inclusion of
  the interval, as morphisms of `Δᵒᵖ`.
* `InfinityCat.BarWedge.atFst`, `InfinityCat.BarWedge.atFstTo`: the same at a fixed interval.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace BotDelta

/-- The maps that send only the least element to the least element. -/
def reflectsBot : MorphismProperty BotDelta.{u} :=
  fun X _ f => ∀ i : Fin ((X.toDeltaN.shape 0).len + 1), i ≠ 0 → (f.1 0).toOrderHom i ≠ 0

instance : reflectsBot.{u}.IsMultiplicative where
  id_mem _ _ hi := hi
  comp_mem _ _ hf hg i hi := hg _ (hf i hi)

end BotDelta

/-- The augmented simplex category, inside `BotDelta`. -/
abbrev AugBotDelta : Type u := WideSubcategory BotDelta.reflectsBot.{u}

namespace AugBotDelta

/-- The inclusion into the maps that keep the least element. -/
abbrev toBot : AugBotDelta.{u} ⥤ BotDelta.{u} := wideSubcategoryInclusion _

/-- The inclusion of the simplex category. -/
def ofDelta : DeltaN.{u} 1 ⥤ AugBotDelta.{u} where
  obj X := ⟨BotDelta.addBot.obj X⟩
  map f := ⟨BotDelta.addBot.map f, fun i hi => by
    induction i using Fin.cases with
    | zero => exact absurd rfl hi
    | succ j => exact Fin.succ_ne_zero _⟩
  map_id _ := WideSubcategory.hom_ext _ (BotDelta.addBot.map_id _)
  map_comp _ _ := WideSubcategory.hom_ext _ (BotDelta.addBot.map_comp _ _)

/-- The inclusion followed by that into `BotDelta` adjoins a least element. -/
theorem ofDelta_comp_toBot : ofDelta.{u} ⋙ toBot = BotDelta.addBot :=
  rfl

/-- The augmentation: the order with one element. -/
def augmentation : AugBotDelta.{u} := ⟨ULift.up fun _ => ⦋0⦌⟩

end AugBotDelta

namespace BarWedge

section Simplex

variable {a a' a'' b b' b'' : SimplexCategory}

/-- The wedge of two maps, glued at the last element of the first source and the least element
of the second. -/
def map (f : a ⟶ a') (g : b ⟶ b') : (⦋a.len + b.len⦌ : SimplexCategory) ⟶ ⦋a'.len + b'.len⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i =>
        if h : (i : ℕ) ≤ a.len then
          ⟨f.toOrderHom ⟨i, Nat.lt_succ_of_le h⟩, by
            have := (f.toOrderHom ⟨i, Nat.lt_succ_of_le h⟩).isLt
            simp only [SimplexCategory.len_mk]
            omega⟩
        else
          ⟨a'.len + g.toOrderHom ⟨i - a.len, by have := i.isLt; simp at this; omega⟩, by
            have := (g.toOrderHom ⟨i - a.len, by have := i.isLt; simp at this; omega⟩).isLt
            simp only [SimplexCategory.len_mk]
            omega⟩
      monotone' := fun i j hij => by
        dsimp only
        have hij' : (i : ℕ) ≤ j := hij
        split_ifs with hi hj hj
        · exact Fin.le_def.2 (f.toOrderHom.monotone (Fin.mk_le_mk.2 hij'))
        · have := (f.toOrderHom ⟨i, Nat.lt_succ_of_le hi⟩).isLt
          exact Fin.le_def.2 (by simp only; omega)
        · omega
        · exact Fin.le_def.2 (Nat.add_le_add_left
            (Fin.le_def.1 (g.toOrderHom.monotone (Fin.mk_le_mk.2 (by omega)))) _) }

theorem map_of_le (f : a ⟶ a') (g : b ⟶ b') (i : Fin (a.len + b.len + 1)) (h : (i : ℕ) ≤ a.len) :
    ((map f g).toOrderHom i : ℕ) = f.toOrderHom ⟨i, Nat.lt_succ_of_le h⟩ := by
  simp [map, h]

theorem map_of_lt (f : a ⟶ a') (g : b ⟶ b') (i : Fin (a.len + b.len + 1)) (h : a.len < (i : ℕ)) :
    ((map f g).toOrderHom i : ℕ) = a'.len + g.toOrderHom ⟨i - a.len, by omega⟩ := by
  simp [map, not_le.2 h]

theorem map_id (a b : SimplexCategory) : map (𝟙 a) (𝟙 b) = 𝟙 _ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
  rcases le_or_gt (i : ℕ) a.len with h | h
  · rw [map_of_le _ _ i h]; rfl
  · rw [map_of_lt _ _ i h]
    simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
    omega

/-- Wedges compose when the second map keeps the last element or the first one reflects the
least. -/
theorem map_comp (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'')
    (hg' : g'.toOrderHom 0 = 0)
    (h : f'.toOrderHom (Fin.last _) = Fin.last _ ∨ ∀ i, i ≠ 0 → g.toOrderHom i ≠ 0) :
    map (f ≫ f') (g ≫ g') = map f g ≫ map f' g' := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  rcases le_or_gt (i : ℕ) a.len with hi | hi
  · rw [map_of_le _ _ i hi, map_of_le f' g' _ (by
      rw [map_of_le f g i hi]; exact Nat.le_of_lt_succ (Fin.isLt _))]
    exact congrArg (fun x => ((f'.toOrderHom x : Fin _) : ℕ))
      (Fin.ext (map_of_le f g i hi).symm)
  · rw [map_of_lt _ _ i hi]
    have hv := map_of_lt f g i hi
    generalize hjd : (⟨i - a.len, by
      have := i.isLt; simp only [SimplexCategory.len_mk] at this; omega⟩ : Fin (b.len + 1)) = j
      at hv ⊢
    change a''.len + ((g'.toOrderHom (g.toOrderHom j) : Fin _) : ℕ) = _
    by_cases hj : g.toOrderHom j = 0
    · have hv' : ((map f g).toOrderHom i : ℕ) = a'.len := by rw [hv, hj]; rfl
      rw [map_of_le f' g' _ hv'.le, hj, hg']
      rcases h with h | h
      · rw [show (⟨((map f g).toOrderHom i : ℕ), Nat.lt_succ_of_le hv'.le⟩ : Fin (a'.len + 1)) =
          Fin.last _ from Fin.ext hv', h]
        rfl
      · refine absurd hj (h j fun h0 => ?_)
        have : (i : ℕ) - a.len = 0 := congrArg Fin.val (hjd.trans h0)
        omega
    · have h0 : 0 < (g.toOrderHom j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 hj)
      rw [map_of_lt f' g' _ (by omega)]
      congr 2
      exact congrArg g'.toOrderHom (Fin.ext (by simp only [hv]; omega))

/-- The inclusion of the interval into the wedge. -/
def inl (a b : SimplexCategory) : a ⟶ ⦋a.len + b.len⦌ :=
  SimplexCategory.Hom.mk
    ⟨Fin.castLE (by simp), fun _ _ h => h⟩

theorem inl_naturality (f : a ⟶ a') (g : b ⟶ b') : f ≫ inl a' b' = inl a b ≫ map f g := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  rw [map_of_le f g _ (Nat.le_of_lt_succ i.isLt)]
  rfl

/-- The inclusion of the interval is inert. -/
theorem isInertMap_inl (a b : SimplexCategory) : IsInertMap (inl a b) :=
  fun i => (Nat.zero_add (i : ℕ)).symm

/-- The wedge of an inert map keeping the last element with an identity is one. -/
theorem isInertMap_map_id (f : a ⟶ a') (hf : IsInertMap f)
    (hlast : f.toOrderHom (Fin.last _) = Fin.last _) (b : SimplexCategory) :
    IsInertMap (map f (𝟙 b)) ∧ (map f (𝟙 b)).toOrderHom (Fin.last _) = Fin.last _ := by
  have key : ∀ i : Fin (a.len + b.len + 1),
      ((map f (𝟙 b)).toOrderHom i : ℕ) = (f.toOrderHom 0 : ℕ) + i := fun i => by
    rcases le_or_gt (i : ℕ) a.len with h | h
    · rw [map_of_le _ _ i h]
      exact hf _
    · rw [map_of_lt _ _ i h]
      have h2 := hf (Fin.last _)
      rw [hlast] at h2
      simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq, Fin.val_last] at h2 ⊢
      omega
  refine ⟨fun i => ?_, Fin.ext ?_⟩
  · rw [key i, key 0]; simp
  · rw [key]
    have h2 := hf (Fin.last _)
    rw [hlast] at h2
    simp only [Fin.val_last, SimplexCategory.len_mk] at h2 ⊢
    omega

end Simplex

/-- The wedge of an object of `Δ¹` and one of `BotDelta`. -/
def obj (X : DeltaN.{u} 1) (Y : BotDelta.{u}) : DeltaN.{u} 1 :=
  DeltaN.of fun k => ⦋(X.shape k).len + (Y.toDeltaN.shape k).len⦌

/-- The wedge of two morphisms. -/
def hom {X X' : DeltaN.{u} 1} {Y Y' : BotDelta.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    obj X Y ⟶ obj X' Y' :=
  fun k => map (f k) (g.1 k)

theorem hom_id (X : DeltaN.{u} 1) (Y : BotDelta.{u}) : hom (𝟙 X) (𝟙 Y) = 𝟙 _ :=
  funext fun _ => map_id _ _

theorem hom_comp {X X' X'' : DeltaN.{u} 1} {Y Y' Y'' : BotDelta.{u}} (f : X ⟶ X')
    (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
    (h : (f' 0).toOrderHom (Fin.last _) = Fin.last _ ∨ BotDelta.reflectsBot g) :
    hom (f ≫ f') (g ≫ g') = hom f g ≫ hom f' g' := funext fun k => by
  obtain rfl := Subsingleton.elim k 0
  exact map_comp _ _ _ _ g'.2 h

/-- The inclusion of the interval, as a morphism of `Δ¹`. -/
def inlHom (X : DeltaN.{u} 1) (Y : BotDelta.{u}) : X ⟶ obj X Y :=
  fun k => inl (X.shape k) (Y.toDeltaN.shape k)

theorem inlHom_naturality {X X' : DeltaN.{u} 1} {Y Y' : BotDelta.{u}} (f : X ⟶ X')
    (g : Y ⟶ Y') : f ≫ inlHom X' Y' = inlHom X Y ≫ hom f g :=
  funext fun _ => inl_naturality _ _

/-- The wedge, contravariant in both variables. -/
def functor : (DeltaN.{u} 1)ᵒᵖ × AugBotDelta.{u}ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ where
  obj c := op (obj c.1.unop c.2.unop.obj)
  map m := (hom m.1.unop m.2.unop.hom).op
  map_id _ := congrArg Quiver.Hom.op (hom_id _ _)
  map_comp _ m' := congrArg Quiver.Hom.op (hom_comp _ _ _ _ (Or.inr m'.2.unop.property))

/-- From the wedge back to the interval. -/
def toFst : functor.{u} ⟶ CategoryTheory.Prod.fst _ _ where
  app c := (inlHom c.1.unop c.2.unop.obj).op
  naturality _ _ m := congrArg Quiver.Hom.op (inlHom_naturality m.1.unop m.2.unop.hom).symm

/-- The wedge at a fixed interval, functorial in every map keeping the least element. -/
def atFst (X : (DeltaN.{u} 1)ᵒᵖ) : BotDelta.{u}ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ where
  obj Y := op (obj X.unop Y.unop)
  map g := (hom (𝟙 _) g.unop).op
  map_id _ := congrArg Quiver.Hom.op (hom_id _ _)
  map_comp _ _ := congrArg Quiver.Hom.op
    ((congrArg (fun φ => hom φ _) (Category.id_comp (𝟙 X.unop)).symm).trans
      (hom_comp _ _ _ _ (Or.inl rfl)))

/-- From the wedge at a fixed interval back to it. -/
def atFstTo (X : (DeltaN.{u} 1)ᵒᵖ) : atFst X ⟶ (Functor.const _).obj X where
  app Y := (inlHom X.unop Y.unop).op
  naturality _ _ g := congrArg Quiver.Hom.op (inlHom_naturality (𝟙 X.unop) g.unop).symm

/-- The wedge with the augmentation is the interval. -/
theorem sectL_comp_functor :
    CategoryTheory.Prod.sectL (DeltaN.{u} 1)ᵒᵖ (op AugBotDelta.augmentation.{u}) ⋙ functor = 𝟭 _ :=
  Functor.hext (fun _ => rfl) fun X X' m => heq_of_eq <| by
    refine congrArg Quiver.Hom.op (funext fun k => ?_)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
    exact map_of_le _ _ i (Nat.le_of_lt_succ i.isLt)

/-- At the augmentation the inclusion of the interval is the identity. -/
theorem toFst_app_augmentation (X : (DeltaN.{u} 1)ᵒᵖ) :
    toFst.app (X, op AugBotDelta.augmentation.{u}) = 𝟙 X :=
  rfl

/-- The inclusion of the interval is inert. -/
theorem isInert_inlHom (X : DeltaN.{u} 1) (Y : BotDelta.{u}) : DeltaN.IsInert (inlHom X Y) :=
  fun _ => isInertMap_inl _ _

/-- The wedge of a last vertex inclusion with an identity is one. -/
theorem isInert_hom_id {X X' : DeltaN.{u} 1} (f : X ⟶ X') (hf : DeltaN.IsInert f)
    (hlast : (f 0).toOrderHom (Fin.last _) = Fin.last _) (Y : BotDelta.{u}) :
    DeltaN.IsInert (hom f (𝟙 Y)) ∧
      ((hom f (𝟙 Y)) 0).toOrderHom (Fin.last _) = Fin.last _ := by
  refine ⟨fun k => ?_, (isInertMap_map_id _ (hf 0) hlast _).2⟩
  obtain rfl := Subsingleton.elim k 0
  exact (isInertMap_map_id _ (hf 0) hlast _).1

end BarWedge

end InfinityCat
