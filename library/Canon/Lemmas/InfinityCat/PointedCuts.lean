import Canon.InfinityCat.ModulePair
import Canon.Lemmas.InfinityCat.CommutativeModules.PointedFamily
import Canon.Lemmas.InfinityCat.SplitAugmented

/-!
# Cuts of orders with a least element

The nonempty downward-closed subsets of an order with a least element, with the full one as marked
point, form a split augmented simplicial object of the pointed finite sets with a marked point.
They are the downward-closed subsets of the order without its least element.

## Main results

* `InfinityCat.BotDelta.cuts`: the nonempty downward-closed subsets.
* `InfinityCat.BotDelta.addBot_comp_cuts`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace MarkedPointed

/-- Pointed sets with a marked point are equal if the sets and the marked points are. -/
theorem obj_ext {a b : MarkedPointed.{u}} (h : a.right = b.right) (h' : HEq a.hom b.hom) :
    a = b := by
  obtain ⟨⟨⟨⟩⟩, r, f⟩ := a
  obtain ⟨⟨⟨⟩⟩, r', f'⟩ := b
  obtain rfl : r = r' := h
  obtain rfl : f = f' := eq_of_heq h'
  rfl

/-- Morphisms between equal pointed sets with a marked point are equal if their maps are. -/
theorem heq_hom {a b a' b' : MarkedPointed.{u}} {f : a ⟶ b} {g : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (h : HEq f.right g.right) : HEq f g := by
  subst ha hb
  exact heq_of_eq (Under.UnderMorphism.ext (eq_of_heq h))

/-- Functors to pointed sets with a marked point are equal if the sets and the marked points are. -/
theorem functor_ext_of_forget {J : Type*} [Category* J] {F G : J ⥤ MarkedPointed.{u}}
    (h : F ⋙ Under.forget _ = G ⋙ Under.forget _)
    (h' : ∀ j, HEq (F.obj j).hom (G.obj j).hom) : F = G :=
  have hobj : ∀ j, F.obj j = G.obj j := fun j => obj_ext (Functor.congr_obj h j) (h' j)
  CategoryTheory.Functor.hext hobj fun _ _ f => heq_hom (hobj _) (hobj _) (Functor.hcongr_hom h f)

end MarkedPointed

namespace BotDelta

/-- The largest element that a monotone map which keeps the least one sends to `k` or below. -/
def lastBelow {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : f 0 = 0) (k : Fin (n + 1)) :
    Fin (m + 1) :=
  (TwoPointed.preimageCard f k.succ).pred fun h =>
    Nat.not_lt_zero _ (lt_of_lt_of_eq ((TwoPointed.lt_preimageCard_iff f k.succ 0).2 (by
      rw [hf]
      exact Nat.succ_pos _)) (congrArg Fin.val h))

/-- It is right adjoint to the map. -/
theorem le_lastBelow_iff {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : f 0 = 0)
    (k : Fin (n + 1)) (i : Fin (m + 1)) : i ≤ lastBelow f hf k ↔ f i ≤ k := by
  refine Fin.succ_le_succ_iff.symm.trans ?_
  rw [lastBelow, Fin.succ_pred]
  refine Iff.trans ?_ ((TwoPointed.lt_preimageCard_iff f k.succ i).trans ?_)
  · exact Iff.rfl
  · exact Nat.lt_succ_iff

/-- The functor that sends an order with a least element to the set of its nonempty
downward-closed subsets, numbered by their last elements, with the full one as marked point. -/
def cuts : BotDelta.{u}ᵒᵖ ⥤ MarkedPointed.{u} where
  obj X := Under.mk
    (show FinPtd.of.{u} 1 ⟶ FinPtd.of ((X.unop.down 0).len + 1) from fun _ => some (Fin.last _))
  map f := Under.homMk (fun k => some (lastBelow (f.unop.1 0).toOrderHom f.unop.2 k))
    (funext fun _ => congrArg some (eq_of_forall_le_iff fun i =>
      iff_of_true ((le_lastBelow_iff _ _ _ i).2 (Fin.le_last _)) (Fin.le_last _)))
  map_id _ := Under.UnderMorphism.ext (funext fun _ => congrArg some
    (eq_of_forall_le_iff fun i => le_lastBelow_iff _ _ _ i))
  map_comp _ _ := Under.UnderMorphism.ext (funext fun _ => congrArg some
    (eq_of_forall_le_iff fun i => (le_lastBelow_iff _ _ _ i).trans
      ((le_lastBelow_iff _ _ _ i).trans (le_lastBelow_iff _ _ _ _)).symm))

end BotDelta

namespace TwoPointed

/-- The second marked point. -/
def second : TwoPointed.{u} ⥤ MarkedPointed.{u} where
  obj P := Under.mk (show FinPtd.of.{u} 1 ⟶ P.right from fun _ => P.hom (1 : Fin 2))
  map u := Under.homMk u.right
    (funext fun _ => congrFun (MorphismProperty.Under.w u) (1 : Fin 2))

end TwoPointed

namespace BotDelta

/-- With a further least element the downward-closed subsets are the nonempty ones. -/
theorem addBot_comp_cuts : addBot.{u}.op ⋙ cuts = TwoPointed.cuts ⋙ TwoPointed.second := by
  refine MarkedPointed.functor_ext_of_forget ?_ fun _ => HEq.rfl
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq (funext fun k => ?_)
  refine congrArg some (eq_of_forall_le_iff fun i => (le_lastBelow_iff _ _ _ i).trans ?_)
  induction i using Fin.cases with
  | zero => exact iff_of_true (Fin.zero_le _) (Fin.zero_le _)
  | succ i =>
    exact ((TwoPointed.lt_preimageCard_iff (f.unop 0).toOrderHom k i).symm : _ ↔ _)

end BotDelta

end InfinityCat
