import Canon.InfinityCat.BeckChevalleyDescent
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion
import Canon.InfinityCat.SplitSimplicialObject
import Canon.Lemmas.InfinityCat.Monadicity.TopDelta
import Canon.Lemmas.InfinityCat.NerveSubcomplex

/-!
# The last coface

The descent along bottom cofaces pushes arrows along the transformation `[n] ⟶ [n] ⋆ [0]` of the
simplex category (Lurie, *Higher algebra*, proof of Corollary 4.7.5.3): the shift `[n] ↦ [n] ⋆ [0]`
factors through the maps that keep the greatest element, and reversing the orders identifies this
category with `BotDelta`, along which split objects extend.

## Main definitions and results

* `InfinityCat.LastCoface.add`, `InfinityCat.LastCoface.forget`: the factors, on nerves.
* `InfinityCat.LastCoface.homotopy`: the last coface, as a cylinder.
* `InfinityCat.LastCoface.contraction`: the order with one element is initial, on nerves.
* `InfinityCat.LastCoface.reverse`, `InfinityCat.LastCoface.isSplit_reverse`: reversal.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

section

variable {C D : Type u} [Category.{0} C] [Category.{u} D]

/-- The map of nerves of a functor from a category with small morphisms to one with morphisms in
the universe of the nerves. -/
def nerveMapToSmall (F : C ⥤ D) : nerve C ⟶ nerve D where
  app _ := ↾fun x => (F.mapComposableArrows _).obj x

/-- The map of nerves of a functor to a category with small morphisms. -/
def nerveMapOfSmall (F : D ⥤ C) : nerve D ⟶ nerve C where
  app _ := ↾fun x => (F.mapComposableArrows _).obj x

end

namespace LastCoface

/-- The simplex category as a category of families with one member. -/
def toFamilies : AsSmall.{u} SimplexCategory ⥤ DeltaN.{u} 1 where
  obj x := DeltaN.of fun _ => AsSmall.down.obj x
  map f := fun _ => AsSmall.down.map f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The member of a family with one member. -/
def ofFamilies : DeltaN.{u} 1 ⥤ AsSmall.{u} SimplexCategory where
  obj X := AsSmall.up.obj (X.shape 0)
  map f := AsSmall.up.map (f 0)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem ofFamilies_toFamilies : ofFamilies.{u} ⋙ toFamilies = 𝟭 _ :=
  CategoryTheory.Functor.hext
    (fun X => ULift.ext _ _ (funext fun k => congrArg X.shape (Subsingleton.elim 0 k)))
    fun X Y f => by
      refine Function.hfunext rfl fun k k' h => ?_
      obtain rfl := eq_of_heq h
      obtain rfl := Subsingleton.elim k 0
      exact HEq.rfl

/-- The functor `[n] ↦ [n] ⋆ [0]`, with values in the maps that keep the greatest element. -/
def addFunctor : AsSmall.{u} SimplexCategory ⥤ AsSmall.{u} TopDelta.{u} :=
  toFamilies ⋙ TopDelta.addTop ⋙ AsSmall.up

/-- The forgetful functor to the simplex category. -/
def forgetFunctor : AsSmall.{u} TopDelta.{u} ⥤ AsSmall.{u} SimplexCategory :=
  AsSmall.down ⋙ TopDelta.forget ⋙ ofFamilies

/-- The last coface, as a natural transformation. -/
def transformation : 𝟭 (AsSmall.{u} SimplexCategory) ⟶ addFunctor ⋙ forgetFunctor where
  app x := AsSmall.up.map (DeltaN.skipMarked.app (toFamilies.obj x) 0)
  naturality _ _ f := ULift.ext _ _ (congrFun (DeltaN.skipMarked.naturality (toFamilies.map f)) 0)

/-- The functor `[n] ↦ [n] ⋆ [0]` on nerves. -/
def add : nerve (AsSmall.{u} SimplexCategory) ⟶ nerve (AsSmall.{u} TopDelta.{u}) :=
  nerveMap addFunctor

/-- The forgetful map of nerves. -/
def forget : nerve (AsSmall.{u} TopDelta.{u}) ⟶ nerve (AsSmall.{u} SimplexCategory) :=
  nerveMap forgetFunctor

/-- The cylinder of the last coface. -/
def homotopy : Δ[1] ⊗ nerve (AsSmall.{u} SimplexCategory) ⟶ nerve (AsSmall.{u} SimplexCategory) :=
  lift (snd _ _) (fst _ _) ≫ nerveHomotopy transformation

theorem endIncl_zero_homotopy : endIncl 0 _ ≫ homotopy.{u} = 𝟙 _ :=
  (ι₀_nerveHomotopy transformation : _)

theorem endIncl_one_homotopy : endIncl 1 _ ≫ homotopy.{u} = add ≫ forget :=
  (ι₁_nerveHomotopy transformation : _)

theorem addTop_obj_injective : Function.Injective TopDelta.addTop.{u}.obj := by
  intro X Y h
  refine ULift.ext _ _ (funext fun k => SimplexCategory.ext ?_)
  have := congrArg (fun Z : TopDelta.{u} => (Z.down k).len) h
  exact Nat.succ.inj this

instance mono_add : Mono add.{u} := by
  have : addFunctor.{u}.Faithful := ⟨fun {X Y} f g h => by
    refine ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    have h' := congrArg (fun φ : addFunctor.obj X ⟶ addFunctor.obj Y =>
      (φ.down.1 0).toOrderHom i.castSucc) h
    exact Fin.castSucc_injective _ (((SimplexCategory.addTop_map_apply_castSucc
      (AsSmall.down.map f) i).symm.trans h').trans
      (SimplexCategory.addTop_map_apply_castSucc (AsSmall.down.map g) i))⟩
  refine (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    (nerveMap_app_injective addFunctor (fun X Y h => ?_) d)
  have := congrArg (fun Z : DeltaN.{u} 1 => Z.shape 0)
    (addTop_obj_injective (congrArg ULift.down h))
  exact ULift.ext _ _ this

instance mono_forget : Mono forget.{u} := by
  have : forgetFunctor.{u}.Faithful := ⟨fun {X Y} f g h =>
      ULift.ext _ _ (Subtype.ext (funext fun k => by
    obtain rfl := Subsingleton.elim k 0
    exact congrArg ULift.down h))⟩
  refine (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    (nerveMap_app_injective forgetFunctor (fun X Y h => ?_) d)
  refine ULift.ext _ _ (ULift.ext _ _ (funext fun k => ?_))
  obtain rfl := Subsingleton.elim k 0
  exact congrArg ULift.down h

instance mono_inclusion : Mono AugDelta.inclusion.{u} := by
  let F : AsSmall.{u} SimplexCategory ⥤ AugDelta.{u} :=
    AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up
  have : F.Faithful := ⟨fun {X Y} f g h => ULift.ext _ _ (congrArg ULift.down h :)⟩
  refine (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    (nerveMap_app_injective F (fun X Y h => ?_) d)
  exact ULift.ext _ _ (WithInitial.of.inj (congrArg ULift.down h))

/-! ### The order with one element -/

/-- The order with one element, as a vertex. -/
def base : (nerve (AsSmall.{u} TopDelta.{u})) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj TopDelta.base)

/-- The orders are the one with one element and those with a last element adjoined. -/
theorem exists_add_or_base (k : (nerve (AsSmall.{u} TopDelta.{u})) _⦋0⦌) :
    k = base ∨ ∃ i, add.app _ i = k := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
  obtain ⟨l, hl⟩ : ∃ l, ((AsSmall.down.obj X : TopDelta.{u}).down 0).len = l := ⟨_, rfl⟩
  cases l with
  | zero =>
    refine Or.inl (congrArg nerveEquiv.symm (ULift.ext _ _ (ULift.ext _ _ (funext fun k => ?_))))
    obtain rfl := Subsingleton.elim k 0
    exact SimplexCategory.ext hl
  | succ n =>
    refine Or.inr ⟨nerveEquiv.symm (AsSmall.up.obj ⦋n⦌), ?_⟩
    refine (nerveMap_app_mk₀ ..).trans (congrArg nerveEquiv.symm
      (ULift.ext _ _ (ULift.ext _ _ (funext fun k => ?_))))
    obtain rfl := Subsingleton.elim k 0
    exact SimplexCategory.ext hl.symm

/-- The transformation from the order with one element to the identity, as a cylinder. -/
def contraction : nerve (AsSmall.{u} TopDelta.{u}) ⊗ Δ[1] ⟶ nerve (AsSmall.{u} TopDelta.{u}) :=
  nerveHomotopy
    ({ app := fun X => AsSmall.up.map (TopDelta.ofBase (AsSmall.down.obj X)),
       naturality := fun _ _ _ => ULift.ext _ _ (Subsingleton.elim (α := TopDelta.base ⟶ _) _ _) } :
      (Functor.const _).obj (AsSmall.up.obj TopDelta.base) ⟶ 𝟭 _)

/-- The contraction starts at the order with one element. -/
theorem ι₀_contraction : ι₀ ≫ contraction.{u} = SSet.const base :=
  (ι₀_nerveHomotopy _).trans (nerveMap_const _)

/-- The contraction ends at the identity. -/
theorem ι₁_contraction : ι₁ ≫ contraction.{u} = 𝟙 _ :=
  (ι₁_nerveHomotopy _).trans rfl

/-- The contraction is stationary at the order with one element. -/
theorem contraction_base :
    lift (SSet.const base) (𝟙 Δ[1]) ≫ contraction.{u} = SSet.const base := by
  apply SSet.yonedaEquiv.injective
  refine (component_nerveHomotopy _ _).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ULift.ext _ _ (Subsingleton.elim (α := TopDelta.base.{u} ⟶ TopDelta.base.{u}) _ _)

/-- A retraction in a category gives one in its nerve. -/
theorem exists_retract_of_hom {C : Type u} [Category.{u} C] {x y : C} (f : x ⟶ y) (g : y ⟶ x)
    (h : f ≫ g = 𝟙 x) {a b : (nerve C) _⦋0⦌} (ha : nerveEquiv.symm x = a)
    (hb : nerveEquiv.symm y = b) :
    ∃ (r : Edge a b) (s : Edge b a), Nonempty (Edge.CompStruct r s (Edge.id a)) := by
  subst ha hb
  refine ⟨nerve.edgeMk f, nerve.edgeMk g, ?_⟩
  rw [← nerve.edgeMk_id]
  exact (nerve.nonempty_compStruct_iff _ _ _).2 h

/-- The order with one element is a retract of that with two. -/
theorem exists_retract_base : ∃ (i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌)
    (r : Edge base (add.app _ i)) (s : Edge (add.app _ i) base),
    Nonempty (Edge.CompStruct r s (Edge.id base)) :=
  ⟨nerveEquiv.symm (AsSmall.up.obj ⦋0⦌),
    exists_retract_of_hom (AsSmall.up.map (TopDelta.ofBase _)) (AsSmall.up.map (TopDelta.toBase _))
      (ULift.ext _ _ (Subsingleton.elim (α := TopDelta.base.{u} ⟶ TopDelta.base.{u}) _ _)) rfl
      (nerveMap_app_mk₀ ..).symm⟩

/-- An order is a retract of that with a last element adjoined. -/
theorem exists_retract (i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌) :
    ∃ (r : Edge i ((add ≫ forget).app _ i)) (s : Edge ((add ≫ forget).app _ i) i),
      Nonempty (Edge.CompStruct r s (Edge.id i)) := by
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective i
  induction n with | _ n
  exact exists_retract_of_hom (AsSmall.up.map (SimplexCategory.δ (Fin.last (n + 1))))
    (AsSmall.up.map (SimplexCategory.σ (Fin.last n)))
    (ULift.ext _ _ (SimplexCategory.δ_comp_σ_succ' (Fin.succ_last n).symm)) rfl
    (nerveMap_app_mk₀ (addFunctor ⋙ forgetFunctor) (AsSmall.up.obj ⦋n⦌)).symm

/-! ### Reversal -/

/-- The reversal of the maps of families. -/
def reverseFamilies : DeltaN.{u} 1 ⥤ DeltaN.{u} 1 where
  obj X := X
  map f := fun k => SimplexCategory.rev.map (f k)
  map_id X := funext fun k => SimplexCategory.rev.map_id (X.shape k)
  map_comp f g := funext fun k => SimplexCategory.rev.map_comp (f k) (g k)

/-- Reversal takes the maps that keep the least element to those that keep the greatest. -/
def reverseBot : BotDelta.{u} ⥤ TopDelta.{u} where
  obj X := ULift.up X.down
  map {X Y} f := ⟨fun k => SimplexCategory.rev.map (f.1 k), by
    change ((f.1 0).toOrderHom (Fin.last _).rev).rev = Fin.last _
    rw [Fin.rev_last, f.2, Fin.rev_zero]⟩
  map_id X := Subtype.ext (funext fun k => SimplexCategory.rev.map_id (X.down k))
  map_comp f g := Subtype.ext (funext fun k => SimplexCategory.rev.map_comp (f.1 k) (g.1 k))

theorem addBot_reverseBot :
    BotDelta.addBot.{u} ⋙ reverseBot = reverseFamilies ⋙ TopDelta.addTop := by
  refine CategoryTheory.Functor.hext (fun X => rfl) fun X Y f => heq_of_eq ?_
  refine Subtype.ext (funext fun k => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => ?_)))
  change ((SimplexCategory.addBottom.map (f k)).toOrderHom i.rev).rev =
    (SimplexCategory.addTop.map (SimplexCategory.rev.map (f k))).toOrderHom i
  induction i using Fin.lastCases with
  | last =>
    refine Eq.trans ?_ (SimplexCategory.addTop_map_apply_last
      (SimplexCategory.rev.map (f k))).symm
    rw [Fin.rev_last]
    exact (congrArg Fin.rev (SimplexCategory.addBottom_map_apply_zero (f k))).trans
      (Fin.rev_zero _)
  | cast i =>
    refine Eq.trans ?_ (SimplexCategory.addTop_map_apply_castSucc
      (SimplexCategory.rev.map (f k)) i).symm
    rw [Fin.rev_castSucc]
    refine (congrArg Fin.rev (SimplexCategory.addBottom_map_apply_succ (f k) i.rev)).trans ?_
    exact Fin.rev_succ _

/-- The simplex category with reversed orders, from the families with one member. -/
def reverseFunctor : DeltaN.{u} 1 ⥤ AsSmall.{u} SimplexCategory :=
  reverseFamilies ⋙ ofFamilies

/-- The reversal, on nerves, with its inverse. -/
def reverse : nerve (DeltaN.{u} 1) ≅ nerve (AsSmall.{u} SimplexCategory) where
  hom := nerveMapToSmall reverseFunctor
  inv := nerveMapOfSmall (toFamilies ⋙ reverseFamilies)
  hom_inv_id := by
    have e : reverseFunctor.{u} ⋙ toFamilies ⋙ reverseFamilies = 𝟭 _ := by
      rw [reverseFunctor, Functor.assoc, ← Functor.assoc ofFamilies, ofFamilies_toFamilies,
        Functor.id_comp]
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq
        (funext fun k => SimplexCategory.rev_map_rev_map (f k))
    ext d x
    exact congrArg (fun F : DeltaN.{u} 1 ⥤ DeltaN.{u} 1 => (F.mapComposableArrows _).obj x) e
  inv_hom_id := by
    have e : (toFamilies.{u} ⋙ reverseFamilies) ⋙ reverseFunctor = 𝟭 _ :=
      CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq
        (ULift.ext _ _ (SimplexCategory.rev_map_rev_map (AsSmall.down.map f)))
    ext d x
    exact congrArg (fun F : AsSmall.{u} SimplexCategory ⥤ AsSmall.{u} SimplexCategory =>
      (F.mapComposableArrows _).obj x) e

/-- A diagram whose image extends along `add` becomes split on reversal. -/
theorem isSplit_reverse {B : SSet.{u}} {V : nerve (AsSmall.{u} SimplexCategory) ⟶ B}
    (W : nerve (AsSmall.{u} TopDelta.{u}) ⟶ B) (hW : add ≫ W = V) :
    IsSplitCosimplicialObject (reverse.hom ≫ V) := by
  refine ⟨nerveMapToSmall (reverseBot ⋙ AsSmall.up) ≫ W, ?_⟩
  have e : BotDelta.addBot.{u} ⋙ reverseBot ⋙ AsSmall.up = reverseFunctor ⋙ addFunctor := by
    rw [← Functor.assoc, addBot_reverseBot, reverseFunctor, addFunctor, Functor.assoc,
      Functor.assoc, ← Functor.assoc ofFamilies, ofFamilies_toFamilies, Functor.id_comp]
  rw [← hW, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ W) ?_
  ext d x
  exact congrArg (fun F : DeltaN.{u} 1 ⥤ AsSmall.{u} TopDelta.{u} =>
    (F.mapComposableArrows _).obj x) e

end LastCoface

end InfinityCat
