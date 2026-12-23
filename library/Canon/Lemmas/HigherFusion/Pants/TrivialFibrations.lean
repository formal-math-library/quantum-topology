/-
Injective fibrations that are weak equivalences.
-/
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# Injective fibrations that are weak equivalences

A map of diagrams of simplicial sets that lifts against the levelwise trivial cofibrations and is a
levelwise weak equivalence lifts against all monomorphisms.

## Main results

* `HigherFusion.Pants.rlp_monomorphisms_of_isWeakEquivalence`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
open MorphismProperty (monomorphisms)

noncomputable section

namespace HigherFusion.Pants

variable {E : Type} [SmallCategory E]

/-- The diagram with a cell for every family of cells of `X`, some of which may be missing. -/
def cofree (X : E ⥤ SSet.{u}) : E ⥤ SSet.{u} where
  obj K :=
    { obj L := ∀ (K' : E) (L' : SimplexCategoryᵒᵖ), (K ⟶ K') → (L ⟶ L') →
        Option ((X.obj K').obj L')
      map θ := ↾fun x K' L' k l => x K' L' k (θ ≫ l)
      map_id L := ConcreteCategory.hom_ext _ _ fun x => funext₂ fun K' L' => funext₂ fun k l =>
        congrArg (x K' L' k) (Category.id_comp l)
      map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x => funext₂ fun K' L' => funext₂ fun k l =>
        congrArg (x K' L' k) (Category.assoc θ θ' l) }
  map f := { app L := ↾fun x K' L' k l => x K' L' (f ≫ k) l }
  map_id K := NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun x =>
    funext₂ fun K' L' => funext₂ fun k l => congrArg (x K' L' · l) (Category.id_comp k))
  map_comp f g := NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun x =>
    funext₂ fun K' L' => funext₂ fun k l => congrArg (x K' L' · l) (Category.assoc f g k))

/-- Maps to this diagram extend along monomorphisms. -/
theorem exists_extension_cofree (X : E ⥤ SSet.{u}) {A B : E ⥤ SSet.{u}} (i : A ⟶ B) [Mono i]
    (s : A ⟶ cofree X) : ∃ t : B ⟶ cofree X, i ≫ t = s := by
  classical
  have hi {K : E} {L} : Function.Injective ((i.app K).app L) :=
    (mono_iff_injective _).1 inferInstance
  let g (K' : E) (L') (b : (B.obj K').obj L') : Option ((X.obj K').obj L') :=
    if h : ∃ a, (i.app K').app L' a = b then (s.app K').app L' h.choose K' L' (𝟙 _) (𝟙 _) else none
  have hg {K' : E} {L'} (a : (A.obj K').obj L') :
      g K' L' ((i.app K').app L' a) = (s.app K').app L' a K' L' (𝟙 _) (𝟙 _) := by
    have h : ∃ a', (i.app K').app L' a' = (i.app K').app L' a := ⟨a, rfl⟩
    exact (dif_pos h).trans (congrArg (fun a => (s.app K').app L' a K' L' (𝟙 _) (𝟙 _))
      (hi h.choose_spec))
  refine ⟨{ app K :=
              { app L := ↾fun b K' L' k l => g K' L' ((B.obj K').map l ((B.map k).app L b))
                naturality L L₁ θ := ConcreteCategory.hom_ext _ _ fun b => funext₂ fun K' L' =>
                  funext₂ fun k l => congrArg (g K' L') ?_ }
            naturality K K₁ f := NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun b =>
              funext₂ fun K' L' => funext₂ fun k l => congrArg (g K' L') ?_) },
    NatTrans.ext (funext fun K =>
      NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun a =>
      funext₂ fun K' L' => funext₂ fun k l => ?_))⟩
  · exact (congrArg _ (NatTrans.naturality_apply (B.map k) θ b)).trans
      (Functor.map_comp_apply _ _ _ _).symm
  · exact congrArg (fun t => (B.obj K').map l (t.app L b)) (B.map_comp f k).symm
  · have h₁ : (B.obj K').map l ((B.map k).app L ((i.app K).app L a)) =
        (i.app K').app L' ((A.obj K').map l ((A.map k).app L a)) :=
      (congrArg ((B.obj K').map l) (congrArg (fun t => t.app L a) (i.naturality k)).symm).trans
        (NatTrans.naturality_apply (i.app K') l _).symm
    refine (congrArg (g K' L') h₁).trans ((hg _).trans ?_)
    have h₂ := NatTrans.naturality_apply (s.app K') l ((A.map k).app L a)
    have h₃ := congrArg (fun t => t.app L a) (s.naturality k)
    refine (congrFun (congrFun (congrFun (congrFun h₂ K') L') (𝟙 _)) (𝟙 _)).trans
      ((congrFun (congrFun (congrFun (congrFun h₃ K') L') (𝟙 _)) (l ≫ 𝟙 _)).trans ?_)
    exact congrArg₂ ((s.app K).app L a K' L') (Category.comp_id k) (Category.comp_id l)

/-- The values of this diagram are contractible. -/
theorem rlp_fst_cofree (X : E ⥤ SSet.{u}) (Y : SSet.{u}) (K : E) :
    (monomorphisms SSet.{u}).rlp (fst Y ((cofree X).obj K)) := by
  classical
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {s v} sq => ?_⟩
  have hi {L} : Function.Injective (i.app L) := (mono_iff_injective _).1 inferInstance
  let g (L') (b : B.obj L') (K' : E) (k : K ⟶ K') : Option ((X.obj K').obj L') :=
    if h : ∃ a, i.app L' a = b then (s.app L' h.choose).2 K' L' k (𝟙 _) else none
  have hg {L'} (a : A.obj L') (K' : E) (k : K ⟶ K') :
      g L' (i.app L' a) K' k = (s.app L' a).2 K' L' k (𝟙 _) := by
    have h : ∃ a', i.app L' a' = i.app L' a := ⟨a, rfl⟩
    exact (dif_pos h).trans (congrArg (fun a => (s.app L' a).2 K' L' k (𝟙 _)) (hi h.choose_spec))
  let t : B ⟶ (cofree X).obj K :=
    { app L := ↾fun b K' L' k l => g L' (B.map l b) K' k
      naturality L L₁ θ := ConcreteCategory.hom_ext _ _ fun b => funext₂ fun K' L' =>
        funext₂ fun k l => congrArg (g L' · K' k) (Functor.map_comp_apply _ _ _ _).symm }
  refine ⟨⟨⟨lift v t, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, lift_fst v t⟩⟩⟩
  · rw [Category.assoc, lift_fst, sq.w]
  · rw [Category.assoc, lift_snd]
    refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun a =>
      funext₂ fun K' L' => funext₂ fun k l => ?_)
    refine (congrArg (g L' · K' k) (NatTrans.naturality_apply i l a).symm).trans
      ((hg _ K' k).trans ?_)
    have h := congrArg Prod.snd (NatTrans.naturality_apply s l a)
    refine (congrFun (congrFun (congrFun (congrFun h K') L') k) (𝟙 _)).trans ?_
    exact congrArg ((s.app L a).2 K' L' k) (Category.comp_id l)

/-- The cells of `X` as families of cells. -/
def toCofree (X : E ⥤ SSet.{u}) : X ⟶ cofree X where
  app _ :=
    { app L := ↾fun x K' _ k l => some ((X.obj K').map l ((X.map k).app L x))
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => funext₂ fun _ _ =>
        funext₂ fun k _ => congrArg some
          ((congrArg _ (NatTrans.naturality_apply (X.map k) θ x)).trans
          (Functor.map_comp_apply _ _ _ _).symm) }
  naturality _ _ f := NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun x =>
    funext₂ fun K' _ => funext₂ fun k l => congrArg some
      (congrArg (fun t => (X.obj K').map l (t.app L x)) (X.map_comp f k).symm))

theorem toCofree_injective (X : E ⥤ SSet.{u}) (K : E) (L) :
    Function.Injective (((toCofree X).app K).app L) := fun x y h => by
  have e (x : (X.obj K).obj L) : (X.obj K).map (𝟙 L) ((X.map (𝟙 K)).app L x) = x :=
    (Functor.map_id_apply _ _ _).trans (congrArg (fun t => t.app L x) (X.map_id K))
  have h' := Option.some_injective _
    (congrFun (congrFun (congrFun (congrFun h K) L) (𝟙 K)) (𝟙 L))
  exact (e x).symm.trans (h'.trans (e y))

/-- **Injective fibrations that are weak equivalences lift against all monomorphisms.** -/
theorem rlp_monomorphisms_of_isWeakEquivalence {X Y : E ⥤ SSet.{u}} (p : X ⟶ Y)
    (hp : ∀ K, IsWeakEquivalence (p.app K))
    (h : ∀ {A B : E ⥤ SSet.{u}} (i : A ⟶ B) [Mono i], (∀ K, IsWeakEquivalence (i.app K)) →
      HasLiftingProperty i p) : (monomorphisms (E ⥤ SSet.{u})).rlp p := by
  let j : X ⟶ Y ⊗ cofree X := lift p (toCofree X)
  have : Mono j := by
    have (K : E) (L) : Mono ((j.app K).app L) :=
      (mono_iff_injective _).2 fun x y h => toCofree_injective X K L (congrArg Prod.snd h)
    have (K : E) : Mono (j.app K) := NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have hj (K : E) : IsWeakEquivalence (j.app K) :=
    .of_comp_right (isWeakEquivalence_of_rlp_monomorphisms (rlp_fst_cofree X (Y.obj K) K)) (hp K)
  have := h j hj
  have sq : CommSq (𝟙 X) j p (fst Y (cofree X)) := ⟨by rw [Category.id_comp, lift_fst]⟩
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {s v} sq' => ?_⟩
  obtain ⟨t, ht⟩ := exists_extension_cofree X i (s ≫ toCofree X)
  refine ⟨⟨⟨lift v t ≫ sq.lift, ?_, ?_⟩⟩⟩
  · have e : i ≫ lift v t = s ≫ j := CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, Category.assoc, lift_fst, sq'.w])
      (by rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ht])
    rw [← Category.assoc, e, Category.assoc, sq.fac_left, Category.comp_id]
  · rw [Category.assoc, sq.fac_right, lift_fst]

end HigherFusion.Pants

end
