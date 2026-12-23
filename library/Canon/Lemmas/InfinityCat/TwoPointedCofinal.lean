import Canon.InfinityCat.ModulePair
import Canon.Lemmas.FoundationalLemmas.Cofinal.OppositeCommas
import Canon.Lemmas.FoundationalLemmas.SiftedCategory.SimplexCategoryOp
import Canon.Lemmas.InfinityCat.NerveAsSmall

/-!
# The downward-closed subsets are cofinal among finite sets with two marked points

A map from a finite set with two marked points to the set of the downward-closed subsets of `[n]` is
a family of downward-closed subsets of `[n]`, with the empty and the full one at the marked points.
A new least element of `[n]`, put into all of them but that of the first marked point, contracts the
category of these families.  So the functor `TwoPointed.cuts` is cofinal (Lurie, *Higher algebra*,
proof of Theorem 4.5.2.1).

## Main results

* `InfinityCat.TwoPointed.isCofinal_nerveMap_cuts`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open FoundationalLemmas.SiftedCategory (addVertex extendFirst succVertex firstVertex)

namespace InfinityCat.TwoPointed

/-- The inverse image of the empty subset is empty. -/
theorem preimageCard_zero {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) : preimageCard f 0 = 0 :=
  preimageCard_ends f 0

/-- A family of downward-closed subsets of some `[n]`, indexed by a finite set with two marked
points, with the empty and the full one at these points. -/
abbrev CutFamily (P : TwoPointed.{u}) : Type u := StructuredArrow P cuts.{u}

namespace CutFamily

variable {P : TwoPointed.{u}}

/-- The simplex `[n]` of a family. -/
abbrev simplex (A : CutFamily P) : SimplexCategory := A.right.unop.shape 0

/-- The sizes of the subsets. -/
def size (A : CutFamily P) (j : Fin P.right.card) : Fin ((simplex A).len + 2) :=
  (A.hom.right j).get (Option.isSome_iff_ne_none.2 (A.hom.prop_hom_right j))

/-- The sizes are the values of the structured arrow. -/
theorem hom_right (A : CutFamily P) (j : Fin P.right.card) : A.hom.right j = some (size A j) :=
  (Option.some_get _).symm

/-- The subsets at the marked points are the empty and the full one. -/
theorem size_marked (A : CutFamily P) {i : Fin 2} {j : Fin P.right.card} (h : P.hom i = some j) :
    size A j = if i = 0 then 0 else Fin.last _ :=
  Option.some.inj ((hom_right A j).symm.trans ((congrArg (Option.bind · A.hom.right) h).symm.trans
    (congrFun (MorphismProperty.Under.w A.hom) i)))

/-- The family of subsets of given sizes. -/
def ofSize (c : SimplexCategory) (φ : Fin P.right.card → Fin (c.len + 2))
    (h : ∀ (i : Fin 2) j, P.hom i = some j → φ j = if i = 0 then 0 else Fin.last _) :
    CutFamily P :=
  StructuredArrow.mk (Y := op (DeltaN.of fun _ => c)) (MorphismProperty.Under.homMk
    (fun j => some (φ j))
    (funext fun i => by
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (P.prop.1 i)
      exact (congrArg (Option.bind · _) hj).trans (congrArg some (h i j hj)))
    fun _ => Option.some_ne_none _)

variable {A B : CutFamily P}

/-- A monotone map under which the inverse images of the subsets of `A` are those of `B`. -/
def homOf (f : simplex B ⟶ simplex A)
    (h : ∀ j, preimageCard f.toOrderHom (size A j) = size B j) : A ⟶ B :=
  StructuredArrow.homMk (Quiver.Hom.op (Fin.cons f fun i => i.elim0))
    (MorphismProperty.Under.Hom.ext (funext fun j =>
      (congrArg (Option.bind · _) (hom_right A j)).trans
        ((congrArg some (h j)).trans (hom_right B j).symm)))

/-- Under a map from `A` to `B` the inverse images of the subsets of `A` are those of `B`. -/
theorem preimageCard_size (g : A ⟶ B) (j : Fin P.right.card) :
    preimageCard (g.right.unop 0).toOrderHom (size A j) = size B j :=
  Option.some.inj ((congrArg (Option.bind · (cuts.map g.right).right) (hom_right A j)).symm.trans
    ((congrFun (congrArg (fun φ => φ.right) (StructuredArrow.w g)) j).trans (hom_right B j)))

/-- Maps are equal if their monotone maps are. -/
theorem hom_ext {f g : A ⟶ B}
    (h : ∀ i, (f.right.unop 0).toOrderHom i = (g.right.unop 0).toOrderHom i) : f = g :=
  StructuredArrow.ext _ _ (Quiver.Hom.unop_inj (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))))

/-- A new least element, put into all subsets but that of the first marked point. -/
def withFirst (A : CutFamily P) : CutFamily P :=
  ofSize (addVertex (simplex A))
    (fun j => if P.hom (0 : Fin 2) = some j then 0 else (size A j).succ) fun i j h => by
      match i with
      | 0 => exact if_pos h
      | 1 =>
        refine (if_neg fun h' => ?_).trans (congrArg Fin.succ (size_marked A h))
        exact Fin.zero_ne_one (P.prop.2 (h'.trans h.symm))

/-- A new least element, as a functor. -/
def addFirst : CutFamily P ⥤ CutFamily P where
  obj := withFirst
  map {A B} g := homOf (extendFirst ((g.right.unop 0 : simplex B ⟶ simplex A) ≫ succVertex _))
    fun j => by
      by_cases h : P.hom (0 : Fin 2) = some j
      · exact (congrArg _ (if_pos h)).trans ((preimageCard_zero _).trans (if_pos h).symm)
      · refine (congrArg _ (if_neg h)).trans (Eq.trans ?_ (if_neg h).symm)
        refine eq_of_forall_lt_iff fun i => (lt_preimageCard_iff _ _ i).trans ?_
        induction i using Fin.cases with
        | zero => exact iff_of_true (Nat.succ_pos _) (Nat.succ_pos _)
        | succ i =>
          refine Nat.succ_lt_succ_iff.trans (Iff.trans ?_ Nat.succ_lt_succ_iff.symm)
          exact (lt_preimageCard_iff (g.right.unop 0).toOrderHom (size A j) i).symm.trans
            (iff_of_eq (congrArg (fun c : Fin _ => (i : ℕ) < c) (preimageCard_size g j)))
  map_id A := hom_ext fun i => by induction i using Fin.cases <;> rfl
  map_comp f g := hom_ext fun i => by induction i using Fin.cases <;> rfl

/-- The inclusion of the old elements. -/
def addFirstToSelf : addFirst (P := P) ⟶ 𝟭 _ where
  app A := homOf (A := withFirst A) (succVertex (simplex A)) fun j => by
    by_cases h : P.hom (0 : Fin 2) = some j
    · exact (congrArg _ (if_pos h)).trans ((preimageCard_zero _).trans (size_marked A h).symm)
    · exact (congrArg _ (if_neg h)).trans (eq_of_forall_lt_iff fun i =>
        (lt_preimageCard_iff _ _ i).trans Nat.succ_lt_succ_iff)
  naturality _ _ _ := hom_ext fun _ => rfl

variable (P) in
/-- The subsets of `[0]`, all of them full but that of the first marked point. -/
def point : CutFamily P :=
  ofSize ⦋0⦌ (fun j => if P.hom (0 : Fin 2) = some j then 0 else 1) fun i j h => by
    match i with
    | 0 => exact if_pos h
    | 1 => exact if_neg fun h' => Fin.zero_ne_one (P.prop.2 (h'.trans h.symm))

/-- The inclusion of the new element. -/
def addFirstToPoint : addFirst ⟶ (Functor.const _).obj (point P) where
  app A := homOf (A := withFirst A) (B := point P) (firstVertex (simplex A)) fun j => by
    by_cases h : P.hom (0 : Fin 2) = some j
    · exact (congrArg _ (if_pos h)).trans ((preimageCard_zero _).trans (if_pos h).symm)
    · refine (congrArg _ (if_neg h)).trans (Eq.trans ?_ (if_neg h).symm)
      exact eq_of_forall_lt_iff fun i => (lt_preimageCard_iff _ _ i).trans
        (iff_of_true (Nat.succ_pos _) i.isLt)
  naturality _ _ _ := hom_ext fun _ => rfl

/-- **The families form a contractible category.**  An equivalent small category has a weakly
contractible nerve. -/
theorem isWeakEquivalence_nerve {K : Type u} [SmallCategory K] (e : K ≌ CutFamily P) :
    HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (nerve K)) := by
  have h₁ := HigherCat.homotopyClass_nerveMap_eq (Functor.whiskerLeft e.functor
    (Functor.whiskerRight (addFirstToSelf (P := P)) e.inverse) ≫ e.unitInv)
  have h₂ := HigherCat.homotopyClass_nerveMap_eq (Functor.whiskerLeft e.functor
    (Functor.whiskerRight (addFirstToPoint (P := P)) e.inverse) ≫ (Functor.constComp _ _ _).hom)
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _
    (SSet.const (nerveEquiv.symm (e.inverse.obj (point P)))) (Eq.trans ?_ (h₂.symm.trans h₁))
    (congrArg _ (stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact congrArg HigherCat.HomotopyClass.mk ((comp_const _ _).trans (nerveMap_const _).symm)

end CutFamily

/-- **The bar construction is cofinal.**  The functor that sends `[n]` to the set of its
downward-closed subsets, marked at the empty and the full one, has a cofinal nerve. -/
theorem isCofinal_nerveMap_cuts : IsCofinal (nerveMap cuts.{u}) := by
  let Ψ : AsSmall.{u} (DeltaN.{u} 1)ᵒᵖ ⥤ AsSmall.{u} TwoPointed.{u} :=
    AsSmall.down ⋙ cuts ⋙ AsSmall.up
  have : (AsSmall.down : AsSmall.{u} (DeltaN.{u} 1)ᵒᵖ ⥤ _).IsEquivalence :=
    AsSmall.equiv.isEquivalence_inverse
  have : (AsSmall.up : TwoPointed.{u} ⥤ AsSmall.{u} TwoPointed.{u}).IsEquivalence :=
    AsSmall.equiv.isEquivalence_functor
  have h : IsCofinal (nerveMap Ψ) :=
    FoundationalLemmas.Cofinal.isLeftCofinal_nerveMap_of_isWeakEquivalence Ψ fun y =>
      CutFamily.isWeakEquivalence_nerve (P := AsSmall.down.obj y)
        ((StructuredArrow.pre y AsSmall.down (cuts ⋙ AsSmall.up)).asEquivalence.trans
          (StructuredArrow.post (AsSmall.down.obj y) cuts AsSmall.up).asEquivalence.symm)
  have w : nerveMap cuts.{u} ≫ (asIso (nerveToAsSmall TwoPointed.{u})).hom =
      (asIso (nerveToAsSmall (DeltaN.{u} 1)ᵒᵖ)).hom ≫ nerveMap Ψ := rfl
  rwa [← isCofinal_comp_iso_iff _ (asIso (nerveToAsSmall TwoPointed.{u})), w,
    isCofinal_iso_comp_iff]

end InfinityCat.TwoPointed
