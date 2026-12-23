import Canon.Lemmas.BarNatan.PlanarOperation
import Canon.Lemmas.SharedLemmasB.Proofs.LocalRelationsWithEnds
import Canon.Lemmas.Links.Proofs.BarNatan.ComplexOperation
import Canon.Lemmas.Links.Proofs.BarNatan.HoleCobordisms
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelIso
import Canon.Other.Proofs.LinkHomology.BarNatan.KobAction

/-!
# The operation of a planar diagram on the categories of cobordisms

A planar diagram turns families of combinations of cobordisms modulo the local relations into such
combinations. The library has the functor `BarNatan.ArcDiagram.coblOp` between the categories
`BarNatan.Cob3l`, and the functor `Canon.ArcCode.cobFunctor` between the equivalent categories
`Canon.BarNatan.UndottedCob`. The equivalences carry one to the other.

## Main results

* `Published.Links.HoleOperation.operationIso`: the two functors agree.
-/

open CategoryTheory Canon SharedLemmasB.CobordismsWithEnds
open Published.Links.PlanarArcDiagram Published.Links.HoleSmoothings
open Canon.BarNatan (UndottedCob)
open BarNatan (Cob3l)

namespace Published.Links.HoleOperation

/-- Maps additive in each variable that agree on generators agree. -/
theorem multilinearMap_eq {ι : Type*} [Finite ι] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] {N : Type*} [AddCommGroup N] {f g : MultilinearMap ℤ M N}
    {s : ∀ i, Set (M i)} (hs : ∀ i, AddSubgroup.closure (s i) = ⊤)
    (h : ∀ x : ∀ i, M i, (∀ i, x i ∈ s i) → f x = g x) : f = g := by
  have := Fintype.ofFinite ι
  suffices H : ∀ (t : Finset ι) (x : ∀ i, M i), (∀ i, i ∉ t → x i ∈ s i) → f x = g x from
    MultilinearMap.ext fun x => H Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun x hx => h x fun i => hx i (Finset.notMem_empty i)
  | insert i t _ ih =>
    intro x hx
    have key (y : M i) : f (Function.update x i y) = g (Function.update x i y) := by
      have hy : y ∈ AddSubgroup.closure (s i) := hs i ▸ AddSubgroup.mem_top y
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        refine ih _ fun j hj => ?_
        rcases eq_or_ne j i with rfl | hji
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hji]
          exact hx j fun h => (Finset.mem_insert.1 h).elim hji hj
      | zero => rw [f.map_update_zero, g.map_update_zero]
      | add a b _ _ ha hb => rw [f.map_update_add, g.map_update_add, ha, hb]
      | neg a _ ha => rw [f.map_update_neg, g.map_update_neg, ha]
    simpa using key (x i)

theorem closure_range_homMk {k : ℕ} (O O' : _root_.BarNatan.Smoothing k) :
    AddSubgroup.closure (Set.range (Cob3l.homMk (O := O) (O' := O'))) = ⊤ :=
  eq_top_iff.2 fun f _ => Cob3l.hom_induction
    (P := fun f => f ∈ AddSubgroup.closure (Set.range (Cob3l.homMk (O := O) (O' := O'))))
    (zero_mem _) (fun C => AddSubgroup.subset_closure ⟨C, rfl⟩) (fun _ _ => add_mem)
    (fun _ => neg_mem) f

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l)

/-- The operation on the categories of combinations of cobordisms, read in the other form. -/
noncomputable abbrev wiringOperation : (∀ i, Cob3l (k i)) ⥤ UndottedCob ℤ l :=
  (wiring D).coblOp (isDrawable D) ⋙ toUndotted l

/-- The operation of the code on combinations of cobordisms, taken from the other form. -/
noncomputable abbrev codeOperation : (∀ i, Cob3l (k i)) ⥤ UndottedCob ℤ l :=
  Functor.pi (fun i => toUndotted (k i)) ⋙ D.cobFunctor ℤ

theorem isMultiadditive_wiringOperation : (wiringOperation D).IsMultiadditive where
  map_update_add {X Y} f i g g' :=
    (congrArg (toUndotted l).map
      ((wiring D).isSlotAdditive_coblOp (isDrawable D) X Y f i g g')).trans (toUndotted l).map_add

theorem isMultiadditive_codeOperation : (codeOperation D).IsMultiadditive where
  map_update_add {X Y} f i g g' := by
    have h (g : X i ⟶ Y i) : (Functor.pi fun i => toUndotted (k i)).map
        (Function.update f i g : X ⟶ Y) = Function.update (fun i => (toUndotted (k i)).map (f i)) i
          ((toUndotted (k i)).map g) :=
      funext fun j => Function.apply_update (fun i (g : X i ⟶ Y i) => (toUndotted (k i)).map g)
        f i g j
    refine (congrArg (D.cobFunctor ℤ).map ((h _).trans
      (congrArg (Function.update _ i) (toUndotted (k i)).map_add))).trans
      ((D.cobFunctor_map_update_add _ i _ _).trans ?_)
    exact congrArg₂ (fun a b => (D.cobFunctor ℤ).map a + (D.cobFunctor ℤ).map b) (h g).symm
      (h g').symm

attribute [local instance] isMultiadditive_wiringOperation isMultiadditive_codeOperation

/-- Renaming the circles carries the cobordism in one form to the cobordism in the other. -/
theorem relabel_naturality {O O' : ∀ i, _root_.BarNatan.Smoothing (k i)}
    (C : ∀ i, _root_.BarNatan.Cobordism (O i) (O' i)) :
    (wiringOperation D).map (X := fun i => Cob3l.of (O i)) (Y := fun i => Cob3l.of (O' i))
        (fun i => Cob3l.homMk (C i)) ≫
      (UndottedCob.relabelIso (circleEquiv D O') (matching_eq D O')).hom =
      (UndottedCob.relabelIso (circleEquiv D O) (matching_eq D O)).hom ≫
        (codeOperation D).map (X := fun i => Cob3l.of (O i)) (Y := fun i => Cob3l.of (O' i))
          fun i => Cob3l.homMk (C i) := by
  have h1 : (wiringOperation D).map (X := fun i => Cob3l.of (O i)) (Y := fun i => Cob3l.of (O' i))
      (fun i => Cob3l.homMk (C i)) =
        UndottedCob.ofCobordism (toOther ((wiring D).map C)) (isUndotted_toOther _) :=
    (congrArg (toUndotted l).map ((wiring D).coblOp_map (isDrawable D) C)).trans
      (Subtype.ext (toUndotted_map_homMk _))
  have h2 : (codeOperation D).map (X := fun i => Cob3l.of (O i)) (Y := fun i => Cob3l.of (O' i))
      (fun i => Cob3l.homMk (C i)) = UndottedCob.ofCobordism
        (D.fillCobordism fun i => toOther (C i))
        (D.isUndotted_fillCobordism fun i => isUndotted_toOther (C i)) :=
    (congrArg (D.cobFunctor ℤ).map (funext fun i => Subtype.ext (toUndotted_map_homMk (C i)))).trans
      (D.cobFunctor_map_ofCobordism _ fun i => isUndotted_toOther (C i))
  rw [h1, h2]
  refine (UndottedCob.ofCobordism_comp _ _ _ (UndottedCob.isUndotted_relabel _ _)).trans
    (Eq.trans ?_ (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel _ _) _).symm)
  congr 1
  exact (BarNatan.Cobordism.relabel_comp_eq _ _ _ _ _ _
    (HoleCobordisms.fillCobordism_components D C)).symm

/-- **The operation of a planar diagram on the categories of cobordisms**: the equivalences of
`BarNatan.Cob3l` and `Canon.BarNatan.UndottedCob ℤ` carry the functor `BarNatan.ArcDiagram.coblOp`
to the functor `Canon.ArcCode.cobFunctor ℤ`, up to the renaming of circles. -/
noncomputable def operationIso :
    (wiring D).coblOp (isDrawable D) ⋙ toUndotted l ≅
      Functor.pi (fun i => toUndotted (k i)) ⋙ D.cobFunctor ℤ :=
  NatIso.ofComponents
    (fun X => UndottedCob.relabelIso (circleEquiv D fun i => (X i).smoothing) (matching_eq D _))
    fun {X Y} f => by
      let β (X : ∀ i, Cob3l (k i)) : (wiringOperation D).obj X ≅ (codeOperation D).obj X :=
        UndottedCob.relabelIso (circleEquiv D fun i => (X i).smoothing) (matching_eq D _)
      refine DFunLike.congr_fun (multilinearMap_eq (ι := Fin d) (M := fun i => X i ⟶ Y i)
        (f := ((Preadditive.rightComp _ (β Y).hom).toIntLinearMap).compMultilinearMap
          ((wiringOperation D).multiMap X Y))
        (g := ((Preadditive.leftComp _ (β X).hom).toIntLinearMap).compMultilinearMap
          ((codeOperation D).multiMap X Y))
        (fun i => closure_range_homMk (X i).smoothing (Y i).smoothing) fun g hg => ?_) f
      choose C hC using hg
      obtain rfl : (fun i => Cob3l.homMk (C i)) = g := funext hC
      exact relabel_naturality D C

end Published.Links.HoleOperation
