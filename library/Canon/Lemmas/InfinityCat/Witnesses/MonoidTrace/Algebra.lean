import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.InfinityCat.Models.TypeProductsMonoidal
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut

/-!
# Monoids as associative algebras in sets

In sets with the cartesian product a monoid `M` is an associative algebra: a map from the
associative ∞-operad.  A map with ordered fibres multiplies the members of a family in the order of
the fibres.

## Main definitions and results

* `InfinityCat.MonoidTrace.tuples M`: the functor of tuples of elements of `M`.
* `InfinityCat.MonoidTrace.monoidAlgebra M`: the monoid as a map from the associative ∞-operad.
* `InfinityCat.MonoidTrace.isOperadMap_monoidAlgebra`
-/

open CategoryTheory SSet Simplicial Opposite FurtherTheory

noncomputable section

namespace InfinityCat.MonoidTrace

variable (M : Type) [Monoid M]

/-- A partial tuple, filled up by `1`. -/
def fill {ι : Type} {P : ι → Prop} (x : ∀ i, P i → M) (i : ι) : M :=
  open scoped Classical in if h : P i then x i h else 1

variable {M} in
theorem fill_of {ι : Type} {P : ι → Prop} (x : ∀ i, P i → M) {i : ι} (h : P i) :
    fill M x i = x i h :=
  dif_pos h

variable {M} in
/-- The product of the products over the members of a list of lists. -/
theorem prod_flatMap {α β : Type} (l : List α) (f : α → List β) (x : β → M) :
    ((l.flatMap f).map x).prod = (l.map fun a ↦ ((f a).map x).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
      List.prod_cons]

/-- The functor that sends `⟨n⟩` to `n` copies of the monoid, and a map with ordered fibres to the
products over the fibres in their orders. -/
def tuples : Assoc ⥤ TypeProd where
  obj (n : ℕ) := ⟨n, fun _ ↦ M⟩
  map {m n} (f : Ass.Hom m n) :=
    { index := fun i ↦ f.toFinPointed.hom.toFun (some i)
      map := fun j x ↦ ((f.fibre j).map (fill M x)).prod }
  map_id n := TypeProd.hom_ext rfl fun j x ↦ (List.prod_singleton).trans (fill_of x rfl)
  map_comp {l m n} (f : Ass.Hom l m) (g : Ass.Hom m n) := by
    refine TypeProd.hom_ext ((AssociativeCut.forgetOrders.{1}).map_comp f g) fun k x ↦ ?_
    refine (prod_flatMap (g.fibre k) f.fibre _).trans (congrArg List.prod
      (List.map_congr_left fun j hj ↦ ?_))
    refine Eq.trans ?_ (fill_of (P := fun j ↦ g.toFinPointed.hom.toFun (some j) = some k) _
      ((g.mem_fibre j k).1 hj)).symm
    refine congrArg List.prod (List.map_congr_left fun i hi ↦ ?_)
    refine Eq.trans ?_ (fill_of (P := fun i ↦ f.toFinPointed.hom.toFun (some i) = some j) _
      ((f.mem_fibre i j).1 hi)).symm
    exact fill_of x (((f ≫ g : l ⟶ n).mem_fibre i k).1 (List.mem_flatMap.2 ⟨j, hj, hi⟩))

/-- The monoid as a map from the associative ∞-operad to the families of sets. -/
def monoidAlgebra : assNerve.{1} ⟶ nerve TypeProd where
  app _ := ↾fun x ↦ x.down ⋙ tuples M

universe v₁ v₂ u₁ u₂ in
/-- A functor on the chain of an arrow. -/
theorem mk₁_comp {D : Type u₁} {E : Type u₂} [Category.{v₁} D] [Category.{v₂} E] (F : D ⥤ E)
    {a b : D} (f : a ⟶ b) : ComposableArrows.mk₁ f ⋙ F = ComposableArrows.mk₁ (F.map f) :=
  ComposableArrows.ext₁ rfl rfl (by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl)

/-- **A monoid is an associative algebra** in sets with the cartesian product. -/
theorem isOperadMap_monoidAlgebra :
    IsOperadMap AssociativeCut.forgetMap TypeProd.proj (monoidAlgebra M) := by
  refine ⟨rfl, fun e he ↦ ⟨he.1, ?_⟩⟩
  obtain ⟨e⟩ := e
  obtain ⟨m, n, f, rfl⟩ := ComposableArrows.mk₁_surjective (e : ComposableArrows Assoc 1)
  refine Eq.mpr (congrArg (IsCoCartesianEdge TypeProd.proj) (mk₁_comp (tuples M) f))
    (TypeProd.isCoCartesianEdge_of_bijective _ fun j ↦ ?_)
  obtain ⟨i, hi, hu⟩ := he.1 j
  have hf : Ass.Hom.fibre f j = [i] := List.perm_singleton.1
    ((List.perm_ext_iff_of_nodup (Ass.Hom.nodup f j) (List.nodup_singleton i)).2 fun l ↦
      (Ass.Hom.mem_fibre f l j).trans ⟨fun h ↦ List.mem_singleton.2 (hu l h),
        fun h ↦ List.mem_singleton.1 h ▸ hi⟩)
  have key : ∀ x, ((tuples M).map f).map j x = x i hi := fun x ↦
    (congrArg (fun l ↦ (List.map (fill M x) l).prod) hf).trans
      ((List.prod_singleton).trans (fill_of x hi))
  refine ⟨fun x y h ↦ funext fun l ↦ funext fun hl ↦ ?_, fun a ↦ ⟨fun _ _ ↦ a, key _⟩⟩
  obtain rfl := hu l hl
  exact (key x).symm.trans (h.trans (key y))

end InfinityCat.MonoidTrace
