/-
The powers of the simplex category as Reedy categories.
-/
import Canon.AlgebraicTopology.Reedy.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Nat.SuccPred

/-!
# Multi-simplices as a Reedy category

The multi-indices `a = (a₁, …, a_N)` are the objects of the `N`-th power of the simplex category.
This is a Reedy category: a family of surjections lowers the total length of the entries and a
family of injections raises it, and every family of monotone maps is in a unique way a family of
surjections followed by a family of injections.

## Main definition

* `Published2.Reedy.multiSimplices N`: the Reedy structure on the `N`-th power of the simplex
  category.
-/

open CategoryTheory Limits HomotopicalAlgebra

namespace Published2.Reedy

variable (N : ℕ)

/-- The families of surjections of simplices. -/
def surjections : MorphismProperty (Fin N → SimplexCategory) :=
  .pi fun _ => .epimorphisms SimplexCategory

/-- The families of injections of simplices. -/
def injections : MorphismProperty (Fin N → SimplexCategory) :=
  .pi fun _ => .monomorphisms SimplexCategory

instance : (surjections N).IsMultiplicative where
  id_mem _ _ := (MorphismProperty.epimorphisms SimplexCategory).id_mem _
  comp_mem _ _ hf hg i :=
    (MorphismProperty.epimorphisms SimplexCategory).comp_mem _ _ (hf i) (hg i)

instance : (injections N).IsMultiplicative where
  id_mem _ _ := (MorphismProperty.monomorphisms SimplexCategory).id_mem _
  comp_mem _ _ hf hg i :=
    (MorphismProperty.monomorphisms SimplexCategory).comp_mem _ _ (hf i) (hg i)

/-- The Reedy structure on the `N`-th power of the simplex category. The degree of a multi-index is
the sum of its entries. -/
noncomputable def multiSimplices : ReedyStructure (surjections N) (injections N) ℕ where
  deg a := ∑ i, (a i).len
  lt₁ {a b} f hf hf' := by
    have hf (i) : Epi (f i) := hf i
    have h (i) : (b i).len ≤ (a i).len := SimplexCategory.len_le_of_epi (f i)
    refine (Finset.sum_le_sum fun i _ => h i).lt_of_ne fun he => hf' ?_
    obtain rfl : b = a := funext fun i => SimplexCategory.ext
      ((Finset.sum_eq_sum_iff_of_le fun i _ => h i).1 he i (Finset.mem_univ i))
    obtain rfl : f = 𝟙 b := funext fun i => SimplexCategory.eq_id_of_epi (f i)
    exact ⟨b⟩
  lt₂ {a b} f hf hf' := by
    have hf (i) : Mono (f i) := hf i
    have h (i) : (a i).len ≤ (b i).len := SimplexCategory.len_le_of_mono (f i)
    refine (Finset.sum_le_sum fun i _ => h i).lt_of_ne fun he => hf' ?_
    obtain rfl : a = b := funext fun i => SimplexCategory.ext
      ((Finset.sum_eq_sum_iff_of_le fun i _ => h i).1 he i (Finset.mem_univ i))
    obtain rfl : f = 𝟙 a := funext fun i => SimplexCategory.eq_id_of_mono (f i)
    exact ⟨a⟩
  nonempty_unique {a b} f := by
    refine ⟨{ default := ⟨fun i => image (f i), fun i => factorThruImage (f i),
      fun i => image.ι (f i), funext fun i => image.fac (f i), fun i => inferInstance,
      fun i => inferInstance⟩, uniq := ?_ }⟩
    rintro ⟨Z, p, q, fac, hp, hq⟩
    have hp (i) : Epi (p i) := hp i
    have hq (i) : Mono (q i) := hq i
    obtain rfl : (fun i => image (f i)) = Z :=
      funext fun i => SimplexCategory.image_eq (congrFun fac i)
    obtain rfl : (fun i => factorThruImage (f i)) = p :=
      funext fun i => SimplexCategory.factorThruImage_eq (congrFun fac i)
    obtain rfl : (fun i => image.ι (f i)) = q :=
      funext fun i => SimplexCategory.image_ι_eq (congrFun fac i)
    rfl

end Published2.Reedy
