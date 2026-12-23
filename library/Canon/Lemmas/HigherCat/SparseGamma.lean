import Canon.Lemmas.HigherCat.GammaMonoid
import Mathlib.Data.ZMod.Basic

/-!
# The `Γ`-space of sparse tuples of bits

The tuples of bits with at most four entries `1` form a `Γ`-set inside Segal's `Γ`-set of the
group with two elements: a map of pointed sets, which sums over its fibres, cannot raise the
number of entries `1`.  It is not special, the quintuple with five entries `1` being absent, but
every bit still has a dual in its bar construction, by a quadruple.  It is a test object for
notions that ask for a symmetric monoidal object and not merely for duals.

## Main definitions

* `HigherCat.sparseTuples`: the `Γ`-set of tuples of bits with at most four entries `1`.
* `HigherCat.sparseGamma`: the same with discrete spaces as values, and `sparseGamma.one` its
  object given by the bit `1`.
-/

namespace HigherCat

open CategoryTheory Simplicial Opposite

/-- A tuple of bits is sparse when at most four of its entries are `1`. -/
def IsSparseTuple {m : ℕ} (a : Fin m → ZMod 2) : Prop :=
  (Finset.univ.filter fun i => a i ≠ 0).card ≤ 4

/-- Pushing a sparse tuple forward along a map of pointed sets gives a sparse tuple: an entry of
the sum that is not zero has a nonzero summand. -/
theorem IsSparseTuple.gammaPush {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) {a : Fin m → ZMod 2}
    (h : IsSparseTuple a) : IsSparseTuple (gammaPush f a) := by
  classical
  refine le_trans ?_ ((Finset.card_image_le (s := Finset.univ.filter fun i => a i ≠ 0)
    (f := fun i => f i.succ)).trans h)
  refine le_trans (Finset.card_image_of_injective _ (Fin.succ_injective k)).ge
    (Finset.card_le_card fun b hb => ?_)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Finset.mem_filter.1 hj).2
  exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, fun h0 => hi (by
    rw [h0, ite_self])⟩, by_contra fun hne => hi (if_neg hne)⟩

/-- The `Γ`-set of sparse tuples of bits: the tuples with at most four entries `1`, on which a map
of pointed sets acts by summing over its fibres.  It is not special: the quintuple with all entries
`1` is missing. -/
def sparseTuples : SegalGamma ⥤ Type where
  obj m := {a : Fin (show ℕ from m) → ZMod 2 // IsSparseTuple a}
  map f := ↾fun a => ⟨gammaPush f.hom.toFun a.1, a.2.gammaPush f.hom.toFun⟩
  map_id m := by
    ext a
    exact congrFun (gammaPush_id a.1) _
  map_comp f g := by
    ext a
    exact (congrFun (gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point a.1) _).symm

/-- The `Γ`-space of sparse tuples of bits, with discrete values. -/
def sparseGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0 :=
  sparseTuples ⋙ discrete ⋙ Functor.const _

/-- The object of the `Γ`-space of sparse tuples given by the bit `1`. -/
def sparseGamma.one : (sparseGamma.obj (1 : ℕ)).Obj :=
  (⟨![1], (Finset.card_filter_le _ _).trans (by simp)⟩ : sparseTuples.obj (1 : ℕ))

end HigherCat
