import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.MonoidNerveComplete

/-!
# The double nerve of a partially ordered monoid is a delooping

A monoid `M` with a partial order for which the product is monotone in both arguments is a
monoidal category: its objects are the elements of `M`, there is a morphism from `x` to `y`
exactly when `x ≤ y`, and the tensor product is the product of `M`, which need not be
commutative. The double nerve `HigherCat.monoidNerve M` is the delooping of this monoidal
category: a 2-fold Segal space whose first direction composes the elements of `M`, with one
object only, and whose second direction is the nerve of the order, which is complete because
the order is antisymmetric. No condition on the invertible elements of `M` is needed, since
the first place is only asked to be discrete.

The order is given as a preorder together with its antisymmetry, so that the statements apply
to monoids that are declared with a preorder only.

## Main results

* `HigherCat.ofBisimplicial_monoidNerve_eq`: the double nerve is the bisimplicial set of
  chains of chains with discrete levels.
* `HigherCat.isKMonoidal_one_ofBisimplicial_monoidNerve`: the double nerve of a partially
  ordered monoid with monotone product is a 1-monoidal complete 1-fold Segal space in delooped
  form.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable (M : Type u) [Monoid M] [Preorder M]

/-- The double nerve of a preordered monoid, regarded as a 2-uple simplicial space, is equal to
the bisimplicial set of chains of chains with discrete levels. -/
theorem ofBisimplicial_monoidNerve_eq :
    NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M) =
      monoidNerveSet M ⋙ discrete :=
  Functor.ext_of_iso (ofBisimplicialMonoidNerveIso M) (fun _ => rfl) (fun _ => rfl)

variable [MulLeftMono M] [MulRightMono M]

/-- The bisimplicial set of chains of chains of a monoid with an antisymmetric preorder whose
product is monotone in both arguments, with discrete levels, is a 1-monoidal complete 1-fold
Segal space in delooped form: a 2-fold Segal space whose levels with first index `0` have one
point, and whose second direction is complete. -/
theorem isKMonoidal_one_monoidNerveSet_comp_discrete
    (hanti : ∀ a b : M, a ≤ b → b ≤ a → a = b) :
    IsKMonoidal 1 0 (monoidNerveSet M ⋙ discrete) := by
  have hsub : ∀ k l : Fin 2 → SimplexCategory,
      Subsingleton ((monoidNerveSet M).obj (op ((freezeFunctor (0 : Fin 2) k).obj l))) :=
    fun k l => monoidNerveSet_subsingleton M _ rfl
  have hbij : ∀ k l : Fin 2 → SimplexCategory, Function.Bijective
      ((monoidNerveSet M).map ((freezeFunctor (0 : Fin 2) k).map (toZero l)).op) := fun k l =>
    ⟨fun a b _ => (hsub k _).elim a b, fun b =>
      ⟨OrderHom.const _ (MonoidChain.ofList [] _), (hsub k l).elim _ b⟩⟩
  refine ⟨⟨(isNFoldSegal_comp_discrete_iff _).2 ⟨fun i k => ?_, fun i k l => ?_⟩,
    fun _ => discrete_kanComplex _, fun i hi => ?_, fun j hj => ?_⟩, fun j hj i hi k => ?_⟩
  · fin_cases i
    · exact monoidColumn.isStrictSegal M (k 1).len
    · exact orderNerve.isStrictSegal (MonoidChain M (k 0).len)
  · fin_cases i
    · exact hbij k l
    · exact (Function.bijective_id :
        Function.Bijective (id : (Fin 1 →o MonoidChain M (k 0).len) → _))
  · obtain rfl : i = 1 := by
      fin_cases i
      · exact absurd hi (by decide)
      · rfl
    exact (satisfiesCSS_comp_discrete_iff _ 1).2 fun k =>
      (isCompleteSegalSpace_orderSpace_iff
        (MonoidChain M (zeroAfter (1 : Fin 2) k 0).len)).2 fun _ _ hcc' hc'c =>
        Subtype.ext (funext fun i => funext fun j => hanti _ _ (hcc' i j) (hc'c i j))
  · obtain rfl : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd hj (by decide)
    exact (satisfiesSC_iff_isWeakEquivalence _ 0).2 fun k =>
      ⟨⟨_, 𝟙 _, isWeakEquivalence_id _⟩, fun x =>
        (isWeakEquivalence_discrete_map_iff _).2 (hbij k x)⟩
  · obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := Fin.ext hi
    have hs := hsub (fun _ => ⦋1⦌) k
    exact (isWeakEquivalence_toUnit_discrete_iff _).2
      ⟨⟨⟨OrderHom.const _ (MonoidChain.ofList [] _)⟩, fun b => hs.elim _ _⟩⟩

/-- The double nerve of a monoid with an antisymmetric preorder whose product is monotone in
both arguments is a 1-monoidal complete 1-fold Segal space in delooped form: the delooping of
the monoidal category of the order, with the product of the monoid as tensor product. -/
theorem isKMonoidal_one_ofBisimplicial_monoidNerve
    (hanti : ∀ a b : M, a ≤ b → b ≤ a → a = b) :
    IsKMonoidal 1 0 (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M)) := by
  rw [ofBisimplicial_monoidNerve_eq]
  exact isKMonoidal_one_monoidNerveSet_comp_discrete M hanti

end HigherCat
