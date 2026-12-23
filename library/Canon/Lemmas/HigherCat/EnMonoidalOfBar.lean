import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.MonoidNerveMonoidal
import Canon.Lemmas.HigherCat.PrependIndex

/-!
# Monoidal higher categories from their bar constructions

An `E_k`-monoidal `(∞, n)`-category is a k-uple monoid in `(∞, n)`-categories, an (n+k)-uple
simplicial space whose first `k` directions are those of the products. Here such a space `X` is
numbered as an `(∞, n + k)`-category is, by `Fin (n + k)`, and `EnMonoidalCategory.ofBar X` is
the `E_k`-monoidal `(∞, n)`-category that it is the bar construction of.

## Main definitions

* `HigherCat.EnMonoidalCategory.ofBar`: the `E_k`-monoidal `(∞, n)`-category with a given bar
  construction.
* `HigherCat.EnMonoidalCategory.ofMonoid`: a monoid as a monoidal `(∞, 0)`-category.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {n k : ℕ}

/-- An (n+k)-uple simplicial space with its directions numbered by `Fin (k + n)`. -/
def NUpleSimplicialSpace.swapIndices (X : NUpleSimplicialSpace.{u} (n + k)) :
    NUpleSimplicialSpace.{u} (k + n) :=
  (Functor.pi' fun j : Fin (n + k) => Pi.eval (fun _ : Fin (k + n) => SimplexCategory)
    (Fin.cast (Nat.add_comm n k) j)).op ⋙ X

/-- The `E_k`-monoidal `(∞, n)`-category with a given bar construction `X`; for `k = 0` the object
`x` is its unit. -/
def EnMonoidalCategory.ofBar (X : NUpleSimplicialSpace.{u} (n + k))
    (hX : IsIteratedMonoid k X.swapIndices) (x : X.Obj) : EnMonoidalCategory.{u} k n :=
  ⟨_, hX, fun _ => x⟩

/-- An `(∞, n)`-category is the bar construction of an `E_0`-monoidal `(∞, n)`-category. -/
theorem isIteratedMonoid_zero_swapIndices {X : NUpleSimplicialSpace.{u} n}
    (hX : IsInftyNCategory X) : IsIteratedMonoid 0 (X.swapIndices (k := 0)) := by
  refine ⟨fun a => ?_, fun i => i.elim0, fun i => i.elim0⟩
  have e : prependIndexFunctor a n ⋙ Functor.pi' (fun j : Fin n =>
      Pi.eval (fun _ : Fin (0 + n) => SimplexCategory) (Fin.cast (Nat.add_comm n 0) j)) = 𝟭 _ := by
    refine Functor.pi_ext _ _ fun j => ?_
    have h (i : Fin (0 + n)) (hi : i = Fin.natAdd 0 j) :
        prependIndexFunctor a n ⋙ Pi.eval (fun _ : Fin (0 + n) => SimplexCategory) i =
          Pi.eval (fun _ : Fin n => SimplexCategory) j := by
      subst hi
      exact prependIndexFunctor_comp_eval_natAdd a n j
    exact h _ (Fin.ext (Nat.zero_add _).symm)
  show IsInftyNCategory ((prependIndexFunctor a n ⋙ Functor.pi' (fun j : Fin n =>
      Pi.eval (fun _ : Fin (0 + n) => SimplexCategory) (Fin.cast (Nat.add_comm n 0) j))).op ⋙ X)
  rw [e]
  exact hX

/-- The ordered set `Fin 2` is an `(∞, 1)`-category: its only isomorphisms are the identities. -/
theorem isInftyNCategory_nerve_fin_two :
    IsInftyNCategory (discreteSpace.obj (nerve (Fin 2))) :=
  (discreteSpace.isCompleteNFoldSegal_nerve_iff (Fin 2)).2 fun _ _ f _ =>
    ⟨le_antisymm (leOfHom f) (leOfHom (inv f)), Subsingleton.elim _ _⟩

/-- The ordered set `Fin 2` with a base element, an `E_0`-monoidal `(∞, 1)`-category. -/
def EnMonoidalCategory.finTwo (c : Fin 2) : EnMonoidalCategory.{0} 0 1 :=
  .ofBar (discreteSpace.obj (nerve (Fin 2)))
    (isIteratedMonoid_zero_swapIndices isInftyNCategory_nerve_fin_two) (nerveEquiv.symm c)

/-- The nerve of a monoid `M`, as a category with one object, is the bar construction of a
monoidal `(∞, 0)`-category. -/
theorem isIteratedMonoid_one_nerve_singleObj (M : Type u) [Monoid M] : IsIteratedMonoid 1
    (swapIndices (n := 0) (k := 1) (discreteSpace.obj (nerve (SingleObj M)))) := by
  have h := discreteSpace.isKMonoidal_nerve_singleObj M
  refine ⟨fun a => ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun K => h.1.2.1 _, fun i => i.elim0⟩,
    fun i K hi => ?_, fun i K => h.1.1.1 _ K⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  show IsWeakEquivalence (CartesianMonoidalCategory.toUnit
    (discrete.obj ((nerve (SingleObj M)).obj (op (K (0 : Fin (1 + 0)))))))
  rw [show K (0 : Fin (1 + 0)) = ⦋0⦌ from hi]
  exact (isWeakEquivalence_toUnit_discrete_iff _).2 ⟨(nerveEquiv (C := SingleObj M)).unique⟩

/-- The monoid `M` as a monoidal `(∞, 0)`-category: its bar construction is the nerve of `M` as a
category with one object. -/
def EnMonoidalCategory.ofMonoid (M : Type u) [Monoid M] : EnMonoidalCategory.{u} 1 0 :=
  .ofBar (n := 0) (discreteSpace.obj (nerve (SingleObj M)))
    (isIteratedMonoid_one_nerve_singleObj M) (nerveEquiv.symm (SingleObj.star M))

end HigherCat
