import Canon.Lemmas.HigherCat.OrderedMonoidNerve
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Two small test objects for functors out of Segal's category

The functor `HigherCat.constSetGamma n` sends `⟨m⟩` to the constant n-uple simplicial space on
the set `⟨m⟩`, so that its values at different objects of Segal's category `Γ` are told apart
by the number of their points, and its maps by their values on the elements. The monoid
`HigherCat.TwoMonoid` with two elements, ordered by equality, is a symmetric monoidal category
with two objects and only identity morphisms: its space of objects is not weakly contractible.
Both serve to tell a construction on functors out of `Γ` from a wrong variant of it.

## Main definitions and results

* `HigherCat.constSetGamma n`: the functor `⟨m⟩ ↦ ⟨m⟩`, with constant spaces.
* `HigherCat.constSetGamma_obj_ne`: its values at `⟨1⟩` and `⟨0⟩` differ in every level.
* `HigherCat.TwoMonoid`: the monoid with two elements ordered by equality.
* `HigherCat.not_isWeakEquivalence_orderedGamma_twoMonoid`: its space of objects has no weak
  homotopy equivalence to a connected simplicial set.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite Limits

/-- The functor from Segal's category to n-uple simplicial spaces that sends `⟨m⟩` to the
constant n-uple simplicial space on the set `⟨m⟩`, and a pointed map to itself. -/
def constSetGamma (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{u} n where
  obj m := (Functor.const _).obj ((Functor.const _).obj (ULift.{u} (Fin ((show ℕ from m) + 1))))
  map g := (Functor.const _).map ((Functor.const _).map (↾ULift.map g.hom.toFun))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The levels of the values of `constSetGamma` at `⟨1⟩` and at `⟨0⟩` are different simplicial
sets: the first has two vertices and the second has one. -/
theorem constSetGamma_obj_ne {n : ℕ} (K K' : (Fin n → SimplexCategory)ᵒᵖ) :
    ((constSetGamma.{u} n).obj (1 : ℕ)).obj K ≠ ((constSetGamma.{u} n).obj (0 : ℕ)).obj K' := by
  intro h
  have h2 : ULift.{u} (Fin 2) = ULift.{u} (Fin 1) :=
    congrArg (fun X : SSet.{u} => X.obj (op ⦋0⦌)) h
  have h3 := congrArg Nat.card h2
  simp at h3

/-- A commutative monoid with two elements, in any universe, ordered by equality. -/
def TwoMonoid : Type u := ULift.{u} (Multiplicative (ZMod 2))

/-- The monoid with two elements is a commutative monoid: the cyclic group of order two. -/
instance : CommMonoid TwoMonoid.{u} :=
  inferInstanceAs (CommMonoid (ULift.{u} (Multiplicative (ZMod 2))))

/-- The monoid with two elements is preordered by equality: `a ≤ b` means `a = b`. -/
instance : Preorder TwoMonoid.{u} where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans

/-- In the monoid with two elements, ordered by equality, multiplication on the left is monotone. -/
instance : MulLeftMono TwoMonoid.{u} := ⟨fun a _ _ h => congrArg (a * ·) h⟩

/-- The element of the monoid with two elements that is not the unit. -/
def TwoMonoid.gen : TwoMonoid.{u} := ULift.up (Multiplicative.ofAdd 1)

/-- A terminal simplicial set is connected: it has at most one path component. -/
theorem subsingleton_π₀_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T) :
    Subsingleton (SSet.π₀ T) := by
  have : Subsingleton (T _⦋0⦌) :=
    ⟨fun _ _ => SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  exact congrArg SSet.π₀.mk (Subsingleton.elim _ _)

/-- The space of objects of the symmetric monoidal category of the monoid with two elements
ordered by equality is the discrete space of its two elements: no map from it to a simplicial
set with at most one path component is a weak homotopy equivalence. -/
theorem not_isWeakEquivalence_orderedGamma_twoMonoid {T : SSet.{u}}
    (hT : Subsingleton (SSet.π₀ T))
    (f : ((orderedGamma TwoMonoid.{u}).obj (1 : ℕ)).obj (op (zeroIndex 1)) ⟶ T) :
    ¬ IsWeakEquivalence f := by
  intro hw
  have hb := (IsWeakEquivalence.bijective_mapπ₀ hw).1
  have h₁ : SSet.π₀.mk
      (X := discrete.obj ((orderNerve (MonoidChain TwoMonoid.{u} 1)).obj (op ⦋0⦌)))
      (orderedGamma.object (M := TwoMonoid.{u}) 1) =
      SSet.π₀.mk (orderedGamma.object (M := TwoMonoid.{u}) TwoMonoid.gen) :=
    hb (Subsingleton.elim _ _)
  have h₂ : orderedGamma.object (M := TwoMonoid.{u}) 1 =
      orderedGamma.object (M := TwoMonoid.{u}) TwoMonoid.gen :=
    (π₀DiscreteEquiv_mk _).symm.trans ((congrArg (π₀DiscreteEquiv _) h₁).trans
      (π₀DiscreteEquiv_mk _))
  have h₃ := congrArg orderedGamma.element h₂
  rw [orderedGamma.element_object, orderedGamma.element_object] at h₃
  have h₄ : (0 : ZMod 2) = 1 :=
    congrArg (fun t : TwoMonoid.{u} => Multiplicative.toAdd t.down) h₃
  exact absurd h₄ (by decide)

end HigherCat
