import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.Discrete
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Nat

/-!
# The `Γ`-object of a commutative monoid

Segal's `Γ`-set of a commutative monoid `M` has the `m`-tuples of elements of `M` at `⟨m⟩`, and a
map of pointed sets acts by summing over its fibres.  This file builds it, and from it the
`Γ`-objects of n-uple simplicial spaces with discrete levels attached to a diagram of
commutative monoids indexed by the multi-indices.  The constant diagrams give the symmetric
monoidal categories with only identity morphisms that are the commutative monoids; they are test
objects for the notions defined on `Γ`-objects.

## Main definitions

* `HigherCat.gammaPush f a`: the push-forward of a tuple along a map of pointed sets.
* `HigherCat.gammaSet`: Segal's `Γ`-set of a commutative monoid, as a functor of the monoid.
* `HigherCat.gammaMonoid`: the `Γ`-object with discrete levels of a diagram of commutative
  monoids.
* `HigherCat.gammaConst n`: the `Γ`-object of a commutative monoid, constant in the multi-index.
* `HigherCat.natChains`: the chains of natural numbers, a diagram of commutative monoids indexed
  by the multi-indices of length one; its `Γ`-object is the nerve of the natural numbers as a
  symmetric monoidal poset.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat

section Push

variable {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- The push-forward of a tuple of elements of a commutative monoid along a map
`f : ⟨m⟩ → ⟨k⟩` of pointed sets: the entry at `j` is the sum of the entries at the elements of
the fibre of `f` over `j`.  The indices `i : Fin m` and `j : Fin k` stand for the elements
`i + 1` and `j + 1` of the pointed sets, so that the entries sent to the base point are
dropped. -/
def gammaPush {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (a : Fin m → M) : Fin k → M :=
  fun j => ∑ i : Fin m, if f i.succ = j.succ then a i else 0

/-- Pushing forward along the identity does nothing. -/
theorem gammaPush_id {m : ℕ} (a : Fin m → M) : gammaPush id a = a := by
  funext j
  simp [gammaPush, Fin.succ_inj]

/-- Pushing forward along a composite of pointed maps is pushing forward twice. -/
theorem gammaPush_comp {m k l : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (g : Fin (k + 1) → Fin (l + 1))
    (hg : g 0 = 0) (a : Fin m → M) : gammaPush g (gammaPush f a) = gammaPush (g ∘ f) a := by
  funext t
  simp only [gammaPush, Function.comp_apply]
  have h1 : ∀ j : Fin k, (if g j.succ = t.succ then
      (∑ i : Fin m, if f i.succ = j.succ then a i else 0) else 0) =
      ∑ i : Fin m, if g j.succ = t.succ then (if f i.succ = j.succ then a i else 0) else 0 := by
    intro j
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Fin.eq_zero_or_eq_succ (f i.succ) with h | ⟨j0, h⟩
  · have : ¬ (g 0 = t.succ) := by rw [hg]; exact (Fin.succ_ne_zero t).symm
    simp [h, this, (Fin.succ_ne_zero _).symm]
  · rw [Finset.sum_eq_single j0]
    · simp [h]
    · intro j _ hj
      simp [h, Fin.succ_inj, Ne.symm hj]
    · intro hj
      exact absurd (Finset.mem_univ j0) hj

/-- Pushing forward commutes with applying a homomorphism of monoids to the entries. -/
theorem gammaPush_map {m k : ℕ} (φ : M →+ N) (f : Fin (m + 1) → Fin (k + 1)) (a : Fin m → M) :
    φ ∘ gammaPush f a = gammaPush f (φ ∘ a) := by
  funext j
  simp only [gammaPush, Function.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

end Push

/-- Segal's `Γ`-set of a commutative monoid `M`, as a functor of the monoid: its value at `⟨m⟩`
is the set of `m`-tuples of elements of `M`, and a map of pointed sets acts by summing over
its fibres. -/
def gammaSet : AddCommMonCat.{u} ⥤ SegalGamma ⥤ Type u where
  obj M :=
    { obj := fun m => Fin m → M
      map := fun f => ↾gammaPush f.hom.toFun
      map_id := fun m => by
        ext a j
        exact congrFun (gammaPush_id a) j
      map_comp := fun f g => by
        ext a j
        exact (congrFun (gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point a) j).symm }
  map φ :=
    { app := fun m => ↾fun a => φ.hom ∘ a
      naturality := fun m k f => by
        ext a j
        exact congrFun (gammaPush_map φ.hom f.hom.toFun a) j }
  map_id M := by
    ext m a
    rfl
  map_comp φ ψ := by
    ext m a
    rfl

variable {n : ℕ}

/-- The `Γ`-object of n-uple simplicial spaces with discrete levels attached to a diagram `𝓜` of
commutative monoids indexed by the multi-indices, as a functor of the diagram: its value at
`⟨m⟩` has at the multi-index `l` the discrete simplicial set on the `m`-tuples of elements of
`𝓜(l)`. -/
def gammaMonoid : ((Fin n → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{u}) ⥤
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  (Functor.whiskeringRight _ _ _).obj gammaSet ⋙ flipFunctor _ _ _ ⋙
    (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj discrete)

/-- The `Γ`-object of n-uple simplicial spaces attached to a commutative monoid `M`, constant in
the multi-index, as a functor of the monoid: every level of its value at `⟨m⟩` is the discrete
simplicial set on the `m`-tuples of elements of `M`.  It is the symmetric monoidal
(∞,n)-category whose objects are the elements of `M`, with only identity morphisms, and the sum
as the tensor product. -/
def gammaConst (n : ℕ) : AddCommMonCat.{u} ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  Functor.const _ ⋙ gammaMonoid

variable {M : Type u} [AddCommMonoid M]

/-- The vertex of the level `k` of the `Γ`-object of a commutative monoid, at `⟨1⟩`, given by an
element of the monoid; at the multi-index `(0, …, 0)` it is an object. -/
def gammaConst.ofElement (n : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ) (a : M) :
    ((((gammaConst n).obj (AddCommMonCat.of M)).obj (1 : ℕ)).obj k) _⦋0⦌ :=
  fun _ => a

/-- The element of the monoid that a vertex of a level of its `Γ`-object at `⟨1⟩` is. -/
def gammaConst.toElement {n : ℕ} {k : (Fin n → SimplexCategory)ᵒᵖ}
    (x : ((((gammaConst n).obj (AddCommMonCat.of M)).obj (1 : ℕ)).obj k) _⦋0⦌) : M :=
  x 0

/-- The fold map `⟨2⟩ ⟶ ⟨1⟩` of Segal's category: both elements other than the base point go
to `1`. -/
def SegalGamma.fold : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j : Fin 3 => if j = 0 then (0 : Fin 2) else 1
      map_point := rfl }

/-- The map `⟨0⟩ ⟶ ⟨1⟩` of Segal's category. -/
def SegalGamma.fromZero : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun _ : Fin 1 => (0 : Fin 2)
      map_point := rfl }

/-- The collapse `⟨1⟩ ⟶ ⟨1⟩` of Segal's category: everything goes to the base point. -/
def SegalGamma.collapse : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun _ : Fin 2 => (0 : Fin 2)
      map_point := rfl }

/-- In the `Γ`-object of a commutative monoid, the Segal morphism `γ_β` picks the entry number
`β` of a tuple. -/
theorem gammaConst_map_segalMorphism (m : ℕ) (β : Fin m) (a : Fin m → M)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ) :
    ((((gammaConst n).obj (AddCommMonCat.of M)).map (SegalGamma.segalMorphism m β)).app k).app c
      a = fun _ => a β := by
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change gammaPush _ _ 0 = _
  simp only [gammaPush, SegalGamma.segalMorphism]
  rw [Finset.sum_eq_single β]
  · simp
  · intro b _ hb
    have : ¬ (b : ℕ) = β := fun h => hb (Fin.ext h)
    simp [this]
  · intro h0
    exact absurd (Finset.mem_univ β) h0

/-- In the `Γ`-object of a commutative monoid, the fold map adds the two entries of a pair. -/
theorem gammaConst_map_fold (a : Fin 2 → M) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ) :
    ((((gammaConst n).obj (AddCommMonCat.of M)).map SegalGamma.fold).app k).app c a =
      fun _ => a 0 + a 1 := by
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change gammaPush _ _ 0 = _
  simp [gammaPush, Fin.sum_univ_two, SegalGamma.fold]

/-- In the `Γ`-object of a commutative monoid, the map `⟨0⟩ ⟶ ⟨1⟩` gives the zero element. -/
theorem gammaConst_map_fromZero (a : Fin 0 → M) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ) :
    ((((gammaConst n).obj (AddCommMonCat.of M)).map SegalGamma.fromZero).app k).app c a =
      fun _ => 0 := by
  funext j
  change gammaPush _ _ j = _
  simp [gammaPush]

/-- In the `Γ`-object of a commutative monoid, the collapse sends every element to zero. -/
theorem gammaConst_map_collapse (a : Fin 1 → M) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ) :
    ((((gammaConst n).obj (AddCommMonCat.of M)).map SegalGamma.collapse).app k).app c a =
      fun _ => 0 := by
  funext j
  change gammaPush _ _ j = _
  simp [gammaPush, SegalGamma.collapse, (Fin.succ_ne_zero _).symm]

/-! ### The natural numbers as a symmetric monoidal poset -/

/-- The monotone maps from `{0, …, l}` to the natural numbers, as a submonoid of all maps under
pointwise addition. -/
def natChainSubmonoid (l : ℕ) : AddSubmonoid (Fin (l + 1) → ℕ) where
  carrier := {f | Monotone f}
  zero_mem' := monotone_const
  add_mem' hf hg := hf.add hg

/-- The diagram of commutative monoids, indexed by the multi-indices of length one, of the
chains `c₀ ≤ ⋯ ≤ c_l` of natural numbers under pointwise addition.  Its `Γ`-object
`gammaMonoid.obj natChains` is the nerve of the natural numbers as an ordered commutative
monoid, that is as a symmetric monoidal poset. -/
def natChains : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{0} where
  obj k := AddCommMonCat.of (natChainSubmonoid (k.unop 0).len)
  map θ := AddCommMonCat.ofHom
    { toFun := fun f => ⟨fun i => f.1 ((θ.unop 0).toOrderHom i),
        f.2.comp (θ.unop 0).toOrderHom.monotone⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Multiplication of a chain of natural numbers by the chain of zeros and ones that a
morphism from a multi-index `l` to the multi-index `(1)` is, as a homomorphism of monoids. -/
def natChains.cutHom (l : (Fin 1 → SimplexCategory)ᵒᵖ)
    (φ : l.unop ⟶ (fun _ => ⦋1⦌ : Fin 1 → SimplexCategory)) :
    natChainSubmonoid (l.unop 0).len →+ natChainSubmonoid (l.unop 0).len where
  toFun f := ⟨fun i => f.1 i * ((φ 0).toOrderHom i : ℕ), fun _ _ h =>
    Nat.mul_le_mul (f.2 h) ((φ 0).toOrderHom.monotone h)⟩
  map_zero' := Subtype.ext (funext fun _ => Nat.zero_mul _)
  map_add' _ _ := Subtype.ext (funext fun _ => Nat.add_mul _ _ _)

/-- The object `1` of the nerve of the natural numbers. -/
def natChains.one : ((gammaMonoid.obj natChains).obj (1 : ℕ)).Obj :=
  fun _ => ⟨fun _ => 1, monotone_const⟩

end HigherCat
