import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.GammaMonoid
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Commutative monoids as symmetric monoidal homotopy categories

The simplicial space all of whose levels are the discrete space on a set `S` has the discrete
category on `S` as its homotopy category: every morphism is an identity. A commutative monoid
structure on `S` therefore makes this homotopy category symmetric monoidal, and all coherence
conditions hold because parallel morphisms are equal. Applied to the value at `⟨1⟩` of the
`Γ`-object of a commutative monoid `M`, whose objects are the `1`-tuples of elements of `M`,
this gives test objects for notions on the homotopy categories of `Γ`-objects: the structure
given by the addition of `M`, and structures given by other operations on the same set.

## Main definitions and results

* `HigherCat.hoCat.exists_eq_eqToHom_of_discrete`: every morphism of the homotopy category of a
  simplicial space with all levels the discrete space on a set is an identity.
* `HigherCat.thinMonoidal`, `HigherCat.thinSymmetric`: symmetric monoidal structures on a
  category with at most one morphism between two objects.
* `HigherCat.discreteMonoidal`, `HigherCat.discreteSymmetric`: the structure given by a
  commutative monoid structure on the set.
* `HigherCat.gammaOne M`: the `Γ`-object of simplicial spaces of a commutative monoid `M`.
* `HigherCat.gammaOneMonoidal`, `HigherCat.gammaOneSymmetric`: the structure given by a
  commutative monoid structure on the set of `1`-tuples of elements of `M`.
* `HigherCat.maxTuple`: the maximum, a second commutative monoid structure on the `1`-tuples of
  natural numbers.
-/

namespace HigherCat

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite NUpleSimplicialSpace

/-! ### The homotopy category of a set -/

section DiscreteSet

variable (S : Type u)

/-- In the homotopy category of the simplicial space with all levels the discrete space on a
set, every morphism is an identity: its source and target are equal, and it is the transport
along this equality. -/
theorem hoCat.exists_eq_eqToHom_of_discrete {p q : hoCat (discreteSpace.obj (discrete.obj S))}
    (f : p ⟶ q) : ∃ h : p = q, f = eqToHom h := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
  refine hoCat.hom_induction (X := discreteSpace.obj (discrete.obj S))
    (P := fun {x y} g => ∃ h : hoCat.mk x = hoCat.mk y, g = eqToHom h) (fun x => ⟨rfl, rfl⟩) ?_ f
  rintro x y z g a ⟨h, rfl⟩
  have hyz : y = z := (discreteSpace.homObjEquiv (discrete.obj S) y z a).src_eq.symm.trans
    (discreteSpace.homObjEquiv (discrete.obj S) y z a).tgt_eq
  subst hyz
  have ha : a = (discreteSpace.obj (discrete.obj S)).idHom y :=
    (discreteSpace.homObjEquiv (discrete.obj S) y y).injective
      (SSet.Edge.ext ((discreteSpace.homObjEquiv (discrete.obj S) y y a).src_eq.trans
        (discreteSpace.homObjEquiv (discrete.obj S) y y _).src_eq.symm))
  subst ha
  exact ⟨h, by rw [hoCat.homMk_idHom, Category.comp_id]⟩

/-- In the homotopy category of the simplicial space with all levels the discrete space on a
set there is at most one morphism between two objects. -/
theorem hoCat.subsingleton_hom_of_discrete (p q : hoCat (discreteSpace.obj (discrete.obj S))) :
    Subsingleton (p ⟶ q) :=
  ⟨fun f g => by
    obtain ⟨h, rfl⟩ := hoCat.exists_eq_eqToHom_of_discrete S f
    obtain ⟨-, rfl⟩ := hoCat.exists_eq_eqToHom_of_discrete S g
    rfl⟩

end DiscreteSet

/-! ### Symmetric monoidal structures on categories with at most one morphism between objects -/

section Thin

variable {C : Type u} [Category.{v} C] (hC : ∀ X Y : C, Subsingleton (X ⟶ Y))

include hC in
/-- A monoidal structure on a category with at most one morphism between any two objects, from
an operation on objects that acts on morphisms and is associative and unital up to
isomorphism: all coherence conditions hold because parallel morphisms are equal. -/
@[instance_reducible]
def thinMonoidal (tensor : C → C → C) (unit : C)
    (map : ∀ {X X' Y Y' : C}, (X ⟶ X') → (Y ⟶ Y') → (tensor X Y ⟶ tensor X' Y'))
    (assoc : ∀ X Y Z : C, tensor (tensor X Y) Z ≅ tensor X (tensor Y Z))
    (leftUnit : ∀ X : C, tensor unit X ≅ X) (rightUnit : ∀ X : C, tensor X unit ≅ X) :
    MonoidalCategory C where
  tensorObj := tensor
  whiskerLeft X _ _ f := map (𝟙 X) f
  whiskerRight f Y := map f (𝟙 Y)
  tensorHom f g := map f g
  tensorUnit := unit
  associator := assoc
  leftUnitor := leftUnit
  rightUnitor := rightUnit
  tensorHom_def _ _ := (hC _ _).elim _ _
  id_tensorHom_id _ _ := (hC _ _).elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := (hC _ _).elim _ _
  whiskerLeft_id _ _ := (hC _ _).elim _ _
  id_whiskerRight _ _ := (hC _ _).elim _ _
  associator_naturality _ _ _ := (hC _ _).elim _ _
  leftUnitor_naturality _ := (hC _ _).elim _ _
  rightUnitor_naturality _ := (hC _ _).elim _ _
  pentagon _ _ _ _ := (hC _ _).elim _ _
  triangle _ _ := (hC _ _).elim _ _

include hC in
/-- A symmetric structure on a monoidal category with at most one morphism between any two
objects, from isomorphisms exchanging the two factors of a tensor product. -/
@[instance_reducible]
def thinSymmetric [MonoidalCategory C] (braiding : ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X) :
    SymmetricCategory C where
  braiding := braiding
  braiding_naturality_right _ _ _ _ := (hC _ _).elim _ _
  braiding_naturality_left _ _ := (hC _ _).elim _ _
  hexagon_forward _ _ _ := (hC _ _).elim _ _
  hexagon_reverse _ _ _ := (hC _ _).elim _ _
  symmetry _ _ := (hC _ _).elim _ _

include hC in
/-- Two braided monoidal structures on a category with at most one morphism between any two
objects, with the same tensor product of objects and the same unit object, are identified: the
identity functor, from the category with the first structure to the category with the second,
has a braided monoidal structure. -/
theorem nonempty_braided_id_of_thin (m₁ m₂ : MonoidalCategory C)
    (b₁ : @BraidedCategory C _ m₁) (b₂ : @BraidedCategory C _ m₂)
    (hobj : ∀ X Y : C, @tensorObj C _ m₁.toMonoidalCategoryStruct X Y =
      @tensorObj C _ m₂.toMonoidalCategoryStruct X Y)
    (hunit : @tensorUnit C _ m₁.toMonoidalCategoryStruct =
      @tensorUnit C _ m₂.toMonoidalCategoryStruct) :
    Nonempty (@Functor.Braided C _ m₁ b₁ C _ m₂ b₂ (𝟭 C)) :=
  ⟨@Functor.Braided.mk C _ m₁ b₁ C _ m₂ b₂ (𝟭 C)
    (@Functor.CoreMonoidal.toMonoidal C _ m₁ C _ m₂ (𝟭 C)
      (@Functor.CoreMonoidal.mk C _ m₁ C _ m₂ (𝟭 C) (eqToIso hunit.symm)
        (fun X Y => eqToIso (hobj X Y).symm) (fun _ _ => (hC _ _).elim _ _)
        (fun _ _ => (hC _ _).elim _ _) (fun _ _ _ => (hC _ _).elim _ _)
        (fun _ => (hC _ _).elim _ _) (fun _ => (hC _ _).elim _ _)))
    (fun _ _ => (hC _ _).elim _ _)⟩

end Thin

/-! ### Commutative monoids as symmetric monoidal categories with only identity morphisms -/

section DiscreteMonoid

variable (S : Type u) (op : S → S → S) (e : S)
  (hassoc : ∀ a b c : S, op (op a b) c = op a (op b c)) (hcomm : ∀ a b : S, op a b = op b a)
  (hleft : ∀ a : S, op e a = a)

/-- The element of `S` that an object of the homotopy category of the simplicial space with all
levels the discrete space on `S` is. -/
def discreteEl (p : hoCat (discreteSpace.obj (discrete.obj S))) : S :=
  p.as

include hassoc hcomm hleft in
/-- The monoidal structure that a commutative monoid structure on a set `S`, with operation `op`
and neutral element `e`, gives to the homotopy category of the simplicial space with all levels
the discrete space on `S`: the tensor product of objects is `op` and the unit is `e`. -/
@[instance_reducible]
noncomputable def discreteMonoidal :
    MonoidalCategory (hoCat (discreteSpace.obj (discrete.obj S))) :=
  thinMonoidal (hoCat.subsingleton_hom_of_discrete S)
    (fun p q => hoCat.mk (op (discreteEl S p) (discreteEl S q))) (hoCat.mk e)
    (fun {p p' q q'} f g => eqToHom (by
      obtain ⟨rfl, -⟩ := hoCat.exists_eq_eqToHom_of_discrete S f
      obtain ⟨rfl, -⟩ := hoCat.exists_eq_eqToHom_of_discrete S g
      rfl))
    (fun p q r => eqToIso (congrArg hoCat.mk (hassoc _ _ _)))
    (fun p => eqToIso (congrArg hoCat.mk (hleft _)))
    (fun p => eqToIso (congrArg hoCat.mk ((hcomm _ _).trans (hleft _))))

/-- The symmetry of the monoidal structure given by a commutative monoid structure. -/
@[instance_reducible]
noncomputable def discreteSymmetric :
    letI := discreteMonoidal S op e hassoc hcomm hleft
    SymmetricCategory (hoCat (discreteSpace.obj (discrete.obj S))) :=
  letI := discreteMonoidal S op e hassoc hcomm hleft
  thinSymmetric (hoCat.subsingleton_hom_of_discrete S)
    (fun _ _ => eqToIso (congrArg hoCat.mk (hcomm _ _)))

end DiscreteMonoid

/-! ### The Γ-object of a commutative monoid -/

section GammaMonoid

variable (M : Type u) [AddCommMonoid M]

/-- The Γ-object of simplicial spaces with discrete levels of a commutative monoid `M`: its
value at `⟨m⟩` has the `m`-tuples of elements of `M` as objects and only identity arrows. -/
abbrev gammaOne : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1) :=
  (gammaConst 1).obj (AddCommMonCat.of M)

/-- The functor induced on homotopy categories by a morphism `f` of `Γ` sends the object given
by a tuple to the object given by its push-forward along `f`. -/
theorem hoCat_map_gammaOne_obj_mk {m m' : SegalGamma} (f : m ⟶ m') (t : Fin m → M) :
    (hoCat.map ((gammaOne M).map f)).obj (hoCat.mk (X := (gammaOne M).obj m) t) =
      hoCat.mk (X := (gammaOne M).obj m') (gammaPush f.hom.toFun t) :=
  rfl

/-- Pushing a pair forward along the first Segal morphism gives its first entry, along the
second its second entry, and along the map from `⟨2⟩` to `⟨1⟩` with value `1` at both elements
the sum of the two. -/
theorem gammaPush_pair (t : Fin 2 → M) :
    gammaPush (m := 2) (k := 1) (SegalGamma.segalMorphism 2 0).hom.toFun t = (fun _ => t 0) ∧
      gammaPush (m := 2) (k := 1) (SegalGamma.segalMorphism 2 1).hom.toFun t = (fun _ => t 1) ∧
        gammaPush (m := 2) (k := 1) (Fin.cases 0 ![1, 1]) t = fun _ => t 0 + t 1 := by
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [gammaPush, SegalGamma.segalMorphism]
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [gammaPush, Fin.sum_univ_two, SegalGamma.segalMorphism]
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [gammaPush, Fin.sum_univ_two]

/-- The symmetric monoidal structure on the homotopy category of the value at `⟨1⟩` of the
Γ-object of `M` given by a commutative monoid structure, with operation `op` and neutral
element `e`, on the set of `1`-tuples of elements of `M`. -/
@[instance_reducible]
noncomputable def gammaOneMonoidal (op : (Fin 1 → M) → (Fin 1 → M) → (Fin 1 → M))
    (e : Fin 1 → M) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b, op a b = op b a) (hleft : ∀ a, op e a = a) :
    MonoidalCategory (hoCat ((gammaOne M).obj (1 : ℕ))) :=
  discreteMonoidal (Fin 1 → M) op e hassoc hcomm hleft

/-- The symmetry of the structure given by a commutative monoid structure on the `1`-tuples. -/
@[instance_reducible]
noncomputable def gammaOneSymmetric (op : (Fin 1 → M) → (Fin 1 → M) → (Fin 1 → M))
    (e : Fin 1 → M) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b, op a b = op b a) (hleft : ∀ a, op e a = a) :
    letI := gammaOneMonoidal M op e hassoc hcomm hleft
    SymmetricCategory (hoCat ((gammaOne M).obj (1 : ℕ))) :=
  discreteSymmetric (Fin 1 → M) op e hassoc hcomm hleft

end GammaMonoid

/-! ### The maximum of natural numbers -/

/-- The maximum of two `1`-tuples of natural numbers. -/
def maxTuple (s t : Fin 1 → ℕ) : Fin 1 → ℕ :=
  fun _ => max (s 0) (t 0)

/-- The maximum is an associative and commutative operation on `1`-tuples of natural numbers
with neutral element the tuple `0`. -/
theorem maxTuple_laws :
    (∀ a b c : Fin 1 → ℕ, maxTuple (maxTuple a b) c = maxTuple a (maxTuple b c)) ∧
      (∀ a b : Fin 1 → ℕ, maxTuple a b = maxTuple b a) ∧
        ∀ a : Fin 1 → ℕ, maxTuple 0 a = a :=
  ⟨fun a b c => funext fun _ => max_assoc _ _ _, fun a b => funext fun _ => max_comm _ _,
    fun a => funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact Nat.zero_max _⟩

end HigherCat
