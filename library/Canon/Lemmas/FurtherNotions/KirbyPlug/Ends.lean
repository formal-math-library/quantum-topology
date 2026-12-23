/-
Finite sums of morphisms of a braided monoidal category with open ends of several kinds.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.OpenEnd
import Mathlib.Data.DFinsupp.BigOperators

/-!
# Open ends of several kinds

For a family `r j : P j ⟶ P j` of endomorphisms in a preadditive braided monoidal category,
`FurtherNotions.KirbyPlug.Ends r X Y` is the group of the finite sums of morphisms from `X` to `Y` with
an open end, the ends being at members of the family.  All operations on morphisms with an open end
(`FurtherNotions.KirbyPlug.Open`) are extended to such sums.

## Main definitions

* `FurtherNotions.KirbyPlug.Ends r X Y`.
* `FurtherNotions.KirbyPlug.Ends.comp`, `pre`, `left`, `right`, `pair`.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace FurtherNotions.KirbyPlug

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] {J : Type w}
  {P Q : J → C}

/-- Finite sums of **morphisms from `X` to `Y` with an open end** at one of the
`r j : P j ⟶ P j`. -/
abbrev Ends (r : ∀ j, P j ⟶ P j) (X Y : C) : Type max w v :=
  Π₀ j, Open (r j) X Y

namespace Ends

variable {r : ∀ j, P j ⟶ P j} {s : ∀ j, Q j ⟶ Q j} {W X Y Z : C}

open scoped Classical in
/-- A morphism with an open end at `r j`. -/
def mk (r : ∀ j, P j ⟶ P j) (j : J) (f : X ⊗ P j ⟶ Y) : Ends r X Y :=
  DFinsupp.single j (Open.mk (r j) f)

/-- The part of `mk r j f` with an end of kind `j` is `f`. -/
theorem mk_apply_self (j : J) (f : X ⊗ P j ⟶ Y) : mk r j f j = Open.mk (r j) f := by
  classical
  exact DFinsupp.single_eq_same

variable (r) in
/-- `mk r j f` has no part with an end of another kind. -/
theorem mk_apply_of_ne {j k : J} (h : k ≠ j) (f : X ⊗ P j ⟶ Y) : mk r j f k = 0 := by
  classical
  exact DFinsupp.single_eq_of_ne h

/-- The morphism `0` with an open end is `0`. -/
@[simp] theorem mk_zero (j : J) : mk r j (0 : X ⊗ P j ⟶ Y) = 0 := by
  classical
  exact DFinsupp.single_zero _

/-- Morphisms with open ends, followed by a morphism. -/
def comp (x : Ends r X Y) (g : Y ⟶ Z) : Ends r X Z :=
  x.mapRange (fun _ y => y.comp g) fun _ => Open.zero_comp g

/-- Morphisms with open ends, after a morphism. -/
def pre (f : X ⟶ Y) (x : Ends r Y Z) : Ends r X Z :=
  x.mapRange (fun _ y => Open.pre f y) fun _ => Open.pre_zero f

/-- The parts of a composite are the composites of the parts. -/
@[simp] theorem comp_apply (x : Ends r X Y) (g : Y ⟶ Z) (j : J) : x.comp g j = (x j).comp g := rfl

/-- The parts of a composite with a morphism in front are the composites of the parts. -/
@[simp] theorem pre_apply (f : X ⟶ Y) (x : Ends r Y Z) (j : J) : pre f x j = Open.pre f (x j) := rfl

/-- A single morphism with an open end is composed with a morphism behind it. -/
@[simp] theorem mk_comp (j : J) (f : X ⊗ P j ⟶ Y) (g : Y ⟶ Z) :
    (mk r j f).comp g = mk r j (f ≫ g) := by
  classical
  exact DFinsupp.mapRange_single

/-- A single morphism with an open end is composed with a morphism in front of it. -/
@[simp] theorem pre_mk (f : X ⟶ Y) (j : J) (g : Y ⊗ P j ⟶ Z) :
    pre f (mk r j g) = mk r j (f ▷ P j ≫ g) := by
  classical
  exact DFinsupp.mapRange_single

/-- Composition with a morphism behind is additive in the sum of morphisms with open ends. -/
@[simp] theorem add_comp (x y : Ends r X Y) (g : Y ⟶ Z) : (x + y).comp g = x.comp g + y.comp g := by
  ext j
  simp

/-- The composite of `0` with a morphism behind it is `0`. -/
@[simp] theorem zero_comp (g : Y ⟶ Z) : (0 : Ends r X Y).comp g = 0 := by
  ext j
  simp

/-- Composition with a morphism in front is additive in the sum of morphisms with open ends. -/
@[simp] theorem pre_add (f : X ⟶ Y) (x y : Ends r Y Z) : pre f (x + y) = pre f x + pre f y := by
  ext j
  simp

/-- The composite of a morphism in front with `0` is `0`. -/
@[simp] theorem pre_zero (f : X ⟶ Y) : pre f (0 : Ends r Y Z) = 0 := by
  ext j
  simp

/-- Composition with a morphism behind is additive in this morphism. -/
@[simp] theorem comp_add (x : Ends r X Y) (g h : Y ⟶ Z) : x.comp (g + h) = x.comp g + x.comp h := by
  ext j
  simp

/-- Composition with an identity behind changes nothing. -/
@[simp] theorem comp_id (x : Ends r X Y) : x.comp (𝟙 Y) = x := by
  ext j
  simp

/-- Composition with an identity in front changes nothing. -/
@[simp] theorem id_pre (x : Ends r X Y) : pre (𝟙 X) x = x := by
  ext j
  simp

/-- Two morphisms behind may be composed first. -/
@[simp] theorem comp_comp (x : Ends r W X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (x.comp f).comp g = x.comp (f ≫ g) := by
  ext j
  simp

/-- Two morphisms in front may be composed first. -/
@[simp] theorem pre_pre (f : W ⟶ X) (g : X ⟶ Y) (x : Ends r Y Z) :
    pre f (pre g x) = pre (f ≫ g) x := by
  ext j
  simp

/-- Composition in front and composition behind commute. -/
@[simp] theorem pre_comp (f : W ⟶ X) (x : Ends r X Y) (g : Y ⟶ Z) :
    (pre f x).comp g = pre f (x.comp g) := by
  ext j
  simp

/-- Only finitely many kinds of ends occur. -/
theorem exists_support (x : Ends r X Y) : ∃ t : Finset J, ∀ j ∉ t, x j = 0 := by
  classical
  exact ⟨x.support, fun j hj => DFinsupp.notMem_support_iff.1 hj⟩

variable [MonoidalPreadditive C]

/-- Morphisms with open ends, with a strand added on their left. -/
def left (Z : C) (x : Ends r X Y) : Ends r (Z ⊗ X) (Z ⊗ Y) :=
  x.mapRange (fun _ y => y.left Z) fun _ => Open.left_zero Z

/-- The parts of a sum beside strands on the left. -/
@[simp] theorem left_apply (Z : C) (x : Ends r X Y) (j : J) : left Z x j = (x j).left Z := rfl

/-- A single morphism with an open end beside strands on the left. -/
@[simp] theorem left_mk (Z : C) (j : J) (f : X ⊗ P j ⟶ Y) :
    left Z (mk r j f) = mk r j (rawLeft Z f) := by
  classical
  exact DFinsupp.mapRange_single

/-- Composition with a morphism in front is additive in this morphism. -/
@[simp] theorem add_pre (f g : X ⟶ Y) (x : Ends r Y Z) : pre (f + g) x = pre f x + pre g x := by
  ext j
  simp

/-- Strands on the left are put beside a sum part by part. -/
@[simp] theorem left_add (Z : C) (x y : Ends r X Y) : left Z (x + y) = left Z x + left Z y := by
  ext j
  simp

/-- Strands on the left of `0` give `0`. -/
@[simp] theorem left_zero (Z : C) : left Z (0 : Ends r X Y) = 0 := by
  ext j
  simp

/-- Strands on the left of a composite with a morphism behind. -/
@[simp] theorem left_comp (Z : C) (x : Ends r W X) (g : X ⟶ Y) :
    left Z (x.comp g) = (left Z x).comp (Z ◁ g) := by
  ext j
  simp

/-- Strands on the left of a composite with a morphism in front. -/
@[simp] theorem left_pre (Z : C) (f : W ⟶ X) (x : Ends r X Y) :
    left Z (pre f x) = pre (Z ◁ f) (left Z x) := by
  ext j
  simp

/-- A morphism of the strands on the left may pass the morphism with an open end. -/
theorem left_exchange (f : W ⟶ X) (x : Ends r Y Z) :
    (left W x).comp (f ▷ Z) = pre (f ▷ Y) (left X x) := by
  ext j
  exact Open.left_exchange f (x j)

/-- Two bundles of strands on the left may be put there one after the other. -/
theorem left_left (x : Ends r X Y) :
    (x.left (W ⊗ Z)).comp (α_ W Z Y).hom = pre (α_ W Z X).hom ((x.left Z).left W) := by
  ext j
  exact Open.left_left (x j)

/-- The unit object on the left changes nothing. -/
theorem left_unit (x : Ends r X Y) : (x.left (𝟙_ C)).comp (λ_ Y).hom = pre (λ_ X).hom x := by
  ext j
  exact Open.left_unit (x j)

variable {c : ∀ j, 𝟙_ C ⟶ P j ⊗ Q j} (h : ∀ j, Open.Carries (c j) (r j) (s j))

open scoped Classical in
/-- Morphisms with open ends, one after the other, the ends of one kind being joined. -/
def pair (x : Ends r X Y) (y : Ends s Y Z) : X ⟶ Z :=
  ∑ j ∈ x.support, Open.pair (h j) (x j) (y j)

/-- The pairing is a finite sum over the kinds of ends that occur. -/
theorem pair_eq_sum {x : Ends r X Y} {t : Finset J} (ht : ∀ j ∉ t, x j = 0) (y : Ends s Y Z) :
    pair h x y = ∑ j ∈ t, Open.pair (h j) (x j) (y j) := by
  classical
  refine (Finset.sum_subset (fun j hj => ?_) fun j _ hj => ?_)
  · by_contra hjt
    exact DFinsupp.mem_support_iff.1 hj (ht j hjt)
  · rw [DFinsupp.notMem_support_iff.1 hj, Open.zero_pair]

/-- The pairing is additive in the second sum. -/
@[simp] theorem pair_add (x : Ends r X Y) (y y' : Ends s Y Z) :
    pair h x (y + y') = pair h x y + pair h x y' := by
  simp [pair, Finset.sum_add_distrib]

/-- The pairing is additive in the first sum. -/
@[simp] theorem add_pair (x x' : Ends r X Y) (y : Ends s Y Z) :
    pair h (x + x') y = pair h x y + pair h x' y := by
  classical
  obtain ⟨t, ht⟩ := x.exists_support
  obtain ⟨t', ht'⟩ := x'.exists_support
  have h1 : ∀ j ∉ t ∪ t', x j = 0 ∧ x' j = 0 := fun j hj => by
    rw [Finset.mem_union, not_or] at hj
    exact ⟨ht j hj.1, ht' j hj.2⟩
  rw [pair_eq_sum h (t := t ∪ t') (fun j hj => by simp [h1 j hj]), pair_eq_sum h fun j hj =>
    (h1 j hj).1, pair_eq_sum h fun j hj => (h1 j hj).2, ← Finset.sum_add_distrib]
  simp

/-- The pairing with `0` on the right is `0`. -/
@[simp] theorem pair_zero (x : Ends r X Y) : pair h x (0 : Ends s Y Z) = 0 := by
  simp [pair]

/-- The pairing with `0` on the left is `0`. -/
@[simp] theorem zero_pair (y : Ends s Y Z) : pair h (0 : Ends r X Y) y = 0 := by
  simp [pair]

/-- A morphism behind the second sum is composed with the pairing. -/
@[simp] theorem pair_comp (x : Ends r W X) (y : Ends s X Y) (g : Y ⟶ Z) :
    pair h x (y.comp g) = pair h x y ≫ g := by
  simp [pair, Preadditive.sum_comp]

/-- A morphism between the two sums may belong to either of them. -/
@[simp] theorem pair_pre (x : Ends r W X) (g : X ⟶ Y) (y : Ends s Y Z) :
    pair h x (pre g y) = pair h (x.comp g) y := by
  obtain ⟨t, ht⟩ := x.exists_support
  rw [pair_eq_sum h ht, pair_eq_sum h (t := t) fun j hj => by simp [ht j hj]]
  simp

/-- A morphism in front of the first sum is composed with the pairing. -/
@[simp] theorem pre_pair (g : W ⟶ X) (x : Ends r X Y) (y : Ends s Y Z) :
    pair h (pre g x) y = g ≫ pair h x y := by
  obtain ⟨t, ht⟩ := x.exists_support
  rw [pair_eq_sum h ht, pair_eq_sum h (t := t) fun j hj => by simp [ht j hj]]
  simp [Preadditive.comp_sum]

/-- Strands on the left of both sums are strands on the left of their pairing. -/
@[simp] theorem pair_left (W : C) (x : Ends r X Y) (y : Ends s Y Z) :
    pair h (left W x) (left W y) = W ◁ pair h x y := by
  obtain ⟨t, ht⟩ := x.exists_support
  rw [pair_eq_sum h ht, pair_eq_sum h (t := t) fun j hj => by simp [ht j hj]]
  simp [whiskerLeft_sum]

/-- The pairing joins two ends of the same kind. -/
@[simp] theorem pair_mk_self (j : J) (f : X ⊗ P j ⟶ Y) (g : Y ⊗ Q j ⟶ Z) :
    pair h (mk r j f) (mk s j g) = rawPair (c j ≫ r j ▷ Q j) f g := by
  classical
  rw [pair_eq_sum h (t := {j}) fun k hk => mk_apply_of_ne r (by simpa using hk) f,
    Finset.sum_singleton, mk_apply_self, mk_apply_self, Open.pair_mk]

/-- Ends of different kinds are not joined. -/
theorem pair_mk_of_ne {j k : J} (hjk : j ≠ k) (f : X ⊗ P j ⟶ Y) (g : Y ⊗ Q k ⟶ Z) :
    pair h (mk r j f) (mk s k g) = 0 := by
  classical
  rw [pair_eq_sum h (t := {j}) fun k hk => mk_apply_of_ne r (by simpa using hk) f,
    Finset.sum_singleton, mk_apply_of_ne s hjk, Open.pair_zero]

variable [BraidedCategory C]

/-- Morphisms with open ends, with a strand added on their right. -/
def right (x : Ends r X Y) (Z : C) : Ends r (X ⊗ Z) (Y ⊗ Z) :=
  x.mapRange (fun _ y => y.right Z) fun _ => Open.zero_right Z

/-- The parts of a sum beside strands on the right. -/
@[simp] theorem right_apply (x : Ends r X Y) (Z : C) (j : J) : x.right Z j = (x j).right Z := rfl

/-- A single morphism with an open end beside strands on the right. -/
@[simp] theorem mk_right (j : J) (f : X ⊗ P j ⟶ Y) (Z : C) :
    (mk r j f).right Z = mk r j (rawRight f Z) := by
  classical
  exact DFinsupp.mapRange_single

/-- Strands on the right are put beside a sum part by part. -/
@[simp] theorem add_right (x y : Ends r X Y) (Z : C) : (x + y).right Z = x.right Z + y.right Z := by
  ext j
  simp

/-- Strands on the right of `0` give `0`. -/
@[simp] theorem zero_right (Z : C) : (0 : Ends r X Y).right Z = 0 := by
  ext j
  simp

/-- Strands on the right of a composite with a morphism behind. -/
@[simp] theorem comp_right (x : Ends r W X) (g : X ⟶ Y) (Z : C) :
    (x.comp g).right Z = (x.right Z).comp (g ▷ Z) := by
  ext j
  simp

/-- Strands on the right of a composite with a morphism in front. -/
@[simp] theorem pre_right (f : W ⟶ X) (x : Ends r X Y) (Z : C) :
    (pre f x).right Z = pre (f ▷ Z) (x.right Z) := by
  ext j
  simp

/-- A morphism of the strands on the right may pass the morphism with an open end. -/
theorem right_exchange (x : Ends r X Y) (g : W ⟶ Z) :
    (x.right W).comp (Y ◁ g) = pre (X ◁ g) (x.right Z) := by
  ext j
  exact Open.right_exchange (x j) g

/-- Two morphisms with open ends side by side may be paired in either order. -/
theorem pair_exchange {c' : ∀ j, 𝟙_ C ⟶ Q j ⊗ P j} (h' : ∀ j, Open.Carries (c' j) (s j) (r j))
    (e : ∀ j, (c' j ≫ s j ▷ P j) ≫ (β_ (Q j) (P j)).hom = c j ≫ r j ▷ Q j) (x : Ends r W X)
    (y : Ends s Y Z) : pair h' (left W y) (x.right Z) = pair h (x.right Y) (left X y) := by
  classical
  obtain ⟨t, ht⟩ := x.exists_support
  obtain ⟨t', ht'⟩ := y.exists_support
  rw [pair_eq_sum h' (t := t ∪ t') fun j hj => ?_, pair_eq_sum h (t := t ∪ t') fun j hj => ?_]
  · exact Finset.sum_congr rfl fun j _ => Open.pair_exchange (h j) (h' j) (e j) (x j) (y j)
  · rw [Finset.mem_union, not_or] at hj
    simp [ht j hj.1]
  · rw [Finset.mem_union, not_or] at hj
    simp [ht' j hj.2]

/-- Strands on the right of both sums are strands on the right of their pairing. -/
@[simp] theorem pair_right (x : Ends r X Y) (y : Ends s Y Z) (W : C) :
    pair h (x.right W) (y.right W) = pair h x y ▷ W := by
  obtain ⟨t, ht⟩ := x.exists_support
  rw [pair_eq_sum h ht, pair_eq_sum h (t := t) fun j hj => by simp [ht j hj]]
  simp [sum_whiskerRight]

/-- Two bundles of strands on the right may be put there one after the other. -/
theorem right_right (x : Ends r X Y) :
    ((x.right W).right Z).comp (α_ Y W Z).hom = pre (α_ X W Z).hom (x.right (W ⊗ Z)) := by
  ext j
  exact Open.right_right (x j)

/-- Strands on the left and on the right may be put there in either order. -/
theorem left_right (x : Ends r X Y) :
    ((x.left W).right Z).comp (α_ W Y Z).hom = pre (α_ W X Z).hom ((x.right Z).left W) := by
  ext j
  exact Open.left_right (x j)

/-- The unit object on the right changes nothing. -/
theorem right_unit (x : Ends r X Y) : (x.right (𝟙_ C)).comp (ρ_ Y).hom = pre (ρ_ X).hom x := by
  ext j
  exact Open.right_unit (x j)

/-- The braiding moves strands from the left to the right of a morphism with an open end. -/
theorem left_braiding (x : Ends r X Y) :
    (x.left Z).comp (β_ Z Y).hom = pre (β_ Z X).hom (x.right Z) := by
  ext j
  exact Open.left_braiding (x j)

/-- The braiding moves strands from the right to the left of a morphism with transparent ends. -/
theorem right_braiding (hr : ∀ j, IsTransparent (r j)) (x : Ends r X Y) :
    (x.right Z).comp (β_ Y Z).hom = pre (β_ X Z).hom (x.left Z) := by
  ext j
  exact Open.right_braiding (hr j) (x j)

omit [MonoidalPreadditive C] in
/-- A twist may pass a morphism whose ends are transparent and absorb the twist. -/
theorem comp_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) (hr : ∀ j, IsTransparent (r j))
    (hr' : ∀ j, r j ≫ θ.hom.app (P j) = r j) (x : Ends r X Y) :
    x.comp (θ.hom.app Y) = pre (θ.hom.app X) x := by
  ext j
  exact Open.comp_twist hθ (hr j) (hr' j) (x j)

end Ends

end FurtherNotions.KirbyPlug

end
