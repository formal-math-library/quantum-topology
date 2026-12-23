import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Families of flagged sets: a tensor product that forgets

Let a flagged set be a type with a flag, a proposition.  A morphism from `A` to `B` exists only
if the two flags agree, and is then a map from the type of `B` to the type of `A`, squashed to a
point if the flag holds.  So the flagged sets are two categories side by side: the opposite of
the category of types, and the opposite of the truth values.  The tensor product is the product
of the types with the disjunction of the flags.  Tensoring with a flagged point thus replaces a
type by the truth value of its being inhabited, and does not carry all colimits of simplicial
objects, which are limits of types, to colimits.

This file gives the category of operators of this symmetric monoidal category.

## Main definitions and results

* `InfinityCat.Squash`: a type, squashed to at most one point if a proposition holds.
* `InfinityCat.FlagType`, `InfinityCat.FlagFam`: flagged sets and their finite families.
* `InfinityCat.FlagFam.push`, `InfinityCat.FlagFam.toPush`: the pushforward of a family along a
  pointed map and the morphism to it.
* `InfinityCat.FlagFam.isCoCartesianEdge_of_bijective`: an edge is coCartesian if its maps
  exhibit the target types as the products over the fibres.
* `InfinityCat.FlagFam.isCoCartesianFibration_proj`: the map of nerves is a coCartesian
  fibration.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The type `T`, squashed to at most one point if `P` holds. -/
def Squash (P : Prop) (T : Type) : Type :=
  Quot fun _ _ : T => P

namespace Squash

variable {P Q R : Prop} {S T U : Type}

/-- The point of the squashed type given by an element. -/
def mk (a : T) : Squash P T :=
  Quot.mk _ a

/-- If `P` holds the squashed type has at most one point. -/
theorem eq_of_prop (h : P) (x y : Squash P T) : x = y := by
  induction x using Quot.ind with
  | mk a => induction y using Quot.ind with
    | mk b => exact Quot.sound h

/-- Two elements have the same point exactly when they are equal or `P` holds. -/
theorem mk_eq_mk_iff (a b : T) : (mk a : Squash P T) = mk b ↔ a = b ∨ P := by
  refine ⟨fun h => ?_, fun h => h.elim (congrArg mk) fun hP => eq_of_prop hP _ _⟩
  have h' := Quot.eqvGen_exact h
  induction h' with
  | rel a b hP => exact Or.inr hP
  | refl a => exact Or.inl rfl
  | symm a b _ ih => exact ih (Quot.eqvGen_sound (by assumption)) |>.imp Eq.symm id
  | trans a b c h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ (Quot.eqvGen_sound h₁) with rfl | hP
    · exact ih₂ (Quot.eqvGen_sound h₂)
    · exact Or.inr hP

/-- A map into a squashed type extends to a type squashed by a stronger proposition. -/
def bind (h : P → Q) (f : S → Squash Q T) : Squash P S → Squash Q T :=
  Quot.lift f fun a b hP => eq_of_prop (h hP) (f a) (f b)

/-- The extension sends the point of an element to its value. -/
theorem bind_mk (h : P → Q) (f : S → Squash Q T) (a : S) : bind h f (mk a) = f a :=
  rfl

/-- The map between types squashed by an implied proposition. -/
def cast (h : P → Q) : Squash P T → Squash Q T :=
  bind h mk

/-- The cast sends the point of an element to the point of the element. -/
theorem cast_mk (h : P → Q) (a : T) : cast h (mk a : Squash P T) = mk a :=
  rfl

/-- Casting to the same proposition is the identity. -/
theorem cast_self (h : P → P) (x : Squash P T) : cast h x = x := by
  induction x using Quot.ind with
  | mk a => rfl

/-- Two casts compose to a cast. -/
theorem cast_cast (h : P → Q) (h' : Q → R) (x : Squash P T) :
    cast h' (cast h x) = cast (h' ∘ h) x := by
  induction x using Quot.ind with
  | mk a => rfl

/-- A cast followed by a cast back is the identity. -/
theorem cast_cast_self (h : P → Q) (h' : Q → P) (x : Squash P T) : cast h' (cast h x) = x :=
  (cast_cast h h' x).trans (cast_self _ x)

/-- Extensions compose. -/
theorem bind_bind {P₁ : Prop} (h : P → Q) (h₁ : P₁ → Q) (g : S → Squash P₁ T)
    (f : T → Squash Q U) (h' : P → P₁) (x : Squash P S) :
    bind h₁ f (bind h' g x) = bind h (fun a => bind h₁ f (g a)) x := by
  induction x using Quot.ind with
  | mk a => rfl

/-- Every point is the point of an element. -/
theorem exists_eq_mk (x : Squash P T) : ∃ a, x = mk a := by
  induction x using Quot.ind with
  | mk a => exact ⟨a, rfl⟩

/-- An element with a given point. -/
noncomputable def out (x : Squash P T) : T :=
  (exists_eq_mk x).choose

/-- The chosen element has the given point. -/
theorem mk_out (x : Squash P T) : mk (out x) = x :=
  (exists_eq_mk x).choose_spec.symm

/-- The point of a family of elements given by a family of points. -/
noncomputable def pi {ι : Type} {A : ι → Type} (x : ∀ i, Squash P (A i)) :
    Squash P (∀ i, A i) :=
  mk fun i => out (x i)

/-- The point of the family of the points of the members of a family is its point. -/
theorem pi_mk {ι : Type} {A : ι → Type} (a : ∀ i, A i) :
    pi (fun i => (mk (a i) : Squash P (A i))) = mk a := by
  by_cases hP : P
  · exact eq_of_prop hP _ _
  · exact congrArg mk (funext fun i => ((mk_eq_mk_iff _ _).1 (mk_out _)).resolve_right hP)

end Squash

/-- A flagged set: a type and a proposition. -/
structure FlagType : Type 1 where
  /-- The flag. -/
  flag : Prop
  /-- The type. -/
  mem : Type

namespace FlagType

/-- A morphism of flagged sets from `A` to `B`: the flags agree, and a map goes from the type of
`B` to the type of `A`, squashed if the flag holds. -/
@[ext]
structure Hom (A B : FlagType) : Type where
  /-- The flags agree. -/
  flag_iff : B.flag ↔ A.flag
  /-- The map, in the opposite direction. -/
  map : B.mem → Squash B.flag A.mem

/-- The category of flagged sets. -/
instance category : Category.{0} FlagType where
  Hom := Hom
  id _ := ⟨Iff.rfl, Squash.mk⟩
  comp {A B C} f g := ⟨g.flag_iff.trans f.flag_iff, fun c =>
    Squash.bind (fun h => h) (fun b => Squash.cast g.flag_iff.2 (f.map b)) (g.map c)⟩
  id_comp {A B} f := Hom.ext (funext fun b => by
    dsimp only
    generalize f.map b = x
    induction x using Quot.ind with
    | mk a => rfl)
  comp_id {A B} f := Hom.ext (funext fun b => Squash.cast_self (fun h => h) (f.map b))
  assoc {A B C D} f g h := Hom.ext (funext fun d => by
    dsimp only
    generalize h.map d = x
    induction x using Quot.ind with
    | mk c =>
      dsimp only [Squash.bind]
      generalize g.map c = y
      induction y using Quot.ind with
      | mk b => exact Squash.cast_cast _ _ _)

/-- Two morphisms with the same map are equal. -/
theorem hom_ext {A B : FlagType} {f g : A ⟶ B} (h : ∀ b, f.map b = g.map b) : f = g :=
  Hom.ext (funext h)

/-- The map of a composite. -/
theorem comp_map {A B C : FlagType} (f : A ⟶ B) (g : B ⟶ C) (c : C.mem) :
    (f ≫ g).map c =
      Squash.bind (fun h => h) (fun b => Squash.cast g.flag_iff.2 (f.map b)) (g.map c) :=
  rfl

end FlagType

/-- A finite family of flagged sets. -/
structure FlagFam : Type 1 where
  /-- The number of members of the family. -/
  card : ℕ
  /-- The members of the family. -/
  mem : Fin card → FlagType

namespace FlagFam

/-- A morphism of families of flagged sets: a pointed map `α` such that a member of the target
is flagged exactly when one of the members over it is, with a map from the type of every member
`Y j` of the target to the type of each `X i` with `α i = j`, squashed if `Y j` is flagged. -/
structure Hom (X Y : FlagFam) : Type where
  /-- The map of index sets. -/
  index : Fin X.card → Option (Fin Y.card)
  /-- A member of the target is flagged exactly when a member over it is flagged. -/
  flag_iff : ∀ j, (Y.mem j).flag ↔ ∃ i, index i = some j ∧ (X.mem i).flag
  /-- The maps, in the opposite direction. -/
  map : ∀ i j, index i = some j → (Y.mem j).mem → Squash (Y.mem j).flag (X.mem i).mem

/-- Two morphisms with the same map of index sets and the same maps are equal. -/
theorem Hom.ext_of_eq {X Y : FlagFam} {f g : Hom X Y} (h : f.index = g.index)
    (h' : ∀ i j (hf : f.index i = some j) (hg : g.index i = some j) y,
      f.map i j hf y = g.map i j hg y) : f = g := by
  obtain ⟨α, hα, φ⟩ := f
  obtain ⟨β, hβ, ψ⟩ := g
  obtain rfl : α = β := h
  congr 1
  funext i j hij y
  exact h' i j hij hij y

/-- The composite of two pointed maps, seen from a point that it does not kill. -/
theorem exists_of_bind_eq_some {a b : ℕ} {o : Option (Fin a)} {β : Fin a → Option (Fin b)}
    {k : Fin b} (h : o.bind β = some k) : o.isSome := by
  cases o with
  | none => exact absurd h (by simp)
  | some _ => rfl

/-- The maps of a composite of morphisms of families. -/
def compMap {X Y Z : FlagFam} (f : Hom X Y) (g : Hom Y Z) (i : Fin X.card) (k : Fin Z.card)
    (h : (f.index i).bind g.index = some k) (z : (Z.mem k).mem) :
    Squash (Z.mem k).flag (X.mem i).mem :=
  have hg : g.index ((f.index i).get (exists_of_bind_eq_some h)) = some k := by
    conv_lhs at h => rw [← Option.some_get (exists_of_bind_eq_some h)]
    exact h
  Squash.bind (fun h => h)
    (fun y => Squash.cast (fun hy => (g.flag_iff k).2 ⟨_, hg, hy⟩)
      (f.map i _ (Option.some_get _).symm y))
    (g.map _ k hg z)

/-- The maps of a composite, computed at the intermediate point. -/
theorem compMap_eq {X Y Z : FlagFam} (f : Hom X Y) (g : Hom Y Z) {i : Fin X.card}
    {j : Fin Y.card} {k : Fin Z.card} (h : (f.index i).bind g.index = some k)
    (hf : f.index i = some j) (hg : g.index j = some k) (z : (Z.mem k).mem) :
    compMap f g i k h z = Squash.bind (fun h => h)
      (fun y => Squash.cast (fun hy => (g.flag_iff k).2 ⟨j, hg, hy⟩) (f.map i j hf y))
      (g.map j k hg z) := by
  obtain rfl : j = (f.index i).get (exists_of_bind_eq_some h) :=
    (Option.get_of_eq_some _ hf).symm
  rfl

/-- The flags of a composite. -/
theorem comp_flag_iff {X Y Z : FlagFam} (f : Hom X Y) (g : Hom Y Z) (k : Fin Z.card) :
    (Z.mem k).flag ↔ ∃ i, (f.index i).bind g.index = some k ∧ (X.mem i).flag := by
  refine (g.flag_iff k).trans ⟨?_, ?_⟩
  · rintro ⟨j, hj, hy⟩
    obtain ⟨i, hi, hx⟩ := (f.flag_iff j).1 hy
    exact ⟨i, by rw [hi]; exact hj, hx⟩
  · rintro ⟨i, hi, hx⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (exists_of_bind_eq_some hi)
    rw [hj] at hi
    exact ⟨j, hi, (f.flag_iff j).2 ⟨i, hj, hx⟩⟩

/-- The category of finite families of flagged sets. -/
instance category : Category.{0} FlagFam where
  Hom := Hom
  id X := ⟨some, fun j => ⟨fun h => ⟨j, rfl, h⟩,
      fun ⟨i, hi, h⟩ => Option.some.inj hi ▸ h⟩,
    fun i j h y => Squash.mk (Option.some.inj h ▸ y)⟩
  comp f g := ⟨fun i => (f.index i).bind g.index, comp_flag_iff f g, compMap f g⟩
  id_comp {X Y} f := Hom.ext_of_eq rfl fun i j hc hf y => by
    refine (compMap_eq _ f hc rfl hf y).trans ?_
    obtain ⟨a, ha⟩ := Squash.exists_eq_mk (f.map i j hf y)
    rw [ha]
    rfl
  comp_id {X Y} f := Hom.ext_of_eq (funext fun _ => Option.bind_fun_some _) fun i j hc hf y =>
    (compMap_eq f _ hc hf rfl y).trans (Squash.cast_self (fun h => h) _)
  assoc {W X Y Z} f g h := Hom.ext_of_eq (funext fun _ => Option.bind_assoc _ _ _)
    fun i l hl hl' z => by
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (exists_of_bind_eq_some hl')
      have hgh : (g.index j).bind h.index = some l := by
        have := hl'
        change (f.index i).bind _ = some l at this
        rw [hj] at this
        exact this
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (exists_of_bind_eq_some hgh)
      have hh : h.index k = some l := by rw [hk] at hgh; exact hgh
      have hfg : (f.index i).bind g.index = some k := by rw [hj]; exact hk
      refine (compMap_eq _ h hl hfg hh z).trans ((compMap_eq f _ hl' hj hgh z).trans ?_).symm
      obtain ⟨y, hy⟩ := Squash.exists_eq_mk (h.map k l hh z)
      dsimp only
      rw [compMap_eq g h hgh hk hh z, hy]
      rw [Squash.bind_mk, Squash.bind_mk, compMap_eq f g hfg hj hk y]
      generalize g.map j k hk y = q
      induction q using Quot.ind with
      | mk x => exact (Squash.cast_cast (fun hy => (g.flag_iff k).2 ⟨j, hk, hy⟩) _ _).symm

/-- Two morphisms of families with the same map of index sets and the same maps are equal. -/
theorem hom_ext {X Y : FlagFam} {f g : X ⟶ Y} (h : f.index = g.index)
    (h' : ∀ i j (hf : f.index i = some j) (hg : g.index i = some j) y,
      f.map i j hf y = g.map i j hg y) : f = g :=
  Hom.ext_of_eq h h'

/-- The functor to pointed finite sets that keeps the index set. -/
def index : FlagFam ⥤ FinPtd.{1} where
  obj X := FinPtd.of X.card
  map f := f.index

/-- The map from the nerve of families of flagged sets to the nerve of pointed finite sets. -/
def proj : nerve FlagFam ⟶ NFin.{1} :=
  nerveMap index

/-- The pushforward of a family along a pointed map: its member of index `j` is flagged if a
member over `j` is, and its type is the product of their types. -/
def push {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → FlagType) : FlagFam :=
  ⟨k, fun j => ⟨∃ i, α i = some j ∧ (X i).flag, ∀ i : {i // α i = some j}, (X i.1).mem⟩⟩

/-- The morphism from a family to its pushforward: its maps are the projections. -/
def toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → FlagType) :
    (⟨m, X⟩ : FlagFam) ⟶ push α X :=
  ⟨α, fun _ => Iff.rfl, fun i _ h y => Squash.mk (y ⟨i, h⟩)⟩

/-- A morphism whose maps are given by maps `pr` that exhibit every type of the target as the
product of the types over it is coCartesian over pointed finite sets in the sense of ordinary
category theory. -/
theorem existsUnique_of_bijective {X Y : FlagFam} (f : X ⟶ Y)
    (pr : ∀ j, (Y.mem j).mem → ∀ i : {i // f.index i = some j}, (X.mem i.1).mem)
    (hpr : ∀ i j h y, f.map i j h y = Squash.mk (pr j y ⟨i, h⟩))
    (hbij : ∀ j, Function.Bijective (pr j)) ⦃Z : FlagFam⦄ (g : X ⟶ Z)
    (u : index.obj Y ⟶ index.obj Z) (hu : index.map f ≫ u = index.map g) :
    ∃! h : Y ⟶ Z, index.map h = u ∧ f ≫ h = g := by
  have hidx : ∀ i, (f.index i).bind u = g.index i := fun i => congrFun hu i
  have hgi : ∀ {i : Fin X.card} {j : Fin Y.card} {k : Fin Z.card},
      f.index i = some j → u j = some k → g.index i = some k := by
    intro i j k hi hj
    rw [← hidx i, hi]
    exact hj
  have hflag : ∀ k, (Z.mem k).flag ↔ ∃ j, u j = some k ∧ (Y.mem j).flag := by
    intro k
    refine (g.flag_iff k).trans ⟨?_, ?_⟩
    · rintro ⟨i, hi, hx⟩
      rw [← hidx i] at hi
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (exists_of_bind_eq_some hi)
      rw [hj] at hi
      exact ⟨j, hi, (f.flag_iff j).2 ⟨i, hj, hx⟩⟩
    · rintro ⟨j, hj, hy⟩
      obtain ⟨i, hi, hx⟩ := (f.flag_iff j).1 hy
      exact ⟨i, hgi hi hj, hx⟩
  let e := fun j => Equiv.ofBijective (pr j) (hbij j)
  let φ : ∀ j k, u j = some k → (Z.mem k).mem → Squash (Z.mem k).flag (Y.mem j).mem :=
    fun j k hj z => Squash.bind (fun h => h) (fun x => Squash.mk ((e j).symm x))
      (Squash.pi fun i : {i // f.index i = some j} => g.map i.1 k (hgi i.2 hj) z)
  refine ⟨⟨u, hflag, φ⟩, ⟨rfl, hom_ext hu fun i k hc hg z => ?_⟩, ?_⟩
  · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (exists_of_bind_eq_some hc)
    have hjk : u j = some k := by
      have := hc
      change (f.index i).bind u = some k at this
      rw [hj] at this
      exact this
    refine (compMap_eq f _ hc hj hjk z).trans ?_
    let x := fun i : {i // f.index i = some j} => Squash.out (g.map i.1 k (hgi i.2 hjk) z)
    refine (congrArg (Squash.cast (fun hy => (hflag k).2 ⟨j, hjk, hy⟩))
      (hpr i j hj ((e j).symm x))).trans ?_
    exact (congrArg Squash.mk (congrFun ((e j).apply_symm_apply x) ⟨i, hj⟩)).trans
      (Squash.mk_out _)
  · rintro h ⟨rfl, hfh⟩
    subst hfh
    refine hom_ext rfl fun j k hjk hjk' z => ?_
    obtain ⟨y, hy⟩ := Squash.exists_eq_mk (h.map j k hjk z)
    rw [hy]
    dsimp only [φ]
    have hcomp : (fun i : {i // f.index i = some j} =>
        (f ≫ h).map i.1 k (hgi i.2 hjk') z) = fun i => Squash.mk (pr j y i) := by
      funext i
      refine (compMap_eq f h (hgi i.2 hjk') i.2 hjk z).trans ?_
      rw [hy, Squash.bind_mk, hpr]
      rfl
    exact ((congrArg (Squash.bind (fun h => h) fun x => Squash.mk ((e j).symm x))
      ((congrArg Squash.pi hcomp).trans (Squash.pi_mk _))).trans
        (congrArg Squash.mk ((e j).symm_apply_apply y))).symm

/-- The edge of a morphism whose maps exhibit every type of the target as the product of the
types over it is coCartesian. -/
theorem isCoCartesianEdge_of_bijective {X Y : FlagFam} (f : X ⟶ Y)
    (pr : ∀ j, (Y.mem j).mem → ∀ i : {i // f.index i = some j}, (X.mem i.1).mem)
    (hpr : ∀ i j h y, f.map i j h y = Squash.mk (pr j y ⟨i, h⟩))
    (hbij : ∀ j, Function.Bijective (pr j)) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ f) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff index f).2 (existsUnique_of_bijective f pr hpr hbij)

/-- The map to the nerve of pointed finite sets is a coCartesian fibration. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration proj := by
  refine ⟨innerFibration_nerveMap index, fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = index.obj X := congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  subst hc
  exact ⟨ComposableArrows.mk₁ (toPush α X.mem), ComposableArrows.ext₀ rfl,
    nerveMap_app_mk₁ index (toPush α X.mem),
    isCoCartesianEdge_of_bijective _ (fun _ y => y) (fun _ _ _ _ => rfl)
      fun _ => Function.bijective_id⟩

end FlagFam

end InfinityCat
