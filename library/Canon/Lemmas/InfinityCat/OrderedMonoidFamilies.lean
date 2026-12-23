import Canon.InfinityCat.InfinityOperad
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Families in an ordered monoid over ordered maps of pointed finite sets

An ordered map of pointed finite sets is a pointed map with a linear ordering of every fibre
other than the one over the base point.  For an ordered monoid `M` the families of elements of
`M` form a category over these maps: there is at most one morphism over an ordered map from a
family to another, and there is one exactly when the ordered products over the fibres are at
most the members of the target.

## Main definitions and results

* `InfinityCat.OrderedMap`: pointed finite sets with ordered maps.
* `InfinityCat.MonoidFam M`: families of elements of an ordered monoid.
* `InfinityCat.MonoidFam.push_comp`: pushing a family along ordered maps is functorial.
-/

open CategoryTheory

namespace InfinityCat

/-- Pointed finite sets with ordered maps. -/
structure OrderedMap : Type where
  /-- The number of points other than the base point. -/
  card : ℕ

namespace OrderedMap

/-- An ordered map: a pointed map with its fibres listed. -/
@[ext]
structure Hom (x y : OrderedMap) : Type where
  /-- The pointed map. -/
  map : Fin x.card → Option (Fin y.card)
  /-- The listed fibres. -/
  fibre : Fin y.card → List (Fin x.card)
  nodup : ∀ j, (fibre j).Nodup
  mem_fibre : ∀ i j, i ∈ fibre j ↔ map i = some j

/-- The identity ordered map. -/
def Hom.id (x : OrderedMap) : Hom x x where
  map := some
  fibre j := [j]
  nodup _ := List.nodup_singleton _
  mem_fibre i j := by rw [List.mem_singleton, Option.some_inj]

/-- The composite of two ordered maps, the fibres ordered lexicographically. -/
def Hom.comp {x y z : OrderedMap} (f : Hom x y) (g : Hom y z) : Hom x z where
  map i := (f.map i).bind g.map
  fibre k := (g.fibre k).flatMap f.fibre
  nodup k := List.nodup_flatMap.2 ⟨fun j _ => f.nodup j, (g.nodup k).imp fun hab i h₁ h₂ =>
    hab (Option.some_inj.1 (((f.mem_fibre i _).1 h₁).symm.trans ((f.mem_fibre i _).1 h₂)))⟩
  mem_fibre i k := by
    simp only [List.mem_flatMap, Option.bind_eq_some_iff]
    exact ⟨fun ⟨j, hj, hi⟩ => ⟨j, (f.mem_fibre i j).1 hi, (g.mem_fibre j k).1 hj⟩,
      fun ⟨j, hi, hj⟩ => ⟨j, (g.mem_fibre j k).2 hj, (f.mem_fibre i j).2 hi⟩⟩

instance : Category OrderedMap where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext rfl (funext fun _ => List.flatMap_singleton' _)
  comp_id f := Hom.ext (funext fun i => Option.bind_fun_some (f.map i))
    (funext fun _ => List.flatMap_singleton _ _)
  assoc f _ _ := Hom.ext (funext fun i => Option.bind_assoc (f.map i) _ _)
    (funext fun _ => List.flatMap_assoc.symm)

/-- The underlying map of pointed sets. -/
def forget : OrderedMap ⥤ FinPtd.{0} where
  obj x := FinPtd.of x.card
  map f := f.map

/-- Two morphisms are equal when their listed fibres are. -/
theorem hom_ext {x y : OrderedMap} {f g : x ⟶ y} (h : f.fibre = g.fibre) : f = g := by
  refine Hom.ext (funext fun i => ?_) h
  apply Option.ext
  intro j
  rw [← f.mem_fibre, ← g.mem_fibre, h]

/-- An ordered map whose underlying map has at most one preimage of every point is determined
by that map. -/
theorem hom_ext_of_injective {x y : OrderedMap} {f g : x ⟶ y} (h : f.map = g.map)
    (hinj : ∀ i i' j, f.map i = some j → f.map i' = some j → i = i') : f = g := by
  refine hom_ext (funext fun j => ?_)
  have hp : (f.fibre j).Perm (g.fibre j) :=
    (List.perm_ext_iff_of_nodup (f.nodup j) (g.nodup j)).2 fun i => by
      rw [f.mem_fibre, g.mem_fibre, h]
  have mem : ∀ i, i ∈ f.fibre j → f.map i = some j := fun i => (f.mem_fibre i j).1
  have nd := f.nodup j
  rcases hl : f.fibre j with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rw [hl] at hp
    exact (List.nil_perm.1 hp).symm
  · rw [hl] at hp
    exact (List.perm_singleton.1 hp.symm).symm
  · rw [hl] at mem nd
    exact absurd (hinj a b j (mem a (by simp)) (mem b (by simp))) (by aesop)

end OrderedMap

/-- A finite family of elements of `M`. -/
structure MonoidFam (M : Type) : Type where
  /-- The pointed set that indexes the family. -/
  index : OrderedMap
  /-- The members. -/
  mem : Fin index.card → M

namespace MonoidFam

variable {M : Type} [Monoid M]

/-- The ordered products of a family over the fibres of an ordered map. -/
def push {x y : OrderedMap} (φ : x ⟶ y) (a : Fin x.card → M) (j : Fin y.card) : M :=
  ((φ.fibre j).map a).prod

/-- Pushing along the identity changes nothing. -/
theorem push_id (x : OrderedMap) (a : Fin x.card → M) : push (𝟙 x) a = a :=
  funext fun _ => List.prod_singleton

/-- Pushing along a composite is pushing twice. -/
theorem push_comp {x y z : OrderedMap} (φ : x ⟶ y) (ψ : y ⟶ z) (a : Fin x.card → M) :
    push (φ ≫ ψ) a = push ψ (push φ a) := by
  funext k
  change (((ψ.fibre k).flatMap φ.fibre).map a).prod = _
  rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  rfl

variable [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- Pushing is monotone. -/
theorem push_mono {x y : OrderedMap} (φ : x ⟶ y) {a b : Fin x.card → M} (h : ∀ i, a i ≤ b i)
    (j : Fin y.card) : push φ a j ≤ push φ b j :=
  List.prod_le_prod' fun i _ => h i

instance : Category (MonoidFam M) where
  Hom a b := {φ : a.index ⟶ b.index // ∀ j, push φ a.mem j ≤ b.mem j}
  id a := ⟨𝟙 _, fun j => (congrFun (push_id a.index a.mem) j).le⟩
  comp f g := ⟨f.1 ≫ g.1, fun j => (congrFun (push_comp f.1 g.1 _) j).le.trans
    ((push_mono g.1 f.2 j).trans (g.2 j))⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The functor to pointed finite sets with ordered maps. -/
def proj (M : Type) [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M] :
    MonoidFam M ⥤ OrderedMap where
  obj a := a.index
  map f := f.1

instance : (proj M).Faithful where
  map_injective h := Subtype.ext h

end MonoidFam

end InfinityCat
