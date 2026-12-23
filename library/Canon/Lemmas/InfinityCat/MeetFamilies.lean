import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Finite families in a meet-semilattice: a poset with the meet as tensor product

A partial order `L` with finite meets is a symmetric monoidal category that is a poset: the
tensor product is the meet and the unit is the greatest element.  Its category of operators
has the finite families of elements of `L` as objects; a morphism from `(x_a)_{a < m}` to
`(y_b)_{b < k}` is a map of pointed finite sets `α` from `⟨m⟩` to `⟨k⟩` such that, for every
`b`, the meet of the `x_a` with `α a = b` is at most `y_b`.  The nerve of this category, with
its map to the nerve of pointed finite sets, is used as a target whose tensor product, unlike
a coproduct, need not preserve the least upper bounds of chains.

## Main definitions and results

* `InfinityCat.MeetFam L`: the category of finite families of elements of `L`.
* `InfinityCat.MeetFam.index`, `InfinityCat.MeetFam.proj`: the functor to pointed finite sets
  and the map of nerves.
* `InfinityCat.MeetFam.push`, `InfinityCat.MeetFam.toPush`: the pushforward of a family along a
  pointed map, whose members are the meets over the fibres, and the morphism to it.
* `InfinityCat.MeetFam.isCoCartesianEdge_of_le_push`: an edge is coCartesian as soon as every
  member of its target is at most the meet of the members of its source sent to it.
* `InfinityCat.MeetFam.isCoCartesianFibration_proj`: the map of nerves is a coCartesian
  fibration.
-/

universe w

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- A finite family of elements of `L`: a natural number `m` together with elements
`x 0, …, x (m - 1)` of `L`. -/
structure MeetFam (L : Type w) : Type w where
  /-- The number of members of the family. -/
  card : ℕ
  /-- The members of the family. -/
  mem : Fin card → L

namespace MeetFam

variable {L : Type w} [SemilatticeInf L] [OrderTop L]

/-- The pushforward of a family `x` of elements of `L` along a pointed map `α` from `⟨m⟩` to
`⟨k⟩`: its member of index `b` is the meet of the `x a` with `α a = b`, the greatest element
if there is no such `a`. -/
def push {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → L) : Fin k → L :=
  fun b => (Finset.univ.filter fun a => α a = some b).inf x

/-- The member of the pushforward of a family at the image of an index is at most the member
of the family at that index. -/
theorem push_le {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → L) {a : Fin m} {b : Fin k}
    (h : α a = some b) : push α x b ≤ x a :=
  Finset.inf_le (f := x) (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)

/-- Every lower bound of the members of a family sent to `b` is at most the member at `b` of
the pushforward. -/
theorem le_push {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → L) {b : Fin k} {y : L}
    (h : ∀ a, α a = some b → y ≤ x a) : y ≤ push α x b :=
  Finset.le_inf fun a ha => h a (Finset.mem_filter.1 ha).2

/-- The pushforward along a pointed map is monotone in the family. -/
theorem push_mono {m k : ℕ} (α : Fin m → Option (Fin k)) {x y : Fin m → L}
    (h : ∀ a, x a ≤ y a) (b : Fin k) : push α x b ≤ push α y b :=
  le_push α y fun a ha => (push_le α x ha).trans (h a)

/-- The pushforward of a family along the identity map is the family. -/
theorem push_some {m : ℕ} (x : Fin m → L) : push some x = x :=
  funext fun _ => le_antisymm (push_le some x rfl) (le_push some x fun _ ha =>
    le_of_eq (congrArg x (Option.some_injective _ ha).symm))

/-- The pushforward of a family along a composite of pointed maps is the pushforward along the
second map of the pushforward along the first. -/
theorem push_bind {m k l : ℕ} (α : Fin m → Option (Fin k)) (β : Fin k → Option (Fin l))
    (x : Fin m → L) : push (fun a => (α a).bind β) x = push β (push α x) := by
  funext c
  refine le_antisymm (le_push _ _ fun b hb => le_push _ _ fun a ha => push_le _ _ ?_)
    (le_push _ _ fun a ha => ?_)
  · rw [ha]
    exact hb
  · obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 ha
    exact (push_le β _ hc).trans (push_le α x hb)

/-- The category of finite families of elements of a partial order with finite meets.  A
morphism from `(x_a)_{a < m}` to `(y_b)_{b < k}` is a pointed map `α` from `⟨m⟩` to `⟨k⟩`,
stored as a function `Fin m → Option (Fin k)`, such that for every `b` the meet of the `x_a`
with `α a = b` is at most `y_b`. -/
instance category : Category.{0} (MeetFam L) where
  Hom X Y := {α : Fin X.card → Option (Fin Y.card) // ∀ b, push α X.mem b ≤ Y.mem b}
  id X := ⟨some, fun b => le_of_eq (congrFun (push_some X.mem) b)⟩
  comp f g := ⟨fun a => (f.1 a).bind g.1, fun c =>
    (le_of_eq (congrFun (push_bind f.1 g.1 _) c)).trans ((push_mono g.1 f.2 c).trans (g.2 c))⟩
  id_comp f := Subtype.ext (by funext a; rfl)
  comp_id f := Subtype.ext (by funext a; simp)
  assoc f g h := Subtype.ext (by funext a; simp [Option.bind_assoc])

variable (L) in
/-- The functor from finite families of elements of `L` to pointed finite sets that keeps the
number of members of a family and the pointed map of a morphism. -/
def index : MeetFam L ⥤ FinPtd.{w} where
  obj X := FinPtd.of X.card
  map f := f.1

/-- The functor to pointed finite sets is faithful: a morphism of families is determined by
its pointed map. -/
instance faithful_index : (index L).Faithful where
  map_injective h := Subtype.ext h

variable (L) in
/-- The map from the nerve of the category of finite families of elements of `L` to the nerve
of pointed finite sets. -/
def proj : nerve (MeetFam L) ⟶ NFin.{w} :=
  nerveMap (index L)

/-- The morphism from a family to its pushforward along a pointed map `α`, with underlying
pointed map `α`. -/
def toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → L) :
    (⟨m, x⟩ : MeetFam L) ⟶ ⟨k, push α x⟩ :=
  ⟨α, fun _ => le_rfl⟩

/-- A morphism `f : X ⟶ Y` of families every member of whose target is at most the meet of
the members of `X` sent to it is coCartesian over pointed finite sets in the sense of ordinary
category theory. -/
theorem existsUnique_of_le_push {X Y : MeetFam L} (f : X ⟶ Y)
    (hf : ∀ b, Y.mem b ≤ push f.1 X.mem b) ⦃Z : MeetFam L⦄ (g : X ⟶ Z)
    (u : (index L).obj Y ⟶ (index L).obj Z) (hu : (index L).map f ≫ u = (index L).map g) :
    ∃! h : Y ⟶ Z, (index L).map h = u ∧ f ≫ h = g := by
  have h1 : (fun a => (f.1 a).bind u) = g.1 := hu
  have h2 : ∀ c, push (L := L) (m := Y.card) (k := Z.card) u (push f.1 X.mem) c =
      push g.1 X.mem c := fun c =>
    (congrFun (push_bind f.1 u X.mem) c).symm.trans (congrArg (fun β => push β X.mem c) h1)
  refine ⟨⟨u, fun c => (push_mono u hf c).trans ((le_of_eq (h2 c)).trans (g.2 c))⟩,
    ⟨rfl, Subtype.ext hu⟩, ?_⟩
  rintro h ⟨rfl, -⟩
  rfl

/-- The edge of a morphism of families every member of whose target is at most the meet of the
members of the source sent to it is coCartesian over the nerve of pointed finite sets. -/
theorem isCoCartesianEdge_of_le_push {X Y : MeetFam L} (f : X ⟶ Y)
    (hf : ∀ b, Y.mem b ≤ push f.1 X.mem b) :
    IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ f) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff (index L) f).2 (existsUnique_of_le_push f hf)

/-- The edge of the morphism from a family to its pushforward is coCartesian. -/
theorem isCoCartesianEdge_toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → L) :
    IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ (toPush α x)) :=
  isCoCartesianEdge_of_le_push _ fun _ => le_rfl

/-- The map from the nerve of finite families of elements of `L` to the nerve of pointed
finite sets is a coCartesian fibration: an edge `α` out of the image of a family lifts to the
morphism to the pushforward along `α`. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration (proj L) := by
  refine ⟨innerFibration_nerveMap (index L), fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = (index L).obj X := congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  subst hc
  refine ⟨ComposableArrows.mk₁ (toPush α X.mem), ComposableArrows.ext₀ rfl, ?_,
    isCoCartesianEdge_toPush _ _⟩
  exact nerveMap_app_mk₁ (index L) (toPush α X.mem)

end MeetFam

end InfinityCat
