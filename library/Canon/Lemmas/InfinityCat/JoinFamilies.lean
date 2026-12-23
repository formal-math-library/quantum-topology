import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Finite families in a join-semilattice: a poset with the join as tensor product

A partial order `L` with finite joins is a symmetric monoidal category that is a poset: the
tensor product is the join and the unit is the least element.  Its category of operators has
the finite families of elements of `L` as objects; a morphism from `(x_a)_{a < m}` to
`(y_b)_{b < k}` is a map of pointed finite sets `α` from `⟨m⟩` to `⟨k⟩` such that `x_a ≤ y_b`
whenever `α a = b`.  The nerve of this category, with its map to the nerve of pointed finite
sets, is used as a target whose underlying ∞-category, the nerve of `L`, need not have
colimits.

## Main definitions and results

* `InfinityCat.JoinFam L`: the category of finite families of elements of `L`.
* `InfinityCat.JoinFam.index`, `InfinityCat.JoinFam.proj`: the functor to pointed finite sets
  and the map of nerves.
* `InfinityCat.JoinFam.push`, `InfinityCat.JoinFam.toPush`: the pushforward of a family along a
  pointed map, whose members are the joins over the fibres, and the morphism to it.
* `InfinityCat.JoinFam.isCoCartesianEdge_of_le_sup`: an edge is coCartesian as soon as every
  member of its target is at most the join of the members of its source sent to it.
* `InfinityCat.JoinFam.isCoCartesianFibration_proj`: the map of nerves is a coCartesian
  fibration.
-/

universe w

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- A finite family of elements of `L`: a natural number `m` together with elements
`x 0, …, x (m - 1)` of `L`. -/
structure JoinFam (L : Type w) : Type w where
  /-- The number of members of the family. -/
  card : ℕ
  /-- The members of the family. -/
  mem : Fin card → L

namespace JoinFam

variable {L : Type w}

section Preorder

variable [Preorder L]

/-- The category of finite families of elements of a preorder.  A morphism from
`(x_a)_{a < m}` to `(y_b)_{b < k}` is a pointed map `α` from `⟨m⟩` to `⟨k⟩`, stored as a
function `Fin m → Option (Fin k)`, such that `x_a ≤ y_b` whenever `α a = b`. -/
instance category : Category.{0} (JoinFam L) where
  Hom X Y :=
    {α : Fin X.card → Option (Fin Y.card) // ∀ a b, α a = some b → X.mem a ≤ Y.mem b}
  id X := ⟨some, fun _ _ h => le_of_eq (congrArg X.mem (Option.some_injective _ h))⟩
  comp f g := ⟨fun a => (f.1 a).bind g.1, fun a c h => by
    obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 h
    exact (f.2 a b hb).trans (g.2 b c hc)⟩
  id_comp f := Subtype.ext (by funext a; rfl)
  comp_id f := Subtype.ext (by funext a; simp)
  assoc f g h := Subtype.ext (by funext a; simp [Option.bind_assoc])

variable (L) in
/-- The functor from finite families of elements of `L` to pointed finite sets that keeps the
number of members of a family and the pointed map of a morphism. -/
def index : JoinFam L ⥤ FinPtd.{w} where
  obj X := FinPtd.of X.card
  map f := f.1

/-- The functor to pointed finite sets is faithful: a morphism of families is determined by
its pointed map. -/
instance faithful_index : (index L).Faithful where
  map_injective h := Subtype.ext h

variable (L) in
/-- The map from the nerve of the category of finite families of elements of `L` to the nerve
of pointed finite sets. -/
def proj : nerve (JoinFam L) ⟶ NFin.{w} :=
  nerveMap (index L)

end Preorder

variable [SemilatticeSup L] [OrderBot L]

/-- The pushforward of a family `x` of elements of `L` along a pointed map `α` from `⟨m⟩` to
`⟨k⟩`: its member of index `b` is the join of the `x a` with `α a = b`. -/
def push {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → L) : Fin k → L :=
  fun b => (Finset.univ.filter fun a => α a = some b).sup x

/-- A member of a family is at most the member of its pushforward that it is sent to. -/
theorem le_push {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → L) {a : Fin m} {b : Fin k}
    (h : α a = some b) : x a ≤ push α x b :=
  Finset.le_sup (f := x) (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)

/-- A member of the pushforward of a family is at most every upper bound of the members sent
to it. -/
theorem push_le {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → L) {b : Fin k} {y : L}
    (h : ∀ a, α a = some b → x a ≤ y) : push α x b ≤ y :=
  Finset.sup_le fun a ha => h a (Finset.mem_filter.1 ha).2

/-- The morphism from a family to its pushforward along a pointed map `α`, with underlying
pointed map `α`. -/
def toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → L) :
    (⟨m, x⟩ : JoinFam L) ⟶ ⟨k, push α x⟩ :=
  ⟨α, fun _ _ h => le_push α x h⟩

/-- A morphism `f : X ⟶ Y` of families every member of whose target is at most the join of the
members of `X` sent to it is coCartesian over pointed finite sets in the sense of ordinary
category theory. -/
theorem existsUnique_of_le_sup {X Y : JoinFam L} (f : X ⟶ Y)
    (hf : ∀ b, Y.mem b ≤ push f.1 X.mem b) ⦃Z : JoinFam L⦄ (g : X ⟶ Z)
    (u : (index L).obj Y ⟶ (index L).obj Z) (hu : (index L).map f ≫ u = (index L).map g) :
    ∃! h : Y ⟶ Z, (index L).map h = u ∧ f ≫ h = g := by
  refine ⟨⟨u, fun b c hbc => (hf b).trans (push_le f.1 X.mem fun a ha => ?_)⟩,
    ⟨rfl, Subtype.ext hu⟩, ?_⟩
  · refine g.2 a c ?_
    have h1 : (f.1 a).bind u = g.1 a := congrFun hu a
    rw [← h1, ha]
    exact hbc
  · rintro h ⟨rfl, -⟩
    rfl

/-- The edge of a morphism of families every member of whose target is at most the join of the
members of the source sent to it is coCartesian over the nerve of pointed finite sets. -/
theorem isCoCartesianEdge_of_le_sup {X Y : JoinFam L} (f : X ⟶ Y)
    (hf : ∀ b, Y.mem b ≤ push f.1 X.mem b) :
    IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ f) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff (index L) f).2 (existsUnique_of_le_sup f hf)

/-- The edge of the morphism from a family to its pushforward is coCartesian. -/
theorem isCoCartesianEdge_toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → L) :
    IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ (toPush α x)) :=
  isCoCartesianEdge_of_le_sup _ fun _ => le_rfl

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

end JoinFam

end InfinityCat
