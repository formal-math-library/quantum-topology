import Canon.InfinityCat.NerveHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Points that live on a part of a chain

Let `P i` be simplicial sets over `B`, `L` a category and `live i` a predicate on its objects.
A simplex of `livePoints live P` is a simplex of `B`, a chain in `L` and, for each `i`, a point
of `P i` over the face of the vertices at which `i` is live.  With `L` the pointed maps out of
the positions of a tuple this lets a point of an entry be forgotten when its position goes to
the base point.

## Main definitions

* `InfinityCat.livePoints live P`, with `InfinityCat.livePoints.chainMap` and
  `InfinityCat.livePoints.baseMap`.
* `InfinityCat.livePoints.lift`: the maps induced by maps of chains and of the members.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace InfinityCat

variable {B : SSet.{w}} {L : Type w} [Category.{0} L] {ι : Type}

/-- A simplex of the points that live on a part of a chain. -/
structure LivePoint (live : ι → L → Prop) (P : ι → Over B) (d : SimplexCategoryᵒᵖ) : Type w where
  /-- The chain. -/
  chain : ComposableArrows L d.unop.len
  /-- The simplex of the base. -/
  base : B.obj d
  /-- The points on the faces at whose vertices the index is live. -/
  point : ∀ i {m : SimplexCategoryᵒᵖ} (θ : d ⟶ m),
    (∀ k, live i (chain.obj (θ.unop.toOrderHom k))) → (P i).left.obj m
  /-- The points are natural in the face. -/
  point_map : ∀ i {m m' : SimplexCategoryᵒᵖ} (θ : d ⟶ m) (φ : m ⟶ m') h h',
    (P i).left.map φ (point i θ h) = point i (θ ≫ φ) h'
  /-- The points lie over the base. -/
  point_over : ∀ i {m : SimplexCategoryᵒᵖ} (θ : d ⟶ m) h,
    (P i).hom.app m (point i θ h) = B.map θ base

namespace LivePoint

variable {live : ι → L → Prop} {P : ι → Over B} {d : SimplexCategoryᵒᵖ}

/-- Simplices agree when they have the same chain, base and points. -/
theorem ext' {x y : LivePoint live P d} (hc : x.chain = y.chain) (hb : x.base = y.base)
    (hp : ∀ i m (θ : d ⟶ m) h h', x.point i θ h = y.point i θ h') : x = y := by
  obtain ⟨c, b, p, _, _⟩ := x
  obtain ⟨c', b', p', _, _⟩ := y
  obtain rfl : c = c' := hc
  obtain rfl : b = b' := hb
  obtain rfl : @p = @p' := by
    funext i m θ h
    exact hp i m θ h h
  rfl

/-- Points of the same simplex on the same face agree. -/
theorem point_congr {x y : LivePoint live P d} (e : x = y) {i : ι} {m : SimplexCategoryᵒᵖ}
    {θ θ' : d ⟶ m} (eθ : θ = θ') (h) (h') : x.point i θ h = y.point i θ' h' := by
  subst e eθ
  rfl

end LivePoint

/-- The simplicial set of points that live on a part of a chain. -/
def livePoints (live : ι → L → Prop) (P : ι → Over B) : SSet.{w} where
  obj d := LivePoint live P d
  map {d d'} φ := ↾fun x =>
    { chain := x.chain.whiskerLeft φ.unop.toOrderHom.monotone.functor
      base := B.map φ x.base
      point := fun i _ θ h => x.point i (φ ≫ θ) fun k => h k
      point_map := fun i m m' θ ψ h _ => by
        rw [x.point_map i (φ ≫ θ) ψ (fun k => h k) fun k => h ((ψ.unop.toOrderHom) k)]
        exact LivePoint.point_congr rfl (Category.assoc _ _ _) _ _
      point_over := fun i m θ h =>
        (x.point_over i (φ ≫ θ) fun k => h k).trans (Functor.map_comp_apply B φ θ x.base) }
  map_id d := ConcreteCategory.hom_ext _ _ fun (x : LivePoint live P d) => by
    refine LivePoint.ext' ?_ ?_ fun i m θ h h' => ?_
    · rfl
    · simp
    · exact LivePoint.point_congr rfl (Category.id_comp θ) _ _
  map_comp {d _ _} φ ψ := ConcreteCategory.hom_ext _ _ fun (x : LivePoint live P d) => by
    refine LivePoint.ext' ?_ ?_ fun i m θ h h' => ?_
    · rfl
    · exact Functor.map_comp_apply B φ ψ x.base
    · exact LivePoint.point_congr rfl (Category.assoc φ ψ θ) _ _

namespace livePoints

/-- A simplex, as a point that lives on a part of a chain. -/
abbrev toPoint {live : ι → L → Prop} {P : ι → Over B} {d : SimplexCategoryᵒᵖ}
    (x : (livePoints live P).obj d) : LivePoint live P d :=
  x

variable (live : ι → L → Prop) (P : ι → Over B)

/-- The chain of a simplex. -/
def chainMap : livePoints live P ⟶ nerve L where
  app d := ↾fun x : LivePoint live P d => x.chain
  naturality _ _ _ := rfl

/-- The simplex of the base under a simplex. -/
def baseMap : livePoints live P ⟶ B where
  app d := ↾fun x : LivePoint live P d => x.base
  naturality _ _ _ := rfl

variable {live P}

section Lift

variable {L' : Type w} [Category.{0} L'] {ι' : Type} {live' : ι' → L' → Prop} {P' : ι' → Over B}
  {Z : SSet.{w}} (a : Z ⟶ livePoints live P) (Φ : Z ⟶ nerve L') (e : ι' → Option ι)
  (g : ∀ i' i, e i' = some i → (P i ⟶ P' i'))
  (hΦ : ∀ {d : SimplexCategoryᵒᵖ} (z : Z.obj d) (i' : ι') (k : Fin (d.unop.len + 1)),
    live' i' ((show ComposableArrows L' _ from Φ.app d z).obj k) →
      ∃ i, e i' = some i ∧ live i ((toPoint (a.app d z)).chain.obj k))

include hΦ

/-- An index that is live somewhere is selected. -/
theorem isSome_of_live {d m : SimplexCategoryᵒᵖ} (z : Z.obj d) {i' : ι'} (θ : d ⟶ m)
    (h : ∀ k, live' i' ((show ComposableArrows L' _ from Φ.app d z).obj (θ.unop.toOrderHom k))) :
    (e i').isSome := by
  obtain ⟨i, hi, -⟩ := hΦ z i' _ (h 0)
  simp [hi]

/-- The selected index is live where the given one is. -/
theorem live_of_live {d m : SimplexCategoryᵒᵖ} (z : Z.obj d) {i' : ι'} {i : ι}
    (hi : e i' = some i) (θ : d ⟶ m)
    (h : ∀ k, live' i' ((show ComposableArrows L' _ from Φ.app d z).obj (θ.unop.toOrderHom k)))
    (k : Fin (m.unop.len + 1)) :
    live i ((toPoint (a.app d z)).chain.obj (θ.unop.toOrderHom k)) := by
  obtain ⟨j, hj, hl⟩ := hΦ z i' _ (h k)
  obtain rfl : i = j := Option.some.inj (hi.symm.trans hj)
  exact hl

/-- The simplex with the given chain and the points moved along the maps of the members. -/
def liftValue {d : SimplexCategoryᵒᵖ} (z : Z.obj d) : LivePoint live' P' d where
  chain := Φ.app d z
  base := (toPoint (a.app d z)).base
  point i' _ θ h :=
    (g i' _ (Option.some_get (isSome_of_live a Φ e hΦ z θ h)).symm).left.app _
      ((toPoint (a.app d z)).point _ θ
        (live_of_live a Φ e hΦ z (Option.some_get (isSome_of_live a Φ e hΦ z θ h)).symm θ h))
  point_map i' {m m'} θ ψ h h' := by
    rw [← NatTrans.naturality_apply (g i' _ _).left ψ]
    rw [(toPoint (a.app d z)).point_map _ θ ψ _ fun k =>
      live_of_live a Φ e hΦ z (Option.some_get (isSome_of_live a Φ e hΦ z θ h)).symm θ h _]
  point_over i' {m} θ h := by
    rw [← NatTrans.comp_app_apply, Over.w, (toPoint (a.app d z)).point_over]

/-- The value of a moved point. -/
theorem liftValue_point {d m : SimplexCategoryᵒᵖ} (z : Z.obj d) {i' : ι'} {i : ι}
    (hi : e i' = some i) (θ : d ⟶ m) (h) (h') :
    (liftValue a Φ e g hΦ z).point i' θ h =
      (g i' i hi).left.app m ((toPoint (a.app d z)).point i θ h') := by
  have key : ∀ (j : ι) (hj : e i' = some j) (hl),
      (g i' j hj).left.app m ((toPoint (a.app d z)).point j θ hl) =
        (g i' i hi).left.app m ((toPoint (a.app d z)).point i θ h') :=
    fun j hj hl => by
      obtain rfl : i = j := Option.some.inj (hi.symm.trans hj)
      rfl
  exact key _ _ _

/-- The map to live points given by a map of chains and maps of the members. -/
def lift : Z ⟶ livePoints live' P' where
  app _ := ↾fun z => liftValue a Φ e g hΦ z
  naturality d d' φ := ConcreteCategory.hom_ext _ _ fun z => by
    refine LivePoint.ext' ?_ ?_ fun i' m θ h h' => ?_
    · exact NatTrans.naturality_apply Φ φ z
    · exact NatTrans.naturality_apply (a ≫ baseMap live P) φ z
    · obtain ⟨i, hi, -⟩ := hΦ z i' ((φ ≫ θ).unop.toOrderHom 0) (h' 0)
      change (liftValue a Φ e g hΦ (Z.map φ z)).point i' θ h =
        (liftValue a Φ e g hΦ z).point i' (φ ≫ θ) fun k => h' k
      refine (liftValue_point a Φ e g hΦ (Z.map φ z) hi θ h
          (live_of_live a Φ e hΦ (Z.map φ z) hi θ h)).trans (Eq.trans ?_
        (liftValue_point a Φ e g hΦ z hi (φ ≫ θ) (fun k => h' k)
          (live_of_live a Φ e hΦ z hi (φ ≫ θ) fun k => h' k)).symm)
      exact congrArg ((g i' i hi).left.app m)
        (LivePoint.point_congr (θ := θ) (θ' := θ) (NatTrans.naturality_apply a φ z) rfl
          (live_of_live a Φ e hΦ (Z.map φ z) hi θ h)
          fun k => live_of_live a Φ e hΦ z hi (φ ≫ θ) (fun k => h' k) k)

theorem lift_app {d : SimplexCategoryᵒᵖ} (z : Z.obj d) :
    (lift a Φ e g hΦ).app d z = liftValue a Φ e g hΦ z :=
  rfl

/-- The chain of the lifted map. -/
theorem lift_chainMap : lift a Φ e g hΦ ≫ chainMap live' P' = Φ :=
  rfl

/-- The base of the lifted map. -/
theorem lift_baseMap : lift a Φ e g hΦ ≫ baseMap live' P' = a ≫ baseMap live P :=
  rfl

end Lift

/-- A map of chains over `L` that keeps the base and the points is the given map. -/
theorem hom_ext {Z : SSet.{w}} {f f' : Z ⟶ livePoints live P}
    (hc : f ≫ chainMap live P = f' ≫ chainMap live P)
    (hb : f ≫ baseMap live P = f' ≫ baseMap live P)
    (hp : ∀ {d m : SimplexCategoryᵒᵖ} (z : Z.obj d) (i : ι) (θ : d ⟶ m) h h',
      (toPoint (f.app d z)).point i θ h = (toPoint (f'.app d z)).point i θ h') : f = f' := by
  ext d z
  refine LivePoint.ext' ?_ ?_ fun i m θ h h' => hp z i θ h h'
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hc d) z
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hb d) z

end livePoints

end InfinityCat
