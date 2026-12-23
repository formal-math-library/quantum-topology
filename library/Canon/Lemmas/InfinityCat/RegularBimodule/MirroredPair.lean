import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Doubling

/-!
# Two copies of a linearly ordered tuple, the second one reversed

In the associative operad a morphism of tuples acts on two copies of them, on the second one with
the orders of the fibres reversed.  The two projections are natural: to the tuples and to the tuples
with reversed orders.

## Main definitions

* `InfinityCat.MirroredPair.functor`, with `copy` and `functor_comp_forgetOrders`.
-/

universe u

open CategoryTheory SSet FurtherTheory

namespace InfinityCat.MirroredPair

/-- A list, read backwards on the second copy. -/
def orient {α : Type*} (b : Fin 2) (L : List α) : List α :=
  if b = 0 then L else L.reverse

theorem mem_orient {α : Type*} {b : Fin 2} {L : List α} {x : α} : x ∈ orient b L ↔ x ∈ L := by
  rw [orient]
  split_ifs
  · rfl
  · exact List.mem_reverse

theorem nodup_orient {α : Type*} {b : Fin 2} {L : List α} (h : L.Nodup) : (orient b L).Nodup := by
  rw [orient]
  split_ifs
  · exact h
  · exact List.nodup_reverse.2 h

theorem orient_flatMap {α β : Type*} (b : Fin 2) (L : List α) (f : α → List β) :
    orient b (L.flatMap f) = (orient b L).flatMap fun x ↦ orient b (f x) := by
  rw [orient, orient]
  split_ifs with h
  · exact List.flatMap_congr fun x _ ↦ (if_pos h).symm
  · rw [List.reverse_flatMap]
    exact List.flatMap_congr fun x _ ↦ (if_neg h).symm

theorem orient_singleton {α : Type*} (b : Fin 2) (x : α) : orient b [x] = [x] := by
  rw [orient]
  split_ifs <;> rfl

/-- The partial map of a morphism of tuples. -/
abbrev val {m n : ℕ} (f : Ass.Hom m n) (i : Fin m) : Option (Fin n) :=
  f.toFinPointed.hom.toFun (some i)

/-- Morphisms with the same orders of the fibres are equal. -/
theorem hom_ext {m n : ℕ} {f g : Ass.Hom m n} (h : ∀ j, f.fibre j = g.fibre j) : f = g := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x ↦ ?_))) (funext h)
  cases x with
  | none => exact f.toFinPointed.hom.map_point.trans g.toFinPointed.hom.map_point.symm
  | some i =>
    refine Option.ext fun j ↦ ?_
    exact (f.mem_fibre i j).symm.trans ((h j).symm ▸ g.mem_fibre i j)

/-- The partial map of a morphism of tuples, on two copies. -/
def mapVal {m n : ℕ} (f : Ass.Hom m n) (i : Fin (2 * m)) : Option (Fin (2 * n)) :=
  (val f (finProdFinEquiv.symm i).2).map fun y ↦ finProdFinEquiv ((finProdFinEquiv.symm i).1, y)

theorem mapVal_eq_some_iff {m n : ℕ} {f : Ass.Hom m n} {a b : Fin 2} {x : Fin m} {y : Fin n} :
    mapVal f (finProdFinEquiv (a, x)) = some (finProdFinEquiv (b, y)) ↔
      val f x = some y ∧ a = b := by
  rw [mapVal, Equiv.symm_apply_apply, Option.map_eq_some_iff]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (finProdFinEquiv.injective h)
    exact ⟨hz.trans (congrArg some h₂), h₁⟩
  · rintro ⟨h, rfl⟩
    exact ⟨y, h, rfl⟩

/-- A morphism of tuples, on two copies. -/
def map {m n : ℕ} (f : Ass.Hom m n) : Ass.Hom (2 * m) (2 * n) where
  toFinPointed := FinPointed.ofPartial (mapVal f)
  fibre j := (orient (finProdFinEquiv.symm j).1 (f.fibre (finProdFinEquiv.symm j).2)).map
    fun x ↦ finProdFinEquiv ((finProdFinEquiv.symm j).1, x)
  nodup j := (nodup_orient (f.nodup _)).map fun _ _ h ↦
    (Prod.ext_iff.1 (finProdFinEquiv.injective h)).2
  mem_fibre i j := by
    obtain ⟨⟨a, x⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨b, y⟩, rfl⟩ := finProdFinEquiv.surjective j
    refine Iff.trans ?_ mapVal_eq_some_iff.symm
    rw [Equiv.symm_apply_apply, List.mem_map, ← f.mem_fibre]
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (finProdFinEquiv.injective h)
      exact ⟨(show z = x from h₂) ▸ mem_orient.1 hz, h₁.symm⟩
    · rintro ⟨h, rfl⟩
      exact ⟨x, mem_orient.2 h, rfl⟩

theorem fibre_map {m n : ℕ} (f : Ass.Hom m n) (b : Fin 2) (y : Fin n) :
    (map f).fibre (finProdFinEquiv (b, y)) =
      (orient b (f.fibre y)).map fun x ↦ finProdFinEquiv (b, x) := by
  change (orient (finProdFinEquiv.symm _).1 (f.fibre (finProdFinEquiv.symm _).2)).map
    (fun x ↦ finProdFinEquiv ((finProdFinEquiv.symm _).1, x)) = _
  rw [Equiv.symm_apply_apply]

/-- On two copies a composite is the composite. -/
theorem fibre_map_of_comp {l m n : ℕ} {f : Ass.Hom l m} {g : Ass.Hom m n} {k : Ass.Hom l n}
    (hk : ∀ y, k.fibre y = (g.fibre y).flatMap f.fibre) (j : Fin (2 * n)) :
    (map k).fibre j = ((map g).fibre j).flatMap (map f).fibre := by
  obtain ⟨⟨b, y⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [fibre_map, fibre_map, hk, orient_flatMap, List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr fun x _ ↦ (fibre_map f b x).symm

/-- Two copies of a tuple, the second one with reversed orders of the fibres. -/
def functor : Assoc ⥤ Assoc where
  obj n := (2 * (show ℕ from n) : ℕ)
  map f := map f
  map_id n := hom_ext fun j ↦ by
    obtain ⟨⟨b, y⟩, rfl⟩ := finProdFinEquiv.surjective j
    refine (fibre_map _ b y).trans ?_
    change (orient b [y]).map _ = [finProdFinEquiv (b, y)]
    rw [orient_singleton]
    rfl
  map_comp _ _ := hom_ext (fibre_map_of_comp fun _ ↦ rfl)

/-- The pointed map underlying a morphism on two copies is the one on two copies. -/
theorem functor_comp_forgetOrders : functor ⋙ AssociativeCut.forgetOrders.{u} =
    AssociativeCut.forgetOrders ⋙ PointwiseTensor.double :=
  rfl

/-- Keeping one of the two copies. -/
def copyHom (b : Fin 2) (n : ℕ) : Ass.Hom (2 * n) n where
  toFinPointed := FinPointed.ofPartial ((PointwiseTensor.copy.{0} b).app (FinPtd.of n))
  fibre y := [finProdFinEquiv (b, y)]
  nodup _ := List.nodup_singleton _
  mem_fibre i y := by
    obtain ⟨⟨a, x⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [List.mem_singleton]
    change _ ↔ (if (finProdFinEquiv.symm (finProdFinEquiv (a, x))).1 = b then
      some (finProdFinEquiv.symm (finProdFinEquiv (a, x))).2 else none) = some y
    rw [Equiv.symm_apply_apply, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs with h
    · exact ⟨fun h' ↦ congrArg some h'.2, fun h' ↦ ⟨h, Option.some_injective _ h'⟩⟩
    · exact ⟨fun h' ↦ absurd h'.1 h, fun h' ↦ by cases h'⟩

/-- Keeping a copy commutes with a morphism, which is read backwards on the second copy. -/
theorem flatMap_copyHom {m n : ℕ} {f f' : Ass.Hom m n} {b : Fin 2}
    (h : ∀ y, f'.fibre y = orient b (f.fibre y)) (y : Fin n) :
    ((copyHom b n).fibre y).flatMap (map f).fibre = (f'.fibre y).flatMap (copyHom b m).fibre := by
  change [finProdFinEquiv (b, y)].flatMap (map f).fibre =
    (f'.fibre y).flatMap fun x ↦ [finProdFinEquiv (b, x)]
  rw [List.flatMap_singleton, fibre_map, h, List.map_eq_flatMap]

/-- The first copy of a tuple. -/
def first : functor ⟶ 𝟭 Assoc where
  app n := copyHom 0 n
  naturality _ _ f := hom_ext (flatMap_copyHom (f := f) (f' := f) fun _ ↦ rfl)

/-- The second copy of a tuple has reversed orders. -/
def second : functor ⟶ Ass.reverse where
  app n := copyHom 1 n
  naturality _ _ f := hom_ext (flatMap_copyHom (f := f) (f' := Ass.Hom.reverse f) fun _ ↦ rfl)

/-- The pointed maps underlying the projections. -/
theorem forgetOrders_map_first (n : Assoc) : AssociativeCut.forgetOrders.{u}.map (first.app n) =
    (PointwiseTensor.copy 0).app (AssociativeCut.forgetOrders.obj n) :=
  rfl

theorem forgetOrders_map_second (n : Assoc) : AssociativeCut.forgetOrders.{u}.map (second.app n) =
    (PointwiseTensor.copy 1).app (AssociativeCut.forgetOrders.obj n) :=
  rfl

end InfinityCat.MirroredPair
