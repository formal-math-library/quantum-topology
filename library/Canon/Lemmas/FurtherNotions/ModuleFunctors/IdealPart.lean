import Canon.Lemmas.InfinityCat.OrderedElementsInd
import Canon.Lemmas.InfinityCat.OrderedMonoidModule
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.RingTheory.Ideal.Basic

/-!
# Functors of modules that are only lax linear

The subsets of a commutative ring, with the products of subsets, are an ordered monoid and so a
module over themselves.  Intersecting with an ideal `I` preserves unions and commutes with the maps
to the algebra and to the sets with a marked point.  As `A * (S ∩ I)` is only contained in
`(A * S) ∩ I`, it is a lax linear functor that is not linear.

## Main definitions and results

* `FurtherNotions.onMarked`: a monotone map, applied to the marked entry.
* `FurtherNotions.idealPart`: intersecting with an ideal.
* `FurtherNotions.exists_not_isCoCartesianEdge_laxFunctor`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.OrderedMonoidModule
open scoped Pointwise

namespace FurtherNotions

section Lax

variable {G : Type}

/-- Apply a map to the last entry of a family. -/
def atLast (f : G → G) {n : ℕ} (a : Fin (n + 1) → G) : Fin (n + 1) → G :=
  Fin.lastCases (f (a (Fin.last n))) fun i => a i.castSucc

@[simp]
theorem atLast_last (f : G → G) {n : ℕ} (a : Fin (n + 1) → G) :
    atLast f a (Fin.last n) = f (a (Fin.last n)) :=
  Fin.lastCases_last

@[simp]
theorem atLast_castSucc (f : G → G) {n : ℕ} (a : Fin (n + 1) → G) (i : Fin n) :
    atLast f a i.castSucc = a i.castSucc :=
  Fin.lastCases_castSucc (motive := fun _ => G) i

theorem atLast_le_atLast [Preorder G] (f : G →o G) {n : ℕ} {a a' : Fin (n + 1) → G} (h : a ≤ a') :
    atLast f a ≤ atLast f a' := fun i => by
  induction i using Fin.lastCases with
  | last => simpa using f.monotone (h (Fin.last n))
  | cast i => simpa using h i.castSucc

variable [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- The marked entry of an image is the product of the entries that act and the marked one. -/
theorem map_apply {b b' : MarkedFin.{0} Unit} (g : b ⟶ b') (a : Fin (b.card + 1) → G)
    (j : Fin (b'.card + 1)) : (actionFunctor G).map g a j =
      (∏ i, if (g i).keep = some j then a i.castSucc else 1) *
        if Fin.last b'.card = j then a (Fin.last b.card) else 1 := by
  change ∏ i with MarkedPos.keepMap g i = some j, a i = _
  rw [Finset.prod_filter, Fin.prod_univ_castSucc]
  simp [MarkedPos.keepMap]

/-- A monotone map, applied to the marked entry of a family. -/
def onMarked (f : G →o G) (b : MarkedFin.{0} Unit) :
    (actionFunctor G).obj b →o (actionFunctor G).obj b where
  toFun := atLast f
  monotone' _ _ h := atLast_le_atLast f h

/-- If the map is lax linear, then it is lax natural on the marked entries. -/
theorem map_onMarked_le {f : G →o G} (hf : ∀ a x, a * f x ≤ f (a * x)) {b b' : MarkedFin.{0} Unit}
    (g : b ⟶ b') (a : (actionFunctor G).obj b) :
    (actionFunctor G).map g (onMarked f b a) ≤ onMarked f b' ((actionFunctor G).map g a) := by
  have key : ∀ (a : Fin (b.card + 1) → G) (c : Fin (b'.card + 1) → G), (∀ j, c j =
      (∏ i, if (g i).keep = some j then a i.castSucc else 1) *
        if Fin.last b'.card = j then a (Fin.last b.card) else 1) → ∀ j,
      (∏ i, if (g i).keep = some j then atLast f a i.castSucc else 1) *
        (if Fin.last b'.card = j then atLast f a (Fin.last b.card) else 1) ≤ atLast f c j := by
    intro a c hc j
    induction j using Fin.lastCases with
    | last => simpa [hc] using hf _ _
    | cast j => simp [hc, (Fin.castSucc_lt_last j).ne']
  exact fun j => (map_apply g (atLast f a) j).trans_le (key a _ (map_apply g a) j)

variable {f : G →o G} (hf : ∀ a x, a * f x ≤ f (a * x))

/-- The functor of modules that applies a monotone map to the marked entries. -/
noncomputable abbrev laxFunctor : nerve (OrderedElements (actionFunctor G)) ⟶
    nerve (OrderedElements (actionFunctor G)) :=
  nerveMap (OrderedElements.mapLax (onMarked f) fun g a => map_onMarked_le hf g a)

/-- It keeps the sets. -/
theorem laxFunctor_toBase : laxFunctor hf ≫ toBase G = toBase G :=
  OrderedElements.nerveMap_mapLax_comp_π _ _

/-- It keeps the entries of the algebra. -/
theorem laxFunctor_toAlgebra : laxFunctor hf ≫ toAlgebra G = toAlgebra G := by
  refine (nerveMap_comp' _ _).symm.trans (congrArg nerveMap
    (OrderedElements.functor_ext _ rfl fun b => congrArg (OrderedElements.mk _)
      (funext fun (i : Fin b.base.card) => ?_)))
  exact (map_forgetMarked G b.base.card (atLast f b.val) i).trans
    ((atLast_castSucc f _ i).trans (map_forgetMarked G b.base.card b.val i).symm)

omit [CommMonoid G] [MulLeftMono G] in
/-- Least upper bounds of families with one entry. -/
theorem isLUB_atLast (h : ∀ S b, IsLUB S b → IsLUB (f '' S) (f b)) {S : Set (Fin 1 → G)}
    {a : Fin 1 → G} (ha : IsLUB S a) : IsLUB (atLast f '' S) (atLast f a) := by
  have h₀ (a : Fin 1 → G) : atLast f a 0 = f (a 0) := atLast_last f a
  rw [isLUB_pi] at ha ⊢
  intro i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  have := h _ _ (ha 0)
  rw [Set.image_image] at this ⊢
  simpa [h₀] using this

/-- If the map preserves least upper bounds, the functor preserves colimits. -/
theorem preservesSmallColimits_laxFunctor (h : ∀ S b, IsLUB S b → IsLUB (f '' S) (f b)) :
    SSet.PreservesSmallColimits.{w}
      (fibreMap (laxFunctor hf) (laxFunctor_toBase hf) (NMarked.pt 0)) := by
  let b : MarkedFin.{0} Unit := MarkedFin.of 0
  let o : nerve ((actionFunctor G).obj b) ≅ (fibre (toBase G) (NMarked.pt 0) : SSet.{0}) :=
    OrderedElements.fibreValIso (actionFunctor G) b ≪≫ OrderedElements.fibreIso _ b
  have e : fibreMap (laxFunctor hf) (laxFunctor_toBase hf) (NMarked.pt 0) =
      o.inv ≫ nerveMap (onMarked f b).monotone.functor ≫ o.hom := by
    rw [Iso.eq_inv_comp]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (OrderedElements.fibreIso_hom_fibreMap_mapLax (onMarked f) _ b)).trans ?_)
    rfl
  rw [e]
  refine (OrderedAction.preservesSmallColimits_conj_iff o o _).2
    (preservesSmallColimits_nerveMap _ fun _ _ => isLUB_atLast h)

/-- If the map is not linear, the functor moves a coCartesian edge. -/
theorem exists_not_isCoCartesianEdge_laxFunctor {a x : G} (h : a * f x ≠ f (a * x)) :
    ∃ e, IsCoCartesianEdge (toBase G) e ∧
      ¬ IsCoCartesianEdge (toBase G) ((laxFunctor hf).app (op ⦋1⦌) e) := by
  let g : MarkedFin.of.{0} (ι := Unit) 1 ⟶ MarkedFin.of 0 := fun _ => .marked ()
  let v : Fin 2 → G := ![a, x]
  let e : (⟨MarkedFin.of 1, v⟩ : OrderedElements (actionFunctor G)) ⟶
    ⟨MarkedFin.of 0, (actionFunctor G).map g v⟩ := ⟨g, le_rfl⟩
  refine ⟨ComposableArrows.mk₁ e, (OrderedElements.isCoCartesianEdge_iff _ e).2 rfl, fun he => h ?_⟩
  rw [nerveMap_app_mk₁] at he
  have hv (v : Fin 2 → G) : (actionFunctor G).map g v (0 : Fin 1) = v 0 * v 1 :=
    (map_apply g v (0 : Fin 1)).trans ((congrArg₂ (· * ·) (by simp [g, MarkedPos.keep])
      (if_pos rfl)))
  have key := (hv (atLast f v)).symm.trans
    (congrFun ((OrderedElements.isCoCartesianEdge_iff _ _).1 he) (0 : Fin 1))
  refine Eq.trans ?_ (key.trans ((atLast_last f ((actionFunctor G).map g v : Fin 1 → G)).trans
    (congrArg f (hv v))))
  exact congrArg₂ (· * ·) (atLast_castSucc f v 0).symm (atLast_last f v).symm

end Lax

section Ideal

variable {R : Type} [CommRing R] (I : Ideal R)

/-- Intersecting the subsets of a ring with an ideal. -/
def idealPart : Set R →o Set R where
  toFun S := S ∩ I
  monotone' _ _ := Set.inter_subset_inter_left _

/-- It is lax linear. -/
theorem mul_idealPart_le (A S : Set R) : A * idealPart I S ≤ idealPart I (A * S) := by
  rintro _ ⟨a, ha, x, ⟨hx, hxI⟩, rfl⟩
  exact ⟨Set.mul_mem_mul ha hx, I.mul_mem_left a hxI⟩

/-- It preserves unions. -/
theorem isLUB_idealPart (S : Set (Set R)) (b : Set R) (h : IsLUB S b) :
    IsLUB (idealPart I '' S) (idealPart I b) := by
  obtain rfl := h.unique (isLUB_sSup S)
  refine ⟨?_, fun c hc x ⟨⟨T, hT, hx⟩, hxI⟩ => hc ⟨T, hT, rfl⟩ ⟨hx, hxI⟩⟩
  rintro _ ⟨T, hT, rfl⟩
  exact (idealPart I).monotone (Set.subset_sUnion_of_mem hT)

/-- It is not linear if the ideal is not the whole ring. -/
theorem mul_idealPart_ne (hI : I ≠ ⊤) : (I : Set R) * idealPart I {1} ≠ idealPart I (I * {1}) := by
  have h : idealPart I {1} = ∅ := Set.singleton_inter_eq_empty.2 (I.ne_top_iff_one.1 hI)
  rw [h, Set.mul_empty, Set.singleton_one, mul_one]
  exact fun h => (h ▸ ⟨I.zero_mem, I.zero_mem⟩ : (0 : R) ∈ (∅ : Set R))

/-- Intersecting with an ideal, as a functor of modules. -/
noncomputable def idealFunctor : nerve (OrderedElements (actionFunctor (Set R))) ⟶
    nerve (OrderedElements (actionFunctor (Set R))) :=
  laxFunctor (mul_idealPart_le I)

end Ideal

end FurtherNotions
