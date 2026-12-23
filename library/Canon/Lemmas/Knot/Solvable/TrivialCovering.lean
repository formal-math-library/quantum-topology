/-
Wall intersection numbers of the trivial covering.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Knot.Solvable.WallNumber
import Mathlib.GroupTheory.Solvable

/-!
# The trivial covering

A regular covering with the whole fundamental group of the base is a homeomorphism.  Its Wall
intersection numbers zero and one are the intersection numbers zero and one of the base.

## Main results

* `FurtherNotions.Wall.exists_homeomorph_of_range_eq_top`: the covering.
* `FurtherNotions.Wall.isIntersectionNumber_id`: the intersection numbers.
-/

open AlgebraicTopology CategoryTheory TopManifold

namespace FurtherNotions.Wall

variable {E W : Type} [TopologicalSpace E] [TopologicalSpace W]

/-- A regular covering with the whole fundamental group of the base is a homeomorphism. -/
theorem exists_homeomorph_of_range_eq_top [PathConnectedSpace E] {q : C(E, W)}
    (hq : IsNormalCovering q) (hs : Function.Surjective q) {e : E}
    (hr : (FundamentalGroup.Concat.map q (rfl : q e = q e)).range = ⊤) :
    ∃ φ : E ≃ₜ W, (φ : C(E, W)) = q := by
  have hi : Function.Injective q := fun x y h => by
    obtain ⟨τ, hτ, rfl⟩ := hq.exists_deck x y h
    have h1 : τ e = e := (mk_mem_range_iff hq.isCoveringMap (congrFun hτ e).symm
      (PathConnectedSpace.somePath e (τ e))).1 (hr ▸ Subgroup.mem_top _)
    exact (congrFun (hq.isCoveringMap.eq_of_comp_eq τ.continuous continuous_id hτ e h1) x).symm
  exact ⟨(Equiv.ofBijective q ⟨hi, hs⟩).toHomeomorphOfContinuousOpen q.continuous
    hq.isCoveringMap.isLocalHomeomorph.isOpenMap, rfl⟩

/-- The intersection numbers of a manifold as Wall intersection numbers zero and one of its trivial
covering. -/
theorem isIntersectionNumber_id [T2Space W] [PathConnectedSpace W] {k : ℕ}
    {o : Orientation (k + k) W} {w : W} {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)} {P : Prop} [Decidable P]
    (h : MixedLemmas.IsIntersectionNumber o x y (if P then 1 else 0)) :
    IsIntersectionNumber o (.id W) (e₀ := w) (derivedSeries _ 0) x y (if P then 1 else 0) := by
  have hτ : ∀ τ : deckTransformations (ContinuousMap.id W), τ = 1 := fun τ =>
    Subtype.ext (Homeomorph.ext (congrFun τ.2))
  refine isIntersectionNumber_of_deck ⟨(Homeomorph.refl W).isCoveringMap, fun x y h => ⟨1, rfl, h⟩⟩
    Function.surjective_id ⟨o, fun e => ⟨Set.univ, Filter.univ_mem, ?_⟩⟩ ?_ fun τ => ?_
  · refine ⟨fun x _ => x.2, continuous_subtype_val, Subtype.val_injective, fun x => ?_⟩
    obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ ((isOpen_interior.preimage
      continuous_subtype_val).isOpenEmbedding_subtypeVal) x (k + k)).2 (o.toFun x.1).val
    exact ⟨α, hα, hα⟩
  · rw [derivedSeries_zero]
    refine MonoidHom.range_eq_top.2 ?_
    rintro ⟨⟨l⟩⟩
    exact ⟨.mk l, MulOpposite.unop_injective (FundamentalGroup.mapOfEq_apply _ rfl _)⟩
  · obtain rfl := hτ τ
    rw [show TopCat.ofHom ((1 : deckTransformations (ContinuousMap.id W)).1 : C(W, W)) = 𝟙 _
      from rfl, CategoryTheory.Functor.map_id]
    convert h using 2
    · rfl
    · exact and_iff_left rfl

end FurtherNotions.Wall
