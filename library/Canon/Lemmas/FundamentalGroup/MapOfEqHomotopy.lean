/-
Maps that are homotopic relative to the base point induce one map of fundamental groups.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Mathlib.Topology.Homotopy.Path

/-!
# Maps that preserve a base point

The homomorphism `FundamentalGroup.mapOfEq f h` of a map `f` with `f x = y` depends only on the
class of `f` up to homotopy relative to `x`.  So a homotopy inverse relative to the base points
gives an isomorphism of fundamental groups.

## Main results

* `FundamentalGroup.mapOfEq_eq_of_homotopicRel`: invariance under homotopies relative to `x`.
* `FundamentalGroup.bijective_mapOfEq_of_homotopicRel`: homotopy inverses relative to the base
  points give bijections.
-/

open Path.Homotopic.Quotient

namespace FundamentalGroup

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

/-- With no change of the base point `mapOfEq` is the induced map. -/
theorem mapOfEq_rfl_apply (f : C(X, Y)) (p : FundamentalGroup X x) :
    mapOfEq f (rfl : f x = f x) p = map f x p := by
  rw [mapOfEq_apply, cast_rfl_rfl]
  rfl

/-- Induced maps that preserve base points compose. -/
theorem mapOfEq_comp (f : C(X, Y)) (k : C(Y, Z)) (hf : f x = y) (hk : k y = z)
    (hkf : (k.comp f) x = z) :
    (mapOfEq k hk).comp (mapOfEq f hf) = mapOfEq (k.comp f) hkf := by
  refine MonoidHom.ext fun p => ?_
  obtain ⟨q, rfl⟩ := mk_surjective p
  simp only [MonoidHom.comp_apply, mapOfEq_apply, ← mk_map, ← mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => rfl))

/-- Maps that are homotopic relative to the base point induce one map. -/
theorem mapOfEq_eq_of_homotopicRel {f k : C(X, Y)} (H : f.HomotopicRel k {x}) (hf : f x = y)
    (hk : k x = y) : mapOfEq f hf = mapOfEq k hk := by
  obtain ⟨H⟩ := H
  refine MonoidHom.ext fun p => ?_
  obtain ⟨q, rfl⟩ := mk_surjective p
  simp only [mapOfEq_apply, ← mk_map, ← mk_cast]
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun s => H (s.1, q s.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun t => H.apply_zero _
    map_one_left := fun t => H.apply_one _
    prop' := ?_ }⟩
  rintro s t (rfl | rfl)
  · exact (H.eq_fst s (by simp)).trans rfl
  · exact (H.eq_fst s (by simp)).trans rfl

/-- A map that is homotopic to the identity relative to the base point induces the identity. -/
theorem mapOfEq_eq_id_of_homotopicRel {f : C(X, X)} (H : f.HomotopicRel (ContinuousMap.id X) {x})
    (hf : f x = x) : mapOfEq f hf = MonoidHom.id _ := by
  rw [mapOfEq_eq_of_homotopicRel H hf (rfl : (ContinuousMap.id X) x = x)]
  exact MonoidHom.ext fun p => (mapOfEq_rfl_apply _ p).trans (map_id_apply x p)

/-- A homotopy inverse relative to the base points gives a bijection of fundamental groups. -/
theorem bijective_mapOfEq_of_homotopicRel (f : C(X, Y)) (k : C(Y, X)) (hf : f x = y) (hk : k y = x)
    (h₁ : (k.comp f).HomotopicRel (ContinuousMap.id X) {x})
    (h₂ : (f.comp k).HomotopicRel (ContinuousMap.id Y) {y}) :
    Function.Bijective (mapOfEq f hf) := by
  refine Function.bijective_iff_has_inverse.2 ⟨mapOfEq k hk, fun p => ?_, fun p => ?_⟩
  · exact (DFunLike.congr_fun (mapOfEq_comp f k hf hk (by simp [hf, hk])) p).trans
      (DFunLike.congr_fun (mapOfEq_eq_id_of_homotopicRel h₁ _) p)
  · exact (DFunLike.congr_fun (mapOfEq_comp k f hk hf (by simp [hf, hk])) p).trans
      (DFunLike.congr_fun (mapOfEq_eq_id_of_homotopicRel h₂ _) p)

/-- A map that preserves base points carries representatives of a free loop to those of its
image. -/
theorem RepresentsLoop.map_of_eq {g : FundamentalGroup X x} {γ : C(Circle, X)}
    (h : RepresentsLoop g γ) (f : C(X, Y)) (hf : f x = y) :
    RepresentsLoop (mapOfEq f hf g) (f.comp γ) := by
  subst hf
  rw [mapOfEq_rfl_apply]
  exact h.map f

end FundamentalGroup
