/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherCat.Proofs.MetComponents
import Canon.Lemmas.HigherCat.Proofs.TwoMorphismMaps
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Equivalences onto path components in a larger universe

A map is an equivalence onto the path components that it meets when its lift to a larger universe is
one.

## Main results

* `HigherCat.isWeakEquivalence_toMetComponents_of_ulift`
-/

universe u v

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- A map that is an equivalence onto path components in a larger universe is one. -/
theorem isWeakEquivalence_toMetComponents_of_ulift {X Y : SSet.{u}} {f : X ⟶ Y}
    (h : IsWeakEquivalence (toMetComponents (SSet.uliftFunctor.{v}.map f))) :
    IsWeakEquivalence (toMetComponents f) := by
  have e : SSet.uliftFunctor.{v}.map (toMetComponents f) ≫
      SSet.uliftFunctor.{v}.map (componentsSubcomplex Y _).ι = SSet.uliftFunctor.{v}.map f :=
    (SSet.uliftFunctor.{v}.map_comp _ _).symm.trans
      (congrArg SSet.uliftFunctor.{v}.map (toMetComponents_ι f))
  rw [← e] at h
  refine (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff _).1
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
      ((isWeakEquivalence_toMetComponents_comp_mono_iff (fun c ↦ ?_)
        (IsComponentwiseMono.uliftFunctor_map.{u, v}
          (isComponentwiseMono_componentsSubcomplex _))).1 h)))
  obtain ⟨⟨y⟩, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨c, hc⟩ := surjective_mapπ₀_toMetComponents f (SSet.π₀.mk y)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨SSet.π₀.mk (ULift.up x), (SSet.mapπ₀_mk _ _).trans ?_⟩
  let L : SSet.{max u v} := SSet.uliftFunctor.{v}.obj
    (componentsSubcomplex Y (Set.range (SSet.mapπ₀ f)) : SSet.{u})
  exact congrArg (SSet.π₀.lift (fun y ↦ SSet.π₀.mk (X := L) (ULift.up y)) fun _ _ e ↦
    SSet.π₀.sound (SSet.Edge.mk (X := L) (ULift.up e.edge) (congrArg ULift.up e.src_eq)
      (congrArg ULift.up e.tgt_eq))) hc

end HigherCat
