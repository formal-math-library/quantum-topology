/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherCat.ArrowSpace
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.IsoEquivalent
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# The Segal functors of homotopy categories

In a complete n-fold Segal space equal classes of arrows are equivalent arrows and lie in one
path component.  So the Segal functors of the homotopy categories of a symmetric monoidal
complete n-fold Segal space are equivalences, in every dimension.

## Main results

* `HigherCat.IsSymmetricMonoidalComplete.segalDiagram_hoDiagram`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat.NUpleSimplicialSpace
  FurtherTheory.FusionLoops.HigherCat

namespace HigherCat

variable {n : ℕ}

/-- The homotopy categories of the values of a symmetric monoidal complete n-fold Segal space
have invertible Segal functors. -/
theorem IsSymmetricMonoidalComplete.segalDiagram_hoDiagram
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidalComplete A) :
    SegalDiagram (hoDiagram A) := fun m => by
  let γ : ∀ β : Fin m, A.obj m ⟶ A.obj (1 : ℕ) := fun β => A.map (SegalGamma.segalMorphism m β)
  have kA : ∀ (l : SegalGamma) K, SSet.KanComplex ((A.obj l).obj K) := fun l K =>
    (hA.2 l).2.1 K.unop
  have hbij : ∀ x y : (A.obj m).Obj, Function.Bijective
      fun (c : SSet.π₀ (((A.obj m).homSpace x y).obj (op (zeroIndex n)))) β =>
        SSet.mapπ₀ ((homSpaceMap (γ β) x y).app (op (zeroIndex n))) c := fun x y =>
    bijective_π₀_of_pi_lift _ (isWeakEquivalence_pi_lift_homSpaceMapOfEq_app γ (fun _ => rfl)
      (fun _ => rfl) (kA m) (fun _ => kA _) (hA.1.2 m) _)
  show (Functor.pi' fun β => hoCat.map (γ β)).IsEquivalence
  refine { faithful := ⟨fun {p q} g₁ g₂ hg => ?_⟩, full := ⟨fun {p q} φ => ?_⟩,
           essSurj := ⟨fun v => ?_⟩ }
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    have hm := (isCompleteSegalSpace_zeroSlice (hA.2 m)).1
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hm g₁
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hm g₂
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ((hbij x y).1 (funext fun β => ?_)))
    exact (SSet.mapπ₀_mk _ _).trans ((π₀_mk_eq_of_homMk_eq (hA.2 _)
      ((hoCat.map_map_homMk (γ β) a).symm.trans
        ((congrFun hg β).trans (hoCat.map_map_homMk (γ β) b)))).trans (SSet.mapπ₀_mk _ _).symm)
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    have h₁ := (isCompleteSegalSpace_zeroSlice (hA.2 (1 : ℕ))).1
    choose c hc using fun β => hoCat.exists_homMk_eq h₁
      (x := objMap (γ β) x) (y := objMap (γ β) y) (φ β)
    obtain ⟨u, hu⟩ := (hbij x y).2 fun β => SSet.π₀.mk (c β)
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
    have key : ∀ β, (hoCat.map (γ β)).map (hoCat.homMk a) = φ β := fun β => by
      have e := congrFun hu β
      rw [← hc β, hoCat.map_map_homMk]
      exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq
        ((SSet.mapπ₀_mk _ _).symm.trans e))
    exact ⟨hoCat.homMk a, funext key⟩
  · obtain ⟨c, hc⟩ := (bijective_π₀_of_pi_lift (fun β => (γ β).app (op (zeroIndex (n + 1))))
      (hA.1.2 m _)).2 fun β => SSet.π₀.mk (v β).as
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    refine ⟨hoCat.mk x, ⟨Pi.isoMk fun β => Classical.choice ?_⟩⟩
    have := kA (1 : ℕ) (op (zeroIndex (n + 1)))
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ ((SSet.mapπ₀_mk _ _).symm.trans (congrFun hc β))
    exact hoCat.nonempty_iso_of_edge e

end HigherCat
