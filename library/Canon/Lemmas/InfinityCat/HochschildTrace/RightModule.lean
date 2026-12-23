/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.HochschildTrace.LeftModule

/-!
# The right module of an algebra over its enveloping algebra

The families of a right and a left module over one algebra, read backwards, are those of a right and
a left module over the opposite algebra.  For the modules `T` over `T ⊗ T^op` these are the modules
that belong to the opposite algebra of `T`.  So the right module, read backwards, is the opposite
algebra of `T` as a bimodule over itself.

## Main definitions and results

* `InfinityCat.TraceDouble.mirror`: the families read backwards.
* `InfinityCat.IsSelfPair.mirror`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherTheory ComparisonTheorems.IntervalAlgebra AssocRL AssocRL.Operators

noncomputable section

namespace InfinityCat

namespace TraceDouble

/-- Products read backwards are products, with the sides of the modules exchanged. -/
theorem isHom_mirror {X Y : Operators.{u}} (f : X ⟶ Y) :
    IsHom (of.{u} fun i => - X.colour i) (of.{u} fun i => - Y.colour i)
      (f.map, fun j => (f.fibre j).reverse) := fun j =>
  ⟨List.nodup_reverse.2 (Hom.nodup_fibre f j), fun i => List.mem_reverse.trans (Hom.mem_fibre f),
    fun i hi => by
      obtain ⟨h, hL, hR⟩ := Hom.isMultimorphism f j i (List.mem_reverse.1 hi)
      exact ⟨h.imp (fun h => (congrArg Neg.neg h).trans neg_zero) (congrArg Neg.neg),
        fun h => List.head?_reverse.trans (hR (neg_injective h)),
        fun h => List.getLast?_reverse.trans (hL (neg_eq_iff_eq_neg.1 h))⟩⟩

/-- Reading the families backwards exchanges the sides of the modules. -/
def mirror : Operators.{u} ⥤ Operators.{u} where
  obj X := of fun i => - X.colour i
  map f := ⟨_, isHom_mirror f⟩
  map_comp f g := hom_ext_fibre (funext fun j => List.reverse_flatMap)

variable {X Y : Operators.{u}}

theorem neg_eq_M_iff : ∀ {c : Colour}, - c = .M ↔ c = .M := by
  decide

/-- The points of the double are those of the family read backwards. -/
def mirrorPoint (X : Operators.{u}) : Point (mirror.obj X) ≃ Point X where
  toFun p := ⟨p.member, p.back, fun h => neg_eq_M_iff.1 (p.colour_eq h)⟩
  invFun p := ⟨p.member, p.back, fun h => neg_eq_M_iff.2 (p.colour_eq h)⟩

theorem map_forwards (L : List (Fin X.card)) :
    (forwards (X := mirror.obj X) L.reverse).map (mirrorPoint X) = (forwards L).reverse :=
  List.map_map.trans List.map_reverse

theorem map_backward? (i : Fin X.card) :
    (backward? (X := mirror.obj X) i).map (mirrorPoint X) = backward? i := by
  refine Option.ext fun p => ?_
  obtain ⟨p, rfl⟩ := (mirrorPoint X).surjective p
  refine Option.map_eq_some_iff.trans (Iff.trans ?_ (backward?_eq_some_iff (X := X)).symm)
  exact ⟨fun ⟨p', h, h'⟩ => (mirrorPoint X).injective h' ▸
    (backward?_eq_some_iff (X := mirror.obj X)).1 h,
    fun h => ⟨p, (backward?_eq_some_iff (X := mirror.obj X)).2 h, rfl⟩⟩

theorem map_backwards (L : List (Fin X.card)) :
    (backwards (X := mirror.obj X) L.reverse).map (mirrorPoint X) = (backwards L).reverse := by
  refine (congrArg (fun L' => List.map (mirrorPoint X) (List.filterMap backward? L'))
    L.reverse_reverse).trans (List.map_filterMap.trans ?_)
  refine (List.filterMap_congr fun i _ => map_backward? (X := X) i).trans ?_
  exact ((congrArg List.reverse List.filterMap_reverse).trans (List.reverse_reverse _)).symm

/-- The products of a family read backwards. -/
theorem factors_mirror (f : X ⟶ Y) (r : Point (mirror.obj Y)) :
    (factors f (mirrorPoint Y r)).reverse = (factors (mirror.map f) r).map (mirrorPoint X) := by
  have h₁ := map_forwards (Hom.fibre f r.member)
  have h₂ := map_backwards (Hom.fibre f r.member)
  suffices h : ∀ (b : Bool) (c : Colour) (F B : List (Point X))
      (F' B' : List (Point (mirror.obj X))), F'.map (mirrorPoint X) = F.reverse →
        B'.map (mirrorPoint X) = B.reverse →
      (if c = .M then if b then B else F else if c = .L then B ++ F else F ++ B).reverse =
        (if - c = .M then if b then B' else F' else if - c = .L then B' ++ F' else F' ++ B').map
          (mirrorPoint X) from
    h r.back (Y.colour r.member) _ _ _ _ h₁ h₂
  intro b c F B F' B' hF hB
  cases c
  · cases b
    · exact hF.symm
    · exact hB.symm
  · exact List.reverse_append.trans ((List.map_append).trans (congrArg₂ _ hF hB)).symm
  · exact List.reverse_append.trans ((List.map_append).trans (congrArg₂ _ hB hF)).symm

/-- The numbers of the points of a family read backwards. -/
def mirrorEquiv (X : Operators.{u}) : Point (mirror.obj X) ≃ Fin (Fintype.card (Point X)) :=
  (mirrorPoint X).trans (number X)

theorem fibre_mirrorEquiv {X Y : Operators.{u}} (f : X ⟶ Y) (r : Point (mirror.obj Y)) :
    Ass.Hom.fibre ((functor ⋙ Ass.reverse).map f) (mirrorEquiv Y r) =
      (factors (mirror.map f) r).map (mirrorEquiv X) := by
  refine (congrArg List.reverse (fibre_map f (mirrorPoint Y r))).trans ?_
  rw [← List.map_reverse, factors_mirror, List.map_map]
  rfl

/-- The double of a family read backwards is the double read backwards. -/
def mirrorDouble : functor.{u} ⋙ Ass.reverse ⟶ mirror ⋙ functor :=
  toDouble mirrorEquiv fibre_mirrorEquiv

/-- Putting the two points of a member together does not depend on the direction of reading. -/
theorem mirrorDouble_folding :
    Functor.whiskerRight mirrorDouble AssociativeCut.forgetOrders.{u} ≫
      Functor.whiskerLeft mirror folding = folding := by
  refine NatTrans.ext (funext fun X => funext fun i => ?_)
  obtain ⟨p, rfl⟩ := (mirrorEquiv X).surjective i
  refine (toDouble_folding fibre_mirrorEquiv X p).trans ?_
  exact (congrArg (fun p : Point X => some p.member)
    (Equiv.symm_apply_apply (number X) (mirrorPoint X p))).symm

end TraceDouble

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {T : assNerve.{u} ⟶ V} {E : assocRL.{u}.1 ⟶ V}

/-- **Read backwards, the pair of modules is that of the opposite algebra.** -/
theorem IsSelfPair.mirror [hq : IsSymmetricMonoidal q]
    (hT : IsOperadMap AssociativeCut.forgetMap q T) (h : IsSelfPair q T E) :
    IsSelfPair q (SSet.oppositeAlgebra T) (nerveMap TraceDouble.mirror ≫ E) := by
  have h' := (MirroredPair.isTransport_homotopy TraceDouble.mirrorDouble hT
    (TraceDouble.exists_fibre_toDouble TraceDouble.fibre_mirrorEquiv)).trans
      hq.isCoCartesianFibration.1 (h.restrict TraceDouble.mirror)
  exact Eq.mp (congrArg (fun α : TraceDouble.functor ⋙ AssociativeCut.forgetOrders.{u} ⟶ forget =>
    MirroredPair.IsTransport q α _ _) TraceDouble.mirrorDouble_folding) h'

end InfinityCat
