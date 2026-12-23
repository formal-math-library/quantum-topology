/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.HochschildTrace.Doubling
import Canon.Lemmas.InfinityCat.RegularBimodule.Halves

/-!
# An algebra as a right and a left module over its enveloping algebra

An associative algebra `T` in a symmetric monoidal infinity-category is a right and a left module
over the algebra `T ⊗ T^op`.  Together they are an algebra over `AssocRL`.  It is made from the
products of `T` by putting together the two points of the double of each member with the colour of
the algebra.

## Main definitions and results

* `InfinityCat.IsSelfPair q T E`: the algebra `E` over `AssocRL` consists of `T ⊗ T^op` with `T` as
  a right and as a left module.
* `InfinityCat.IsSelfPair.isOperadMap`: it is an algebra.
* `InfinityCat.exists_isSelfPair`: it exists.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory FurtherTheory
open ComparisonTheorems.IntervalAlgebra

namespace InfinityCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {T : assNerve.{u} ⟶ V} {E : assocRL.{u}.1 ⟶ V}

/-- A transport, restricted along a functor. -/
theorem MirroredPair.IsTransport.restrict {J J' : Type u} [Category.{0} J] [Category.{0} J']
    {F G : J ⥤ FinPtd.{u}} {α : F ⟶ G} {a b : nerve J ⟶ V} (h : IsTransport q α a b)
    (K : J' ⥤ J) :
    IsTransport q (Functor.whiskerLeft K α) (nerveMap K ≫ a) (nerveMap K ≫ b) := by
  obtain ⟨d, hdq, rfl, rfl, hd⟩ := h
  refine ⟨nerveMap K ▷ Δ[1] ≫ d, ?_, ι₀_comp_assoc _ _, ι₁_comp_assoc _ _, fun x => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (nerveMap K ▷ Δ[1] ≫ ·) hdq).trans
      (nerveMap_whiskerRight_nerveHomotopy K α))
  · rw [HoCat.component_whiskerRight]
    exact hd _

/-- The algebra `E` over `AssocRL` consists of the algebra `T ⊗ T^op` with `T` as its right and as
its left module: it comes from the products of `T` on the doubles of the families of colours, by
putting the two points of each member together. -/
def IsSelfPair (q : V ⟶ NFin.{u}) (T : assNerve.{u} ⟶ V) (E : assocRL.{u}.1 ⟶ V) : Prop :=
  MirroredPair.IsTransport q TraceDouble.folding (MirroredPair.toAss TraceDouble.functor ≫ T) E

/-- It is an algebra. -/
theorem IsSelfPair.isOperadMap (hq : IsCoCartesianFibration q)
    (hT : IsOperadMap AssociativeCut.forgetMap q T) (h : IsSelfPair q T E) :
    IsOperadMap assocRL.2 q E := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨k, hkq, h₀, rfl, hk⟩ := h
  have hE : (ι₁ ≫ k) ≫ q = assocRL.2 := by
    rw [Category.assoc, hkq]
    exact ι₁_nerveHomotopy TraceDouble.folding
  refine ⟨hE, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine ⟨?_, isCoCartesianEdge_app_end hq.1 k _ ?_ hk⟩
  · exact (congrArg (fun F : assocRL.{u}.1 ⟶ NFin.{u} => NFin.IsInertEdge
      (F.app _ (ComposableArrows.mk₁ f))) hE).mpr he.1
  · have hf := (isInertEdgeOver_assocRL_iff f).1 he
    rw [h₀]
    exact (hT.2 _ (isInertEdgeOver_forgetMap (MirroredPair.isInert_forgetOrders _
      (TraceDouble.exists_fibre_eq hf)))).2

/-- **Every algebra `T` is a right and a left module over `T ⊗ T^op`.** -/
theorem exists_isSelfPair (hq : IsCoCartesianFibration q)
    (hT : IsOperadMap AssociativeCut.forgetMap q T) : ∃ E, IsSelfPair q T E := by
  obtain ⟨k, hkq, hk₀, hk⟩ := hq.exists_coCartesian_homotopy
    (MirroredPair.toAss TraceDouble.functor.{u} ≫ T) (nerveHomotopy TraceDouble.folding)
    ((ι₀_nerveHomotopy _).trans ((Category.assoc _ _ _).trans
      (congrArg (MirroredPair.toAss TraceDouble.functor ≫ ·) hT.1)).symm)
  exact ⟨_, k, hkq, hk₀, rfl, hk⟩

end InfinityCat
