/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.ModuleUnit.ModuleHomotopies
import Canon.Lemmas.InfinityCat.PartlyMarked.SieveSections
import Canon.Lemmas.SatakeTheory.PowerFamily.Basic

/-!
# Maps along which the coCartesian edges of an algebra lift

Let `q` be a coCartesian fibration and `W` a simplicial set over its source.  An inner fibration
over `W` may have coCartesian lifts of the edges of `W` that are coCartesian for `q`.  This holds
for a module over the pullback of its algebra, it is stable under base change and composition, and
passes to families of sections over a sieve.  If `W` is a pullback of `q`, then the composite is a
coCartesian fibration.

## Main definitions and results

* `InfinityCat.LiftsCoCartesianEdges`
* `InfinityCat.LiftsCoCartesianEdges.isCoCartesianFibration`,
  `InfinityCat.LiftsCoCartesianEdges.isCoCartesianEdge_fst`
* `InfinityCat.IsCommutativeModule.liftsCoCartesianEdges`
* `InfinityCat.IsSieve.liftsCoCartesianEdges`
-/

universe u

open CategoryTheory SSet Simplicial Limits Opposite

namespace InfinityCat

variable {V B W C : SSet.{u}}

/-- The map `u` is an inner fibration, and an edge of its target that is coCartesian for `q` lifts
to a coCartesian edge, from every object over its source. -/
structure LiftsCoCartesianEdges (q : V ⟶ B) (w : W ⟶ V) (u : C ⟶ W) : Prop where
  innerFibration : InnerFibration u
  exists_lift : ∀ (x : C _⦋0⦌) (α : W _⦋1⦌), W.δ 1 α = u.app _ x →
    IsCoCartesianEdge q (w.app _ α) →
      ∃ e : C _⦋1⦌, C.δ 1 e = x ∧ u.app _ e = α ∧ IsCoCartesianEdge u e

namespace LiftsCoCartesianEdges

variable {q : V ⟶ B} {w : W ⟶ V} {u : C ⟶ W}

/-- Base change. -/
theorem of_isPullback {W' C' : SSet.{u}} {b : W' ⟶ W} {b' : C' ⟶ C} {u' : C' ⟶ W'}
    (sq : IsPullback b' u' u b) (h : LiftsCoCartesianEdges q w u) :
    LiftsCoCartesianEdges q (b ≫ w) u' := by
  refine ⟨⟨MorphismProperty.of_isPullback sq h.innerFibration.mem⟩, fun x α hx hα => ?_⟩
  have hw : ∀ {k} (a : C'.obj k), u.app k (b'.app k a) = b.app k (u'.app k a) := fun {k} a =>
    congrArg (fun φ : C' ⟶ W => φ.app k a) sq.w
  obtain ⟨e, he, hu, hc⟩ := h.exists_lift (b'.app _ x) (b.app _ α)
    (by rw [← δ_naturality_apply, hx, hw]) hα
  obtain ⟨e', he', hu'⟩ := exists_app_of_isPullback sq e α hu
  refine ⟨e', app_ext_of_isPullback sq ?_ ?_, hu', .of_isPullback sq (he'.symm ▸ hc)⟩
  · rw [δ_naturality_apply, he', he]
  · rw [δ_naturality_apply, hu', hx]

/-- Composition. -/
theorem comp {W₂ : SSet.{u}} {w₂ : W₂ ⟶ V} {u₂ : W ⟶ W₂} (h : LiftsCoCartesianEdges q (u₂ ≫ w₂) u)
    (h₂ : LiftsCoCartesianEdges q w₂ u₂) : LiftsCoCartesianEdges q w₂ (u ≫ u₂) := by
  refine ⟨⟨MorphismProperty.comp_mem _ _ _ h.innerFibration.mem h₂.innerFibration.mem⟩,
    fun x α hx hα => ?_⟩
  obtain ⟨e₂, h₁, rfl, hc₂⟩ := h₂.exists_lift (u.app _ x) α hx hα
  obtain ⟨e, he, rfl, hc⟩ := h.exists_lift x e₂ h₁ hα
  exact ⟨e, he, rfl, hc.comp_of_app hc₂⟩

section Pullback

variable {S : SSet.{u}} {g : S ⟶ B} {u : C ⟶ pullback q g}
  (h : LiftsCoCartesianEdges q (pullback.fst q g) u)

/-- An edge that is coCartesian for `u` and has a coCartesian image is coCartesian over the base. -/
theorem isCoCartesianEdge_comp {e : C _⦋1⦌} (he : IsCoCartesianEdge u e)
    (hq : IsCoCartesianEdge q ((u ≫ pullback.fst q g).app _ e)) :
    IsCoCartesianEdge (u ≫ pullback.snd q g) e :=
  he.comp_of_app (.of_isPullback (.of_hasPullback q g) hq)

include h

/-- Edges of the base lift to such edges. -/
theorem exists_lift_base (hq : IsCoCartesianFibration q) (x : C _⦋0⦌) (α : S _⦋1⦌)
    (hα : S.δ 1 α = (u ≫ pullback.snd q g).app _ x) : ∃ e : C _⦋1⦌, C.δ 1 e = x ∧
      (u ≫ pullback.snd q g).app _ e = α ∧ IsCoCartesianEdge u e ∧
        IsCoCartesianEdge q ((u ≫ pullback.fst q g).app _ e) := by
  have sq := IsPullback.of_hasPullback q g
  obtain ⟨b, hb, hbq, hbc⟩ := hq.2 ((pullback.fst q g).app _ (u.app _ x)) (g.app _ α) (by
    rw [← δ_naturality_apply, hα]
    exact (congrArg (fun φ : pullback q g ⟶ B => φ.app _ (u.app _ x)) sq.w).symm)
  obtain ⟨a, ha, rfl⟩ := exists_app_of_isPullback sq b α hbq
  subst ha
  obtain ⟨e, he, rfl, hc⟩ := h.exists_lift x a (app_ext_of_isPullback sq
    ((δ_naturality_apply _ 1 a).trans hb) ((δ_naturality_apply _ 1 a).trans hα)) hbc
  exact ⟨e, he, rfl, hc, hbc⟩

/-- The composite with the map to the base is a coCartesian fibration. -/
theorem isCoCartesianFibration (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (u ≫ pullback.snd q g) := by
  refine ⟨⟨MorphismProperty.comp_mem _ _ _ h.innerFibration.mem
    (IsCoCartesianFibration.of_isPullback (.of_hasPullback q g) hq).1.mem⟩, fun x α hα => ?_⟩
  obtain ⟨e, he, heα, hc, hq'⟩ := h.exists_lift_base hq x α hα
  exact ⟨e, he, heα, isCoCartesianEdge_comp hc hq'⟩

/-- CoCartesian edges over the base have a coCartesian image. -/
theorem isCoCartesianEdge_fst (hq : IsCoCartesianFibration q) {e : C _⦋1⦌}
    (he : IsCoCartesianEdge (u ≫ pullback.snd q g) e) :
    IsCoCartesianEdge q ((u ≫ pullback.fst q g).app _ e) := by
  obtain ⟨e', h₁, h₂, hc, hq'⟩ := h.exists_lift_base hq (C.δ 1 e)
    ((u ≫ pullback.snd q g).app _ e) (δ_naturality_apply _ 1 e).symm
  exact SatakeTheory.isCoCartesianEdge_app_of_same_source (b := g)
    (by rw [Category.assoc, Category.assoc, pullback.condition]) (h.isCoCartesianFibration hq) hq he
    (isCoCartesianEdge_comp hc hq') h₁.symm h₂ hq'

end Pullback

end LiftsCoCartesianEdges

/-- The map of a module to the pullback of its algebra. -/
theorem IsCommutativeModule.liftsCoCartesianEdges {M : SSet.{u}} {q : V ⟶ NFin.{u}}
    {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V} (h : IsCommutativeModule q s r) :
    LiftsCoCartesianEdges q (pullback.fst q NMarked.collapse) h.toAlgebraOver :=
  ⟨h.isIsofibration.2.2.1, fun x α hx hα =>
    have ⟨e, he, hu, hc, _⟩ := h.exists_edge_lift x α hx hα
    ⟨e, he, hu, hc⟩⟩

/-- The family of sections over a sieve. -/
theorem IsSieve.liftsCoCartesianEdges {T : SSet.{u}} {q : V ⟶ B} {w : W ⟶ V} {t : T ⟶ W}
    (ht : IsSieve t) {p : C ⟶ T} (h : LiftsCoCartesianEdges q (t ≫ w) p) :
    LiftsCoCartesianEdges q w (SatakeTheory.SectionFamily.proj t p) :=
  ⟨ht.innerFibration_proj h.innerFibration, fun x α hx hα => ht.exists_lift x α hx
    fun x' y _ hy hyx => h.exists_lift x' y hyx (by rwa [NatTrans.comp_app_apply, hy])⟩

end InfinityCat
