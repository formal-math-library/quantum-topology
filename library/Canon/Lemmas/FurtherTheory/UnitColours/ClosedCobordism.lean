/-
Closed cobordisms with graphs whose colours are isomorphic to the unit object, component by
component.
-/
import Canon.Lemmas.Bordism.OutgoingRegion.Closed
import Canon.Lemmas.DGGPR.CompositeCoupons
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.FurtherTheory.UnitColours.ConnectedValue
import Canon.Lemmas.Manifold.SphereConnected

/-!
# Closed cobordisms with graphs of unit colours

Composites and parts of cobordisms with graphs whose colours are isomorphic to the unit object by
morphisms that the coupons respect are of this kind.  A symmetric monoidal functor on decorated
cobordisms which has the value one on the connected closed ones has it on all closed ones.

## Main results

* `FurtherTheory.UnitColours.map_eq_id_of_connected`
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DecoratedCobordism
open scoped Manifold ContDiff

noncomputable section

universe w w' v u

namespace FurtherTheory.UnitColours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {t : ∀ V : C, V ⟶ 𝟙_ C} {s : ∀ V : C, 𝟙_ C ⟶ V} {R S T : DecoratedSurface C}

/-- A graph without ribbons and coupons has no colours. -/
theorem isUnitalGraph_of_figure_eq {W : BordismB S.surface T.surface}
    {G : CobordismGraph (S := S) (S' := T) W} (h : G.figure = (∅, ∅)) : IsUnitalGraph t s G := by
  refine ⟨fun z hz => ((congrArg Prod.fst h).subset hz).elim, fun c => ?_⟩
  obtain ⟨_, hc⟩ := G.exists_mem_figure_snd c
  exact ((congrArg Prod.snd h).subset hc).elim

/-- Composites along surfaces without marked points. -/
theorem IsUnitalGraph.of_isGluing {M : DecoratedCobordism R S} {N : DecoratedCobordism S T}
    {X : DecoratedCobordism R T} (hM : IsUnitalGraph t s M.graph) (hN : IsUnitalGraph t s N.graph)
    (h : M.IsGluing N X) (hS : S.marks = ∅) : IsUnitalGraph t s X.graph := by
  refine ⟨fun z hz => ?_, fun c => ?_⟩
  · obtain ⟨w, hw, e⟩ | ⟨w, hw, e⟩ := h.exists_mem_figure hS hz
    exacts [e ▸ hM.1 w hw, e ▸ hN.1 w hw]
  · obtain ⟨a, ha⟩ | ⟨a, ha⟩ := h.exists_couponRow_eq c
    exacts [ha ▸ hM.2 a, ha ▸ hN.2 a]

/-- Parts of closed cobordisms. -/
theorem IsUnitalGraph.of_isPart
    {X P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hX : IsUnitalGraph t s X.graph) {j : P.toBordismB.carrier → X.toBordismB.carrier}
    (h : X.IsPart P j) : IsUnitalGraph t s P.graph := by
  refine ⟨fun z hz => ?_, fun c => ?_⟩
  · exact hX.1 _ ((congrArg Prod.fst h.figure).superset ⟨z, hz, rfl⟩).1
  · obtain ⟨a, ha⟩ := h.exists_couponRow_eq c
    exact ha ▸ hX.2 a

variable {V : Type w} [Category.{w'} V] [MonoidalCategory V] [BraidedCategory V]
  {obj : DecoratedSurface C → V}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ V ≅ obj DecoratedSurface.empty}

/-- **Component by component**: if the connected closed cobordisms with these graphs act as
identities, so do all of them. -/
theorem map_eq_id_of_connected (h : IsGraphFunctor obj map μ u)
    (h1 : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, IsUnitalGraph t s X.graph → ConnectedSpace X.toBordismB.carrier →
        map X = 𝟙 _)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : IsUnitalGraph t s X.graph) : map X = 𝟙 _ := by
  induction X using induction_on_components with
  | connected X hc => exact h1 X hX hc
  | glue P Q X hg hP hQ =>
    obtain ⟨j₁, j₂, h₁, h₂, -⟩ := hg.exists_isPart
    rw [h.map_comp _ _ _ hg, hP (hX.of_isPart h₁), hQ (hX.of_isPart h₂), Category.comp_id]
  | empty X hE =>
    let S : ClosedOrientedManifold 3 :=
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 }
    have : ConnectedSpace S.carrier := Manifold.connectedSpace_sphere 3
    let d := Manifold.OverHalfSpace.diffeomorph 3 S.carrier ∞
    let Q : ℤ → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty := fun n => plain rfl rfl S.toBordism n
    have hQ : ∀ n, (Q n).graph.figure = (∅, ∅) := fun n =>
      CobordismGraph.figure_withoutRibbons rfl rfl _
    have h2 : ∀ n, map (Q n) = 𝟙 _ := fun n => h1 _ (isUnitalGraph_of_figure_eq (hQ n))
      (d.surjective.connectedSpace d.continuous)
    have hp : ∀ K, (Q X.weight).graph.figure.part K = (∅, ∅) := fun K =>
      (BordismFigure.part_eq_self (fun z hz => ((congrArg Prod.fst (hQ _)).subset hz).elim)
        fun w hw => ((congrArg Prod.snd (hQ _)).subset hw).elim).trans (hQ _)
    have hg : X.IsGluing (Q 0) (Q X.weight) := by
      refine isGluing_of_isPart (j₁ := isEmptyElim) (j₂ := id)
        ⟨isEmptyElim, fun x => isEmptyElim x, isEmptyElim, (hp _).trans (Prod.ext ?_ ?_)⟩
        ⟨(Diffeomorph.refl _ _ _).isLocalDiffeomorph, Function.injective_id,
          (Q 0).toBordismB.orientation.preservesAt_id, (hp _).trans ?_⟩
        ((Set.range_id (α := S.toBordism.carrier)).trans ?_) (add_zero _).symm
      · refine (Set.eq_empty_of_forall_notMem ?_).symm
        rintro _ ⟨z, -, rfl⟩
        exact isEmptyElim z.1
      · refine (Set.eq_empty_of_forall_notMem ?_).symm
        rintro _ ⟨w, -, rfl⟩
        exact isEmptyElim (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)
      · exact (hQ 0).symm.trans (BordismFigure.map_id_eq _).symm
      · exact (Set.compl_empty.symm.trans (congrArg compl (Set.range_eq_empty _).symm))
    have e := h.map_comp _ _ _ hg
    rwa [h2, h2, Category.comp_id, eq_comm] at e

end FurtherTheory.UnitColours
