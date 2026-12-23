import Canon.Jacobi.ParallelStrands
import Canon.Jacobi.StackDiagram
import Canon.Lemmas.Jacobi.StrandResolution.Pull
import Canon.Lemmas.Jacobi.Strands.Plane.UnionSystem

/-!
# Cabling and stacking of Jacobi diagrams on strands

The cabling of Jacobi diagrams along a map of strands is the cabling of chord diagrams, carried over
by the isomorphism between the two algebras, and on a single strand it is the map that replaces the
strand by parallels.  The union of two graphs with numbered vertices is the graph of the stacked
diagrams, with the vertices of the first diagram numbered first.

## Main results

* `Published3.Links.strandPullLinear_downAlgEquiv`, `Published3.Links.strandPull_eq_pull`: cabling
  of chord diagrams.
* `Published3.Links.strandPull_eq_parallelStrands`: parallels of a single strand.
* `Published3.Links.graph_stack_map`: stacking.
-/

open Jacobi Jacobi.Strands Jacobi.StrandResolution Jacobi.TangleDiagram StrandChord

noncomputable section

namespace Published3.Links

/-! ### Cabling -/

section Cabling

variable {k : Type*} [CommRing k] {S X : Type} [Fintype S] [DecidableEq S] [Fintype X]
  [DecidableEq X]

/-- **Cabling.**  The isomorphism of algebras from chord diagrams to Jacobi diagrams on strands
carries the cabling of chord diagrams along a map of strands to the cabling of Jacobi diagrams. -/
theorem strandPullLinear_downAlgEquiv (f : X → Option S) (a : ChordAlgebra k S) :
    strandPullLinear k f (downAlgEquiv k S a) =
      downAlgEquiv k X (ChordAlgebra.pull k f a) :=
  (downEquiv_pull f a).symm

/-- The cabling of Jacobi diagrams along a map of strands is the map of algebras that the cabling of
chord diagrams induces. -/
theorem strandPull_eq_pull (f : X → Option S) :
    strandPull k f = (downAlgEquiv k X).toAlgHom.comp
      ((ChordAlgebra.pull k f).comp (downAlgEquiv k S).symm.toAlgHom) := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := (downAlgEquiv k S).surjective x
  refine (strandPullLinear_downAlgEquiv f a).trans ?_
  exact congrArg (fun b => downAlgEquiv k X (ChordAlgebra.pull k f b))
    ((downAlgEquiv k S).symm_apply_apply a).symm

/-- **Parallels.**  When all new strands lie over a single one, cabling replaces that strand by
parallels. -/
theorem strandPull_eq_parallelStrands (n : ℕ) (x : TangleSpace k fun _ : Unit => SiteKind.interval) :
    strandPull k (fun _ : Fin n => some ()) x = parallelStrands k n x := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hof D =>
    have hD : ∀ g : D.L → Fin n, IsLift (fun _ : Fin n => some ()) D g := fun _ _ _ _ => rfl
    refine (strandPull_of D).trans (Eq.trans ?_ (TangleSpace.lift_of _ _ _ _ _ _ D).symm)
    refine Finset.sum_congr (Finset.ext fun _ => ?_) fun g _ => ?_
    · exact iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)
    · rw [liftTerm_of (hD g)]
      refine congrArg _ (mk_legs_congr _ (funext fun j => ?_) ..)
      exact List.filter_congr fun l _ => by simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul c x hx => rw [map_smul, map_smul, hx]

end Cabling

/-! ### Stacking -/

/-- **Stacking.**  Let the vertices and the legs of two diagrams on strands be numbered.  When the
vertices and the legs of the stacked diagram are numbered with those of the first diagram first, its
graph is the union of the two numbered graphs. -/
theorem graph_stack_map {S : Type} (D E : TangleDiagram S) {t₁ s₁ t₂ s₂ : ℕ} (v₁ : D.V ≃ Fin t₁)
    (l₁ : D.L ≃ Fin s₁) (v₂ : E.V ≃ Fin t₂) (l₂ : E.L ≃ Fin s₂) :
    (D.stack E).graph.map (halfEdgeEquiv ((v₁.sumCongr v₂).trans finSumFinEquiv)
        ((l₁.sumCongr l₂).trans finSumFinEquiv)) =
      unionDiagram (D.graph.map (halfEdgeEquiv v₁ l₁)) (E.graph.map (halfEdgeEquiv v₂ l₂)) := by
  have hl : ∀ y, unionHalfEdge (Sum.inl (halfEdgeEquiv v₁ l₁ y)) =
      halfEdgeEquiv ((v₁.sumCongr v₂).trans finSumFinEquiv) ((l₁.sumCongr l₂).trans finSumFinEquiv)
        (Diagram.sumEquiv D.V E.V D.L E.L (Sum.inl y)) := by
    rintro (⟨a, i⟩ | a) <;> rfl
  have hr : ∀ y, unionHalfEdge (Sum.inr (halfEdgeEquiv v₂ l₂ y)) =
      halfEdgeEquiv ((v₁.sumCongr v₂).trans finSumFinEquiv) ((l₁.sumCongr l₂).trans finSumFinEquiv)
        (Diagram.sumEquiv D.V E.V D.L E.L (Sum.inr y)) := by
    rintro (⟨a, i⟩ | a) <;> rfl
  refine Diagram.ext fun x => ?_
  obtain ⟨x | x, rfl⟩ := unionHalfEdge.surjective x
  · obtain ⟨y, rfl⟩ := (halfEdgeEquiv v₁ l₁).surjective x
    rw [unionDiagram_pair_inl, Diagram.map_pair_apply, hl, hl]
    exact (Diagram.map_pair_apply _ (D.graph.sum E.graph) _).trans
      (congrArg _ (Diagram.sum_pair_inl D.graph E.graph y))
  · obtain ⟨y, rfl⟩ := (halfEdgeEquiv v₂ l₂).surjective x
    rw [unionDiagram_pair_inr, Diagram.map_pair_apply, hr, hr]
    exact (Diagram.map_pair_apply _ (D.graph.sum E.graph) _).trans
      (congrArg _ (Diagram.sum_pair_inr D.graph E.graph y))

end Published3.Links
