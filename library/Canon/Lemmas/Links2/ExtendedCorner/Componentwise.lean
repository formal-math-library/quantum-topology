/-
Componentwise extended surfaces.
-/
import Canon.Lemmas.Links2.ExtendedCorner.Parts
import Canon.Published2.ExtendedCorner.Surface

/-!
# Componentwise extended surfaces

An extended surface is componentwise exactly when its Lagrangian subspace contains the parts of its
classes over unions of connected components.

## Main statements

* `Published2.ExtendedSurfaceBordism.isComponentwise_iff`: this description.
* `Published2.ExtendedSurfaceBordism.isComponentwise_of_preconnectedSpace`: extended surfaces with
  at most one component are componentwise.
-/

open AlgebraicTopology BordismB Set Published2.ClopenHomology

namespace Published2.ExtendedSurfaceBordism

variable {M N : ClosedOrientedManifold 1} {S : ExtendedSurfaceBordism M N}

/-- The Lagrangian subspace of a componentwise extended surface contains the parts of its classes
over unions of components. -/
theorem IsComponentwise.cohomologyPart_mem (hS : S.IsComponentwise) {A : Set S.surface.carrier}
    (hA : IsClopen A) {x : singularCohomologyB ℝ S.surface.carrier ℝ 1} (hx : x ∈ S.lagrangian) :
    cohomologyPart ℝ ℝ hA 1 x ∈ S.lagrangian := by
  have hx' := hS ▸ hx
  clear hx
  induction hx' using Submodule.iSup_induction' with
  | mem c y hy =>
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    have hp : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk p} : Set S.surface.carrier) =
        connectedComponent p := connectedComponents_preimage_singleton
    by_cases hpA : p ∈ A
    · rw [cohomologyPart_eq_self hA (hp.trans_subset (hA.connectedComponent_subset hpA)) hy.2]
      exact hy.1
    · rw [cohomologyPart_eq_zero hA (disjoint_right.2 fun q hq =>
        hA.compl.connectedComponent_subset hpA (hp.subset hq)) hy.2]
      exact zero_mem _
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x x' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'

/-- **Componentwise extended surfaces** are those whose Lagrangian subspace contains the parts of
its classes over unions of components. -/
theorem isComponentwise_iff : S.IsComponentwise ↔ ∀ (A : Set S.surface.carrier) (hA : IsClopen A),
    ∀ x ∈ S.lagrangian, cohomologyPart ℝ ℝ hA 1 x ∈ S.lagrangian := by
  classical
  refine ⟨fun h A hA x hx => h.cohomologyPart_mem hA hx, fun h => ?_⟩
  have : LocallyConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have := Fintype.ofFinite (ConnectedComponents S.surface.carrier)
  have hcl (F : Set (ConnectedComponents S.surface.carrier)) :
      IsClopen (ConnectedComponents.mk ⁻¹' F) :=
    (isClopen_discrete F).preimage ConnectedComponents.continuous_coe
  have key (F : Finset (ConnectedComponents S.surface.carrier)) :
      S.lagrangian ⊓ Bordism.supportedClasses S.surface 1 (ConnectedComponents.mk ⁻¹' F) ≤
        ⨆ c, S.lagrangian ⊓
          Bordism.supportedClasses S.surface 1 (ConnectedComponents.mk ⁻¹' {c}) := by
    induction F using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, preimage_empty, disjoint_self.1
        (disjoint_supportedClasses (S := S.surface) isClopen_empty disjoint_bot_left), inf_bot_eq]
      exact bot_le
    | insert c F hc ih =>
      intro x hx
      rw [Finset.coe_insert, insert_eq, preimage_union] at hx
      rw [← cohomologyPart_add_of_disjoint (hcl {c}) (hcl F)
        (Disjoint.preimage _ (disjoint_singleton_left.2 hc)) hx.2]
      exact add_mem (Submodule.mem_iSup_of_mem c
        ⟨h _ _ x hx.1, cohomologyPart_mem_supportedClasses _ hx.2.1⟩)
        (ih ⟨h _ _ x hx.1, cohomologyPart_mem_supportedClasses _ hx.2.1⟩)
  refine le_antisymm (fun x hx => key Finset.univ ⟨hx, ?_⟩) (iSup_le fun c => inf_le_left)
  rw [Finset.coe_univ, preimage_univ, supportedClasses_univ]
  exact S.isLagrangian.1 hx

/-- An extended surface with at most one component is componentwise. -/
theorem isComponentwise_of_preconnectedSpace [PreconnectedSpace S.surface.carrier] :
    S.IsComponentwise :=
  isComponentwise_iff.2 fun _ hA x hx => (cohomologyPart_eq_zero_or_eq hA x).elim
    (fun h => h ▸ zero_mem _) fun h => h.symm ▸ hx

end Published2.ExtendedSurfaceBordism
