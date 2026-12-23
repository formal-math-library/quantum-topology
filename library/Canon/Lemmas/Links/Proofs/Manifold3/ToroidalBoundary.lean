import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold3.ToroidalBoundaryComponents
import Canon.Lemmas.Manifold3.ToroidalBoundaryTori
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Other.Proofs.Manifold.ThreeManifold.EssentialTorus

/-!
# Two notions of a 3-manifold with toroidal boundary

`Manifold3.HasToroidalBoundary` asks for a boundary that consists of finitely many tori, and
`Canon.HasToroidalBoundary` for a 3-manifold each of whose boundary components is a torus. For
3-manifolds with compact boundary, and so for compact 3-manifolds, these are the same. A 3-manifold
with infinitely many boundary tori shows that compactness is needed.

## Main results

* `Published.Links.Toroidal.hasToroidalBoundary_and_isCompact_iff`: the comparison in general.
* `Published.Links.Toroidal.hasToroidalBoundary_iff`: the notions agree for compact 3-manifolds.
* `Published.Links.Toroidal.hasToroidalBoundary_nat_prod_and_not`: they differ without compactness.
-/

open Set Topology TopManifold
open scoped unitInterval

namespace Published.Links.Toroidal

/-- A compact, locally connected Hausdorff space whose components are all homeomorphic to `F`
consists of finitely many copies of `F`. -/
theorem exists_homeomorph_fin_prod {S F : Type*} [TopologicalSpace S] [TopologicalSpace F]
    [CompactSpace S] [T2Space S] [LocallyConnectedSpace S] [CompactSpace F]
    (h : ∀ x : S, Nonempty (connectedComponent x ≃ₜ F)) : ∃ k : ℕ, Nonempty (S ≃ₜ Fin k × F) := by
  have : Finite (ConnectedComponents S) := finite_of_compact_of_discrete
  let c := (Finite.equivFin (ConnectedComponents S)).symm
  choose r hr using fun i => ConnectedComponents.surjective_coe (c i)
  have hd : Pairwise (Function.onFun Disjoint fun i => connectedComponent (r i)) := fun i j hij =>
    connectedComponent_disjoint fun he => hij (c.injective (by
      rw [← hr i, ← hr j, ConnectedComponents.coe_eq_coe.2 he]))
  have hU : ⋃ i, connectedComponent (r i) = univ := eq_univ_of_forall fun x => mem_iUnion.2
    ⟨c.symm x, ConnectedComponents.coe_eq_coe'.1 (by rw [hr, Equiv.apply_symm_apply])⟩
  obtain ⟨g⟩ := Manifold3.nonempty_homeomorph_fin_prod hd fun i => h (r i)
  exact ⟨_, ⟨((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hU.symm)).trans g⟩⟩

variable {M : Type*} [TopologicalSpace M]

/-- The boundary of a space is toroidal in the sense of `Canon.HasToroidalBoundary`, and compact,
exactly when the space is a 3-manifold with toroidal boundary in the sense of
`Manifold3.HasToroidalBoundary`. -/
theorem hasToroidalBoundary_and_isCompact_iff :
    Canon.HasToroidalBoundary M ∧ IsCompact (Canon.manifoldBoundary 3 M) ↔
      IsTopologicalManifold 3 M ∧ Manifold3.HasToroidalBoundary M := by
  constructor
  · rintro ⟨⟨h, htori⟩, hc⟩
    have hM := IsTopologicalManifold.ofOther h
    refine ⟨hM, ?_⟩
    rw [← hM.boundary_eq_other] at hc htori
    obtain ⟨-, _, ⟨_⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1
      (IsTopologicalManifold.isTopologicalManifold_boundary (n := 2) hM)
    have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) ↥(TopManifold.boundary 3 M)
    have := isCompact_iff_compactSpace.1 hc
    exact exists_homeomorph_fin_prod fun x =>
      ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans <|
        (Homeomorph.setCongr (connectedComponentIn_eq_image x.2).symm).trans (htori x x.2).some⟩
  · rintro ⟨hM, h⟩
    refine ⟨⟨hM.toOther, fun x hx => ?_⟩, ?_⟩
    · rw [← hM.boundary_eq_other] at hx ⊢
      exact h.nonempty_homeomorph_torus hx
    · obtain ⟨k, ⟨e⟩⟩ := h
      rw [← hM.boundary_eq_other]
      exact isCompact_iff_compactSpace.2 e.symm.compactSpace

/-- **Toroidal boundary.** A compact space has toroidal boundary in the sense of
`Canon.HasToroidalBoundary` exactly when it is a 3-manifold with toroidal boundary in the sense of
`Manifold3.HasToroidalBoundary`. -/
theorem hasToroidalBoundary_iff [CompactSpace M] :
    Canon.HasToroidalBoundary M ↔ IsTopologicalManifold 3 M ∧ Manifold3.HasToroidalBoundary M := by
  rw [← hasToroidalBoundary_and_isCompact_iff]
  exact (and_iff_left Canon.isClosed_manifoldBoundary.isCompact).symm

/-- A component of a set that consists of discretely many copies of a connected space `F` is
homeomorphic to `F`. -/
theorem nonempty_homeomorph_component {X D F : Type*} [TopologicalSpace X] [TopologicalSpace D]
    [DiscreteTopology D] [TopologicalSpace F] [ConnectedSpace F] {T : Set X} (e : T ≃ₜ D × F)
    {y : X} (hy : y ∈ T) : Nonempty (↥(connectedComponentIn T y) ≃ₜ F) := by
  have h : e '' connectedComponent ⟨y, hy⟩ = {(e ⟨y, hy⟩).1} ×ˢ (univ : Set F) := by
    rw [← connectedComponentIn_univ, e.image_connectedComponentIn (mem_univ _), image_univ,
      e.surjective.range_eq, connectedComponentIn_univ, connectedComponent_prod,
      connectedComponent_eq_singleton, PreconnectedSpace.connectedComponent_eq_univ]
  exact ⟨(Homeomorph.setCongr (connectedComponentIn_eq_image hy)).trans <|
    (IsEmbedding.subtypeVal.homeomorphImage _).symm.trans <| (e.image _).trans <|
    (Homeomorph.setCongr h).trans <| (Homeomorph.Set.prod _ _).trans <|
    (Homeomorph.uniqueProd _ _).trans (Homeomorph.Set.univ _)⟩

/-- Infinitely many thickened tori have toroidal boundary in the sense of
`Canon.HasToroidalBoundary`, but not in that of `Manifold3.HasToroidalBoundary`. -/
theorem hasToroidalBoundary_nat_prod_and_not :
    Canon.HasToroidalBoundary (ℕ × (Canon.Torus × I)) ∧
      ¬ Manifold3.HasToroidalBoundary (ℕ × (Canon.Torus × I)) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hK := Canon.isTopologicalManifoldWithBoundary_torus_prod_interval
  have := hK.secondCountable
  have hj : ∀ n : ℕ, IsOpenEmbedding fun y : Canon.Torus × I => (n, y) := fun n =>
    ⟨isEmbedding_prodMkRight n, by
      convert (isOpen_discrete {n}).prod (isOpen_univ (X := Canon.Torus × I)) using 1
      ext ⟨m, y⟩
      simp [eq_comm]⟩
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 (ℕ × (Canon.Torus × I)) := by
    refine ⟨inferInstance, inferInstance, fun ⟨n, y⟩ => ?_⟩
    obtain ⟨e, he⟩ := hK.exists_chart y
    let φ := (hj n).toOpenPartialHomeomorph
    have hφ : φ.symm (n, y) = y := φ.left_inv (x := y) trivial
    exact ⟨φ.symm.trans e, φ.map_source (x := y) trivial, by
      change φ.symm (n, y) ∈ e.source
      rwa [hφ]⟩
  have hB : ∀ p, p ∈ Canon.manifoldBoundary 3 (ℕ × (Canon.Torus × I)) ↔
      p.2.2 = 0 ∨ p.2.2 = 1 := fun ⟨n, y⟩ => by
    rw [← Canon.mem_manifoldBoundary_torus_prod_interval_iff]
    exact (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff
      ((hj n).toOpenPartialHomeomorph _) (x := y) (by simp)).symm
  let e : Canon.manifoldBoundary 3 (ℕ × (Canon.Torus × I)) ≃ₜ
      (ℕ × {t : I // t = 0 ∨ t = 1}) × Canon.Torus :=
    { toFun := fun p => ((p.1.1, ⟨p.1.2.2, (hB p).1 p.2⟩), p.1.2.1)
      invFun := fun q => ⟨(q.1.1, q.2, q.1.2), (hB _).2 q.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Finite {t : I // t = 0 ∨ t = 1} := (toFinite {0, 1}).to_subtype
  refine ⟨⟨hM, fun x hx => nonempty_homeomorph_component e hx⟩, fun h => ?_⟩
  have := isCompact_iff_compactSpace.1
    (hasToroidalBoundary_and_isCompact_iff.2 ⟨.ofOther hM, h⟩).2
  have : CompactSpace ℕ := Function.Surjective.compactSpace
    (f := fun p : Canon.manifoldBoundary 3 (ℕ × (Canon.Torus × I)) => p.1.1) (by fun_prop)
    fun n => ⟨⟨(n, (1, 1), 0), (hB _).2 (.inl rfl)⟩, rfl⟩
  exact not_finite_iff_infinite.2 inferInstance (finite_of_compact_of_discrete (X := ℕ))

end Published.Links.Toroidal
