/-
Point-set and top homological facts about the surface with one boundary circle.
-/
import Canon.HomologyCylinder.Surface
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# The surface with one boundary circle as a manifold

## Main results

* `Surface.OneBoundary.isTopologicalManifold`.
* `Surface.OneBoundary.exists_notMem_boundary`: there is an interior point.
* `Surface.OneBoundary.subsingleton_homology_two`: the second homology vanishes.
* `Surface.OneBoundary.span_restrict_fundamentalClass`: the fundamental class restricts to a
  generator at every interior point.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace AlgebraicTopology

/-- Homology of the whole space as a subspace is homology of the space. -/
theorem subsingleton_homology_univ_iff {X : Type} [TopologicalSpace X] (n : ℕ) :
    Subsingleton ((singularChainComplexB ℤ (univ : Set X)).homology n) ↔
      Subsingleton ((singularHomologyB ℤ n).obj (TopCat.of X)) :=
  (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) n
    (Homeomorph.Set.univ X)).toEquiv.subsingleton_congr

/-- Homology of the range of an embedding is homology of the source. -/
theorem subsingleton_homology_range {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : IsEmbedding f) (n : ℕ)
    (h : Subsingleton ((singularHomologyB ℤ n).obj (TopCat.of X))) :
    Subsingleton ((singularChainComplexB ℤ (range f)).homology n) :=
  (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) n
    hf.toHomeomorph).toEquiv.subsingleton_congr.1 h

end AlgebraicTopology

namespace Surface.OneBoundary

variable {g : ℕ} (S : OneBoundary g)

instance : CompactSpace S.carrier := S.isOfType.compactSpace

instance : ConnectedSpace S.carrier := S.isOfType.connectedSpace

instance : T2Space S.carrier := S.isOfType.t2Space

/-- The surface is a topological manifold of dimension two. -/
theorem isTopologicalManifold : IsTopologicalManifold 2 S.carrier :=
  S.isOfType.isTopologicalManifold

/-- The boundary circle is closed. -/
theorem isClosed_boundary : IsClosed S.boundary :=
  isClosed_boundary_of_forall_exists_chart fun x =>
    S.isTopologicalManifold.exists_halfSpace_chart x

/-- The surface has an interior point. -/
theorem exists_notMem_boundary : ∃ x : S.carrier, x ∉ S.boundary := by
  obtain ⟨G, -, hG, -⟩ := exists_push_off_boundary S.isTopologicalManifold
  exact ⟨G (S.basepoint, 1), hG _⟩

/-- The second homology of the surface vanishes. -/
theorem subsingleton_homology_two :
    Subsingleton ((singularHomologyB ℤ 2).obj (TopCat.of S.carrier)) := by
  obtain ⟨Φ, hΦ, h0⟩ := S.basepoint_mem
  refine (subsingleton_homology_univ_iff 2).1 (subsingleton_homology_univ_of_boundary_point ℤ
    (exists_halfSpace_embedding S.isTopologicalManifold) ?_)
  exact ⟨Φ.source, fun z => Φ z, ⟨S.basepoint, hΦ⟩, Φ.open_source, Φ.isOpenEmbedding_restrict, h0⟩

/-- The third homology of the surface vanishes. -/
theorem subsingleton_homology_three :
    Subsingleton ((singularHomologyB ℤ 3).obj (TopCat.of S.carrier)) :=
  (subsingleton_homology_univ_iff 3).1 (subsingleton_homology_univ_of_lt ℤ
    (exists_halfSpace_embedding S.isTopologicalManifold) (by norm_num))

/-- The fundamental class restricts to a generator at every interior point. -/
theorem span_restrict_fundamentalClass {x : S.carrier} (hx : x ∉ S.boundary) :
    Submodule.span ℤ {(pairRestriction ℤ S.boundary x hx :
      relativeHomology ℤ (univ : Set S.carrier) S.boundary (subset_univ _) 2 ⟶ _).hom
        S.fundamentalClass} = ⊤ := by
  obtain ⟨μ, hμ⟩ := S.exists_orientation
  have hbij := relativeHomology.bijective_map_val_compl_singleton ℤ S.isClosed_boundary ⟨x, hx⟩
    isClosed_singleton 2
  rw [show (pairRestriction ℤ S.boundary x hx :
      relativeHomology ℤ (univ : Set S.carrier) S.boundary (subset_univ _) 2 ⟶ _).hom
        S.fundamentalClass = _ from hμ ⟨x, hx⟩]
  exact LinearMap.span_singleton_apply_eq_top _ hbij.2 (μ.toFun ⟨x, hx⟩).span_eq_top

end Surface.OneBoundary
