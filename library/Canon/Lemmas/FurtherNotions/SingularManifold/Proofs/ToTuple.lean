import Canon.Lemmas.FurtherNotions.SingularManifold.CollarExists
import Canon.Lemmas.FurtherNotions.SingularManifold.Homeomorphism
import Canon.Lemmas.FurtherNotions.SingularManifold.Proofs.IsWallMap
import Canon.Lemmas.FurtherNotions.SingularManifold.WallCollars
import Canon.Lemmas.FurtherNotions.SingularManifold.WallCorners

/-!
# Compact manifolds with singularities are glued from bordisms

Every compact manifold with singularities of a datum has a cut-open form: it is glued from the
strata of a bordism of the datum, and its maps from the cones are the collars of the walls.  This is
the converse of `exists_isSingularManifold`: the bordisms of codimension zero are cut-open forms of
manifolds with singularities, and all compact ones arise.

## Main results

* `ConeMaps.CollarSystem.IsBody.isTuple`: the cut-open strata with their walls are a bordism.
* `ConeMaps.IsSingularManifold.exists_isCutOpen`: the manifold has it as its cut-open form.
-/

open HigherBord

namespace CobordismSingularities.ConeMaps

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  [CompactSpace M] [T2Space M] {S : ConeMaps X M}

/-- The cut-open strata with the identifications of their walls are a bordism of the datum. -/
theorem CollarSystem.IsBody.isTuple {C : S.CollarSystem}
    {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ} (hS : S.IsSingularManifold)
    (B : C.IsBody r β) :
    X.toStructuredShape.IsTuple (m := 1) (fun _ => endIntervals 1) (fun j _ => C.graph β r j)
      fun _ j _ => C.wallGraph β r (j := linkCodim j) (Nat.lt_succ_iff.1 j.isLt) := by
  refine ⟨fun j => ?_, ?_, fun _ j _ => B.isWallMap hS (j := linkCodim j) _,
    fun _ _ _ => ⟨fun _ => C.a, continuousOn_const, fun _ _ => C.pos, B.isCollared hS⟩,
    fun _ _ _ _ => ⟨fun _ => C.a, continuousOn_const, fun _ _ => C.pos, B.isNested hS⟩,
    X.isDatumShape⟩
  · obtain ⟨τ, hI, hsym, hG⟩ := B.exists_isBundleGraph j
    exact ⟨r, fun _ => τ, Subsingleton.pairwise, fun _ => ⟨hI, hsym,
      (congrArg (IsBundleGraph τ _) (B.graphOf_eq j)).mp hG⟩⟩
  · rintro j - _ ⟨w, -, rfl⟩ p hp
    exact B.cut_eq_zero hp w

/-- **The cut-open form.**  Every compact manifold with singularities is glued from the strata of a
bordism of the datum, with the collars of the walls as its maps from the cones. -/
theorem IsSingularManifold.exists_isCutOpen (hS : S.IsSingularManifold) :
    ∃ (p : X.toStructuredShape.Tuple 1 (fun _ => 1) 0) (φ : M ≃ₜ GluedSpace (p.pointSets 0)),
      S.IsCutOpen p 0 φ := by
  obtain ⟨C⟩ := hS.nonempty_collarSystem
  obtain ⟨r, β, B⟩ := C.exists_isBody
  exact ⟨_, B.exists_isCutOpen hS ⟨⟨_, _, _⟩, B.isTuple hS⟩ (fun _ => rfl) fun _ _ => rfl⟩

end CobordismSingularities.ConeMaps
