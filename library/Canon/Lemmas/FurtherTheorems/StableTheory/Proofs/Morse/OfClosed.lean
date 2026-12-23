/-
Maps between closed four-manifolds charted over Euclidean space and over the half-space.
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Steps

/-!
# Four-manifolds charted over Euclidean space

The steps of `Steps.lean` are about manifolds charted over the half-space.  A local diffeomorphism
between manifolds charted over Euclidean space is one between the manifolds charted anew.
-/

open Set Function BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

variable {M N : ClosedOrientedManifold 4}

/-- The four-manifold charted over the half-space. -/
abbrev overHalf (M : ClosedOrientedManifold 4) : HandleCalculus.Wall.ClosedFour :=
  SimplyConnectedFour.ofEuclidean M.carrier M.orientation

/-- The identity of a four-manifold, charted anew on the right. -/
def overHalfDiffeomorph (M : ClosedOrientedManifold 4) :
    M.carrier ≃ₘ^∞⟮𝓡 4, 𝓡∂ 4⟯ (overHalf M).carrier :=
  Manifold.OverHalfSpace.diffeomorph 4 M.carrier ∞

theorem preserves_overHalfDiffeomorph (M : ClosedOrientedManifold 4) :
    M.orientation.Preserves (overHalf M).orientation (overHalfDiffeomorph M) :=
  Manifold.ModelChange.preserves_equiv _ _ M.orientation

theorem preserves_overHalfDiffeomorph_symm (M : ClosedOrientedManifold 4) :
    (overHalf M).orientation.Preserves M.orientation (overHalfDiffeomorph M).symm :=
  Manifold.ModelChange.preserves_equiv_symm _ _ M.orientation

/-- A local diffeomorphism to a four-manifold is one to the manifold charted anew. -/
theorem isLocalDiffeomorphAt_overHalf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {S : Type*} [TopologicalSpace S]
    [ChartedSpace G S] {T : S → M.carrier} {w : S} (h : IsLocalDiffeomorphAt J (𝓡 4) ∞ T w) :
    IsLocalDiffeomorphAt J (𝓡∂ 4) ∞ (overHalfDiffeomorph M ∘ T) w :=
  h.comp _ _ ((overHalfDiffeomorph M).isLocalDiffeomorph _)

/-- A local diffeomorphism between four-manifolds is one between the manifolds charted anew. -/
theorem isLocalDiffeomorphAt_overHalf_overHalf {u : M.carrier → N.carrier} {z : M.carrier}
    (h : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ u z) :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (overHalfDiffeomorph N ∘ u ∘ (overHalfDiffeomorph M).symm)
      (overHalfDiffeomorph M z) :=
  isLocalDiffeomorphAt_overHalf (((overHalfDiffeomorph M).symm.isLocalDiffeomorph _).comp _ _ h)

/-- A positive local diffeomorphism between four-manifolds is one between the manifolds charted
anew. -/
theorem preservesAt_overHalf {u : M.carrier → N.carrier} {z : M.carrier}
    (h : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ u z)
    (ho : M.orientation.PreservesAt N.orientation u z) :
    (overHalf M).orientation.PreservesAt (overHalf N).orientation
      (overHalfDiffeomorph N ∘ u ∘ (overHalfDiffeomorph M).symm) (overHalfDiffeomorph M z) := by
  have h1 : (overHalf M).orientation.PreservesAt N.orientation (u ∘ (overHalfDiffeomorph M).symm)
      (overHalfDiffeomorph M z) :=
    Manifold.Orientation.PreservesAt.comp (f := (overHalfDiffeomorph M).symm) ho
      (preserves_overHalfDiffeomorph_symm M _) (h.mdifferentiableAt (by simp))
      ((overHalfDiffeomorph M).symm.mdifferentiable (by simp) _)
  have h2 : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (u ∘ (overHalfDiffeomorph M).symm)
      (overHalfDiffeomorph M z) :=
    MDifferentiableAt.comp (I' := 𝓡 4) (g := u) _ (h.mdifferentiableAt (by simp))
      ((overHalfDiffeomorph M).symm.mdifferentiable (by simp) _)
  exact Manifold.Orientation.PreservesAt.comp (g := overHalfDiffeomorph N)
    (preserves_overHalfDiffeomorph N _) h1 ((overHalfDiffeomorph N).mdifferentiable (by simp) _) h2

/-- A positive diffeomorphism which carries a map to a homotopic one is an equivalence. -/
theorem equiv_ofClosed {K : Type*} [TopologicalSpace K] {f : C(M.carrier, K)} {g : C(N.carrier, K)}
    (u : M.carrier ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ N.carrier) (hu : M.orientation.Preserves N.orientation u)
    (h : f.Homotopic (g.comp ⟨u, u.continuous⟩)) :
    (FourOver.ofClosed M f).Equiv (FourOver.ofClosed N g) := by
  obtain ⟨H⟩ := h
  exact ⟨((overHalfDiffeomorph M).symm.trans u).trans (overHalfDiffeomorph N),
    fun z => preservesAt_overHalf (u.isLocalDiffeomorph _) (hu _), H, H.continuous.continuousOn,
      fun z _ => H.apply_zero z, fun z _ => H.apply_one z⟩

end FurtherTheorems.StableTheory
