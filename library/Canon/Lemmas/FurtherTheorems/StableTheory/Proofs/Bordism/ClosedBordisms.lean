/-
Closed bordisms with the same image of the fundamental class.
-/
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.EqualClass
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.OfClosed
import Canon.FurtherTheorems.NonspinCover

/-!
# Closed bordisms with the same image of the fundamental class

A closed oriented four-manifold is also a bordism between empty manifolds, charted over the
half-space. Charted over Euclidean space, two such manifolds with maps to a path connected space
are bordant over it if they have the same signature and the same image of the fundamental class.
-/

open scoped Manifold ContDiff
open Set Function BordismB AlgebraicTopology
open HandleCalculus.Wall (ClosedFour)

noncomputable section

namespace FurtherTheorems.StableTheory

/-- A closed bordism of dimension four, charted over Euclidean space. -/
def overEuclidean (M : ClosedFour) : ClosedOrientedManifold 4 where
  carrier := Manifold.OverEuclidean 4 M.carrier
  orientation := Manifold.OverEuclidean.orientation 4 M.orientation

variable {M N : ClosedFour}

/-- The identity of a closed bordism, charted anew on the right. -/
def overEuclideanDiffeomorph (M : ClosedFour) :
    M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ (overEuclidean M).carrier :=
  Manifold.OverEuclidean.diffeomorph 4 M.carrier ∞

/-- The identity preserves the orientation. -/
theorem preserves_overEuclideanDiffeomorph (M : ClosedFour) :
    M.orientation.Preserves (overEuclidean M).orientation (overEuclideanDiffeomorph M) :=
  Manifold.ModelChange.preserves_equiv _ _ M.orientation

/-- A closed bordism and the manifold charted over Euclidean space have the same signatures. -/
theorem isSignature_overEuclidean_iff {s : ℤ} :
    Manifold.IsSignature 1 (overEuclidean M).orientation s ↔
      Manifold.IsSignature 1 M.orientation s :=
  ⟨fun h => h.map_diffeomorph (overEuclideanDiffeomorph M).symm
    (preserves_overEuclideanDiffeomorph M).diffeomorph_symm rfl, fun h =>
    h.map_diffeomorph (overEuclideanDiffeomorph M) (preserves_overEuclideanDiffeomorph M) rfl⟩

variable {K : Type} [TopologicalSpace K]

/-- A map of a closed bordism as a map of the manifold charted over Euclidean space. -/
def overEuclideanMap (f : C(M.carrier, K)) : C((overEuclidean M).carrier, K) :=
  f.comp ⟨(overEuclideanDiffeomorph M).symm, (overEuclideanDiffeomorph M).symm.continuous⟩

/-- A closed bordism over `K` is equivalent to the manifold charted over Euclidean space. -/
theorem equiv_overEuclidean (f : C(M.carrier, K)) :
    FourOver.Equiv ⟨M, f⟩ (FourOver.ofClosed (overEuclidean M) (overEuclideanMap f)) :=
  ⟨(overEuclideanDiffeomorph M).trans (overHalfDiffeomorph (overEuclidean M)), fun x =>
    Manifold.Orientation.PreservesAt.comp (I'' := 𝓡∂ 4)
      (g := overHalfDiffeomorph (overEuclidean M))
      (preserves_overHalfDiffeomorph _ _) (preserves_overEuclideanDiffeomorph M x)
      ((overHalfDiffeomorph _).mdifferentiable (by simp) _)
      ((overEuclideanDiffeomorph M).mdifferentiable (by simp) _),
    fun p => f p.2, (f.continuous.comp continuous_snd).continuousOn, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- **Closed bordisms with the same signature and the same image of the fundamental class** are
bordant over a path connected space. -/
theorem isBordantMap_overEuclidean [PathConnectedSpace K] {c : C(M.carrier, K)}
    {d : C(N.carrier, K)} (h : NonspinCover.SameImageClass M N c d)
    (hs : ∀ s, Manifold.IsSignature 1 M.orientation s ↔ Manifold.IsSignature 1 N.orientation s) :
    IsBordantMap (overEuclideanMap c) (overEuclideanMap d) := by
  obtain ⟨y, z, w, hy, hz, hw⟩ := h
  refine isBordantMap_of_signature_eq (M := overEuclidean M) (N := overEuclidean N)
    ((Manifold.OverEuclidean.isFundamentalCycle_iff M.orientation y).2 hy)
    ((Manifold.OverEuclidean.isFundamentalCycle_iff N.orientation z).2 hz) hw
    (BordismPresentation.Signature.eq_signature _ ?_)
  rw [isSignature_overEuclidean_iff, ← hs, ← isSignature_overEuclidean_iff]
  exact BordismPresentation.Signature.isSignature_signature _

end FurtherTheorems.StableTheory
