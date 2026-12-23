/-
Duality for the image of a fundamental chain under a map of degree one.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycleRelUnique
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.TwistedHomotopy
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Umkehr
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic

/-!
# Duality for the image of a fundamental chain

A map `f` that is homotopic to a homeomorphism sends a fundamental chain to a chain that generates
the local homology at every point.  Hence capping with the image is a duality for every twist of
every open subset.

## Main results

* `HandleCalculus.Gompf.isLocalGenerator_pushTwisted`: the image of a local generator.
* `HandleCalculus.Gompf.capTheory_isAcyclicOn_univ_of_homotopic`: duality for the image, for closed
  four-manifolds.
-/

open Canon Set
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold

noncomputable section

namespace HandleCalculus.Gompf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {n : ℕ}
  {B : Set X} {B' : Set Y} {μ : TwistedChains X R (n + 1)}

/-- The ends of a homotopy of pairs send a relative cycle to homologous relative cycles. -/
theorem isRelNull_pushTwisted_sub {K : C(unitInterval × X, Y)} (hK : ∀ t, ∀ x ∈ B, K (t, x) ∈ B')
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n) (L : Set Y) :
    IsRelNull B' L
      (pushTwisted R (K.curry 1) (n + 1) μ - pushTwisted R (K.curry 0) (n + 1) μ) := by
  refine ⟨(EdgeTwist.trivial Y R).prism K (n + 1) μ, Submodule.mem_sup_right ?_⟩
  have h := (EdgeTwist.trivial Y R).boundary_prism K μ
  rw [(EdgeTwist.trivial Y R).pushEnd_eq_smul K (u := 1) fun _ => rfl, Units.val_one, one_smul] at h
  rw [← h, chainBoundary, add_sub_cancel_left]
  exact (EdgeTwist.trivial Y R).prism_mem_within K hK hμ

/-- **The image of a local generator.**  Let a map of pairs be homotopic to a homeomorphism.  Then
it sends a relative cycle that generates the local homology at `x` to one that does so at the image
of `x` under the homeomorphism. -/
theorem isLocalGenerator_pushTwisted [T1Space Y] (h : X ≃ₜ Y) (hB : h ⁻¹' B' = B) {f : C(X, Y)}
    (K : f.Homotopy (h : C(X, Y))) (hK : ∀ t, ∀ x ∈ B, K (t, x) ∈ B')
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n) {x : X}
    (hx : IsLocalGenerator B x μ) : IsLocalGenerator B' (h x) (pushTwisted R f (n + 1) μ) := by
  subst hB
  refine ((isLocalGenerator_pushTwisted_iff (h : C(X, Y)) h.isOpenEmbedding
    hx.isRelCycle).2 hx).of_isRelNull_sub ?_
  have h2 := isRelNull_pushTwisted_sub (K := K.toContinuousMap) hK hμ {h x}
  rwa [show K.toContinuousMap.curry 1 = (h : C(X, Y)) from ContinuousMap.ext K.apply_one,
    show K.toContinuousMap.curry 0 = f from ContinuousMap.ext K.apply_zero] at h2

/-- **Duality for the image of a fundamental chain.**  Let a map of pairs to a compact manifold and
its boundary be homotopic to a homeomorphism.  Capping with the image of a relative cycle is then a
duality for every twist of an open subset, if the cycle generates the local homology at the points
that the homeomorphism sends to the open subset. -/
theorem capTheory_isAcyclicOn_univ_of_homotopy {m : ℕ} {μ : TwistedChains X R (m + 2)} [T2Space Y]
    [CompactSpace Y] (hY : IsTopologicalManifoldWithBoundary (m + 2) Y)
    (hB' : manifoldBoundary (m + 2) Y = B') (h : X ≃ₜ Y) (hB : h ⁻¹' B' = B) {f : C(X, Y)}
    (K : f.Homotopy (h : C(X, Y))) (hK : ∀ t, ∀ x ∈ B, K (t, x) ∈ B') (hf : MapsTo f B B')
    (hμ : (EdgeTwist.trivial X R).boundary (m + 1) μ ∈ twistedWithin R B (m + 1)) {W : Set Y}
    (hW : IsOpen W) (hx : ∀ x, h x ∈ W → IsLocalGenerator B x μ) (θ : EdgeTwist W R) :
    (θ.capTheory _ hW (boundary_pushTwisted_mem hf hμ)).IsAcyclicOn univ := by
  subst hB'
  refine θ.capTheory_isAcyclicOn_univ_of_isLocalGenerator hY hW _ fun y hy => ?_
  have h1 := isLocalGenerator_pushTwisted h hB K hK hμ (hx (h.symm y) (by simpa using hy))
  rwa [h.apply_symm_apply] at h1

/-- **Duality for the image of a fundamental chain**, for a map of closed four-manifolds. -/
theorem capTheory_isAcyclicOn_univ_of_homotopic {M N : ClosedFour} {μ : TwistedChains M.carrier R 4}
    (h : M.carrier ≃ₜ N.carrier) {f : C(M.carrier, N.carrier)}
    (hf : f.Homotopic (h : C(M.carrier, N.carrier)))
    (hμ : (EdgeTwist.trivial M.carrier R).boundary 3 μ ∈ twistedWithin R ∅ 3) {W : Set N.carrier}
    (hW : IsOpen W) (hx : ∀ x, h x ∈ W → IsLocalGenerator ∅ x μ) (θ : EdgeTwist W R) :
    (θ.capTheory _ hW (boundary_pushTwisted_mem (mapsTo_empty f ∅) hμ)).IsAcyclicOn univ := by
  have := Manifold.secondCountableTopology_of_halfSpace (M := N.carrier) 4
  have hN : manifoldBoundary 4 N.carrier = ∅ :=
    manifoldBoundary_eq_boundary.trans ModelWithCorners.Boundaryless.boundary_eq_empty
  obtain ⟨K⟩ := hf
  exact capTheory_isAcyclicOn_univ_of_homotopy (m := 2)
    isTopologicalManifoldWithBoundary_of_chartedSpace hN h preimage_empty K
    (fun _ _ hx => hx.elim) (mapsTo_empty f ∅) hμ hW hx θ

end HandleCalculus.Gompf
