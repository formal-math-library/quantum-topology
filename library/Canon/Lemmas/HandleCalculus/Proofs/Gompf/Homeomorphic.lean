/-
Homeomorphic four-manifolds in which a turn bounds are stably diffeomorphic.
-/
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Move
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.TurnInvariance
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.StablyDiffeomorphic
import Canon.Lemmas.FurtherTheorems.StableTheory.SignatureHomotopy

/-!
# Homeomorphic four-manifolds in which a turn bounds

An oriented homeomorphism of closed four-manifolds carries the fundamental class to the fundamental
class, so it keeps the signature.  If a turn bounds in one of two connected manifolds, then they are
stably diffeomorphic.  If not, then the homeomorphism is admissible.

## Main results

* `HandleCalculus.Gompf.isSignature_iff_of_homeomorph`: the signature.
* `HandleCalculus.Gompf.isStablyDiffeomorphic_of_turnBounds`: the first case.
* `HandleCalculus.Gompf.isAdmissible_of_homeomorph`: the second case.
-/

open AlgebraicTopology Set
open HandleCalculus.Wall (ClosedFour TurnBounds turnBounds_of_homeomorph)
open FurtherTheorems FurtherTheorems.StableTheory
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {x : M.carrier}

/-- Oriented homeomorphisms carry the fundamental class to the fundamental class. -/
theorem sameImageClass_of_homeomorph (h : M.carrier ≃ₜ N.carrier)
    (hh : M.orientation.HomeomorphPreserves N.orientation h) :
    NonspinCover.SameImageClass M N ⟨h, h.continuous⟩ (.id N.carrier) := by
  obtain ⟨y, hy⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace M.orientation (n := 4)
    (by simp)
  refine ⟨y, _, 0, hy, hy.push_homeomorphPreserves h hh (by simp) fun _ =>
    iff_of_true BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint, ?_⟩
  rw [map_zero, singularChainPush_id]
  exact (sub_self _).symm

/-- **Oriented homeomorphisms keep the signature.** -/
theorem isSignature_iff_of_homeomorph (h : M.carrier ≃ₜ N.carrier)
    (hh : M.orientation.HomeomorphPreserves N.orientation h) (s : ℤ) :
    Manifold.IsSignature 1 M.orientation s ↔ Manifold.IsSignature 1 N.orientation s := by
  have key : ∀ s, Manifold.IsSignature 1 M.orientation s → Manifold.IsSignature 1 N.orientation s :=
    fun s hs => by
      obtain ⟨y, z, w, hy, hz, hw⟩ := sameImageClass_of_homeomorph h hh
      rw [singularChainPush_id] at hw
      exact isSignature_of_homotopyEquiv hs h.toHomotopyEquiv hy hz ⟨w, hw⟩
  refine ⟨key s, fun hs => ?_⟩
  obtain ⟨t, ht, -⟩ := Manifold.existsUnique_isSignature (k := 1) (by simp) M.orientation
  rwa [hs.eq_of_compactSpace (key t ht)]

/-- A homeomorphism is one to one on closed curves. -/
theorem injectiveOnLoops_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : InjectiveOnLoops (⟨h, h.continuous⟩ : C(X, Y)) := fun γ hγ => by
  convert hγ.comp_right (⟨h.symm, h.symm.continuous⟩ : C(Y, X)) using 1
  exact ContinuousMap.ext fun z => (h.symm_apply_apply _).symm

/-- A homeomorphism is onto on classes of paths. -/
theorem surjectiveOnPaths_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : SurjectiveOnPaths (⟨h, h.continuous⟩ : C(X, Y)) := fun x y p =>
  ⟨(p.map h.symm.continuous).cast (h.symm_apply_apply x).symm (h.symm_apply_apply y).symm, by
    convert Path.Homotopic.refl p using 1
    exact Path.ext (funext fun t => h.apply_symm_apply (p t))⟩

/-- **Manifolds in which a turn bounds**: if they are homeomorphic, they are stably
diffeomorphic. -/
theorem isStablyDiffeomorphic_of_turnBounds [ConnectedSpace M.carrier] (hx : TurnBounds univ x)
    (h : M.carrier ≃ₜ N.carrier) (hh : M.orientation.HomeomorphPreserves N.orientation h) :
    M.IsStablyDiffeomorphic N := by
  have : ConnectedSpace N.carrier := h.surjective.connectedSpace h.continuous
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) N.carrier
  exact isStablyDiffeomorphic_of_sameImageClass hx (turnBounds_of_homeomorph hx h hh (h x))
    (injectiveOnLoops_homeomorph h) (surjectiveOnPaths_homeomorph h)
    (injectiveOnLoops_homeomorph (.refl _)) (surjectiveOnPaths_homeomorph (.refl _))
    (eulerCharacteristic_eq_of_homotopyEquiv h.toHomotopyEquiv)
    (isSignature_iff_of_homeomorph h hh) (sameImageClass_of_homeomorph h hh)

/-- **Manifolds in which no turn bounds**: a homeomorphism is admissible. -/
theorem isAdmissible_of_homeomorph [ConnectedSpace M.carrier]
    (hx : ∀ x : M.carrier, ¬TurnBounds univ x) (h : M.carrier ≃ₜ N.carrier) :
    IsAdmissible ⟨M, ⟨h, h.continuous⟩⟩ where
  connectedSpace := ‹_›
  injectiveOnLoops := injectiveOnLoops_homeomorph h
  surjectiveOnPaths := surjectiveOnPaths_homeomorph h
  not_turnBounds := hx

end HandleCalculus.Gompf
