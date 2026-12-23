/-
The transport of the states of a surface along a diffeomorphism, as the official isometry.
-/
import Canon.Lemmas.FiniteGauge.StateSpaceMap
import Canon.Lemmas.Links2.Proofs.FiniteGauge.Amplitude
import Canon.Published2.FiniteGauge.StateMap

/-!
# Diffeomorphisms act on the states of surfaces

The lemmas on finite gauge theory in dimension three carry the states of a closed oriented surface
along diffeomorphisms, and along pairs of inverse maps that respect the fundamental cycles.  These
are the official isometries of the state spaces.

## Main results

* `Published2.Links.FiniteGauge.comapPush_stateEquiv`: pairs of inverse maps.
* `Published2.Links.FiniteGauge.map_stateEquiv`: diffeomorphisms.
-/

open AlgebraicTopology BordismB FiniteGauge groupCohomology
open scoped ContDiff Manifold

namespace Published2.Links.FiniteGauge

variable {G : Type*} [Group G] [Finite G] {α : G → G → G → Circle} (hα : IsMulCocycle₃B α)
  {S S' : ClosedOrientedManifold 2}

/-- The homeomorphism that two maps inverse to each other are. -/
def homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {u : C(X, Y)} {v : C(Y, X)}
    (huv : u.comp v = ContinuousMap.id Y) (hvu : v.comp u = ContinuousMap.id X) : X ≃ₜ Y where
  toFun := u
  invFun := v
  left_inv := DFunLike.congr_fun hvu
  right_inv := DFunLike.congr_fun huv

variable {u : C(S.carrier, S'.carrier)} {v : C(S'.carrier, S.carrier)}

/-- Under a homeomorphism that carries fundamental cycles to fundamental cycles in both directions,
the fundamental cycles correspond. -/
theorem isFundamentalCycle_iff_push (huv : u.comp v = ContinuousMap.id S'.carrier)
    (hvu : v.comp u = ContinuousMap.id S.carrier)
    (hu : ∀ y, Manifold.IsFundamentalCycle S.orientation y →
      Manifold.IsFundamentalCycle S'.orientation (singularChainPush 2 u y))
    (hv : ∀ y', Manifold.IsFundamentalCycle S'.orientation y' →
      Manifold.IsFundamentalCycle S.orientation (singularChainPush 2 v y'))
    (y : singularChain S.carrier 2) :
    Manifold.IsFundamentalCycle S.orientation y ↔
      Manifold.IsFundamentalCycle S'.orientation (singularChainPush 2 (homeomorph huv hvu) y) := by
  refine ⟨hu y, fun h => ?_⟩
  have h' := hv _ h
  have e : singularChainPush 2 v (singularChainPush 2 u y) = y := by
    rw [← singularChainPush_comp, hvu, singularChainPush_id']
  exact e ▸ h'

/-- **The transports of states along a homeomorphism agree**: for two maps inverse to each other
that carry fundamental cycles to fundamental cycles, the isomorphism of the state spaces in the
lemmas is the official isometry of the homeomorphism. -/
theorem comapPush_stateEquiv (huv : u.comp v = ContinuousMap.id S'.carrier)
    (hvu : v.comp u = ContinuousMap.id S.carrier)
    (hu : ∀ y, Manifold.IsFundamentalCycle S.orientation y →
      Manifold.IsFundamentalCycle S'.orientation (singularChainPush 2 u y))
    (hv : ∀ y', Manifold.IsFundamentalCycle S'.orientation y' →
      Manifold.IsFundamentalCycle S.orientation (singularChainPush 2 v y'))
    (φ : StateSpace (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf S) :
    StateSpace₃.comapPush huv hvu hu hv (stateEquiv hα S φ) =
      stateEquiv hα S' (Published2.FiniteGauge.stateMapOfHomeomorph _ _ (homeomorph huv hvu)
        (isFundamentalCycle_iff_push huv hvu hu hv) φ) :=
  rfl

/-- **The transports of states along a diffeomorphism agree**: for an orientation-preserving
diffeomorphism of closed oriented surfaces the isomorphism of the state spaces in the lemmas is the
official isometry. -/
theorem map_stateEquiv (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f)
    (φ : StateSpace (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf S) :
    StateSpace₃.map α hα f hf (stateEquiv hα S φ) =
      stateEquiv hα S' (Published2.FiniteGauge.stateMap _ _ f hf φ) :=
  Subtype.ext (funext fun τ => funext fun y => StateSpace₃.map_apply f hf (stateEquiv hα S φ) τ y)

end Published2.Links.FiniteGauge
