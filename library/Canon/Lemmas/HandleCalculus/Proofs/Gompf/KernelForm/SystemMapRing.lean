/-
Semilinear maps of twisted homology and a change of the rings.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SystemMap

/-!
# Maps of systems and ring homomorphisms

A map of systems of rank one over a ring homomorphism gives one over another ring homomorphism, if
both are part of a commutative square.  The induced maps of homology commute with the change of the
rings.

## Main definitions

* `Canon.EdgeTwist.SystemMap.mapRing`: the map of the systems over the other rings.

## Main results

* `Canon.EdgeTwist.SystemMap.homology_mapRing`: the square of homology groups.
-/

open Set Finsupp

noncomputable section

namespace Canon.EdgeTwist.SystemMap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R R' S S' : Type} [CommRing R]
  [CommRing R'] [CommRing S] [CommRing S'] {θ : EdgeTwist X R} {θ' : EdgeTwist Y R'}
  {ψ : R →+* R'} {φ : R →+* S} {φ' : R' →+* S'} {χ : S →+* S'} {k : ℕ}

/-- The map of the systems over other rings. -/
@[simps]
def mapRing (F : SystemMap θ θ' ψ) (h : ∀ a, χ (φ a) = φ' (ψ a)) :
    SystemMap (θ.mapRing φ) (θ'.mapRing φ') χ where
  map := F.map
  unit x := Units.map φ' (F.unit x)
  unit_mul e := by
    have h1 := congrArg (Units.map (φ' : R' →* S')) (F.unit_mul e)
    rw [map_mul, map_mul] at h1
    refine Eq.trans (congrArg (· * _) (Units.ext ?_)) h1
    exact h _

/-- The map of chains and the change of the rings. -/
theorem chainMap_mapRing (F : SystemMap θ θ' ψ) (h : ∀ a, χ (φ a) = φ' (ψ a))
    (c : TwistedChains X R k) :
    (F.mapRing h).chainMap k (mapCoeffs φ k c) = mapCoeffs φ' k (F.chainMap k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [mapCoeffs_single, chainMap_single, chainMap_single, mapCoeffs_single, map_mul, h]
    rfl

/-- **The map of homology and the change of the rings.** -/
theorem homology_mapRing (F : SystemMap θ θ' ψ) (h : ∀ a, χ (φ a) = φ' (ψ a))
    (x : θ.Homology univ k) :
    (F.mapRing h).homology k (mapRingHomology θ φ k x) =
      mapRingHomology θ' φ' k (F.homology k x) := by
  obtain ⟨z, rfl⟩ := relClass_surjective x
  exact congrArg (relClass _ _ _ k) (Subtype.ext (F.chainMap_mapRing h z.1))

end Canon.EdgeTwist.SystemMap
