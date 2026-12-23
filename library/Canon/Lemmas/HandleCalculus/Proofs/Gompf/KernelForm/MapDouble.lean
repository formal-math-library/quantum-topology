import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Double

/-!
# The cycles of curves under maps of systems

A map of systems over a continuous map and a ring homomorphism carries the cycle of a turned curve
to a multiple of that of the image of the curve.

## Main definitions

* `Canon.EdgeTwist.SystemMap.comap`: the map of the systems pulled back to two other spaces.

## Main results

* `Canon.EdgeTwist.IsDouble.map`: the image of the cycle of a curve.
-/

open Finsupp Set

noncomputable section

namespace Canon.EdgeTwist

variable {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace Y'] {R R' : Type} [CommRing R] [CommRing R'] {k : ℕ} {θ : EdgeTwist Y R}
  {θ' : EdgeTwist Y' R'} {ψ : R →+* R'} (F : SystemMap θ θ' ψ)

/-- The map of the systems pulled back along `g` and `g'`, over a map of their sources. -/
@[simps]
def SystemMap.comap {g : C(X, Y)} {g' : C(X', Y')} {d : C(X, X')}
    (h : F.map.comp g = g'.comp d) : SystemMap (θ.comap g) (θ'.comap g') ψ where
  map := d
  unit x := F.unit (g x)
  unit_mul e := by
    have h1 := F.unit_mul (g.comp e)
    rwa [← ContinuousMap.comp_assoc, h] at h1

/-- The map of chains on the chain homotopy of a simplex. -/
theorem SystemMap.chainMap_prism (K : C(unitInterval × X, Y)) (σ : SingularSimplex X k) (a : R) :
    F.chainMap (k + 1) (θ.prism K k (single σ a)) =
      θ'.prism (F.map.comp K) k
        (single σ (ψ a * (F.unit (K (0, σ (simplexVertex 0))) : R'))) := by
  have h : homotopyPrism K σ (simplexVertex 0) = K (0, σ (simplexVertex 0)) := by
    have h1 := DFunLike.congr_fun (homotopyPrism_lower K σ) (simplexVertex 0)
    rwa [ContinuousMap.comp_apply, affineSimplex_vertex] at h1
  rw [prism, prism, linearCombination_single, linearCombination_single, map_smulₛₗ, mul_smul,
    chainMap_realize, h]
  rfl

variable {K : C(unitInterval × Circle, Y)} {r : R} {y : TwistedChains Y R 2}
  {x : θ.Homology univ 2}

/-- **The image of the cycle of a curve** under a map of systems. -/
theorem IsDouble.map (h : IsDouble θ K r y x) : IsDouble θ' (F.map.comp K)
    (ψ r * (F.unit (K (0, 1)) : R')) (F.chainMap 2 y) (F.homology 2 x) := by
  obtain ⟨h1, h2, rfl⟩ := h
  have hy : F.chainMap 2 ((2 : R) • y + θ.prism K 1 (r • single circleEdge 1)) =
      (2 : R') • F.chainMap 2 y + θ'.prism (F.map.comp K) 1
        ((ψ r * (F.unit (K (0, 1)) : R')) • single circleEdge 1) := by
    rw [map_add, map_smulₛₗ, map_ofNat, smul_single, smul_single, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, F.chainMap_prism, circleEdge_vertex]
  refine ⟨?_, ?_⟩
  · rw [← F.boundary_chainMap, h1, map_smulₛₗ, pushTwisted_single, pushTwisted_single,
      F.chainMap_single, map_one, one_mul, mul_smul, smul_single_one, ContinuousMap.comp_apply,
      circleEdge_vertex]
    rfl
  · exact ⟨hy ▸ mapsTo_relCycles F.chainMap
      (fun _ _ hc => F.chainMap_mem_within (mapsTo_univ _ univ) hc)
      (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
      (fun _ c => F.boundary_chainMap c) h2, congrArg (relClass _ _ _ 2) (Subtype.ext hy)⟩

/-- Multiples of the cycle of a curve. -/
theorem IsDouble.smul (h : IsDouble θ K r y x) (a : R) :
    IsDouble θ K (a * r) (a • y) (a • x) := by
  obtain ⟨h1, h2, rfl⟩ := h
  have hy : a • ((2 : R) • y + θ.prism K 1 (r • single circleEdge 1)) =
      (2 : R) • a • y + θ.prism K 1 ((a * r) • single circleEdge 1) := by
    rw [smul_add, smul_comm, ← map_smul, smul_smul a r]
  exact ⟨by rw [map_smul, h1, smul_smul], hy ▸ Submodule.smul_mem _ a h2,
    congrArg (relClass _ _ _ 2) (Subtype.ext hy)⟩

/-- The cycle of a curve with coefficients in another ring. -/
theorem IsDouble.mapRing (h : IsDouble θ K r y x) (τ : R →+* R') :
    IsDouble (θ.mapRing τ) K (τ r) (mapCoeffs τ 2 y) (mapRingHomology θ τ 2 x) := by
  obtain ⟨h1, h2, rfl⟩ := h
  have hy : mapCoeffs τ 2 ((2 : R) • y + θ.prism K 1 (r • single circleEdge 1)) =
      (2 : R') • mapCoeffs τ 2 y + (θ.mapRing τ).prism K 1 (τ r • single circleEdge 1) := by
    rw [map_add, map_smulₛₗ, map_ofNat, mapCoeffs_prism, map_smulₛₗ, mapCoeffs_single, map_one]
  refine ⟨?_, hy ▸ ⟨twistedWithin_univ (R := R').ge trivial, ?_⟩, ?_⟩
  · rw [← boundary_mapCoeffs, h1, map_smulₛₗ, pushTwisted_single, mapCoeffs_single, map_one,
      pushTwisted_single]
  · show (θ.mapRing τ).boundary 1 _ = 0
    rw [← boundary_mapCoeffs, show θ.boundary 1 _ = 0 from h2.2, map_zero]
  · exact congrArg (relClass _ _ _ 2) (Subtype.ext hy)

end Canon.EdgeTwist
