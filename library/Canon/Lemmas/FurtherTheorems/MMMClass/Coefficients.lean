/-
The Mumford–Morita–Miller classes with other coefficients.
-/
import Canon.Lemmas.FurtherTheorems.MMMClass.Existence
import Canon.Lemmas.StableMappingClass.FibreIntegral.Coefficients

/-!
# The Mumford–Morita–Miller classes with other coefficients

The Euler class is given by a factor set of integers and the integral by a transfer, which may be
read with any coefficients.

## Main results

* `FurtherTheorems.MMMClass.IsEulerClass.exists_map`, `IsMMMClass.exists_map`: a homomorphism of
  coefficient rings carries some cocycle of the class to one of the class.
-/

open Set Function groupCohomology StableMappingClass
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.MMMClass

variable {k k' : Type} [CommRing k] [CommRing k'] (φ : k →+* k') {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S} {x : S}

/-- The Euler class with other coefficients. -/
theorem IsEulerClass.exists_map
    {e : groupCohomology (Rep.trivial k (Surface.Mod o ({x} : Set S)) k) 2}
    (he : IsEulerClass k o x e) :
    ∃ (z : cocycles (Rep.trivial k (Surface.Mod o ({x} : Set S)) k) 2)
      (z' : cocycles (Rep.trivial k' (Surface.Mod o ({x} : Set S)) k') 2),
      π _ 2 z = e ∧ IsEulerClass k' o x (π _ 2 z') ∧
        ∀ y, iCocycles _ 2 z' y = φ (iCocycles _ 2 z y) := by
  obtain ⟨S₁, i₁, i₂, i₃, o₁, f, cap, t, hf, hx, hcap, ht, hs, hc, hfin, hk, s, c, z, hs', hc', hz,
    rfl⟩ := he
  obtain ⟨z', hz'⟩ := exists_cocycle_map φ z
  exact ⟨z, z', rfl, ⟨S₁, i₁, i₂, i₃, o₁, f, cap, t, hf, hx, hcap, ht, hs, hc, hfin, hk, s, c, z',
    hs', hc', fun y => by rw [hz', hz, map_intCast], rfl⟩, hz'⟩

/-- The powers of a cochain with other coefficients. -/
theorem map_powCochain {G : Type} (f : (Fin 2 → G) → k) :
    ∀ i y, powCochain (fun y => φ (f y)) i y = φ (powCochain f i y)
  | 0, _ => rfl
  | i + 1, y => by
    change powCochain (fun y => φ (f y)) i _ * φ (f _) = φ (powCochain f i _ * f _)
    rw [map_powCochain f i, map_mul]

/-- **The Mumford–Morita–Miller classes with other coefficients** are the images of the classes: a
homomorphism of coefficient rings carries some cocycle of the one to a cocycle of the other. -/
theorem IsMMMClass.exists_map [IsDomain k] [CharZero k] [IsDomain k'] [CharZero k'] {i : ℕ}
    {κ : groupCohomology (Rep.trivial k (Surface.Mod o (∅ : Set S)) k) (2 * i)}
    {κ' : groupCohomology (Rep.trivial k' (Surface.Mod o (∅ : Set S)) k') (2 * i)}
    (h : IsMMMClass k o i κ) (h' : IsMMMClass k' o i κ') :
    ∃ (z : cocycles (Rep.trivial k (Surface.Mod o (∅ : Set S)) k) (2 * i))
      (z' : cocycles (Rep.trivial k' (Surface.Mod o (∅ : Set S)) k') (2 * i)),
      π _ (2 * i) z = κ ∧ π _ (2 * i) z' = κ' ∧
        ∀ y, iCocycles _ (2 * i) z' y = φ (iCocycles _ (2 * i) z y) := by
  obtain ⟨g, x, e, T, hg, hS, he, hv, -, -, hT⟩ := h
  have := hS.t2Space
  have := hS.connectedSpace
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨z, z', rfl, he', hz⟩ := he.exists_map φ
  -- the class at the same point with the other coefficients
  obtain ⟨κ₂, ⟨T', hv', hT'⟩, -⟩ := he'.existsUnique_integral hS hg (cupPow (π _ 2 z') i)
  obtain rfl : κ₂ = κ' := (existsUnique_isMMMClass k' hS hg o i).unique
    ⟨g, x, _, T', hg, hS, he', hv', hT'⟩ h'
  -- the cocycle of the power evaluated on the transfer
  obtain ⟨f, hf, hfv⟩ := exists_powCocycle z i
  obtain ⟨f', hf', hfv'⟩ := exists_powCocycle z' i
  obtain ⟨w, hw⟩ := exists_cocycle_pullCochain (forgetMarked o ({x} : Set S))
    (hT.1.transferHom_comm (2 * i)) f
  rw [pullCochain_transferHom] at hw
  obtain ⟨w', hw'⟩ := exists_cocycle_map φ w
  obtain ⟨ρ, -⟩ := he'.exists_fibre hS hg
  refine ⟨w, w', IsTransferIntegral.unique ⟨hT.1, f, w, hf, rfl, congrFun hw⟩ hT,
    IsTransferIntegral.eq_of_isFibreValue (forgetMarked_singleton_surjective o x)
      (by omega : 1 ≤ g) ρ (two_sub_ne_zero hg) (T := fun n y => mapCoeff _ _ φ (n + 2) (T n y)) ?_
      hv' ⟨hT.1.mapCoeff φ, f', w', hf', rfl, fun y => ?_⟩ hT'.2.2, hw'⟩
  · refine ⟨by rw [fibreBoundary_mapCoeff, hv.1, map_zero], z', rfl, ?_⟩
    rw [show iCocycles _ 2 z' = _ from funext hz, chainEval_mapCoeff,
      IsFibreValue.unique ⟨hv.1, z, rfl, rfl⟩ hv, map_sub, map_mul, map_ofNat, map_natCast]
  · rw [hw', hfv', show iCocycles _ 2 z' = _ from funext hz,
      show powCochain (fun y => φ (iCocycles _ 2 z y)) i = _ from funext (map_powCochain φ _ i),
      chainEval_mapCoeff, ← hfv]
    exact congrArg φ (congrFun hw y)

end FurtherTheorems.MMMClass

end
