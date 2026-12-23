import Canon.Lemmas.LatticeConjectures.LevinWen.General.Descent
import Canon.Lemmas.LatticeConjectures.LevinWen.General.LoopNetProduct
import Canon.Lemmas.LatticeConjectures.LevinWen.General.NormalisedGauge
import Canon.Lemmas.LatticeConjectures.LevinWen.General.RegionProjection
import Canon.Lemmas.LatticeConjectures.LevinWen.General.Vacuum

/-!
# The algebra of the projection of a region

The plaquette operators of a region and the agreement on its glued edges are commuting
idempotents, so their product absorbs each of them.

## Main results

* `LatticeConjectures.LevinWenNet.loopNet_vacuum_mul_self`
* `LatticeConjectures.LevinWenNet.regionProjection_mul_vacuum`, `vacuum_mul_regionProjection`
* `LatticeConjectures.LevinWenNet.regionProjection_mul_netPlaquette`
* `LatticeConjectures.LevinWenNet.regionProjection_apply_eq_zero_of_disagree`
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {dir : E → D}
  (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
include hΓ hdir

/-- Strings with the vacuum label are idempotent. -/
theorem loopNet_vacuum_mul_self {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) :
    loopNet T Γ dir W gl (fun _ => T.one) * loopNet T Γ dir W gl (fun _ => T.one) =
      loopNet T Γ dir W gl fun _ => T.one := by
  classical
  have h : loopNet T Γ dir W gl (fun _ => T.one) = Matrix.diagonal fun y =>
      if ∀ d ∈ gl, stateLabel Γ dir (y (Γ.vert (Γ.flip d))) (Γ.flip d) =
        stateLabel Γ dir (y (Γ.vert d)) d then 1 else 0 := by
    ext y' y
    rw [loopNet_vacuum_apply hdir hΓ hR, Matrix.diagonal_apply]
    by_cases hy : y' = y
    · subst hy
      simp
    · simp [hy]
  rw [h, Matrix.diagonal_mul_diagonal]
  congr 1
  funext y
  simp

variable [DecidableEq F]

/-- The plaquette operators of the faces of a region commute and are idempotent, and the vacuum
strings commute with their product. -/
theorem netPlaquette_factors (H : Finset F) :
    (∀ a ∈ H.toList.map (netPlaquette T Γ dir (regionVerts Γ H) (regionDarts Γ H)),
      ∀ b ∈ H.toList.map (netPlaquette T Γ dir (regionVerts Γ H) (regionDarts Γ H)),
        Commute a b) ∧
    (∀ a ∈ H.toList.map (netPlaquette T Γ dir (regionVerts Γ H) (regionDarts Γ H)),
      a * a = a ∧
        Commute a (loopNet T Γ dir (regionVerts Γ H) (regionDarts Γ H) fun _ => T.one)) := by
  have hp : ∀ {p}, p ∈ H.toList → ∀ d, Γ.face d = p → d ∈ regionDarts Γ H := fun hp d hd =>
    mem_regionDarts_of_mem Γ (Finset.mem_toList.1 hp) (Or.inl hd)
  have hK := isNormalisedGauge_bondGauge T
  refine ⟨fun a ha b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨p, hpH, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hb
    exact commute_netPlaquette hK hΓ hdir (isRegion_of_faces Γ H) (hp hpH)
  · obtain ⟨p, hpH, rfl⟩ := List.mem_map.1 ha
    exact ⟨netPlaquette_mul_self hK hΓ hdir (isRegion_of_faces Γ H) (hp hpH),
      commute_netPlaquette_vacuum hK hΓ hdir (isRegion_of_faces Γ H) (hp hpH)⟩

/-- The projection of a region absorbs the vacuum strings on the right. -/
theorem regionProjection_mul_vacuum (H : Finset F) :
    regionProjection T Γ dir H *
        loopNet T Γ dir (regionVerts Γ H) (regionDarts Γ H) (fun _ => T.one) =
      regionProjection T Γ dir H := by
  rw [regionProjection, mul_assoc, loopNet_vacuum_mul_self hΓ hdir (isRegion_of_faces Γ H)]

/-- The projection of a region absorbs the vacuum strings on the left. -/
theorem vacuum_mul_regionProjection (H : Finset F) :
    loopNet T Γ dir (regionVerts Γ H) (regionDarts Γ H) (fun _ => T.one) *
        regionProjection T Γ dir H =
      regionProjection T Γ dir H := by
  rw [regionProjection, ← mul_assoc,
    (Commute.list_prod_right _ _ fun b hb => ((netPlaquette_factors hΓ hdir H).2 b hb).2.symm).eq,
    mul_assoc,
    loopNet_vacuum_mul_self hΓ hdir (isRegion_of_faces Γ H)]

/-- The projection of a region absorbs the plaquette operator of each of its faces on the
right. -/
theorem regionProjection_mul_netPlaquette {H : Finset F} {p : F} (hp : p ∈ H) :
    regionProjection T Γ dir H * netPlaquette T Γ dir (regionVerts Γ H) (regionDarts Γ H) p =
      regionProjection T Γ dir H := by
  obtain ⟨hc, hf⟩ := netPlaquette_factors (T := T) hΓ hdir H
  have hmem := List.mem_map_of_mem
    (f := netPlaquette T Γ dir (regionVerts Γ H) (regionDarts Γ H)) (Finset.mem_toList.2 hp)
  rw [regionProjection, mul_assoc, ← (hf _ hmem).2.eq, ← mul_assoc,
    (list_prod_mul_of_mem hc (fun a ha => (hf a ha).1) hmem).1]

/-- The projection of a region kills the families of states that disagree on one of its
edges. -/
theorem regionProjection_apply_eq_zero_of_disagree {H : Finset F} {y : V → State T} {d : D}
    (hd : d ∈ regionDarts Γ H)
    (hne : regionLabel T Γ dir y (Γ.flip d) ≠ regionLabel T Γ dir y d) (y' : V → State T) :
    regionProjection T Γ dir H y' y = 0 :=
  regionProjection_apply_eq_zero (fun z => by
    rw [loopNet_vacuum_apply hdir hΓ (isRegion_of_faces Γ H), if_neg fun h => hne (h.2 d hd)]) y'

end LatticeConjectures.LevinWenNet
