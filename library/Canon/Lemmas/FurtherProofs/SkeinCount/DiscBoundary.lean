/-
The boundary of a disc in a subset with a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereGenerator
import Canon.Lemmas.SkeinCount.DiscTurn

/-!
# The boundary of a disc

## Main result

* `SkeinCount.turn_boundary_discClass`: the boundary of a disc turns as often as its boundary curve.
-/

open AlgebraicTopology JHolomorphic Metric Set SkeinsOnBranes

noncomputable section

namespace SkeinCount

variable {Y : Type} [TopologicalSpace Y] {L : Set Y} {u v : ℂ → Y}

/-- The class of a disc depends on its values on the closed disc only. -/
theorem discClass_congr (hu : ContinuousOn u (closedBall 0 1)) (hL : MapsTo u (sphere 0 1) L)
    (h : EqOn u v (closedBall 0 1)) : discClass L u = discClass L v := by
  rw [discClass_eq_relativeClass hu hL, discClass_eq_relativeClass (hu.congr h.symm)
    (hL.congr (h.mono sphere_subset_closedBall))]
  congr 2
  exact ContinuousMap.ext fun t => h (discSimplex_mem_closedBall t)

/-- **The boundary of a disc.**  If the boundary values of the disc go to `z ^ n` under the map `ψ`
to the circle, then its boundary turns `n` times. -/
theorem turn_boundary_discClass (hu : ContinuousOn u (closedBall 0 1))
    (hL : MapsTo u (sphere 0 1) L) (ψ : C(L, Circle)) {n : ℤ}
    (h : ∀ (z : ℂ) (hz : z ∈ sphere 0 1), (ψ ⟨u z, hL hz⟩ : ℂ) = z ^ n) :
    turn ψ ((relativeHomology.boundary ℤ univ L (subset_univ L) 1).hom (discClass L u)) =
      2 * Real.pi * n := by
  let R : Set ℂ := {z | 1 ≤ ‖z‖}
  have hR : MapsTo (ContinuousMap.id ℂ) R {0}ᶜ := fun z hz => norm_pos_iff.1 (one_pos.trans_le hz)
  have hmax : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => one_pos.trans_le (le_max_left _ _)
  let r : C(ℂ, ℂ) := ⟨fun z => (max 1 ‖z‖)⁻¹ • z,
    ((continuous_const.max continuous_norm).inv₀ fun z => (hmax z).ne').smul continuous_id⟩
  have hr : ∀ z, r z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff]
    show ‖(max 1 ‖z‖)⁻¹ • z‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hmax z).le, inv_mul_le_iff₀ (hmax z), mul_one]
    exact le_max_right _ _
  have hr1 : ∀ z ∈ R, r z = z / (‖z‖ : ℂ) := fun z hz => by
    show (max 1 ‖z‖)⁻¹ • z = _
    rw [max_eq_right hz, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  have hrR : ∀ z ∈ R, r z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    rw [hr1 z hz, mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (one_pos.trans_le hz).ne']
  let U : C(ℂ, Y) := ⟨u ∘ r, hu.comp_continuous r.continuous hr⟩
  have hU : MapsTo U R L := fun z hz => hL (hrR z hz)
  have hRs : MapsTo (fun z : ℂ => z) (sphere 0 1) R := fun z hz =>
    (mem_sphere_zero_iff_norm.1 hz).ge
  let x := discClass R fun z => z
  have h1 : (relativeHomology.map ℤ U (subset_univ R) (subset_univ L) (mapsTo_univ _ _) hU 2).hom
      x = discClass L u := by
    refine (map_discClass U hU continuousOn_id hRs).trans
      (discClass_congr hu hL fun z hz => ?_).symm
    show u z = u ((max 1 ‖z‖)⁻¹ • z)
    rw [max_eq_left (mem_closedBall_zero_iff.1 hz), inv_one, one_smul]
  have h2 : (relativeHomology.map ℤ (ContinuousMap.id ℂ) (subset_univ R) (subset_univ _)
      (mapsTo_univ _ _) hR 2).hom x = discClass {0}ᶜ fun z => z :=
    map_discClass _ hR continuousOn_id hRs
  have h3 : ψ.comp (restrictPair U hU) = (direction.comp (restrictPair _ hR)) ^ n := by
    refine ContinuousMap.ext fun z => Circle.ext ((h (r z) (hrR z z.2)).trans ?_)
    rw [hr1 z z.2]
    rfl
  have hn : ∀ {Z : Type} [TopologicalSpace Z] {K : Set Z} (f : C(ℂ, Z)) (hf : MapsTo f R K)
      (φ : C(K, Circle)), turn φ ((relativeHomology.boundary ℤ univ K (subset_univ K) 1).hom
        ((relativeHomology.map ℤ f (subset_univ R) (subset_univ K) (mapsTo_univ _ _) hf 2).hom x)) =
      turn (φ.comp (restrictPair f hf))
        ((relativeHomology.boundary ℤ univ R (subset_univ R) 1).hom x) := fun f hf φ => by
    rw [← turn_map]
    exact congrArg (fun g => turn φ (g.hom x)) (relativeHomology.boundary_naturality ℤ f
      (subset_univ R) (subset_univ _) (mapsTo_univ _ _) hf 1).symm
  rw [← h1, hn U hU ψ, h3, turn_zpow, ← hn _ hR direction, h2]
  exact (congrArg ((n : ℝ) * ·) turn_boundary_discClass_id).trans (mul_comm _ _)

end SkeinCount
