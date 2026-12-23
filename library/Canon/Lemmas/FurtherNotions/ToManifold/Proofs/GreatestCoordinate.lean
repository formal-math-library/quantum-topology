/-
The greatest coordinate of a point of a gluing is linear on the second subdivision.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineRealisation
import Canon.Lemmas.Topology.TetrahedralGluing.CornerCut

/-!
# The greatest coordinate in the second subdivision

On a simplex of the barycentric subdivision of a tetrahedron one coordinate is the greatest.  So
the greatest coordinate of a point is a linear function of its weights at the vertices of the
second subdivision.

## Main results

* `FurtherNotions.ToManifold.exists_linearMap_secondWeights`
-/

open Equiv Finset Canon.BarycentricChamber TetrahedralGluing

noncomputable section

namespace FurtherNotions.ToManifold

/-- The mean of `1 / (k + 1)` over some labels. -/
def meanHeight (s : Finset (Fin 4)) : ℝ :=
  (∑ k ∈ s, (1 : ℝ) / ((k : ℕ) + 1)) / s.card

/-- The means over the cells of a flag weigh the centred coordinates to a sum over the labels. -/
theorem sum_toCentred_mul_meanHeight (z : Fin 4 → ℝ) (ρ : Perm (Fin 4)) :
    ∑ i, toCentred (z ∘ ρ) i * meanHeight (cellLabels ρ i) = ∑ k, z k * (1 / ((k : ℕ) + 1)) := by
  have hsum : ∀ i, meanHeight (cellLabels ρ i) =
      (∑ k, if k ≤ i then (1 : ℝ) / ((ρ k : ℕ) + 1) else 0) / (univ.filter (· ≤ i)).card := by
    intro i
    rw [meanHeight, cellLabels, sum_image fun _ _ _ _ h => ρ.injective h,
      card_image_of_injective _ ρ.injective, sum_filter]
  have hcard : ∀ i : Fin 4, (univ.filter (· ≤ i)).card = i + 1 := by decide
  have hall : ∑ k, z (ρ k) * (1 / ((ρ k : ℕ) + 1)) = ∑ k, z k * (1 / ((k : ℕ) + 1)) :=
    Equiv.sum_comp ρ fun k => z k * (1 / ((k : ℕ) + 1))
  rw [← hall]
  simp only [hsum, hcard, Fin.sum_univ_four]
  have h01 : ¬(1 : Fin 4) ≤ 0 := by decide
  simp [toCentred, h01]
  ring

/-- The height over all vertices is the first of the sorted coordinates. -/
theorem rootHeight_univ_eq {σ : Type} (K : TetrahedralGluing σ) (t : σ) (y : stdSimplex ℝ (Fin 4))
    {π : Perm (Fin 4)} (hπ : Antitone ((y : Fin 4 → ℝ) ∘ π)) :
    K.rootHeight Set.univ (Quot.mk _ ⟨t, y⟩) = y (π 0) := by
  classical
  refine le_antisymm ((K.pieceHeight_le_iff Set.univ ⟨t, y⟩ (y.2.1 _)).2 fun a _ => ?_) ?_
  · exact (congrArg (y : Fin 4 → ℝ) (π.apply_symm_apply a)).ge.trans (hπ (Fin.zero_le (π.symm a)))
  · exact (if_pos trivial).symm.le.trans (le_sup' (fun b =>
      if K.AtRoot Set.univ t b then (y : Fin 4 → ℝ) b else 0) (mem_univ (π 0)))

variable {σ : Type} (K : TetrahedralGluing σ) [DecidableEq (secondSubdivision K).Vertices]
  [Fintype (secondSubdivision K).Vertices]

/-- **The greatest coordinate is linear** in the weights at the vertices of the second
subdivision. -/
theorem exists_linearMap_secondWeights :
    ∃ l : ((secondSubdivision K).Vertices → ℝ) →ₗ[ℝ] ℝ,
      ∀ z, l (K.secondWeights z) = K.rootHeight Set.univ z := by
  have hrep : ∀ v : (secondSubdivision K).Vertices,
      ∃ x : ((σ × Perm (Fin 4)) × Perm (Fin 4)) × Fin 4,
        (secondSubdivision K).cornerVertex x = v := fun v => by
    obtain ⟨c, hc⟩ := exists_cornerClass v.2
    exact ⟨c, Subtype.ext hc⟩
  choose r hr using hrep
  refine ⟨∑ v, meanHeight (cellLabels (r v).1.2 (r v).2) • LinearMap.proj v, fun z => ?_⟩
  obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep z
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_chamber (y : Fin 4 → ℝ)
  have hc : ∀ i, meanHeight
      (cellLabels (r ((secondSubdivision K).cornerVertex (((t, π), ρ), i))).1.2
        (r ((secondSubdivision K).cornerVertex (((t, π), ρ), i))).2) =
      meanHeight (cellLabels ρ i) := fun i => by
    obtain ⟨h1, h2⟩ := (subdivision K).cellLabels_eq (fun _ => rfl)
      ((subdivision K).cornerVertex_eq_iff.1 (hr _))
    rw [h2, h1]
  rw [K.secondWeights_mk t y hπ hρ, rootHeight_univ_eq K t y hπ]
  have h0 : ∑ k, toCentred ((y : Fin 4 → ℝ) ∘ π) k * (1 / ((k : ℕ) + 1)) = y (π 0) := by
    simp [toCentred, Fin.sum_univ_four]
    ring
  refine Eq.trans ?_ ((sum_toCentred_mul_meanHeight _ ρ).trans h0)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    chamberWeights_apply, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq, if_pos (mem_univ _), hc, mul_comm]

end FurtherNotions.ToManifold
