import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.CoreSection
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.MirrorSphere
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Spheres

/-!
# The region near the double locus over three close points

The points `-η`, `0`, `η` replace the point `0` of a configuration of the smaller slice.  Near the
double locus the fibre of the larger slice has the coordinates `coreChart`.

## Main definitions

* `SeidelSmith.IsClusterRegion`: an open set with these coordinates.
* `SeidelSmith.IsClusterMatrix`, `SeidelSmith.LiesInRegion`: the sphere bundles in coordinates.

## Main results

* `SeidelSmith.coreChart_mem_fibre_iff`: the equations of the fibre in coordinates.
-/

open Function Matrix Polynomial FurtherProofs.SeidelSmith Set SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {i : Fin n} {Q : Slice n}

/-- The matrices of the spheres over the projection `P`: those in the definition of
`clusterSphere`. -/
def IsClusterMatrix (ε η : ℝ) (P m : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ (a : ℝ) (b : Matrix (Fin 2) (Fin 2) ℂ), ε * a ∈ Icc (-η) 0 ∧ P * b * (1 - P) = b ∧
    ε • (blockAdjoint P b * b) = (a * (a ^ 2 - η ^ 2)) • (1 - P) ∧
    m = a • (1 - P) + (a ^ 2 - η ^ 2) • P + b + ε • blockAdjoint P b

/-- The coordinates near the double locus on the open set `O`: `G` is a smooth inverse of the chart
and takes points of the fibres over `-η`, `0`, `η` to points over the fibre of the smaller slice. -/
structure IsClusterRegion (i : Fin n) (O : Set (Slice (n + 1)))
    (G : Slice (n + 1) → Slice n × Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  isOpen : IsOpen O
  contDiffOn : ContDiffOn ℝ ∞ G O
  differentiableOn : DifferentiableOn ℂ G O
  coreChart_apply : ∀ y ∈ O, coreChart i (G y) = y
  mem_fibre : ∀ η : ℝ, ∀ y ∈ O ∩ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)),
    (G y).1 ∈ fibre n (withPoint i 0)

/-- The sphere bundle lies in the region, and its points have the expected coordinates. -/
def LiesInRegion (i : Fin n) (O : Set (Slice (n + 1)))
    (G : Slice (n + 1) → Slice n × Matrix (Fin 2) (Fin 2) ℂ) (ε η : ℝ) (A : Set (Slice n)) : Prop :=
  ∀ y ∈ clusterSphere i ε η A, y ∈ O ∧ (G y).1 ∈ A ∧
    IsClusterMatrix ε η (coreProjection i (G y).1) (G y).2

/-- The coordinates of the points of the sphere bundles. -/
theorem mem_clusterSphere_iff {ε η : ℝ} {A : Set (Slice n)} {y : Slice (n + 1)} :
    y ∈ clusterSphere i ε η A ↔ ∃ Q ∈ A, ∃ m, IsClusterMatrix ε η (coreProjection i Q) m ∧
      y = coreChart i (Q, m) := by
  constructor
  · rintro ⟨Q, hQ, a, b, ha, hb, hab, rfl⟩
    exact ⟨Q, hQ, _, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
  · rintro ⟨Q, hQ, m, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    exact ⟨Q, hQ, a, b, ha, hb, hab, rfl⟩

/-- The point of index `i` is zero. -/
theorem withPoint_self (i : Fin n) (w : ℂ) : withPoint i w ⟨i.val, by omega⟩ = w :=
  update_self ..

/-- The projections have rank one. -/
theorem coreProjection_spec (hi : Injective (withPoint i 0)) (hQ : Q ∈ fibre n (withPoint i 0)) :
    (coreProjection i Q).trace = 1 ∧ (coreProjection i Q).det = 0 := by
  have h1 := det_shifted_eq_mul (by have := i.2; omega) hQ ⟨i.val, by omega⟩
  have h2 := rootWeight_mul_eval hi (k₀ := ⟨i.val, by omega⟩)
  rw [withPoint_self, zero_add] at h1 h2
  exact ⟨trace_kernelProjection h1 h2, det_kernelProjection h1⟩

/-- The polynomial of the points `-η`, `0`, `η` and the others. -/
theorem prod_closePoints (i : Fin n) (η : ℝ) :
    ∏ k, (X - C (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ) k)) =
      (X ^ 3 - C ((η : ℂ) ^ 2) * X) *
        ∏ k ∈ Finset.univ.erase ⟨i.val, by omega⟩, (X - C (withPoint i 0 k)) := by
  have h : ∀ k ∈ Finset.univ.erase (⟨i.val, by omega⟩ : Fin (2 * n)),
      X - C (withPoint i (-η : ℂ) k) = X - C (withPoint i 0 k) := fun k hk => by
    rw [withPoint, withPoint, update_of_ne (Finset.ne_of_mem_erase hk),
      update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [prod_insertPair fun w => X - C w, ← Finset.mul_prod_erase _ _
    (Finset.mem_univ (⟨i.val, by omega⟩ : Fin (2 * n))), withPoint_self, Finset.prod_congr rfl h]
  simp only [C_0, C_neg, C_pow]
  ring

/-- **The equations of the fibre** in coordinates. -/
theorem coreChart_mem_fibre_iff (hi : Injective (withPoint i 0)) {η : ℝ}
    (hQ : Q ∈ fibre n (withPoint i 0)) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    coreChart i (Q, m) ∈ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) ↔
      (coreProjection i Q * m).trace = ((1 - coreProjection i Q) * m).trace ^ 2 - (η : ℂ) ^ 2 ∧
        m.det = 0 :=
  cubicChart_mem_fibre_iff (by have := i.2; omega) hi (withPoint_self i 0) hQ rfl
    (prod_closePoints i η) m

end SeidelSmith
