/-
The diagonal of the one-forms with one pole and the normalised projective connection.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Variation
import Canon.Lemmas.FurtherNotions.Ghost.OneCurve

/-!
# The connection form of the ghosts and the projective connection

The one-forms with one pole and without periods on a Lagrangian subgroup are orthogonal to the
functions, and the sum of their diagonal coefficients against the expansions of a vector field is a
sixth of the sum of the residues of the normalised projective connection against these.

## Main results

* `FurtherNotions.Ghost.exists_secondKind_sum_eq`: such one-forms for the normalised connection.
-/

open Set BordismB FarTopology.ConformalBlocks
open FarTopology.ConformalBlocks.Connection (residueSum)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Ghost

variable {S : MarkedSurface} {m : ℕ}
  {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)}

/-- **The normalised one-forms of the second kind** at the points of a curve, orthogonal to the
functions, and their diagonal as residues of the normalised projective connection. -/
theorem exists_secondKind_sum_eq [DecidableEq (PointIndex S m)] {c : PointedCurve S m}
    {σ : PointIndex S m → LaurentSeries ℂ} (hσ : IsNormalisedConnectionAt c σ L) :
    ∃ (η : PointIndex S m → ℕ → CovectorField S.surface.carrier)
      (C : PointIndex S m → ℕ → PointIndex S m → LaurentSeries ℂ),
      (∀ i r, letI := c.complexStructure.chartedSpace
        IsHolomorphicFormOn (η i r) {c.point i}ᶜ ∧
          HasZeroPeriods S.surface (η i r) {c.point i}ᶜ L) ∧
      (∀ i r j, IsFormExpansion (η i r) (c.insertion.coord j) (C i r j)) ∧
      (∀ i r j, ∀ k : ℤ, k < 0 →
        (C i r j).coeff k = if j = i ∧ k = -((r : ℤ) + 2) then 1 else 0) ∧
      (∀ i r, ∀ f ∈ c.insertion.expansions, residueSum f (C i r) = 0) ∧
      ∀ (ℓ : PointIndex S m → LaurentSeries ℂ) (M : ℕ),
        (∀ i, ∀ k < -(M : ℤ), (ℓ i).coeff k = 0) →
          ∑ i, ∑ r ∈ Finset.range M, ∑ k ∈ Finset.range M,
            ((r : ℂ) + 1) * (ℓ i).coeff (-((k : ℤ) + r + 1)) * (C i r i).coeff k =
              1 / 6 * ∑ i, (σ i * ℓ i).coeff (-1) := by
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  obtain ⟨η, C, -, hη, hexp, hpol, hdiag⟩ := exists_secondKindData hσ
  refine ⟨η, C, hη, hexp, hpol, fun i r f hf => ?_, fun ℓ M hM => ?_⟩
  · have hsub : (range P.point)ᶜ ⊆ {P.point i}ᶜ :=
      compl_subset_compl.2 (singleton_subset_iff.2 (mem_range_self i))
    exact residueSum_eq_zero_of_mem_expansions P c.complexStructure.hasRegularCharts
      (fun e he => ((hη i r).1 e he).imp fun _ h => ⟨h.1.mono (image_mono
        (inter_subset_inter_right _ hsub)), fun x hx => h.2 x ⟨hx.1, hsub hx.2⟩⟩) (hexp i r) hf
  · have h0 : ∀ i, ∀ k < 0, (σ i).coeff k = 0 := fun i => by
      obtain ⟨-, -, -, -, h, -⟩ := hσ i
      exact h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Connection.coeff_mul_eq_sum_table (h0 i) (hM i) (hdiag i), ← mul_assoc,
      show (1 / 6 : ℂ) * 6 = 1 by norm_num, one_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show -((k : ℤ) + r + 1) = -1 - (r + k) by ring]
    ring

end FurtherNotions.Ghost

end
