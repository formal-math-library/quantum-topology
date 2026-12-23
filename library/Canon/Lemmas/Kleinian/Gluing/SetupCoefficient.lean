/-
The coefficient against which one step of gluing loses mass.
-/
import Canon.Lemmas.Kleinian.Gluing.AlignedCoefficient
import Canon.Lemmas.Kleinian.Gluing.GluingOperator

/-!
# The coefficient of one step

Let `z` be glued from `x` and let `φ` be a family of differentials on the domains of `z`.  On each
domain of `x` the phase of the image of `φ` is a coefficient invariant under the deformed group.
The losses against it of the forms carried from the discs add up to exactly the mass lost by the
operator, so a step of small loss is one in which every disc has small loss against an invariant
coefficient.

## Main results

* `Kleinian.Gluing.Setup.IsGlued.exists_stepCoefficient`: the coefficient.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning Kleinian.PoincareSeries
  Kleinian.QuadraticDifferential

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J} (hS : S.IsValid)

/-- **The coefficient of one step.**  There is an invariant coefficient on each domain of `x`
against which the forms carried from the discs lose in all what the operator loses. -/
theorem IsGlued.exists_stepCoefficient [Fintype I] [Fintype J]
    {x z : ∀ i, Deformation (S.frame i)} (hz : S.IsGlued x z) {F G : I → Set ℂ}
    (hF : ∀ i, IsTiling (fun b : (x i).deformedGroup => planeMap b) (x i).domain (F i))
    (hG : ∀ i, IsTiling (fun b : (z i).deformedGroup => planeMap b) (z i).domain (G i))
    {φ : I → ℂ → ℂ}
    (hφ : ∀ i, φ i ∈ invariantDifferentials (fun b : (z i).deformedGroup => planeMap b)
      (z i).domain (G i)) :
    ∃ μ : I → ℂ → ℂ, (∀ k, Measurable (μ k)) ∧ (∀ k w, ‖μ k w‖ ≤ 1) ∧
      (∀ k, ∀ g : SL(2, ℂ),
        (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ (x k).deformedGroup →
          μ k =ᵐ[volume] beltramiPullback g (μ k)) ∧
      (∀ k, ∀ a : (x k).deformedGroup, ∀ᵐ w, w ∈ (x k).domain →
        μ k (planeMap a w) * conj (deriv (planeMap a) w) = μ k w * deriv (planeMap a) w) ∧
      ∑ j, ∫⁻ w in (hz.discTransfer hS (j := j) rfl).targetSet (F (S.piece (S.τ j))),
          ENNReal.ofReal (‖(hz.discTransfer hS (j := j) rfl).pulled (φ (S.piece j)) w‖ -
            (μ (S.piece (S.τ j)) w *
              (hz.discTransfer hS (j := j) rfl).pulled (φ (S.piece j)) w).re) ≤
        ENNReal.ofReal (∑ i, mass (φ i) (G i) - ∑ k, mass (hz.glueSeries hS φ k) (F k)) := by
  classical
  have := fun i => hS.countable i
  have := fun i => (x i).countable_deformedGroup
  have := fun i => (z i).countable_deformedGroup
  have hmem := fun k => hz.glueSeries_mem hS hF hG hφ k
  choose μ hμm hμb hμg hμa hμl using fun k => exists_aligned_coefficient (G := (x k).deformedGroup)
    (hF k).isOpen
    (fun a ha w hw => ⟨_, mem_domain_planeMap ⟨a, ha⟩ hw,
      (coe_planeMap_deformedGroup ⟨a, ha⟩ hw).symm⟩)
    (hmem k).1.continuousOn (fun a ha w hw => (hmem k).2.2.1 ⟨a, ha⟩ w hw)
  refine ⟨μ, hμm, hμb, hμg, fun k a => (hμa k a a.2).mono fun w hw _ => hw, ?_⟩
  have hnonneg : ∀ j, 0 ≤ ∫ w in (hz.discTransfer hS (j := j) rfl).targetSet
      (F (S.piece (S.τ j))), defect (hz.glueSeries hS φ (S.piece (S.τ j)))
        ((hz.discTransfer hS (j := j) rfl).pulled (φ (S.piece j))) w := fun j =>
    setIntegral_defect_nonneg _ _ _
  have hloss : ∀ j, ∫⁻ w in (hz.discTransfer hS (j := j) rfl).targetSet (F (S.piece (S.τ j))),
      ENNReal.ofReal (‖(hz.discTransfer hS (j := j) rfl).pulled (φ (S.piece j)) w‖ -
        (μ (S.piece (S.τ j)) w *
          (hz.discTransfer hS (j := j) rfl).pulled (φ (S.piece j)) w).re) =
      ENNReal.ofReal (∫ w in (hz.discTransfer hS (j := j) rfl).targetSet (F (S.piece (S.τ j))),
        defect (hz.glueSeries hS φ (S.piece (S.τ j)))
          ((hz.discTransfer hS (j := j) rfl).pulled (φ (S.piece j))) w) := fun j => by
    set d := hz.discTransfer hS (j := j) rfl
    have hX := d.isTiling_target (hF (S.piece (S.τ j)))
    exact hμl _ _ _ hX.measurableSet (hX.subset.trans d.target_subset)
      (d.integrableOn_pulled (hG _) (hF _) (hφ _) (integrableOn_discSet hS hG hφ j))
  simp only [hloss]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hnonneg j]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hk : ∀ k, ∑ j : {j // S.piece (S.τ j) = k},
      ∫ w in (hz.discTransfer hS (j := (j : J)) rfl).targetSet (F (S.piece (S.τ j))),
        defect (hz.glueSeries hS φ (S.piece (S.τ j)))
          ((hz.discTransfer hS (j := (j : J)) rfl).pulled (φ (S.piece j))) w =
      ∑ j : {j // S.piece (S.τ j) = k}, mass (φ (S.piece j))
          (S.discSet j (z (S.piece j)) (G (S.piece j))) -
        mass (hz.glueSeries hS φ k) (F k) := fun k => by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (sum_setIntegral_defect_series (fun j : {j // S.piece (S.τ j) = k} =>
        hz.discTransfer hS j.2) (fun j => hG _) (hF k) (fun j => hφ _)
        fun j => integrableOn_discSet hS hG hφ j)
    obtain ⟨j, rfl⟩ := j
    rfl
  rw [← Fintype.sum_fiberwise (fun j => S.piece (S.τ j)), Finset.sum_congr rfl fun k _ => hk k,
    Finset.sum_sub_distrib, Fintype.sum_fiberwise (fun j => S.piece (S.τ j)) fun j =>
      mass (φ (S.piece j)) (S.discSet j (z (S.piece j)) (G (S.piece j))),
    sum_mass_discSet hS hG hφ]

end Kleinian.Gluing.Setup
