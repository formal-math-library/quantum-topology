/-
The rotations of a quasi-local algebra by on-site charges with integer eigenvalues.
-/
import Canon.Lemmas.Quantum.CommutingProjector.Charge
import Canon.Lemmas.Quantum.Lattice.CommutingDynamics
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Quantum.Lattice.KuboHall

/-!
# The `U(1)` action of on-site charges

Self-adjoint on-site charges are the terms of an interaction of range zero, so they have a
dynamics: on the elements of a volume `X` it is the conjugation by `exp (i φ Q_X)`.  When their
eigenvalues are integers it has the period `2π`.

* `FurtherTheory.exists_chargeAction`: the action.
-/

open Filter Topology LatticeDynamics
open Quantum.Lattice

namespace FurtherTheory

variable {V : Type*} [DecidableEq V] [Countable V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- On-site self-adjoint charges with integer eigenvalues act by a periodic group of
automorphisms, on the elements of a volume the conjugation by the exponential of its charge. -/
theorem exists_chargeAction (hι : IsQuasiLocalAlgebra d ι) {Q : ∀ j : V, VolumeOp d {j}}
    (hsa : ∀ j, IsSelfAdjoint (Q j)) (hz : ∀ j, ∀ z ∈ spectrum ℂ (Q j), ∃ n : ℤ, z = n) :
    ∃ ρ : ℝ → (A ≃⋆ₐ[ℂ] A), IsChargeAction hι Q ρ := by
  classical
  -- the charges as an interaction
  set Φ : ∀ X : Finset V, VolumeOp d X := fun X =>
    ∑ j : X, if X = {(j : V)} then includeOp (Finset.singleton_subset_iff.2 j.2) (Q j) else 0
    with hΦdef
  have happ : ∀ Y, ι Y (Φ Y) = ∑ j ∈ Y, if Y = {j} then ι {j} (Q j) else 0 := fun Y => by
    rw [hΦdef, map_sum, ← Finset.sum_coe_sort Y]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact hι.apply_includeOp _ _
    · exact map_zero _
  have hrange : ∀ X Y : Finset V, ¬ Disjoint Y X → ¬ Y ⊆ X → Φ Y = 0 := fun X Y hd hY => by
    refine Finset.sum_eq_zero fun j _ => if_neg fun h => ?_
    rw [h] at hd hY
    simp_all
  have hcc : ∀ i j : V, Commute (ι {i} (Q i)) (ι {j} (Q j)) := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · exact Commute.refl _
    · exact hι.commute_apply (Finset.disjoint_singleton.2 h) _ _
  have hc : ∀ X Y, Commute (ι X (Φ X)) (ι Y (Φ Y)) := fun X Y => by
    rw [happ, happ]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
    split_ifs
    exacts [hcc i j, Commute.zero_right _, Commute.zero_left _, Commute.zero_left _]
  have hΦsa : ∀ X, IsSelfAdjoint (Φ X) := fun X => by
    refine hι.injective X ?_
    show ι X (star (Φ X)) = ι X (Φ X)
    rw [map_star, happ, star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact ((hsa j).map (ι {j})).star_eq
    · exact star_zero _
  have hH : ∀ X, ι X (volumeHamiltonian Φ X) = regionCharge hι Q X := fun X => by
    rw [hι.apply_volumeHamiltonian, regionCharge]
    calc ∑ Y ∈ X.powerset, ι Y (Φ Y)
        = ∑ Y ∈ X.powerset, ∑ j ∈ X, if Y = {j} then ι {j} (Q j) else 0 := by
          refine Finset.sum_congr rfl fun Y hY => ?_
          rw [happ]
          refine Finset.sum_subset (Finset.mem_powerset.1 hY) fun j _ hj => if_neg fun h => hj ?_
          simp [h]
      _ = ∑ j ∈ X, ι {j} (Q j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.sum_ite_eq', if_pos (Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hj))]
  obtain ⟨τ, hτ⟩ := hι.exists_isDynamics hc (fun X => ⟨X, hrange X⟩) hΦsa
  have hform : ∀ (φ : ℝ) (X : Finset V) (a : VolumeOp d X),
      τ φ (ι X a) = NormedSpace.exp ((Complex.I * φ) • regionCharge hι Q X) * ι X a *
        NormedSpace.exp (-((Complex.I * φ) • regionCharge hι Q X)) := fun φ X a => by
    rw [← hH X]
    exact tendsto_nhds_unique (hτ.tendsto φ X a)
      (hι.tendsto_heisenberg_volumeHamiltonian hc (hrange X) a φ)
  have hone : ∀ X : Finset V,
      NormedSpace.exp ((Complex.I * (2 * Real.pi : ℝ)) • regionCharge hι Q X) = 1 := fun X => by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    induction X using Finset.induction_on with
    | empty => simp [regionCharge]
    | @insert i s hi ih =>
      rw [regionCharge, Finset.sum_insert hi, smul_add, NormedSpace.exp_add_of_commute,
        CommutingProjector.exp_two_pi_eq_one ((hsa i).map (ι {i}))
          (fun z hz' => hz i z (AlgHom.spectrum_apply_subset (ι {i}) (Q i) hz')), one_mul]
      · exact ih
      · exact ((Commute.sum_right _ _ _ fun j _ => hcc i j).smul_left _).smul_right _
  refine ⟨τ, hsa, hz, hτ.apply_add, fun φ => ?_, hform⟩
  refine congrFun (Continuous.ext_on hι.dense
    ((StarAlgEquiv.isometry (τ (φ + 2 * Real.pi))).continuous)
    (StarAlgEquiv.isometry (τ φ)).continuous fun x hx => ?_)
  obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hx
  have hX := hone X
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [hform, hform, Complex.ofReal_add, mul_add, add_smul, neg_add,
    NormedSpace.exp_add_of_commute ((Commute.refl _).smul_left _ |>.smul_right _), hX, mul_one,
    NormedSpace.exp_add_of_commute
      (((Commute.refl _).smul_left _).smul_right _ |>.neg_left.neg_right)]
  have hi :
      NormedSpace.exp (-((Complex.I * ((2 * Real.pi : ℝ) : ℂ)) • regionCharge hι Q X)) = 1 := by
    have h := NormedSpace.exp_add_of_commute
      (Commute.refl ((Complex.I * ((2 * Real.pi : ℝ) : ℂ)) • regionCharge hι Q X)).neg_right
    rw [add_neg_cancel, NormedSpace.exp_zero, hX, one_mul] at h
    exact h.symm
  rw [hi, mul_one]

end FurtherTheory
