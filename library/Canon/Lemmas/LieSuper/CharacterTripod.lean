import Canon.LieSuper.ClosedWeightSystem
import Canon.Lemmas.LieSuper.ClosedEnveloping
import Canon.Lemmas.LieSuper.RotationTripod

/-!
# The tripod in a representation of dimension one

In a representation of a Lie superalgebra on a super vector space of dimension one the odd
elements act by zero and the matrices commute. The value of the universal weight system on the
tripod, one trivalent vertex joined to three legs on the Wilson loop, then acts by zero: its
only entry is `-B ([x, x], x)` for an even vector `x`, and the bracket of an even vector with
itself is zero.

## Main statements

* `LieSuperalgebraB.envelopingMap_closedUniversalWeightSystem_tripod_of_unique`: in a
  representation of dimension one the value of the universal weight system on the tripod acts by
  zero.
-/

namespace LieSuperalgebraB

open Jacobi Matrix LieSuper

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- In characteristic zero the bracket of an even element with itself is zero. -/
theorem bracket_self_of_mem_part_zero {x : L} (hx : x ∈ g.part 0) : g.bracket x x = 0 := by
  have h := g.bracket_skew 0 0 x x hx hx
  simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul] at h
  have h2 : (2 : K) • g.bracket x x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Unique κ] {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K}

omit [CharZero K] [DecidableEq κ] in
/-- In a representation on a super vector space of dimension one an odd element acts by zero. -/
theorem IsRepresentation.apply_eq_zero_of_unique (hρ : g.IsRepresentation ε ρ) {x : L}
    (hx : x ∈ g.part 1) : ρ x default default = 0 :=
  hρ.1 1 x hx default default (by
    rw [(by decide : ∀ z : ZMod 2, z + z = 0) (ε default)]
    exact zero_ne_one)

/-- In a representation of a metrized Lie superalgebra on a super vector space of dimension one,
the image in `U(g)` of the tensor of the tripod acts by zero. -/
theorem envelopingMap_envelopingValue_tripod_of_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (hρ : g.IsRepresentation ε ρ) :
    hρ.envelopingMap (g.envelopingValue B b Diagram.tripod) = 0 := by
  have hG := h.isUnit_det_toMatrix b.basis
  set lam : ι → K := fun i => ρ (b.basis i) default default with hlam
  have hodd : ∀ i, b.degree i = 1 → lam i = 0 := fun i hi =>
    hρ.apply_eq_zero_of_unique (hi ▸ b.mem_part i)
  have hdeg : ∀ i, b.degree i ≠ 1 → b.degree i = 0 := fun i hi => by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (b.degree i) with h0 | h1
    · exact h0
    · exact absurd h1 hi
  have hterm : ∀ a : Fin 3 → ι, hρ.envelopingMap (g.tensorCoeff B b Diagram.tripod a •
      (List.ofFn fun i => UniversalEnveloping.ι g (b.basis (a i))).prod) =
      (fun i j k => (-(B (g.bracket (dualVec B b.basis i) (dualVec B b.basis j))
        (dualVec B b.basis k)) * (lam i * lam j * lam k)) • (1 : Matrix κ κ K))
        (a 0) (a 1) (a 2) := by
    intro a
    rw [map_smul, prod_ofFn_three, map_mul, map_mul]
    have hι : ∀ x : L, hρ.envelopingMap (UniversalEnveloping.ι g x) = ρ x := fun x =>
      UniversalEnveloping.lift_ι _ _ x
    rw [hι, hι, hι]
    ext x y
    rw [Unique.eq_default x, Unique.eq_default y]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    change _ * (lam (a 0) * (lam (a 1) * lam (a 2))) = _
    rw [tensorCoeff_tripod h b hG a]
    by_cases h0 : b.degree (a 0) = 1
    · rw [hodd _ h0]
      ring
    by_cases h1 : b.degree (a 1) = 1
    · rw [hodd _ h1]
      ring
    by_cases h2 : b.degree (a 2) = 1
    · rw [hodd _ h2]
      ring
    rw [hdeg _ h0, hdeg _ h1, hdeg _ h2]
    simp only [Diagram.ksgn_zero_right, one_mul]
    ring
  unfold envelopingValue
  rw [map_sum]
  refine (Finset.sum_congr rfl fun a _ => hterm a).trans ?_
  refine (sum_fin_three_arrow_add (M := Matrix κ κ K) (fun i j k =>
    (-(B (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)) (dualVec B b.basis k)) *
      (lam i * lam j * lam k)) • (1 : Matrix κ κ K))).trans ?_
  simp only [← Finset.sum_smul]
  set x : L := ∑ i, lam i • dualVec B b.basis i with hx
  have hx0 : x ∈ g.part 0 := by
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : b.degree i = 1
    · rw [hodd i hi, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hdeg i hi ▸ dualVec_mem_part h b hG i)
  have hxx : B (g.bracket x x) x = 0 := by
    rw [bracket_self_of_mem_part_zero hx0, map_zero, LinearMap.zero_apply]
  have hexp : B (g.bracket x x) x = ∑ k, ∑ j, ∑ i,
      B (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)) (dualVec B b.basis k) *
        (lam i * lam j * lam k) := by
    rw [hx]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcomm : ∑ i, ∑ j, ∑ k,
      -(B (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)) (dualVec B b.basis k)) *
        (lam i * lam j * lam k) = -B (g.bracket x x) x := by
    rw [hexp]
    simp only [neg_mul, Finset.sum_neg_distrib]
    refine congrArg Neg.neg ?_
    calc _ = ∑ i, ∑ k, ∑ j,
          B (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)) (dualVec B b.basis k) *
            (lam i * lam j * lam k) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j,
          B (g.bracket (dualVec B b.basis i) (dualVec B b.basis j)) (dualVec B b.basis k) *
            (lam i * lam j * lam k) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hcomm, hxx, neg_zero, zero_smul]

variable [FiniteDimensional K L]

/-- In a representation of a Lie superalgebra on a super vector space of dimension one, the value
of the universal weight system on the tripod acts by zero. -/
theorem envelopingMap_closedUniversalWeightSystem_tripod_of_unique
    (hρ : g.IsRepresentation ε ρ) :
    hρ.envelopingMap (g.closedUniversalWeightSystem B (TangleSpace.of _ _ SmallDiagram.tripod)) =
        0 := by
  by_cases h : g.IsMetrized B
  swap
  · rw [closedUniversalWeightSystem_of_not_isMetrized h, map_zero]
  have hn : ∀ (n : ℕ) (e : SmallDiagram.tripod.V ≃ Fin n),
      hρ.envelopingMap (g.envelopingValue B g.finiteHomogeneousBasis
        (SmallDiagram.tripod.graph.map (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3)))
          SmallDiagram.tripod.legIndex))) = 0 := by
    intro n e
    obtain rfl : n = 1 := by
      have h := Fintype.card_congr e
      rw [Fintype.card_fin] at h
      exact h.symm
    rw [Witness.tripod_map_refl e]
    exact envelopingMap_envelopingValue_tripod_of_unique h _ hρ
  rw [closedUniversalWeightSystem_eq_envelopingValue h g.finiteHomogeneousBasis
    SmallDiagram.tripod (Fintype.equivFin SmallDiagram.tripod.V)]
  exact hn _ _

end LieSuperalgebraB
