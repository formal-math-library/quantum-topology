/-
Kashiwara's operators and the crystal lattice of the negative half in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Halves
import Canon.Crystal.Infinity
import Canon.Lemmas.Crystal.KashiwaraOperator
import Canon.Other.Proofs.Lemmas.QuantumGroup.VermaModule
import Canon.Other.Proofs.QuantumGroup.Crystal.Basic

/-!
# Kashiwara's operators on the negative half in the two parts of the library

The isomorphism `QuantumGroup.LusztigAlgebraB.ofOther` takes the skew derivations, the
Kashiwara operators and the lattice `L(∞)` of the algebra presented by the quantum Serre relations
to those of Lusztig's algebra `f`.

## Main statements

* `Published3.Links.KashiwaraHalf.ofOther_kashiwaraF`,
  `Published3.Links.KashiwaraHalf.ofOther_kashiwaraE`: the Kashiwara operators agree.
* `Published3.Links.KashiwaraHalf.ofOther_mem_crystalLattice_iff`: the lattices agree.
-/

noncomputable section

namespace Published3.Links.KashiwaraHalf

open QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The isomorphism takes the skew derivation `e'_i` to the skew derivation `e'_i`. -/
theorem ofOther_skewDerivation (i : I) (x : Canon.NegativeHalf C.toOther) :
    LusztigAlgebraB.ofOther C (Canon.NegativeHalf.skewDerivation i x) =
      LusztigAlgebraB.der C i (LusztigAlgebraB.ofOther C x) := by
  classical
  induction x using Canon.NegativeHalf.induction_left with
  | one => rw [Canon.NegativeHalf.skewDerivation_one, map_one, map_zero, LusztigAlgebraB.der_one]
  | theta l x ih =>
    rw [Canon.NegativeHalf.skewDerivation_mul, Canon.NegativeHalf.skewDerivation_theta,
      Canon.NegativeHalf.twist_theta, map_add, map_mul, map_mul, map_mul, map_smul, ih,
      LusztigAlgebraB.ofOther_theta, LusztigAlgebraB.der_theta_mul, smul_mul_assoc]
    congr 1
    · split_ifs <;> simp
    · congr 1
      rw [Units.val_zpow_eq_zpow_val]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_smul, hx]

/-- The isomorphism takes the Kashiwara operator `f̃_i` on the negative half, in the form of the
algebra presented by the quantum Serre relations, to Kashiwara's operator `f̃_i` on Lusztig's
algebra `f`. -/
theorem ofOther_kashiwaraF (i : I) (x : Canon.NegativeHalf C.toOther) :
    LusztigAlgebraB.ofOther C (Canon.NegativeHalf.kashiwaraF C.toOther i x) =
      LusztigAlgebraB.kashiwaraF C i (LusztigAlgebraB.ofOther C x) := by
  have h : (LusztigAlgebraB.ofOther C).toLinearMap ∘ₗ Canon.NegativeHalf.kashiwaraF C.toOther i ∘ₗ
      (LusztigAlgebraB.ofOther C).symm.toLinearMap = LusztigAlgebraB.kashiwaraF C i := by
    refine LusztigAlgebraB.eq_kashiwaraF C i _ fun n u hu => ?_
    obtain ⟨v, rfl⟩ := (LusztigAlgebraB.ofOther C).surjective u
    rw [← ofOther_skewDerivation, map_eq_zero_iff _ (LusztigAlgebraB.ofOther C).injective] at hu
    rw [← LusztigAlgebraB.ofOther_dividedPower, ← LusztigAlgebraB.ofOther_dividedPower,
      ← map_mul, ← map_mul]
    simp [Canon.NegativeHalf.kashiwaraF_dividedPower_mul hu]
  rw [← h]
  simp

/-- The isomorphism takes the Kashiwara operator `ẽ_i` on the negative half, in the form of the
algebra presented by the quantum Serre relations, to Kashiwara's operator `ẽ_i` on Lusztig's
algebra `f`. -/
theorem ofOther_kashiwaraE (i : I) (x : Canon.NegativeHalf C.toOther) :
    LusztigAlgebraB.ofOther C (Canon.NegativeHalf.kashiwaraE C.toOther i x) =
      LusztigAlgebraB.kashiwaraE C i (LusztigAlgebraB.ofOther C x) := by
  have h : (LusztigAlgebraB.ofOther C).toLinearMap ∘ₗ Canon.NegativeHalf.kashiwaraE C.toOther i ∘ₗ
      (LusztigAlgebraB.ofOther C).symm.toLinearMap = LusztigAlgebraB.kashiwaraE C i := by
    refine LusztigAlgebraB.eq_kashiwaraE C i _ (fun u hu => ?_) fun n u hu => ?_
    all_goals
      obtain ⟨v, rfl⟩ := (LusztigAlgebraB.ofOther C).surjective u
      rw [← ofOther_skewDerivation, map_eq_zero_iff _ (LusztigAlgebraB.ofOther C).injective] at hu
    · simp [Canon.NegativeHalf.kashiwaraE_eq_zero hu]
    · rw [← LusztigAlgebraB.ofOther_dividedPower, ← LusztigAlgebraB.ofOther_dividedPower,
        ← map_mul, ← map_mul]
      simp [Canon.NegativeHalf.kashiwaraE_dividedPower_mul hu]
  rw [← h]
  simp

/-- The isomorphism takes the monomials in the operators `f̃_i`, applied to `1`, to each other. -/
theorem ofOther_foldr_one (w : List I) :
    LusztigAlgebraB.ofOther C (w.foldr (fun i => Canon.NegativeHalf.kashiwaraF C.toOther i) 1) =
      (w.map (LusztigAlgebraB.kashiwaraF C)).prod 1 := by
  induction w with
  | nil => exact map_one _
  | cons i w ih =>
    rw [List.foldr_cons, ofOther_kashiwaraF, ih, List.map_cons, List.prod_cons,
      Module.End.mul_apply]

/-- The rings of rational functions regular at `q = 0` of the two parts of the library are equal. -/
theorem regularAtZero_eq : Canon.regularAtZero = Crystal.regularAtZero := rfl

/-- The isomorphism takes the lattice `L(∞)` in the algebra presented by the quantum Serre
relations onto the lattice `L(∞)` in Lusztig's algebra `f`. -/
theorem ofOther_mem_crystalLattice_iff (x : Canon.NegativeHalf C.toOther) :
    LusztigAlgebraB.ofOther C x ∈ LusztigAlgebraB.crystalLattice C ↔
      x ∈ Canon.NegativeHalf.crystalLattice C.toOther := by
  have h : LusztigAlgebraB.crystalLattice C = (Canon.NegativeHalf.crystalLattice C.toOther).map
      ((LusztigAlgebraB.ofOther C).toLinearMap.restrictScalars Canon.regularAtZero) := by
    rw [Canon.NegativeHalf.crystalLattice, Canon.CrystalLattice.wordLattice, Submodule.map_span,
      ← Set.range_comp, LusztigAlgebraB.crystalLattice]
    congr 2
    exact funext fun w => (ofOther_foldr_one C w).symm
  rw [h]
  exact (LusztigAlgebraB.ofOther C).injective.mem_set_image

end Published3.Links.KashiwaraHalf
