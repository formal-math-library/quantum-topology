/-
Operators with Hitchin's explicit formula exist.
-/
import Canon.Lemmas.Supplements.QuantumRep.HitchinExists
import Canon.Lemmas.FurtherNotions.HitchinFormula.Proofs.RicciGenusTwo
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.FormulaGenusTwo
import Canon.Lemmas.QuantumRep.SUnCoprime

/-!
# Operators with Hitchin's formula exist

Let `n` and `d` be coprime, or let `g = 2`, `n = 2` and `d = 0`.  The moduli space has Ricci
potentials, they are smooth in the point of Teichmüller space, and tangent vectors of Teichmüller
space may be turned by `√-1`.  So operators with Hitchin's formula exist.

## Main result

* `FurtherNotions.HitchinFormula.exists_isHitchinFormula`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn FurtherNotions.HitchinOperator
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {g n : ℕ} {d : ZMod n}

/-- **Operators with Hitchin's formula exist.** -/
theorem exists_isHitchinFormula (Q : QuantumModuli g n d)
    (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)) (k : ℕ+) :
    ∃ u, Q.IsHitchinFormula k u := by
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  let := Q.charted
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  have h1 : ∃ (F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ)
      (φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ), Q.AreRicciPotentials F ∧
        (∀ m, ContDiff ℝ ∞ fun y => φ y m) ∧
          ∀ h, IsTeichmullerPoint h → ∀ m, 2 * F h m = φ (C.coord h) m := by
    obtain hd | ⟨rfl, rfl, rfl⟩ := hd
    · have hirr := irreducibleModuli_eq_univ (g := g) hd
      obtain ⟨F, hF⟩ := exists_areRicciPotentials Q C hirr rfl
      obtain ⟨φ, hφ, -, hFφ⟩ := exists_isDensityFamily_two_mul C hirr rfl hF
      exact ⟨F, φ, hF, fun m => contMDiff_iff_contDiff.1
        (hφ.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := m)))), hFφ⟩
    · obtain ⟨F, hF⟩ := exists_areRicciPotentials_genusTwo Q C
      exact ⟨F, fun y m => 2 * F (C.lift y) m, hF, fun m => contMDiff_iff_contDiff.1
        ((contMDiff_two_mul_potential C hF).comp (contMDiff_id.prodMk (contMDiff_const (c := m)))),
        fun h hh m => by rw [potential_eq_lift C hF hh]⟩
  obtain ⟨F, φ, hF, hφ, hFφ⟩ := h1
  exact Supplements.exists_isHitchinFormula_of_potentials C hF hφ hFφ k

end FurtherNotions.HitchinFormula

end
