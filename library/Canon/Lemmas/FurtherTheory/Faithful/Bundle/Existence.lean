/-
Existence of the prequantum line bundle over the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Prequantum
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RelatorCurvature
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RelatorOrbit

/-!
# Existence of the prequantum line bundle

The Toeplitz idempotents of the loops of the representations with central holonomy, with their
one-form, have the curvature of the prequantum line bundle of level one.  The determinants of their
images give the prequantum line bundle over the moduli space.

## Main results

* `FurtherTheory.Faithful.nonempty_relatorIdempotent`: the idempotents.
* `Supplements.exists_hasChernForm`: the prequantum line bundle.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped ContDiff Topology Real Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

open Wiener

/-- **Existence of the idempotents** over the representations with central holonomy. -/
theorem nonempty_relatorIdempotent (g n : ℕ) (d : ZMod n) : Nonempty (RelatorIdempotent g n d) := by
  obtain ⟨m, hm0, hm⟩ := exists_isUnit_relatorFamily g d
  obtain ⟨r, hr⟩ := exists_nat_mul n hm0 d
  obtain ⟨N, hN⟩ := exists_int_ampleMultiple_mul n m d
  have hs := fun (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) s hs t ht =>
    And.intro (contDiffAt_relatorFamily m ρ s t) (hm ρ s hs t ht)
  exact ⟨
    { κ := (Fin n × Fin 2) × Fin (2 * m)
      idem := relatorIdem d m
      contDiffAt_idem := fun ρ i j =>
        (Matrix.entryLinearMap ℝ ℂ i.1 j.1).toContinuousLinearMap.contDiff.contDiffAt.comp _
          (contDiffAt_toeplitz (contDiffAt_relatorPoly m ρ) (isUnit_poly_relatorPoly (hm ρ))
            (fun _ => isPolynomial_trunc m _) i.2 j.2)
      mul_self := fun ρ => relatorIdem_mul_self (hm ρ)
      rank := r
      trace_idem := fun ρ => by
        have h := trace_diagHom_mul_relatorIdem (hm ρ) (X := 1) fun x => Commute.one_left _
        rw [map_one, map_one, one_mul, trace_one, Fintype.card_fin, hr] at h
        exact h
      ext := (diagHom _ (Fin (2 * m))).comp (diagHom _ (Fin 2))
      ext_mul_idem := fun k ρ => diagHom_mul_relatorIdem (ConjAct.ofConjAct k) (entries ρ)
      exists_trace_ext_mul := ⟨N, fun ρ X hX => by
        rw [← hN, mul_assoc]
        exact congrArg _ (trace_diagHom_mul_relatorIdem (hm ρ) hX)⟩
      form := relatorForm d m
      isLinearMap_form := fun ρ => (-(4 * π)⁻¹ • (isLinearMap_loopPrimitive (hs ρ)
        fun t _ w => contDiffAt_pathRep ρ t w).mk' _).isLinear
      contDiffAt_form := fun ρ e => contDiffAt_const.mul
        (contDiffAt_loopPrimitive (hs ρ) (fun t _ w => contDiffAt_pathRep ρ t w) e)
      form_conj := fun k ρ e => relatorForm_conjEntries m ρ k e
      form_orbit := fun ρ X hX hX0 => relatorForm_bracketEntries (hm ρ) ⟨X, hX, hX0⟩
      curvature := fun _ _ _ _ _ hF hQ₁ hQ₂ hc hc' => curvature_relatorIdem hm hF hQ₁ hQ₂ hc hc' }⟩

/-- **Existence of the prequantum line bundle** over the moduli space: some line bundle has the
Chern form `(2n / gcd(n, d)) ω`. -/
theorem _root_.Supplements.exists_hasChernForm {g n : ℕ} (hg : 2 ≤ g) (hn : n ≠ 0) (d : ZMod n) :
    ∃ L : Supplements.ModuliLineBundle g n d, L.HasChernForm (2 * ampleMultiple n d) := by
  obtain ⟨D⟩ := nonempty_relatorIdempotent g n d
  obtain ⟨L⟩ := D.nonempty_relatorLine
  exact Supplements.exists_hasChernForm_of_relatorLine L hg hn

end FurtherTheory.Faithful
