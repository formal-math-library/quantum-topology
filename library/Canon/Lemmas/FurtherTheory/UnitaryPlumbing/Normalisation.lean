/-
The two normalisations of the U(N) invariant of a plumbed 3-manifold.
-/
import Canon.ChernSimons.UnitaryPlumbing.Chamber

/-!
# The partition function of a plumbed 3-manifold

The unknots of framing `±1` have the values `ξ^(±1) / S_{ρρ}` on a chamber, with the framing
phase `ξ`.  So `S_{ρρ}` times the Witten–Reshetikhin–Turaev invariant is the partition function, the
sum over colours with the framing correction `ξ ^ (-σ)`.

## Main results

* `FurtherTheory.UnitaryPlumbing.vacuum_mul_unitaryPlumbingValue`
* `FurtherTheory.UnitaryPlumbing.vacuum_mul_unitaryPlumbingValue_eq_sum_residues`
-/

noncomputable section

open Finset
open scoped Real

open ChernSimons

namespace FurtherTheory.UnitaryPlumbing

variable {N k : ℕ}

open Classical in
/-- **The partition function** `S_{ρρ} τ(M, c)` is the sum over colours in the canonical framing. -/
theorem vacuum_mul_unitaryPlumbingValue (hl : 0 < k + N) {s : ℕ} (Γ : Plumbing.Graph s)
    (hΓ : Γ.graph.IsAcyclic) (hdet : Γ.linkingMatrix.det ≠ 0) (c : Fin s → ℤ)
    (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2]) :
    let edges := univ.filter fun e : Fin s × Fin s => e.1 < e.2 ∧ Γ.graph.Adj e.1 e.2
    unitarySMatrix N k (weylVector N) (weylVector N) * unitaryPlumbingValue N k Γ hΓ hdet c hc =
      unitaryFramingPhase N k ^ (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature) *
        unitarySMatrix N k (weylVector N) (weylVector N) ^ (1 + (edges.card : ℤ) - (s : ℤ)) *
        ∑ᶠ α ∈ Set.univ.pi fun v => unitaryChamber N k (((k : ℤ) + 1) * c v),
          (∏ v, unitarySMatrix N k (weylVector N) (α v) ^ (2 - (Γ.degree v : ℤ)) *
              unitaryTwist N k (α v) ^ Γ.weight v) *
            ∏ e ∈ edges, unitarySMatrix N k (α e.1) (α e.2) := by
  intro edges
  set S := unitarySMatrix N k (weylVector N) (weylVector N) with hS
  have hS0 : S ≠ 0 := vacuum_ne_zero hl
  have hξ : unitaryFramingPhase N k ≠ 0 := Complex.exp_ne_zero _
  set M := Γ.linkingMatrix.map (Int.cast : ℤ → ℝ) with hM
  have hin : M.posInertia + M.negInertia = s := by
    rw [hM, Matrix.posInertia_add_negInertia_map_intCast_of_det_ne_zero Γ.linkingMatrix_isSymm hdet,
      Fintype.card_fin]
  have hfin := finite_pi_unitaryChamber N k fun v => ((k : ℤ) + 1) * c v
  have hterm : ∀ α ∈ hfin.toFinset,
      (∏ v, unitaryDimension N k (α v)) * unitaryLinkValue N k Γ α =
      S ^ ((edges.card : ℤ) - 2 * s) *
        ((∏ v, unitarySMatrix N k (weylVector N) (α v) ^ (2 - (Γ.degree v : ℤ)) *
            unitaryTwist N k (α v) ^ Γ.weight v) *
          ∏ e ∈ edges, unitarySMatrix N k (α e.1) (α e.2)) := fun α hα => by
    rw [prod_dimension_mul_linkValue hl Γ (hfin.mem_toFinset.1 hα)]
    change (∏ v, _) * ∏ e ∈ edges, _ = _
    have hpow : ∏ v, S ^ (2 - (Γ.degree v : ℤ)) = S ^ (2 * (s : ℤ) - 2 * (edges.card : ℤ)) := by
      rw [← sum_degree_eq, show 2 * (s : ℤ) = ∑ _v : Fin s, 2 by simp [mul_comm],
        ← sum_sub_distrib, prod_zpow_eq hS0]
    simp only [unitaryDimension, ← hS, div_zpow, prod_mul_distrib, prod_div_distrib, prod_const]
    rw [hpow]
    generalize hp : 2 * (s : ℤ) - 2 * (edges.card : ℤ) = p
    rw [show (edges.card : ℤ) - 2 * s = -p - edges.card by rw [← hp]; ring, zpow_sub₀ hS0,
      _root_.zpow_neg, zpow_natCast]
    have hp0 : S ^ p ≠ 0 := zpow_ne_zero _ hS0
    field_simp
  rw [unitaryPlumbingValue_eq_chamber, chamberKirbySum_unknot hl (Or.inl rfl),
    chamberKirbySum_unknot hl (Or.inr rfl), chamberKirbySum, unitaryKirbySum,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    sum_congr rfl hterm, ← mul_sum]
  generalize (∑ α ∈ hfin.toFinset, _ : ℂ) = Z
  have hσ : unitaryFramingPhase N k ^ (-M.signature) =
      unitaryFramingPhase N k ^ M.negInertia / unitaryFramingPhase N k ^ M.posInertia := by
    rw [Matrix.signature, neg_sub, zpow_sub₀ hξ, zpow_natCast, zpow_natCast]
  have hS1 : S ^ (1 + (edges.card : ℤ) - (s : ℤ)) =
      S * S ^ ((edges.card : ℤ) - 2 * s) * (S ^ M.posInertia * S ^ M.negInertia) := by
    rw [← pow_add, hin, ← zpow_natCast S s, ← zpow_one_add₀ hS0, ← zpow_add₀ hS0]
    congr 1
    ring
  rw [hσ, hS1, zpow_one, zpow_neg_one, ← hM, ← hS, div_pow, div_pow, inv_pow]
  field_simp

open Classical in
/-- The partition function as a sum over increasing tuples of residues. -/
theorem vacuum_mul_unitaryPlumbingValue_eq_sum_residues (hl : 0 < k + N) {s : ℕ}
    (Γ : Plumbing.Graph s) (hΓ : Γ.graph.IsAcyclic) (hdet : Γ.linkingMatrix.det ≠ 0)
    (c : Fin s → ℤ) (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2]) :
    let edges := univ.filter fun e : Fin s × Fin s => e.1 < e.2 ∧ Γ.graph.Adj e.1 e.2
    let colours := univ.filter fun m : Fin N → Fin (k + N) => ∀ i j, i < j → m i < m j
    let a := fun (m : Fin s → Fin N → Fin (k + N)) v =>
      residueColour (chamberParity N (((k : ℤ) + 1) * c v)) (m v)
    (unitaryVacuumEntry N k : ℂ) * unitaryPlumbingValue N k Γ hΓ hdet c hc =
      unitaryFramingPhase N k ^ (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature) *
        unitarySMatrix N k (weylVector N) (weylVector N) ^ (1 + (edges.card : ℤ) - (s : ℤ)) *
        ∑ m ∈ Fintype.piFinset fun _ : Fin s => colours,
          (∏ v, unitarySMatrix N k (weylVector N) (a m v) ^ (2 - (Γ.degree v : ℤ)) *
              unitaryTwist N k (a m v) ^ Γ.weight v) *
            ∏ e ∈ edges, unitarySMatrix N k (a m e.1) (a m e.2) := by
  intro edges colours a
  rw [← vacuum_eq_unitaryVacuumEntry, vacuum_mul_unitaryPlumbingValue hl,
    pi_unitaryChamber_eq_image, finsum_mem_image (residueColour_pi_injective _).injOn,
    finsum_mem_coe_finset]

end FurtherTheory.UnitaryPlumbing

end
