import Canon.Lemmas.LatticeConjectures.WalkerWang.General.CutEuler
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetTrace

/-!
# The power of `D²` in the trace of the nets of all curves

Each edge gives `D⁻²` and each vertex `D⁴`. On a trivalent graph `2E = 3V`, and in a cellulation
`V + P = E + C` for the number `C` of three-cells, so if the rest of the sum over rings and labels
of the curves is `D^(2C)`, the whole is `D^(2P)`.

## Main results

* `LatticeConjectures.Modular.sum_trace_netOperator_eq`: the trace formula from the values of the
  vertices.
-/

open FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*} [Fintype P]
  {L : PlaquetteCurves Γ P} {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {b : {dir : E → D // Γ.IsBranching dir}}

omit [DecidableEq V] [DecidableEq E] in
/-- A branched trivalent graph in a cellulation with `C` three-cells has `2V + C = E + P`. -/
theorem two_mul_card_add_card_pieces (hL : L.IsCellulation) :
    2 * Fintype.card V + Nat.card (Quot L.AreAdjacent) = Fintype.card E + Fintype.card P := by
  have h3 := card_darts_eq_three_mul (Γ := Γ) L.trivalent
  have h2 := card_darts_eq_two_mul_edges Γ
  have h := hL.2
  simp only [Nat.card_eq_fintype_card] at h3 h2 h
  omega

open Classical in
/-- **The trace of the nets of all curves, summed over their labels.** If each root has the value
`D⁴` times `w` and the sum over rings and labels of the products of `w`, conjugate at fusion
roots, is `D^(2C)`, the weighted traces add up to `D^(2P)`. -/
theorem sum_trace_netOperator_eq (act : P → Bool) {B : T.Braiding} (hB : B.IsNondegenerate)
    (hL : L.IsCellulation)
    (w : ∀ lab : P → M, D → (∀ e, NetRingIndex L act b.1 T lab e) → ℂ)
    (hw : ∀ lab r σ, Γ.IsRoot b.1 r →
      netVertexSum L act b.1 lab B r (decide (b.1 (Γ.edge r) = r)) σ =
        ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ) ^ 2 * w lab r σ)
    (hsum : ∑ lab : P → M, (∏ p, (T.qdim (lab p) : ℂ)) *
        ∑ σ : ∀ e, NetRingIndex L act b.1 T lab e,
          ∏ r ∈ Finset.univ.filter (Γ.IsRoot b.1),
            (if b.1 (Γ.edge r) = r then star (w lab r σ) else w lab r σ) =
      ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ) ^ Nat.card (Quot L.AreAdjacent)) :
    ∑ lab : P → M, (∏ p, (T.qdim (lab p) : ℂ)) *
        LinearMap.trace ℂ _ (netOperator L act lab B b).toLinearMap =
      ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ) ^ Fintype.card P := by
  set D2 : ℂ := ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ) with hD2
  have hD0 : D2 ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.sum_pos
    (fun a _ => mul_pos (T.qdim_pos a) (T.qdim_pos a)) ⟨T.one, Finset.mem_univ _⟩).ne'
  have hroots : (Finset.univ.filter (Γ.IsRoot b.1)).card = Fintype.card V :=
    Finset.card_bij (fun r _ => Γ.vert r) (fun r _ => Finset.mem_univ _)
      (fun r hr r' hr' h => b.2.isRoot_unique L.trivalent h (Finset.mem_filter.1 hr).2
        (Finset.mem_filter.1 hr').2) fun v _ => by
      obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot L.trivalent v
      exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, hrv⟩
  have hprod : ∀ lab (σ : ∀ e, NetRingIndex L act b.1 T lab e),
      (∏ r ∈ Finset.univ.filter (Γ.IsRoot b.1),
        if b.1 (Γ.edge r) = r then star (netVertexSum L act b.1 lab B r true σ)
        else netVertexSum L act b.1 lab B r false σ) =
      (D2 ^ 2) ^ Fintype.card V * ∏ r ∈ Finset.univ.filter (Γ.IsRoot b.1),
        (if b.1 (Γ.edge r) = r then star (w lab r σ) else w lab r σ) := by
    intro lab σ
    rw [← hroots, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    have h := hw lab r σ (Finset.mem_filter.1 hr).2
    by_cases ho : b.1 (Γ.edge r) = r
    · rw [decide_eq_true ho] at h
      rw [if_pos ho, if_pos ho, h, star_mul', star_pow, hD2, Complex.star_def,
        Complex.conj_ofReal]
    · rw [decide_eq_false ho] at h
      rw [if_neg ho, if_neg ho, h]
  calc _ = D2⁻¹ ^ Fintype.card E * (D2 ^ 2) ^ Fintype.card V *
        ∑ lab : P → M, (∏ p, (T.qdim (lab p) : ℂ)) *
          ∑ σ : ∀ e, NetRingIndex L act b.1 T lab e,
            ∏ r ∈ Finset.univ.filter (Γ.IsRoot b.1),
              (if b.1 (Γ.edge r) = r then star (w lab r σ) else w lab r σ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun lab _ => ?_
        rw [trace_netOperator L act lab L.trivalent hB]
        simp only [hprod, ← Finset.mul_sum]
        ring
    _ = _ := by
        rw [hsum, ← pow_mul, inv_pow, inv_mul_eq_div, div_mul_eq_mul_div, ← pow_add,
          two_mul_card_add_card_pieces (L := L) hL, pow_add,
          mul_div_cancel_left₀ _ (pow_ne_zero _ hD0)]

end LatticeConjectures.Modular
