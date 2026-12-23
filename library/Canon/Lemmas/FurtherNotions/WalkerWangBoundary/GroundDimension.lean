/-
The ground states of the Walker–Wang model of a modular category on a manifold with boundary.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Bridge
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.LoopAdmissible
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFusion
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetNone
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetSelection
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.FixedLabels

/-!
# Ground states on a manifold with smooth boundary

Plaquette curves also describe a cellulation of a manifold with boundary that contains the edges
and two-cells of the boundary: the outside is then one more piece for each boundary component, of
the genus of this component. For a modular category the dimension of the ground space is the
product over the pieces of the sums `∑ S₀ₐ ^ (2 - 2g)`, which are one for the three-cells and
Verlinde's numbers for the boundary components. With one boundary component, a torus, it is the
number of labels.

## Main results

* `FurtherNotions.WalkerWang.finrank_groundSpace_eq_prod`: the dimension of the ground space.
* `FurtherNotions.WalkerWang.finrank_groundSpace_eq_card`: one torus as boundary.
-/

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.Modular

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} {B : T.Braiding} {P : Type*} [Fintype P]
  (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir})
  [Fintype (Quot L.AreAdjacent)]

open Classical in
/-- **The trace of the nets of all curves**, over their labels with the dimensions. -/
theorem sum_trace_netOperator_all_eq (hB : B.IsNondegenerate) :
    ∑ lab : P → M, (∏ p, (T.qdim (lab p) : ℂ)) *
        LinearMap.trace ℂ _ (netOperator L (fun _ => true) lab B b).toLinearMap =
      ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ ^ Fintype.card E *
        (((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ) ^ 2) ^ Fintype.card V *
        ((∏ c, ∑ s, T.qdim s ^ 2 / T.qdim s ^ (2 * pieceGenus L c) : ℝ) : ℂ) := by
  set r : ℝ := (∑ s, T.qdim s * T.qdim s)⁻¹ ^ Fintype.card E *
    ((∑ s, T.qdim s * T.qdim s) ^ 2) ^ Fintype.card V with hr
  have h : ∑ lab : P → M, (∏ p, T.qdim (lab p)) * (r * ∑ m : Quot L.AreAdjacent → M,
      (∏ c, T.qdim (m c) ^ 2 / T.qdim (m c) ^ (2 * pieceGenus L c)) *
        ∏ p, (Fintype.card (T.V (lab p) (m (sidePiece L (p, false)))
            (m (sidePiece L (p, true)))) : ℝ) /
          (T.qdim (m (sidePiece L (p, true))) * T.qdim (m (sidePiece L (p, false))))) =
      r * ∏ c, ∑ s, T.qdim s ^ 2 / T.qdim s ^ (2 * pieceGenus L c) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_one (r * _), ← sum_labels_eq_one T (fun p => m (sidePiece L (p, false)))
      fun p => m (sidePiece L (p, true)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun lab _ => by ring
  simp only [trace_netOperator_all_eq L b hB, ← hr]
  exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h

/-- **Ground states on a manifold with smooth boundary.** For a modular category the dimension of
the ground space is the product over the pieces, with `S₀ₐ = d_a / D` and `g` the genus of the
piece, of the sums of `S₀ₐ ^ (2 - 2g)`. -/
theorem finrank_groundSpace_eq_prod (hB : B.IsNondegenerate) :
    (Module.finrank ℂ (L.groundSpace T B b) : ℝ) =
      ∏ c, ∑ a, (T.qdim a ^ 2 / ∑ s, T.qdim s * T.qdim s) ^ (1 - (pieceGenus L c : ℤ)) := by
  classical
  set q : ℝ := ∑ s, T.qdim s * T.qdim s with hq
  have hq0 : q ≠ 0 := (Finset.sum_pos (fun a _ => mul_pos (T.qdim_pos a) (T.qdim_pos a))
    ⟨T.one, Finset.mem_univ _⟩).ne'
  have h := finrank_groundSpace_eq_sum_netOperator (L := L) (T := T) (B := B) (b := b) L.trivalent
    (fun p s => loopOp_mul_admissibleProjection_eq L.trivalent p s)
    (fun lab act₁ act₂ hd => netOperator_mul_netOperator L lab B L.trivalent b hd)
    (fun lab => netOperator_none L lab B L.trivalent b)
    (fun p s t => netOperator_mul_eq_sum B (p₀ := p) (act := fun q => decide (q = p))
      fun _ => decide_eq_true_iff)
  rw [sum_trace_netOperator_all_eq L b hB, ← hq] at h
  have hterm : ∀ c, ∑ a, (T.qdim a ^ 2 / q) ^ (1 - (pieceGenus L c : ℤ)) =
      q ^ pieceGenus L c / q * ∑ a, T.qdim a ^ 2 / T.qdim a ^ (2 * pieceGenus L c) := fun c => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha := (T.qdim_pos a).ne'
    rw [zpow_sub₀ (div_ne_zero (pow_ne_zero 2 ha) hq0), zpow_one, zpow_natCast, div_pow, pow_mul]
    field_simp
  have hE := card_add_sum_pieceGenus L
  have h3 := card_darts_eq_three_mul (Γ := Γ) L.trivalent
  have h2 := card_darts_eq_two_mul_edges Γ
  simp only [Nat.card_eq_fintype_card] at hE h3 h2
  rw [Finset.prod_congr rfl fun c _ => hterm c, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ]
  have hpow : q⁻¹ ^ Fintype.card P * (q⁻¹ ^ Fintype.card E * (q ^ 2) ^ Fintype.card V) =
      q ^ (∑ c, pieceGenus L c) / q ^ Fintype.card (Quot L.AreAdjacent) := by
    rw [inv_pow, inv_pow, ← pow_mul]
    field_simp
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [← hpow]
  apply Complex.ofReal_injective
  push_cast at h ⊢
  rw [h]
  ring

/-- **One torus as boundary.** If the outside of the cellulation is one torus and all other pieces
are three-cells, the dimension of the ground space is the number of labels. -/
theorem finrank_groundSpace_eq_card (hB : B.IsNondegenerate)
    (hL : Nat.card V + Nat.card P + 1 = Nat.card E + Nat.card (Quot L.AreAdjacent)) :
    Module.finrank ℂ (L.groundSpace T B b) = Fintype.card M := by
  have hE := card_add_sum_pieceGenus L
  have hsum : ∑ c, pieceGenus L c = 1 := by omega
  obtain ⟨c₀, h₀, hne⟩ : ∃ c₀, pieceGenus L c₀ = 1 ∧ ∀ c, c ≠ c₀ → pieceGenus L c = 0 := by
    classical
    obtain ⟨c₀, -, h₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    have h := Finset.add_sum_erase Finset.univ (pieceGenus L) (Finset.mem_univ c₀)
    refine ⟨c₀, by omega, fun c hc => ?_⟩
    exact Finset.sum_eq_zero_iff.1 (show ∑ c ∈ Finset.univ.erase c₀, pieceGenus L c = 0 by omega) c
      (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)
  have hq0 : ∑ s, T.qdim s * T.qdim s ≠ 0 :=
    (Finset.sum_pos (fun a _ => mul_pos (T.qdim_pos a) (T.qdim_pos a))
      ⟨T.one, Finset.mem_univ _⟩).ne'
  have h := finrank_groundSpace_eq_prod (T := T) L b hB
  rw [Fintype.prod_eq_single c₀ fun c hc => ?_] at h
  · rw [h₀] at h
    simpa using h
  · rw [hne c hc]
    simp only [Nat.cast_zero, sub_zero, zpow_one, ← Finset.sum_div, pow_two]
    exact div_self hq0

end FurtherNotions.WalkerWang
