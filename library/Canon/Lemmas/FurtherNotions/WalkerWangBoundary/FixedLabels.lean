/-
The trace of the nets of all curves with fixed labels.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.NetStateSum

/-!
# The nets of all curves with fixed labels

The trace of the nets of all curves is a state sum over the labellings of the pieces, in which the
labels of the curves are given. Summed over the label of a curve, with its dimension as weight, the
factor of the curve is one.

## Main results

* `FurtherNotions.WalkerWang.trace_netOperator_all_eq`: the trace.
* `FurtherNotions.WalkerWang.sum_labels_eq_one`: the sum over the labels of curves.
-/

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.Modular

universe u

/-- The factors of some curves between pieces with given labels add up to one over the labels of the
curves, weighted by the dimensions. -/
theorem sum_labels_eq_one {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)
    {P : Type*} [Fintype P] [DecidableEq P] (x y : P → M) :
    ∑ lab : P → M, (∏ p, T.qdim (lab p)) *
      ∏ p, (Fintype.card (T.V (lab p) (x p) (y p)) : ℝ) / (T.qdim (y p) * T.qdim (x p)) = 1 := by
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun p s => T.qdim s *
    ((Fintype.card (T.V s (x p) (y p)) : ℝ) / (T.qdim (y p) * T.qdim (x p)))]
  refine Finset.prod_eq_one fun p _ => ?_
  simp only [← mul_div_assoc, ← Finset.sum_div, sum_qdim_mul_card_V_first]
  rw [mul_comm]
  exact div_self (mul_pos (T.qdim_pos _) (T.qdim_pos _)).ne'

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} {B : T.Braiding} {P : Type*} [Fintype P]
  (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir})
  [Fintype (Quot L.AreAdjacent)]

open Classical in
/-- **The trace of the nets of all curves with fixed labels.** It is a sum over the labellings of
the pieces: a piece of genus `g` with the label `a` counts `d_a ^ (2 - 2g)`, a curve the number of
junctions of its label between its two sides over the product of their dimensions. -/
theorem trace_netOperator_all_eq (hB : B.IsNondegenerate) (lab : P → M) :
    LinearMap.trace ℂ _ (netOperator L (fun _ => true) lab B b).toLinearMap =
      (((∑ s, T.qdim s * T.qdim s)⁻¹ ^ Fintype.card E *
        ((∑ s, T.qdim s * T.qdim s) ^ 2) ^ Fintype.card V *
          ∑ m : Quot L.AreAdjacent → M,
            (∏ c, T.qdim (m c) ^ 2 / T.qdim (m c) ^ (2 * pieceGenus L c)) *
              ∏ p, (Fintype.card (T.V (lab p) (m (sidePiece L (p, false)))
                  (m (sidePiece L (p, true)))) : ℝ) /
                (T.qdim (m (sidePiece L (p, true))) * T.qdim (m (sidePiece L (p, false)))) : ℝ) :
                  ℂ) := by
  set D2 : ℂ := ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ) with hD2
  let w : D → (∀ e, NetRingIndex L (fun _ => true) b.1 T lab e) → ℂ :=
    fun r σ => netWeight L (fun _ => true) b.1 lab r (decide (b.1 (Γ.edge r) = r)) σ B
      (junctionCoupling B)
  have hroots : (Finset.univ.filter (Γ.IsRoot b.1)).card = Fintype.card V :=
    Finset.card_bij (fun r _ => Γ.vert r) (fun r _ => Finset.mem_univ _)
      (fun r hr r' hr' h => b.2.isRoot_unique L.trivalent h (Finset.mem_filter.1 hr).2
        (Finset.mem_filter.1 hr').2) fun v _ => by
      obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot L.trivalent v
      exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, hrv⟩
  have hprod : ∀ σ : ∀ e, NetRingIndex L (fun _ => true) b.1 T lab e,
      (∏ r ∈ Finset.univ.filter (Γ.IsRoot b.1),
        if b.1 (Γ.edge r) = r then star (netVertexSum L (fun _ => true) b.1 lab B r true σ)
        else netVertexSum L (fun _ => true) b.1 lab B r false σ) =
      (D2 ^ 2) ^ Fintype.card V * ∏ r ∈ Finset.univ.filter (Γ.IsRoot b.1),
        (if b.1 (Γ.edge r) = r then star (w r σ) else w r σ) := by
    intro σ
    rw [← hroots, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    have h := netVertexSum_eq_netWeight (lab := lab) hB b.2 (Finset.mem_filter.1 hr).2
      (out := decide (b.1 (Γ.edge r) = r)) (by simp) σ
    by_cases ho : b.1 (Γ.edge r) = r
    · rw [if_pos ho, if_pos ho]
      rw [decide_eq_true ho] at h
      simp only [w]
      rw [decide_eq_true ho, h, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
    · rw [if_neg ho, if_neg ho]
      rw [decide_eq_false ho] at h
      simp only [w]
      rw [decide_eq_false ho, h]
  rw [trace_netOperator L (fun _ => true) lab L.trivalent hB]
  simp only [hprod, ← Finset.mul_sum]
  rw [← mul_assoc, Complex.ofReal_mul]
  refine congrArg₂ (· * ·) (by rw [hD2]; push_cast; rfl) ?_
  have key := sum_prod_netWeight_eq (L := L) (lab := lab) (act := fun _ => true) (fun _ => rfl)
    b.2 B (junctionCoupling B) (fun Jb Jt => junctionCoupling_flip B Jb Jt)
    (junctionCoupling_eq_zero B)
  refine key.trans ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum, sum_entryJunctions_eq _ (fun q g k b t => junctionCoupling_flip B _ _)
    (fun q g k t t' => sum_junctionCoupling_mul_star_left B rfl g k t t')
    (fun q g k x y => sum_junctionCoupling_mul_star B rfl g k x y)]
  have h := prod_chords_mul_eq L (rootGap L b.2) (rootGap_mem L b.2) (fun c => T.qdim (m c))
    fun c => T.qdim_pos _
  have hs : 0 < ∏ p, T.qdim (m (sidePiece L (p, true))) * T.qdim (m (sidePiece L (p, false))) :=
    Finset.prod_pos fun p _ => mul_pos (T.qdim_pos _) (T.qdim_pos _)
  have hd : 0 < ∏ d, T.qdim (m (rimPiece L d)) := Finset.prod_pos fun d _ => T.qdim_pos _
  beta_reduce
  rw [(div_eq_div_iff hd.ne' hs.ne').2 h, Finset.prod_div_distrib (s := Finset.univ (α := P))]
  push_cast
  ring

end FurtherNotions.WalkerWang
