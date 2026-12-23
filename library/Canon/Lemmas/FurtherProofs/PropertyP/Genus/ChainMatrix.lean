/-
Sums of signs over chains of solutions as entries of products of matrices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.PathSums
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ChainNet

/-!
# Chains of solutions and matrices

The solutions on a space with several necks are families of solutions on the rest of the space, on
the letters in the necks and on the tubes between them, which have the same limits.  If the signs of
such families are products of signs of the letters, then the numbers are products of matrices.

## Main result

* `FurtherProofs.PropertyP.NetPiece.sum_chain_eq`
-/

open Finset Function

namespace FurtherProofs.PropertyP

variable {ϑ N E K ι : Type} [Fintype E] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
  {m : ι → ℕ} {η : E ≃ ι × ℤˣ}
  {o : NetPiece ϑ N E K} {p : (Σ a, Fin (m a)) → NetPiece ϑ N ℤˣ K}
  {q : (Σ a, Fin (m a + 1)) → NetPiece ϑ N ℤˣ K}

open scoped Classical in
/-- **Sums of signs** `s` over chains of solutions in the necks `a` are entries of products of
matrices, if the sign of a chain is a product of signs `δ` and `ε` of its parts. -/
theorem NetPiece.sum_chain_eq {k : ∀ r, K ≃ (q r).solutions}
    (hk : ∀ r c, (q r).point (k r c) = fun _ => c)
    {s : (∀ a, (NetPiece.chain o p a).solutions) → (∀ r, (q r).solutions) → ℤ}
    {δ : o.solutions → ℤ} {ε : ∀ a, (p a).solutions → ℤ}
    (hs : ∀ v v', (∀ a e, (NetPiece.chain o p a).point (v a) e =
        (q _).point (v' (chainJoint η m ⟨a, e⟩).1) (chainJoint η m ⟨a, e⟩).2) →
      s v v' = δ (v none) * ∏ a, ε a (v (some a)))
    (hs' : ∀ v v', (∃ a e, (NetPiece.chain o p a).point (v a) e ≠
        (q _).point (v' (chainJoint η m ⟨a, e⟩).1) (chainJoint η m ⟨a, e⟩).2) → s v v' = 0)
    (t : o.solutions → Prop) :
    (∑ v : ∀ a, (NetPiece.chain o p a).solutions with t (v none), ∑ v', s v v') =
      ∑ x : o.solutions with t x, δ x * ∏ a, (List.ofFn fun i =>
        letterMatrix (p ⟨a, i⟩).point (ε ⟨a, i⟩)).prod (o.point x (η.symm (a, 1)))
          (o.point x (η.symm (a, -1))) := by
  have hn : (-1 : ℤˣ) ≠ 1 := by decide
  let u := (Equiv.piOptionEquivProd (β := fun a => (NetPiece.chain o p a).solutions)).symm
  have h1 : ∀ x (z : ∀ a, (p a).solutions) (w : (Σ a, Fin (m a + 1)) → K),
      (∀ a e, (NetPiece.chain o p a).point (u (x, z) a) e = (q _).point
        (Equiv.piCongrRight k w (chainJoint η m ⟨a, e⟩).1) (chainJoint η m ⟨a, e⟩).2) ↔
      (∀ a, w ⟨a, 0⟩ = o.point x (η.symm (a, 1)) ∧
        w ⟨a, Fin.last _⟩ = o.point x (η.symm (a, -1))) ∧
        ∀ i, (p i).point (z i) 1 = w ⟨i.1, i.2.castSucc⟩ ∧
          (p i).point (z i) (-1) = w ⟨i.1, i.2.succ⟩ := fun x z w => by
    have h2 : ∀ P : ℤˣ → Prop, (∀ e, P e) ↔ P 1 ∧ P (-1) := fun P =>
      ⟨fun h => ⟨h _, h _⟩, fun h e => (Int.units_eq_one_or e).elim (· ▸ h.1) (· ▸ h.2)⟩
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, hk, Option.forall]
    refine and_congr ?_ (forall_congr' fun i => ?_)
    · change (∀ e, o.point x e = w (outerTube m (η e)).1) ↔ _
      rw [← η.symm.forall_congr_right, Prod.forall]
      refine forall_congr' fun a => ?_
      have h3 : ∀ s, outerTube m (η (η.symm (a, s))) = outerTube m (a, s) := fun s => by
        rw [η.apply_symm_apply]
      simp only [h2, h3]
      simp only [outerTube, if_true, if_neg hn]
      exact and_congr eq_comm eq_comm
    · change (∀ e : ℤˣ, (p i).point (z i) e = w (chainTube η m ⟨some i, e⟩).1) ↔ _
      simp only [h2, chainTube, if_true, if_neg hn]
  have h2 : ∀ v v', s v v' = if (∀ a e, (NetPiece.chain o p a).point (v a) e =
      (q _).point (v' (chainJoint η m ⟨a, e⟩).1) (chainJoint η m ⟨a, e⟩).2) then
        δ (v none) * ∏ a, ε a (v (some a)) else 0 := fun v v' => by
    split_ifs with h3
    · exact hs v v' h3
    · push Not at h3
      exact hs' v v' h3
  simp only [h2, sum_filter]
  rw [← u.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  change (∑ z : ∀ a, (p a).solutions, if t x then _ else 0) = _
  split_ifs with h3
  · refine Eq.trans ?_ (congrArg (δ x * ·) (sum_words_eq_prod (fun i => (p i).point) ε _ _))
    refine Eq.trans (sum_congr rfl fun z _ => ?_) (mul_sum ..).symm
    rw [← (Equiv.piCongrRight k).sum_comp, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_ite, mul_zero]
    exact if_congr (h1 x z w) rfl rfl
  · exact sum_const_zero

end FurtherProofs.PropertyP
