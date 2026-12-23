/-
Products over the edges of a finite tree with numbered vertices.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Products over the edges of a tree

If the vertices of a tree are numbered so that each but the first is joined to an earlier one, its
parent, then the edges are the pairs of a vertex and its parent.  A product over the edges is a
product over the later vertices.

## Main results

* `FurtherNotions.PlumbingWRT.prod_edges_eq_prod_parents`: the product over the edges.
* `FurtherNotions.PlumbingWRT.prod_pow_ncard_neighborSet`: the product of the powers of the vertices
  by their degrees.
-/

namespace FurtherNotions.PlumbingWRT

variable {R : Type*} [CommMonoid R]

open Classical in
/-- A product of a symmetric function over the pairs `u < v` of neighbours is a product over the
edges. -/
theorem prod_lt_adj_eq_prod_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) (h : Fin n → Fin n → R)
    (hh : ∀ u v, h u v = h v u) :
    ∏ u, ∏ v, (if u < v ∧ G.Adj u v then h u v else 1) =
      ∏ e ∈ G.edgeFinset, Sym2.lift ⟨h, hh⟩ e := by
  rw [← Finset.prod_product', ← Finset.prod_filter]
  refine Finset.prod_bij (fun x _ => s(x.1, x.2)) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    (fun e he => ?_) fun x _ => rfl
  · simpa using (Finset.mem_filter.1 hx).2.2
  · have h1 := (Finset.mem_filter.1 hx).2.1
    have h2 := (Finset.mem_filter.1 hy).2.1
    rcases Sym2.eq_iff.1 hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Prod.ext e1 e2
    · rw [e1, e2] at h1
      exact absurd h1 h2.not_gt
  · induction e with
    | _ u v =>
      have huv : G.Adj u v := by simpa using he
      rcases lt_or_gt_of_ne huv.ne with h1 | h1
      · exact ⟨(u, v), by simp [h1, huv], rfl⟩
      · exact ⟨(v, u), by simp [h1, huv.symm], Sym2.eq_swap⟩

open Classical in
/-- **Products over the edges of a tree.**  Let the vertices of a tree be numbered so that each one
but the first is joined to an earlier one.  Then a product of a symmetric function over the pairs
`u < v` of neighbours is the product over the later vertices and their parents. -/
theorem prod_edges_eq_prod_parents {m : ℕ} {G : SimpleGraph (Fin (m + 1))} (hG : G.IsTree)
    (σ : Equiv.Perm (Fin (m + 1))) (p : Fin m → Fin (m + 1)) (hp : ∀ b, (p b).val ≤ b.val)
    (hadj : ∀ b, G.Adj (σ (p b)) (σ b.succ)) (h : Fin (m + 1) → Fin (m + 1) → R)
    (hh : ∀ u v, h u v = h v u) :
    ∏ u, ∏ v, (if u < v ∧ G.Adj u v then h u v else 1) = ∏ b, h (σ (p b)) (σ b.succ) := by
  rw [prod_lt_adj_eq_prod_edgeFinset G h hh]
  have hinj : Function.Injective fun b : Fin m => s(σ (p b), σ b.succ) := fun b b' e => by
    rcases Sym2.eq_iff.1 e with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact Fin.succ_injective _ (σ.injective h2)
    · have h1' := congrArg Fin.val (σ.injective h1)
      have h2' := congrArg Fin.val (σ.injective h2)
      have := hp b
      have := hp b'
      simp only [Fin.val_succ] at h1' h2'
      omega
  have himg : Finset.univ.image (fun b : Fin m => s(σ (p b), σ b.succ)) = G.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le (fun e he => ?_) ?_
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 he
      simpa using hadj b
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have := hG.card_edgeFinset
      rw [Fintype.card_fin] at this
      omega
  rw [← himg, Finset.prod_image fun b _ b' _ e => hinj e]
  rfl

open Classical in
/-- The product of the powers of a function of the vertices by their degrees is a product over the
edges. -/
theorem prod_pow_ncard_neighborSet {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → R) :
    ∏ v, f v ^ (G.neighborSet v).ncard =
      ∏ u, ∏ v, (if u < v ∧ G.Adj u v then f u * f v else 1) := by
  have h1 : ∀ v, f v ^ (G.neighborSet v).ncard = (∏ w, if v < w ∧ G.Adj v w then f v else 1) *
      ∏ w, if w < v ∧ G.Adj w v then f v else 1 := fun v => by
    have h2 : ∀ w, ((if v < w ∧ G.Adj v w then f v else 1) *
        if w < v ∧ G.Adj w v then f v else 1) = if G.Adj v w then f v else 1 := fun w => by
      by_cases h : G.Adj v w
      · rcases lt_or_gt_of_ne h.ne with h' | h'
        · simp [h, h', h'.not_gt]
        · simp [h, h.symm, h', h'.not_gt]
      · simp [h, show ¬ G.Adj w v from fun h' => h h'.symm]
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun w _ => h2 w, ← Finset.prod_filter,
      Finset.prod_const, Set.ncard_eq_toFinset_card']
    congr 2
    ext w
    simp
  rw [Finset.prod_congr rfl fun v _ => h1 v, Finset.prod_mul_distrib,
    Finset.prod_comm (f := fun v w => if w < v ∧ G.Adj w v then f v else 1),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by split_ifs <;> simp

end FurtherNotions.PlumbingWRT
