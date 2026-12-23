import Canon.Lemmas.JonesDichotomy.CodeNetwork
import Canon.Lemmas.JonesDichotomy.Route
import Mathlib.Algebra.Module.BigOperators

/-!
# Folding a network of code operators over words that realise them

Let `act` send a word (a list of letters of any kind) to a linear map of a module, the first
letter acting first, and let `e` be a family of vectors indexed by the bit words of `B` blocks.
If the word `W op` of every operator `op` of a list acts on the family as a scalar `c op` times
the matrix of the operator, then the concatenation of the words acts on the family as the product
of the scalars times the matrix of the list (`JonesDichotomy.act_flatMap_eq_netMatrix`).

A diagonal operator of two far blocks is routed: a word that acts as the operator of the blocks
`x`, `y`, between words that exchange neighbouring bits and the same words in the opposite order,
acts as the operator of the blocks to which the exchanges send `x` and `y`
(`JonesDichotomy.act_route_placeDiag`, with `JonesRep.Generic.routeBlock` for the places).

For the network of a formula the column at the zero word is a multiple of the zero word, so words
that realise its operators send `e 0` to the number of satisfying assignments times a monomial and
the product of their scalars, times `e 0` (`JonesDichotomy.act_flatMap_cnfNet`).
-/

namespace JonesDichotomy

variable {K : Type*} [Field K] {M : Type*} [AddCommMonoid M] [Module K M] {α : Type*}

/-- Words that act on a family of vectors as scalars times the matrices of code operators: their
concatenation along a list of operators acts as the product of the scalars times the matrix of
the list. -/
theorem act_flatMap_eq_netMatrix (δ : K) (B : ℕ) (act : List α → M →ₗ[K] M)
    (hnil : act [] = LinearMap.id) (happ : ∀ u v, act (u ++ v) = act v ∘ₗ act u)
    (e : (Fin B → Bool) → M) (W : CodeOp → List α) (c : CodeOp → K) (ops : List CodeOp)
    (h : ∀ op ∈ ops, ∀ s, act (W op) (e s) = c op • ∑ s', opMatrix δ B op s' s • e s')
    (s : Fin B → Bool) :
    act (ops.flatMap W) (e s) = (ops.map c).prod • ∑ s', netMatrix δ B ops s' s • e s' := by
  induction ops generalizing s with
  | nil =>
    simp only [List.flatMap_nil, hnil, LinearMap.id_coe, id_eq, List.map_nil, List.prod_nil,
      one_smul, netMatrix, List.reverse_nil, Matrix.one_apply]
    rw [Finset.sum_eq_single s (fun t _ hts => by rw [if_neg hts, zero_smul])
      (fun hs => absurd (Finset.mem_univ s) hs), if_pos rfl, one_smul]
  | cons op ops ih =>
    have hnet : netMatrix δ B (op :: ops) = netMatrix δ B ops * opMatrix δ B op := by
      simp only [netMatrix, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [List.flatMap_cons, happ, LinearMap.comp_apply, h op List.mem_cons_self s, map_smul,
      map_sum, List.map_cons, List.prod_cons, hnet, mul_smul]
    congr 1
    have hstep : ∀ t : Fin B → Bool, act (ops.flatMap W) (opMatrix δ B op t s • e t) =
        (ops.map c).prod • ∑ s', (netMatrix δ B ops s' t * opMatrix δ B op t s) • e s' := by
      intro t
      rw [map_smul, ih (fun op' hop' => h op' (List.mem_cons_of_mem _ hop')) t, smul_comm,
        Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [smul_smul, mul_comm]
    rw [Finset.sum_congr rfl fun t _ => hstep t, ← Finset.smul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_smul]

/-- A diagonal operator of two blocks on a family of vectors is a multiple of the vector. -/
theorem sum_placeDiag_smul (B x y : ℕ) (G : Bool → Bool → K) (e : (Fin B → Bool) → M)
    (s : Fin B → Bool) :
    ∑ s', placeDiag B x y G s' s • e s' = placeDiag B x y G s s • e s := by
  refine Finset.sum_eq_single s (fun t _ hts => ?_) (fun hs => absurd (Finset.mem_univ s) hs)
  rw [placeDiag, Matrix.diagonal_apply_ne _ hts, zero_smul]

open JonesRep.Generic in
/-- **Routing.** A word that acts on a family of vectors as a diagonal operator of the blocks
`x`, `y`, after words that exchange neighbouring bits and before the same words in the opposite
order, acts as the diagonal operator of the blocks to which the exchanges send `x` and `y`. -/
theorem act_route_placeDiag (B : ℕ) (act : List α → M →ₗ[K] M)
    (happ : ∀ u v, act (u ++ v) = act v ∘ₗ act u) (e : (Fin B → Bool) → M)
    (swp : ℕ → List α) (hswp : ∀ t, t + 1 < B → ∀ s, act (swp t) (e s) = e (swapBits t s))
    (Wg : List α) (c : K) (G : Bool → Bool → K) {x y : ℕ} (hx : x < B) (hy : y < B)
    (hg : ∀ s, act Wg (e s) = c • ∑ s', placeDiag B x y G s' s • e s')
    (cs : List ℕ) (hcs : ∀ t ∈ cs, t + 1 < B) (s : Fin B → Bool) :
    act (cs.flatMap swp ++ Wg ++ cs.reverse.flatMap swp) (e s) =
      c • ∑ s', placeDiag B (routeBlock cs x) (routeBlock cs y) G s' s • e s' := by
  induction cs generalizing s with
  | nil =>
    simp only [List.flatMap_nil, List.reverse_nil, List.nil_append, List.append_nil]
    exact hg s
  | cons t cs ih =>
    have ht : t + 1 < B := hcs t List.mem_cons_self
    have hcs' : ∀ t' ∈ cs, t' + 1 < B := fun t' ht' => hcs t' (List.mem_cons_of_mem _ ht')
    have hw : (t :: cs).flatMap swp ++ Wg ++ (t :: cs).reverse.flatMap swp =
        swp t ++ ((cs.flatMap swp ++ Wg ++ cs.reverse.flatMap swp) ++ swp t) := by
      simp only [List.flatMap_cons, List.reverse_cons, List.flatMap_append, List.flatMap_nil,
        List.append_nil, List.append_assoc]
    have hx' := routeBlock_lt hcs' hx
    have hy' := routeBlock_lt hcs' hy
    rw [hw, happ, LinearMap.comp_apply, hswp t ht s, happ, LinearMap.comp_apply,
      ih hcs' (swapBits t s), sum_placeDiag_smul, sum_placeDiag_smul, map_smul, map_smul,
      hswp t ht, swapBits_swapBits]
    congr 2
    have hrb : ∀ z, routeBlock (t :: cs) z = Equiv.swap t (t + 1) (routeBlock cs z) := fun _ => rfl
    rw [placeDiag, placeDiag, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      dif_pos ⟨hx', hy'⟩, dif_pos ⟨routeBlock_lt hcs hx, routeBlock_lt hcs hy⟩,
      swapBits_apply ht s hx', swapBits_apply ht s hy']
    simp only [hrb]

/-- Words that realise the operators of the network of a formula send the vector of the zero
word to a multiple of itself: the product of their scalars times the monomial of the network
times the number of satisfying assignments. -/
theorem act_flatMap_cnfNet (δ : K) (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) (V : ℕ) (Φ : CNF)
    (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) (act : List α → M →ₗ[K] M)
    (hnil : act [] = LinearMap.id) (happ : ∀ u v, act (u ++ v) = act v ∘ₗ act u)
    (e : (Fin (cnfNet V Φ).1 → Bool) → M) (W : CodeOp → List α) (c : CodeOp → K)
    (h : ∀ op ∈ (cnfNet V Φ).2, ∀ s,
      act (W op) (e s) = c op • ∑ s', opMatrix δ (cnfNet V Φ).1 op s' s • e s') :
    act ((cnfNet V Φ).2.flatMap W) (e fun _ => false) =
      (((cnfNet V Φ).2.map c).prod * (netScalar δ V Φ * (numSat V Φ : K))) •
        e fun _ => false := by
  rw [act_flatMap_eq_netMatrix δ _ act hnil happ e W c _ h, mul_smul]
  congr 1
  rw [Finset.sum_eq_single (fun _ => false)
    (fun s _ hs => by rw [netMatrix_cnfNet_apply δ hδ hΔ V Φ hΦ, if_neg hs, zero_smul])
    (fun hs => absurd (Finset.mem_univ _) hs), netMatrix_cnfNet δ hδ hΔ V Φ hΦ]

end JonesDichotomy
