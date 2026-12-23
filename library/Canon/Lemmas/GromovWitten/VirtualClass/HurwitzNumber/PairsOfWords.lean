/-
Pairs of words of transpositions, counted by their graphs.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Count.NumberedCycles
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Vertex
import Canon.Lemmas.GromovWitten.VirtualClass.HurwitzNumber.Incidence

/-!
# Pairs of words and their graphs

Two words of transpositions with inverse products have a graph: its vertices are the orbits of both
words, and its edges the cycles of their products.  The words with a given graph are counted by the
factorisations of rotations at its vertices.

## Main results

* `GromovWitten.sum_pairs`: pairs of words by their graphs.
* `GromovWitten.sum_numberings_eq`: the pairs with one graph, by the lengths of the cycles.
-/

open Equiv Finset Function GromovWitten.TorusKnotBrane
open scoped Nat

noncomputable section

namespace GromovWitten

variable {α : Type*} [Fintype α] [DecidableEq α] {a b e : ℕ}

open Classical in
/-- Pairs of words by their graphs. -/
theorem sum_pairs [Nonempty α] (j k : ℕ) :
    ∑ x ∈ words (transpositions α) j ×ˢ words (transpositions α) k with
        x.1.prod * x.2.prod = 1 ∧ wordSetoid (x.1 ++ x.2) = ⊤,
      ∑ c ∈ numberings (Perm.SameCycle.setoid x.1.prod) e,
        #{f : Fin e → Fin a × Fin b | Prod.fst ∘ f ∘ c ∈ numberings (wordSetoid x.1) a ∧
          Prod.snd ∘ f ∘ c ∈ numberings (wordSetoid x.2) b} =
    ∑ f : Fin e → Fin a × Fin b with (incidenceGraph f).Connected,
      ∑ y : Perm α × (α → Fin e) with y.2 ∈ numberings (Perm.SameCycle.setoid y.1) e,
        #{v ∈ words (transpositions α) j |
          v.prod = y.1 ∧ Prod.fst ∘ f ∘ y.2 ∈ numberings (wordSetoid v) a} *
        #{w ∈ words (transpositions α) k |
          w.prod = y.1⁻¹ ∧ Prod.snd ∘ f ∘ y.2 ∈ numberings (wordSetoid w) b} := by
  have hconn {v w : List (Perm α)} {σ : Perm α} {c : α → Fin e} {f : Fin e → Fin a × Fin b}
      (hc : c ∈ numberings (Perm.SameCycle.setoid σ) e)
      (hv : Prod.fst ∘ f ∘ c ∈ numberings (wordSetoid v) a)
      (hw : Prod.snd ∘ f ∘ c ∈ numberings (wordSetoid w) b) :
      (incidenceGraph f).Connected ↔ wordSetoid (v ++ w) = ⊤ := by
    rw [mem_numberings] at hc hv hw
    exact connected_incidenceGraph_iff hc.1 (Surjective.of_comp (g := c) hv.1)
      (Surjective.of_comp (g := c) hw.1) hv.2 hw.2
  simp only [← card_sigma, ← card_product]
  refine card_nbij' (fun x => ⟨x.2.2, (x.1.1.prod, x.2.1), x.1⟩) (fun y => ⟨y.2.2, y.2.1.2, y.1⟩)
    ?_ ?_ (fun _ _ => rfl) ?_
  · rintro ⟨⟨v, w⟩, c, f⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_product, mem_univ,
      true_and] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7⟩ := h
    exact ⟨(hconn h5 h6 h7).2 h4, h5, ⟨h1, h6⟩, h2, eq_inv_of_mul_eq_one_right h3, h7⟩
  · rintro ⟨f, ⟨σ, c⟩, v, w⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_product, mem_univ,
      true_and] at h ⊢
    obtain ⟨h1, h2, ⟨h3, rfl, h4⟩, h5, h6, h7⟩ := h
    exact ⟨⟨⟨h3, h5⟩, h6 ▸ mul_inv_cancel _, (hconn h2 h4 h7).1 h1⟩, h2, h4, h7⟩
  · rintro ⟨f, ⟨σ, c⟩, v, w⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_product] at h
    obtain ⟨-, -, ⟨-, rfl, -⟩, -⟩ := h
    rfl

/-- Permutations with numbered cycles by the lengths of these. -/
theorem sum_numberings_eq [Nonempty α] {d : ℕ} (hd : Fintype.card α = d)
    {f : Fin e → Fin a × Fin b} (he : 0 < e) (hf : (incidenceGraph f).Connected) (j k : ℕ) :
    (∑ y : Perm α × (α → Fin e) with y.2 ∈ numberings (Perm.SameCycle.setoid y.1) e,
      #{v ∈ words (transpositions α) j |
          v.prod = y.1 ∧ Prod.fst ∘ f ∘ y.2 ∈ numberings (wordSetoid v) a} *
        #{w ∈ words (transpositions α) k |
          w.prod = y.1⁻¹ ∧ Prod.snd ∘ f ∘ y.2 ∈ numberings (wordSetoid w) b} : ℂ) =
    ∑ D : Fin e → Fin (d + 1) with (∀ i, 0 < (D i : ℕ)) ∧ ∑ i, (D i : ℕ) = d,
      d ! / (∏ i, (D i : ℕ) : ℂ) *
        ((j ! * PowerSeries.coeff j (∏ u, transitiveSeries
          (((List.finRange e).filter fun i => (f i).1 = u).map fun i => D i))) *
        (k ! * PowerSeries.coeff k (∏ u, transitiveSeries
          (((List.finRange e).filter fun i => (f i).2 = u).map fun i => D i)))) := by
  subst hd
  let g : Perm α × (α → Fin e) → Fin e → Fin (Fintype.card α + 1) := fun y i =>
    ⟨#{x | y.2 x = i}, Nat.lt_succ_of_le (card_le_univ _)⟩
  have hg : ∀ y ∈ ({y | y.2 ∈ numberings (Perm.SameCycle.setoid y.1) e} : Finset _),
      g y ∈ ({D | (∀ i, 0 < (D i : ℕ)) ∧ ∑ i, (D i : ℕ) = Fintype.card α} : Finset _) :=
    fun y hy => mem_filter.2 ⟨mem_univ _, fun i => card_pos.2 ?_, ?_⟩
  · rw [← sum_fiberwise_of_maps_to hg]
    refine sum_congr rfl fun D hD => ?_
    obtain ⟨h0, hs⟩ := (mem_filter.1 hD).2
    have hN : ({y ∈ ({y | y.2 ∈ numberings (Perm.SameCycle.setoid y.1) e} : Finset _) | g y = D} :
        Finset (Perm α × (α → Fin e))) = numberedCycles α fun i => D i := by
      ext y
      rw [mem_filter, mem_filter_univ, mem_numberedCycles, mem_numberings]
      refine ⟨fun h => ⟨h.1.2, fun i => congrArg Fin.val (congrFun h.2 i)⟩, fun h =>
        ⟨⟨fun i => ?_, h.1⟩, funext fun i => Fin.ext (h.2 i)⟩⟩
      obtain ⟨x, hx⟩ := card_pos.1 ((h0 i).trans_eq (h.2 i).symm)
      exact ⟨x, (mem_filter.1 hx).2⟩
    have hp := surjective_of_connected hf he
    have hc {y : Perm α × (α → Fin e)} (hy : y ∈ numberedCycles α fun i => D i) :=
      congrArg₂ (· * ·)
        (card_words_of_orbits (mem_numberedCycles.1 hy).1 (mem_numberedCycles.1 hy).2 h0 hp.1 j)
        (card_words_of_orbits (σ := y.1⁻¹)
          (fun x z => ((mem_numberedCycles.1 hy).1 x z).trans Perm.sameCycle_inv.symm)
          (mem_numberedCycles.1 hy).2 h0 hp.2 k)
    have h1 : (∏ i, (D i : ℕ) : ℂ) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (h0 i).ne'
    rw [hN, ← card_numberedCycles_mul h0 hs, Nat.cast_mul, Nat.cast_prod,
      mul_div_cancel_right₀ _ h1, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy => hc hy
  · obtain ⟨x, hx⟩ := (mem_numberings.1 (mem_filter.1 hy).2).1 i
    exact ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  · exact (card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_univ (y.2 x))).symm

end GromovWitten
