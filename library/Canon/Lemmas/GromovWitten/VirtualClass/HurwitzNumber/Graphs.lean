/-
Hurwitz numbers as sums over the graphs of fixed maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BranchNumber
import Canon.Lemmas.GromovWitten.VirtualClass.HurwitzNumber.Genera
import Canon.Lemmas.GromovWitten.VirtualClass.HurwitzNumber.PairsOfWords

/-!
# Hurwitz numbers by graphs

Take a cover of the sphere of degree `d` and genus `g` with `r` simple branch points, and move `j`
of them to `0` and the other ones to `∞`.  In the limit the cover is a map that a torus fixes.  So
the number of these covers is a sum over graphs with `j` branch points over `0`, for every `j`.

## Main definitions

* `GromovWitten.hurwitzWeight`: the number of covers that belong to a graph.

## Main results

* `GromovWitten.ncard_factorisations_eq_sumFixedGraph`: the number of covers, for every `j`.
-/

open Equiv Finset Function GromovWitten.TorusKnotBrane GromovWitten.FixedMaps
open scoped Nat

noncomputable section

namespace GromovWitten

variable {g d a b e j k : ℕ}

open Classical in
/-- A sum over the graphs of a given shape. -/
theorem sum_fixedGraph {M : Type*} [AddCommMonoid M]
    (F : (Fin e → Fin a × Fin b) → (Fin e → Fin (d + 1)) → (Fin a ⊕ Fin b → Fin (g + 1)) → M) :
    ∑ Γ : FixedGraph g d 0 a b e, F Γ.ends Γ.degree Γ.genus =
      ∑ f with (incidenceGraph f).Connected, ∑ D with (∀ i, 0 < (D i : ℕ)) ∧ ∑ i, (D i : ℕ) = d,
        ∑ h with (∑ v, (h v : ℕ)) + e + 1 = g + a + b, F f D h := by
  rw [sum_sigma', sum_sigma']
  refine (sum_bij (fun x hx => ?_) ?_ ?_ ?_ ?_).symm
  · simp only [mem_sigma, mem_filter, mem_univ, true_and] at hx
    exact ⟨x.2, x.1.1, x.1.2, Fin.elim0, hx.1.1, hx.1.2.1, hx.1.2.2, hx.2⟩
  · exact fun _ _ => mem_univ _
  · rintro ⟨⟨f, D⟩, h⟩ _ ⟨⟨f', D'⟩, h'⟩ _ hh
    injection hh with h1 h2 h3
    subst h1 h2 h3
    rfl
  · intro Γ _
    refine ⟨⟨⟨Γ.ends, Γ.degree⟩, Γ.genus⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_filter, mem_univ, true_and]
      exact ⟨⟨Γ.connected, Γ.degree_pos, Γ.degree_sum⟩, Γ.genus_eq⟩
    · obtain ⟨_, _, _, l, _, _, _, _⟩ := Γ
      congr
      exact Subsingleton.elim _ _
  · exact fun _ _ => rfl

/-- The product over the vertices of the numbers of factorisations, for a graph with `j` branch
points over `0`, divided by the degrees of the edges. -/
def hurwitzWeight (j : ℕ) (Γ : FixedGraph g d 0 a b e) : ℂ :=
  if ∑ u, branchNumber Γ (.inl u) = j then
    (∏ v, PowerSeries.coeff (branchNumber Γ v)
      (transitiveSeries (edgeDegrees Γ.ends (fun i => Γ.degree i) v))) /
        ∏ i, ((Γ.degree i : ℕ) : ℂ) else 0

open Classical in
/-- Pairs of words by the numbered graphs of fixed maps. -/
theorem sum_pairs_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hd : Fintype.card α = d) (hr : j + k + 2 = 2 * g + 2 * d) :
    (∑ x ∈ words (transpositions α) j ×ˢ words (transpositions α) k with
        x.1.prod * x.2.prod = 1 ∧ wordSetoid (x.1 ++ x.2) = ⊤,
      ∑ c ∈ numberings (Perm.SameCycle.setoid x.1.prod) e,
        #{f : Fin e → Fin a × Fin b | Prod.fst ∘ f ∘ c ∈ numberings (wordSetoid x.1) a ∧
          Prod.snd ∘ f ∘ c ∈ numberings (wordSetoid x.2) b} : ℂ) =
    d ! * j ! * k ! * ∑ Γ : FixedGraph g d 0 a b e, hurwitzWeight j Γ := by
  have hd0 : 0 < d := hd ▸ Fintype.card_pos
  obtain rfl | he := Nat.eq_zero_or_pos e
  · have h1 : IsEmpty (FixedGraph g d 0 a b 0) := ⟨fun Γ => hd0.ne Γ.degree_sum⟩
    have h2 (s : Setoid α) : numberings s 0 = ∅ := eq_empty_of_forall_notMem fun f _ =>
      (f (Classical.arbitrary α)).elim0
    simp [h2]
  let m (f : Fin e → Fin a × Fin b) (D : Fin e → Fin (d + 1)) (v : Fin a ⊕ Fin b) : ℕ :=
    ∑ k with .inl (f k).1 = v ∨ .inr (f k).2 = v, ((D k : ℕ) + 1)
  let F (f : Fin e → Fin a × Fin b) (D : Fin e → Fin (d + 1)) (h : Fin a ⊕ Fin b → Fin (g + 1)) :
      ℂ := if ∑ u, (2 * (h (.inl u) : ℕ) + m f D (.inl u) - 2) = j then
    (∏ v, PowerSeries.coeff (2 * (h v : ℕ) + m f D v - 2)
      (transitiveSeries (edgeDegrees f (fun i => D i) v))) / ∏ i, ((D i : ℕ) : ℂ) else 0
  have h := congrArg (Nat.cast : ℕ → ℂ) (sum_pairs (α := α) (a := a) (b := b) (e := e) j k)
  push_cast at h
  rw [h, show ∑ Γ : FixedGraph g d 0 a b e, hurwitzWeight j Γ = ∑ Γ : FixedGraph g d 0 a b e,
    F Γ.ends Γ.degree Γ.genus from rfl, sum_fixedGraph, mul_sum]
  refine sum_congr rfl fun f hf => ?_
  rw [sum_numberings_eq hd he (mem_filter.1 hf).2, mul_sum]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨hD0, hD1⟩ := (mem_filter.1 hD).2
  set μ := edgeDegrees f fun i => D i with hμ
  have hm (v) : (μ v).sum + (μ v).length = m f D v := sum_edgeDegrees_add_length _ v
  have hne (v) : μ v ≠ [] := edgeDegrees_ne_nil (mem_filter.1 hf).2 he _ v
  have hpos : ∀ v, ∀ k ∈ μ v, 0 < k := fun v => List.forall_mem_map.2 fun i _ => hD0 i
  have hfib {l : ℕ} (p : Fin e → Fin l) : ∑ u, ∑ k with p k = u, ((D k : ℕ) + 1) = d + e :=
    (sum_fiberwise _ _ _).trans (by simp [sum_add_distrib, hD1])
  have h2 := coeff_prod_mul_coeff_prod (g := g) (d := d) (e := e) (j := j) (k := k)
    (F := fun v => transitiveSeries (μ v)) (m := m f D)
    (fun v => ?_) (fun v r h => ?_) ?_ ?_ (card_vertices_le_of_connected (mem_filter.1 hf).2) hr
  · have h3 : ∑ h : Fin a ⊕ Fin b → Fin (g + 1) with (∑ v, (h v : ℕ)) + e + 1 = g + a + b,
        F f D h = PowerSeries.coeff j (∏ u, transitiveSeries (μ (.inl u))) *
          PowerSeries.coeff k (∏ u, transitiveSeries (μ (.inr u))) / ∏ i, ((D i : ℕ) : ℂ) := by
      rw [h2, sum_div]
      exact sum_congr rfl fun h _ => by rw [ite_div, zero_div]
    rw [h3]
    simp only [hμ, edgeDegrees_inl, edgeDegrees_inr]
    ring
  · have h3 := List.length_pos_of_ne_nil (hne v)
    have h4 := List.length_le_sum_of_one_le (μ v) (hpos v)
    have := hm v
    omega
  · obtain ⟨h, hh⟩ := exists_genus_of_coeff_ne_zero (hpos v) (hne v) h
    exact ⟨h, by rw [hh, add_assoc, hm]⟩
  · exact Eq.trans (by simp only [m, Sum.inl.injEq, reduceCtorEq, or_false]) (hfib fun k => (f k).1)
  · exact Eq.trans (by simp only [m, Sum.inr.injEq, reduceCtorEq, false_or]) (hfib fun k => (f k).2)

/-- The words of a given length, cut into two words. -/
theorem card_words_add {X : Type*} (S : Finset X) (P : List X → Prop) [DecidablePred P] :
    #{w ∈ words S (j + k) | P w} = #{x ∈ words S j ×ˢ words S k | P (x.1 ++ x.2)} := by
  refine card_nbij' (fun w => (w.take j, w.drop j)) (fun x => x.1 ++ x.2) (fun w hw => ?_)
    (fun x hx => ?_) (fun w _ => List.take_append_drop j w) fun x hx => ?_
  · obtain ⟨hw, h⟩ := mem_filter.1 hw
    obtain ⟨h1, h2⟩ := mem_words.1 hw
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_words.2 ⟨by simp [h1], fun x hx => ?_⟩,
      mem_words.2 ⟨by simp [h1], fun x hx => ?_⟩⟩, (List.take_append_drop j w).symm ▸ h⟩
    exacts [h2 x (List.mem_of_mem_take hx), h2 x (List.mem_of_mem_drop hx)]
  · obtain ⟨hx, h⟩ := mem_filter.1 hx
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    rw [mem_words] at h1 h2
    exact mem_filter.2 ⟨mem_words.2 ⟨by simp [h1.1, h2.1], fun y hy =>
      (List.mem_append.1 hy).elim (h1.2 y) (h2.2 y)⟩, h⟩
  · have h1 := (mem_words.1 (mem_product.1 (mem_filter.1 hx).1).1).1
    exact Prod.ext (List.take_left' h1) (List.drop_left' h1)

/-- **Hurwitz numbers by graphs**, with `j` branch points over `0` and `k` over `∞`. -/
theorem ncard_factorisations_eq_sumFixedGraph (hd : 0 < d) (hr : j + k + 2 = 2 * g + 2 * d) :
    ((factorisations (fun _ : Fin d => 1) (j + k)).ncard : ℂ) = d ! * j ! * k ! *
      sumFixedGraph g d 0 fun Γ => hurwitzWeight j Γ := by
  classical
  have : Nonempty (Σ _ : Fin d, Fin 1) := ⟨⟨⟨0, hd⟩, 0⟩⟩
  have hα : Fintype.card (Σ _ : Fin d, Fin 1) = d := by simp
  have hrot : rotation (fun _ : Fin d => 1) = 1 :=
    Perm.ext fun x => Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  have hset : transitiveFactorizations (j + k) (1 : Perm (Σ _ : Fin d, Fin 1)) =
      ({w ∈ words (transpositions (Σ _ : Fin d, Fin 1)) (j + k) |
        w.prod = 1 ∧ wordSetoid w = ⊤} : Finset _) := by
    ext w
    rw [mem_coe, mem_filter, mem_words, transitiveFactorizations, Set.mem_ofPred_eq, and_assoc]
    refine and_congr_right fun _ => and_congr (by simp [mem_transpositions]) (and_congr_right
      fun _ => ⟨fun h => eq_top_iff.2 fun x y _ => MulAction.exists_smul_eq _ y x,
        fun h => ⟨fun x y => (h.symm ▸ trivial : wordSetoid w y x)⟩⟩)
  rw [← ncard_transitiveFactorizations, hrot, hset, Set.ncard_coe_finset, card_words_add,
    card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  simp only [List.prod_append]
  have h1 := fun x (hx : x ∈ ({x ∈ words (transpositions (Σ _ : Fin d, Fin 1)) j ×ˢ
      words (transpositions (Σ _ : Fin d, Fin 1)) k | x.1.prod * x.2.prod = 1 ∧
        wordSetoid (x.1 ++ x.2) = ⊤} : Finset _)) =>
    sum_card_numbered_graphs ℂ (t := Perm.SameCycle.setoid x.1.prod) (s₁ := wordSetoid x.1)
      (s₂ := wordSetoid x.2) (d := d) (setoid_prod_le_wordSetoid _)
      (fun y z h => setoid_prod_le_wordSetoid x.2
        (eq_inv_of_mul_eq_one_right (mem_filter.1 hx).2.1 ▸ Perm.sameCycle_inv.2 h)) (by simp)
  rw [sum_congr rfl fun x hx => (h1 x hx).symm, sum_comm]
  simp only [sumFixedGraph, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_div, sum_pairs_eq hα hr, mul_div_assoc]

end GromovWitten
