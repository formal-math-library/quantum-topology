/-
The divisor equation for the fixed-point sums of the torus-knot branes.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.StringEquation
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.FixedIntegral

/-!
# The divisor equation

A marking without `ψ` on a vertex multiplies it by the sum of the inverses of its flag parameters,
by the string equation.  At `p₁` these inverses are the degrees of the edges over `P + Q`, so an
insertion of the class `H` multiplies the invariant of degree `d` by `d`.

## Main results

* `GromovWitten.TorusKnotBrane.flagVertex_replicate_zero`: the string equation at a vertex.
* `GromovWitten.TorusKnotBrane.closedGraphSum_replicate`,
  `GromovWitten.TorusKnotBrane.openInvariant_replicate`: the divisor equation.
-/

noncomputable section

open Finset

namespace GromovWitten.TorusKnotBrane

/-- At the parameter `1` the tangent weights are `tangentWeights`. -/
theorem closedGraphSum_one (P Q g d : ℕ) {n : ℕ} (z : Fin n → ℚ)
    (γ : List (ℕ × (Fin 2 → ℚ))) :
    closedGraphSum P Q g d 1 γ n z =
      ∑ e ∈ range (d + 1), ∑ a ∈ range (e + 2), ∑ b ∈ range (e + 2),
        (∑ Γ : FixedGraph g d n a b e, ∑ mark : Fin γ.length → Fin a ⊕ Fin b,
          Γ.weight (tangentWeights P Q) z
              (fun v => ((univ.filter fun i => mark i = v).val.map fun i => (γ.get i).1)) *
            ∏ i, (γ.get i).2 (vertexPlace (mark i))) /
          ((a.factorial * b.factorial * e.factorial : ℕ) : ℚ) := by
  simp only [closedGraphSum, sumFixedGraph, FixedGraph.markedWeight, smul_eq_mul,
    mul_one]

/-- Without markings the invariant is the sum of the weights of the graphs. -/
theorem closedGraphSum_nil (P Q g d : ℕ) {n : ℕ} (z : Fin n → ℚ) :
    closedGraphSum P Q g d 1 [] n z =
      ∑ e ∈ range (d + 1), ∑ a ∈ range (e + 2), ∑ b ∈ range (e + 2),
        (∑ Γ : FixedGraph g d n a b e, Γ.weight (tangentWeights P Q) z) /
          ((a.factorial * b.factorial * e.factorial : ℕ) : ℚ) := by
  simp [closedGraphSum_one, Pi.zero_def]

/-- The string equation at a vertex with flags numbered by any type. -/
theorem flagVertex_replicate_zero (P Q : ℕ) (α : Fin 2) (h : ℕ) {ι : Type} [Fintype ι] [Nonempty ι]
    (z : ι → ℚ) (hz : ∀ i, 0 < z i) (l : ℕ) :
    flagVertex (tangentWeights P Q) α h z (Multiset.replicate l 0) =
      (∑ i, (z i)⁻¹) ^ l * flagVertex (tangentWeights P Q) α h z := by
  rw [flagVertex, markedVertexContribution_replicate_zero Fintype.card_pos (fun j => hz _),
    Equiv.sum_comp (Fintype.equivFin ι).symm fun i => (z i)⁻¹]
  simp [flagVertex, markedVertexContribution]

variable {P Q g d n a b e : ℕ}

/-- Every vertex at `p₁` of a graph with an insertion is on an edge. -/
theorem FixedGraph.nonempty_edges (Γ : FixedGraph g d (n + 1) a b e) (v : Fin b) :
    Nonempty {i // (Γ.ends i).2 = v} := by
  obtain ⟨w, hw, -⟩ := (Γ.connected.preconnected (Sum.inr v)
    (Sum.inl (Γ.leg 0))).exists_isPath.choose.exists_eq_cons_of_ne (by simp)
  simp only [incidenceGraph, SimpleGraph.fromRel_adj] at hw
  obtain ⟨-, ⟨i, h, -⟩ | ⟨i, -, h⟩⟩ := hw
  · exact absurd h Sum.inr_ne_inl
  · exact ⟨⟨i, (Sum.inr_injective h).symm⟩⟩

/-- **The divisor equation at a graph.**  The markings with `H` and without `ψ` multiply a graph by
the degrees of the edges at their vertices at `p₁`. -/
theorem FixedGraph.weight_mul_prod_hyperplane (hPQ : 0 < P + Q) (z : Fin (n + 1) → ℚ)
    (Γ : FixedGraph g d (n + 1) a b e) {ι : Type} [Fintype ι] (mark : ι → Fin a ⊕ Fin b) :
    Γ.weight (tangentWeights P Q) z (fun v => Multiset.replicate #{i | mark i = v} 0) *
        ∏ i, (![0, (P : ℚ) + Q] : Fin 2 → ℚ) (vertexPlace (mark i)) =
      Γ.weight (tangentWeights P Q) z * ∏ i, Sum.elim (fun _ => 0)
        (fun v => ∑ j : {j // (Γ.ends j).2 = v}, ((Γ.degree j : ℕ) : ℚ)) (mark i) := by
  classical
  by_cases hl : ∃ i u, mark i = Sum.inl u
  · obtain ⟨i, u, hu⟩ := hl
    rw [prod_eq_zero (mem_univ i) (by simp [hu, vertexPlace]),
      prod_eq_zero (mem_univ i) (by simp [hu]), mul_zero, mul_zero]
  push Not at hl
  have hr : ∀ i, ∃ v, mark i = Sum.inr v := fun i => by
    rcases hv : mark i with u | v
    · exact absurd hv (hl i u)
    · exact ⟨v, rfl⟩
  choose mv hmv using hr
  have h0 : ∀ u : Fin a, #{i | mark i = Sum.inl u} = 0 := fun u => by simp [hl]
  have hS : ((P : ℚ) + Q) ≠ 0 := by exact_mod_cast (by omega : P + Q ≠ 0)
  have hflag : ∀ v, flagVertex (tangentWeights P Q) 1 (Γ.genus (Sum.inr v))
      (fun i : {i // (Γ.ends i).2 = v} => tangentWeights P Q 1 0 / (Γ.degree i : ℕ))
      (Multiset.replicate #{i | mark i = Sum.inr v} 0) =
      ((∑ j : {j // (Γ.ends j).2 = v}, ((Γ.degree j : ℕ) : ℚ)) / ((P : ℚ) + Q)) ^
          #{i | mark i = Sum.inr v} *
        flagVertex (tangentWeights P Q) 1 (Γ.genus (Sum.inr v))
          fun i : {i // (Γ.ends i).2 = v} => tangentWeights P Q 1 0 / (Γ.degree i : ℕ) := fun v => by
    have := Γ.nonempty_edges v
    rw [flagVertex_replicate_zero _ _ _ _ _ (fun i => div_pos ?_ ?_)]
    · congr 2
      rw [sum_div]
      exact sum_congr rfl fun i _ => by simp [tangentWeights, inv_div]
    · simpa [tangentWeights] using (by exact_mod_cast hPQ : (0 : ℚ) < (P : ℚ) + Q)
    · exact_mod_cast Γ.degree_pos i
  have hfib : ∀ f : Fin b → ℚ, ∏ v, f v ^ #{i | mark i = Sum.inr v} = ∏ i, f (mv i) := fun f => by
    rw [← prod_fiberwise (univ : Finset ι) mv fun i => f (mv i)]
    refine prod_congr rfl fun v _ => ?_
    rw [prod_congr rfl (g := fun _ => f v) fun i hi => by rw [(mem_filter.1 hi).2], prod_const]
    exact congrArg _ (congrArg card (filter_congr fun i _ => by simp [hmv]))
  simp only [FixedGraph.weight]
  simp only [hflag, h0, Multiset.replicate_zero, Pi.zero_apply, prod_mul_distrib]
  rw [hfib]
  simp only [hmv, vertexPlace, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero,
    prod_div_distrib, prod_const]
  field_simp

/-- **The divisor equation**: each insertion of `H` multiplies the invariant of degree `d` by
`d`. -/
theorem closedGraphSum_replicate (hPQ : 0 < P + Q) (z : Fin (n + 1) → ℚ) (l : ℕ) :
    closedGraphSum P Q g d 1 (List.replicate l (0, ![0, (P : ℚ) + Q])) (n + 1) z =
      (d : ℚ) ^ l * closedGraphSum P Q g d 1 [] (n + 1) z := by
  rw [closedGraphSum_nil, closedGraphSum_one, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_div_assoc, mul_sum]
  refine congrArg (· / _) (sum_congr rfl fun Γ _ => ?_)
  simp only [List.get_eq_getElem, List.getElem_replicate, Multiset.map_const', card_val]
  rw [sum_congr rfl fun m _ => Γ.weight_mul_prod_hyperplane hPQ z m]
  rw [← mul_sum, mul_comm ((d : ℚ) ^ l), ← Fintype.sum_pow, List.length_replicate]
  refine congrArg (fun x => Γ.weight (tangentWeights P Q) z * x ^ l) ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const_zero, zero_add]
  have := congrArg (Nat.cast : ℕ → ℚ) Γ.degree_sum
  push_cast at this
  rw [← this, ← sum_fiberwise (univ : Finset (Fin e)) (fun j => (Γ.ends j).2)]
  exact sum_congr rfl fun v _ => (sum_subtype (p := fun j => (Γ.ends j).2 = v) _ (fun j => by simp) fun j => ((Γ.degree j : ℕ) : ℚ)).symm

/-- Without insertions the open invariant is the product of the disc factors with the sum. -/
theorem openInvariant_nil (hP : 0 < P) (hQ : 0 < Q) (g d : ℕ) {μ : Fin n → ℕ} (hμ : ∀ j, 0 < μ j) :
    openInvariant P Q g d μ =
      (∏ j, diskFactor P Q (μ j)) * closedGraphSum P Q g d 1 [] n fun j => 1 / (μ j : ℚ) :=
  openInvariant_eq_mul hP hQ hμ []

/-- The divisor equation for the open invariants. -/
theorem openInvariant_replicate (hP : 0 < P) (hQ : 0 < Q) {μ : Fin (n + 1) → ℕ} (hμ : ∀ j, 0 < μ j)
    (l : ℕ) : openInvariant P Q g d μ (List.replicate l ![0, (P : ℚ) + Q]) =
      (d : ℚ) ^ l * openInvariant P Q g d μ := by
  rw [openInvariant_eq_mul hP hQ hμ, openInvariant_nil hP hQ g d hμ, List.map_replicate,
    closedGraphSum_replicate (Nat.add_pos_left hP Q)]
  ring

end GromovWitten.TorusKnotBrane
