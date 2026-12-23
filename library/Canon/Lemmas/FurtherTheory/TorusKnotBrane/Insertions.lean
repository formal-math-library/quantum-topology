/-
Interior insertions without cotangent classes in the open invariants of the torus-knot branes.
-/
import Canon.Lemmas.Homfly.FangZong.DivisorEquation

/-!
# The string and divisor equations of the torus-knot branes

An insertion of a class `γ` without `ψ` multiplies the open invariant of degree `d` with windings
`μ` by `γ(p₀) ∑ μ_j + (γ(p₁) - γ(p₀)) d / (P + Q)`.  For `γ = 1` this is the string equation, for
`γ = H` the divisor equation.  At a vertex an insertion gives the sum of the inverses of the flag
parameters; over a graph the flags of an edge cancel against each other.

## Main results

* `FurtherTheory.TorusKnotBrane.openInvariant_insertions`: the open invariant with insertions.
-/

noncomputable section

open Finset GromovWitten GromovWitten.TorusKnotBrane

namespace FurtherTheory.TorusKnotBrane

variable {h m : ℕ} {w : Fin 3 → ℚ} {z : Fin m → ℚ}

/-- The string equation at a vertex whose flags have any signs: an insertion without `ψ` gives the
sum of the inverses of the flag parameters. -/
theorem markedVertexContribution_replicate_zero (hm : 0 < m) (hz : ∀ j, z j ≠ 0)
    (h2 : h = 0 → m = 2 → ∑ j, z j ≠ 0) (l : ℕ) :
    markedVertexContribution h w z (Multiset.replicate l 0) =
      (∑ j, (z j)⁻¹) ^ l * markedVertexContribution h w z 0 := by
  have hval : ∀ l, 2 < 2 * h + (m + l) → markedVertexContribution h w z (Multiset.replicate l 0) =
      (∏ i, w i) ^ ((m : ℤ) - 1) * markedSum h w z l (3 * h + m + l + 1) := fun l hs => by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [← sum_fin_eq_markedSum, Multiset.replicate_zero,
        vertex_eq_sum h w z fun _ => ⟨by omega, by omega⟩]
      simp
    · rw [markedSum_eq_of_le l (N := 3 * h + m + l) (by omega) (Nat.le_succ _),
        ← sum_fin_eq_markedSum, markedVertexContribution, if_neg (by
        simp [Multiset.eq_zero_iff_forall_notMem, Multiset.mem_replicate]; omega),
        if_neg (by simp; omega), Multiset.card_replicate]
  have h3 : ∀ d : Multiset ℕ, d.card = 3 → d.sum = 0 →
      hodgeIntegral 0 d (∏ i, dualHodgePolynomial 0 (w i)) = 1 := fun d hd hs => by
    rw [hodgeIntegral_zero_prod_dual, psiNumber_zero_three d hd hs, map_one]
  induction l with
  | zero => simp
  | succ l ih =>
    by_cases hs : 2 < 2 * h + (m + l)
    · have hstep := markedSum_succ (w := w) (z := z) l hs (N := 3 * h + m + l + 1) (by omega)
      rw [hval l hs] at ih
      rw [hval (l + 1) (by omega),
        show 3 * h + m + (l + 1) + 1 = 3 * h + m + l + 1 + 1 by omega, hstep]
      linear_combination (∑ j, (z j)⁻¹) * ih
    · obtain ⟨rfl, hml⟩ : h = 0 ∧ m + l ≤ 2 := by omega
      rcases (show (m = 1 ∧ l = 0) ∨ (m = 1 ∧ l = 1) ∨ (m = 2 ∧ l = 0) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [vertex_zero_one]
        simp [markedVertexContribution, hz 0]
      · rw [hval 2 (by omega), markedSum_eq_of_le 2 (N := 1) (by omega) (by omega), markedSum]
        simp [vertex_zero_one, h3]
        field_simp [hz 0]
      · have h0 := h2 rfl rfl
        rw [Fin.sum_univ_two] at h0
        rw [hval 1 (by omega), markedSum_eq_of_le 1 (N := 1) (by omega) (by omega), markedSum]
        rw [vertex_zero_two w hz, ← Fin.prod_univ_three w]
        simp [h3, Fin.sum_univ_two, Fin.prod_univ_two]
        field_simp [hz 0, hz 1]
        ring

/-- The string equation at a vertex with flags numbered by any type. -/
theorem flagVertex_replicate_zero (P Q : ℕ) (α : Fin 2) (h : ℕ) {ι : Type} [Fintype ι] [Nonempty ι]
    (z : ι → ℚ) (hz : ∀ i, z i ≠ 0) (h2 : h = 0 → Fintype.card ι = 2 → ∑ i, z i ≠ 0) (l : ℕ) :
    flagVertex (tangentWeights P Q) α h z (Multiset.replicate l 0) =
      (∑ i, (z i)⁻¹) ^ l * flagVertex (tangentWeights P Q) α h z := by
  rw [flagVertex, markedVertexContribution_replicate_zero Fintype.card_pos (fun j => hz _)
    (fun hh hc => by rw [Equiv.sum_comp (Fintype.equivFin ι).symm z]; exact h2 hh hc),
    Equiv.sum_comp (Fintype.equivFin ι).symm fun i => (z i)⁻¹]
  simp [flagVertex]

variable {P Q g d n a b e : ℕ}

/-- A line of degree `(P + Q) μ` contributes nothing: both its normal summands have a weight zero
there. -/
theorem edgeContribution_eq_zero (hP : 0 < P) (hQ : 0 < Q) {μ : ℕ} (hμ : 0 < μ) :
    edgeContribution (tangentWeights P Q 0 0) (tangentWeights P Q 0 1) (tangentWeights P Q 0 2)
      (-1) (-1) ((P + Q) * μ) = 0 := by
  have hS : ((P : ℚ) + Q) ≠ 0 := by exact_mod_cast (by omega : P + Q ≠ 0)
  have hμ' : (μ : ℚ) ≠ 0 := by exact_mod_cast hμ.ne'
  have h0 : lineBundleFactor (tangentWeights P Q 0 0) (tangentWeights P Q 0 1) (-1)
      ((P + Q) * μ) = 0 := by
    rw [lineBundleFactor, if_neg (by decide)]
    refine prod_eq_zero (i := P * μ) (mem_Icc.2 ⟨Nat.mul_pos hP hμ, ?_⟩) ?_
    · have : 0 < Q * μ := Nat.mul_pos hQ hμ
      simp [add_mul]
      omega
    · simp [tangentWeights]
      field_simp
      ring
  rw [edgeContribution, h0]
  ring

/-- Every vertex at `p₀` of a graph with a disc has a disc or an edge. -/
theorem nonempty_flags (Γ : FixedGraph g d (n + 1) a b e) (u : Fin a) :
    Nonempty ({j // Γ.leg j = u} ⊕ {i // (Γ.ends i).1 = u}) := by
  by_cases hu : Γ.leg 0 = u
  · exact ⟨Sum.inl ⟨0, hu⟩⟩
  obtain ⟨w, hw, -⟩ := (Γ.connected.preconnected (Sum.inl u)
    (Sum.inl (Γ.leg 0))).exists_isPath.choose.exists_eq_cons_of_ne
      fun h => hu (Sum.inl_injective h).symm
  simp only [incidenceGraph, SimpleGraph.fromRel_adj] at hw
  obtain ⟨-, ⟨i, h, -⟩ | ⟨i, -, h⟩⟩ := hw
  · exact ⟨Sum.inr ⟨i, (Sum.inl_injective h).symm⟩⟩
  · exact absurd h Sum.inl_ne_inr

/-- The sum of the inverses of the flag parameters at a vertex: the windings of its discs and the
degrees of its edges over `-(P + Q)` at `p₀`, over `P + Q` at `p₁`. -/
def flagSum (P Q : ℕ) (μ : Fin n → ℕ) (Γ : FixedGraph g d n a b e) : Fin a ⊕ Fin b → ℚ :=
  Sum.elim
    (fun u => ∑ j : {j // Γ.leg j = u}, (μ j : ℚ) -
      ∑ i : {i // (Γ.ends i).1 = u}, ((Γ.degree i : ℕ) : ℚ) / ((P : ℚ) + Q))
    fun v => ∑ i : {i // (Γ.ends i).2 = v}, ((Γ.degree i : ℕ) : ℚ) / ((P : ℚ) + Q)

/-- Two flags of a vertex at `p₀` cancel only if the graph has no weight. -/
theorem sum_flags_ne_zero (hP : 0 < P) (hQ : 0 < Q) {μ : Fin (n + 1) → ℕ} (hμ : ∀ j, 0 < μ j)
    (Γ : FixedGraph g d (n + 1) a b e)
    (hΓ : ∀ i, edgeContribution (tangentWeights P Q 0 0) (tangentWeights P Q 0 1)
      (tangentWeights P Q 0 2) (-1) (-1) (Γ.degree i : ℕ) ≠ 0) (u : Fin a)
    (hu : Fintype.card ({j // Γ.leg j = u} ⊕ {i // (Γ.ends i).1 = u}) = 2) :
    ∑ f, Sum.elim (fun j : {j // Γ.leg j = u} => 1 / (μ j : ℚ))
      (fun i : {i // (Γ.ends i).1 = u} => tangentWeights P Q 0 0 / (Γ.degree i : ℕ)) f ≠ 0 := by
  have hS : (0 : ℚ) < (P : ℚ) + Q := by exact_mod_cast (by omega : 0 < P + Q)
  have hμ' : ∀ j, (0 : ℚ) < 1 / μ j := fun j => by
    have := hμ j
    positivity
  have hk : ∀ i, tangentWeights P Q 0 0 / (Γ.degree i : ℕ) < 0 := fun i =>
    div_neg_of_neg_of_pos (neg_neg_of_pos hS) (by exact_mod_cast Γ.degree_pos i)
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fintype.card_sum] at hu
  rcases (show (Fintype.card {j // Γ.leg j = u} = 2 ∧ Fintype.card {i // (Γ.ends i).1 = u} = 0) ∨
      (Fintype.card {j // Γ.leg j = u} = 1 ∧ Fintype.card {i // (Γ.ends i).1 = u} = 1) ∨
      (Fintype.card {j // Γ.leg j = u} = 0 ∧ Fintype.card {i // (Γ.ends i).1 = u} = 2) by omega)
    with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := Fintype.card_eq_zero_iff.1 h2
    have : Nonempty {j // Γ.leg j = u} := Fintype.card_pos_iff.1 (by omega)
    refine ne_of_gt (add_pos_of_pos_of_nonneg (sum_pos (fun j _ => hμ' _) univ_nonempty) ?_)
    exact (Fintype.sum_empty _).ge
  · obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.1 h1
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 h2
    rw [Fintype.sum_eq_single j fun x hx => absurd (hj x) hx,
      Fintype.sum_eq_single i fun x hx => absurd (hi x) hx]
    intro h0
    refine hΓ i ?_
    have hki : ((Γ.degree i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Γ.degree_pos i).ne'
    have hj0 : ((μ j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (hμ j).ne'
    have : (Γ.degree i : ℕ) = (P + Q) * μ j := by
      simp only [tangentWeights, if_true, Matrix.cons_val_zero] at h0
      field_simp at h0
      have : ((Γ.degree i : ℕ) : ℚ) = ((P : ℚ) + Q) * μ j := by linear_combination h0
      exact_mod_cast this
    rw [this]
    exact edgeContribution_eq_zero hP hQ (hμ j)
  · have := Fintype.card_eq_zero_iff.1 h1
    have : Nonempty {i // (Γ.ends i).1 = u} := Fintype.card_pos_iff.1 (by omega)
    refine ne_of_lt (add_neg_of_nonpos_of_neg ?_ (sum_neg (fun i _ => hk _) univ_nonempty))
    exact (Fintype.sum_empty _).le

/-- **Insertions at a graph**: each gives the sum of the inverses of the flags at its vertex. -/
theorem weight_insertions (hP : 0 < P) (hQ : 0 < Q) {μ : Fin (n + 1) → ℕ} (hμ : ∀ j, 0 < μ j)
    (Γ : FixedGraph g d (n + 1) a b e) {ι : Type} [Fintype ι] (mark : ι → Fin a ⊕ Fin b) :
    Γ.weight (tangentWeights P Q) (fun j => 1 / (μ j : ℚ))
        (fun v => Multiset.replicate #{i | mark i = v} 0) =
      Γ.weight (tangentWeights P Q) (fun j => 1 / (μ j : ℚ)) * ∏ i, flagSum P Q μ Γ (mark i) := by
  classical
  by_cases hΓ : ∀ i, edgeContribution (tangentWeights P Q 0 0) (tangentWeights P Q 0 1)
      (tangentWeights P Q 0 2) (-1) (-1) (Γ.degree i : ℕ) ≠ 0
  swap
  · push Not at hΓ
    obtain ⟨i, hi⟩ := hΓ
    simp only [FixedGraph.weight]
    rw [prod_eq_zero (mem_univ i) hi]
    simp
  have hS : (0 : ℚ) < (P : ℚ) + Q := by exact_mod_cast (by omega : 0 < P + Q)
  have hk : ∀ i, (0 : ℚ) < (Γ.degree i : ℕ) := fun i => by exact_mod_cast Γ.degree_pos i
  have hl : ∀ u, flagVertex (tangentWeights P Q) 0 (Γ.genus (Sum.inl u))
      (Sum.elim (fun j : {j // Γ.leg j = u} => 1 / (μ j : ℚ))
        fun i : {i // (Γ.ends i).1 = u} => tangentWeights P Q 0 0 / (Γ.degree i : ℕ))
      (Multiset.replicate #{i | mark i = Sum.inl u} 0) =
      flagSum P Q μ Γ (Sum.inl u) ^ #{i | mark i = Sum.inl u} *
        flagVertex (tangentWeights P Q) 0 (Γ.genus (Sum.inl u))
          (Sum.elim (fun j : {j // Γ.leg j = u} => 1 / (μ j : ℚ))
            fun i : {i // (Γ.ends i).1 = u} => tangentWeights P Q 0 0 / (Γ.degree i : ℕ)) := by
    intro u
    have := nonempty_flags Γ u
    rw [flagVertex_replicate_zero _ _ _ _ _ ?_ fun _ => sum_flags_ne_zero hP hQ hμ Γ hΓ u]
    · congr 2
      have hi : ∀ i : {i // (Γ.ends i).1 = u}, (tangentWeights P Q 0 0 / (Γ.degree i : ℕ))⁻¹ =
          -(((Γ.degree i : ℕ) : ℚ) / ((P : ℚ) + Q)) := fun i => by
        rw [inv_div, ← div_neg]
        rfl
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, one_div, inv_inv, hi, sum_neg_distrib, flagSum,
        sub_eq_add_neg]
    · rintro (j | i)
      · have := hμ j
        simp
        omega
      · exact (div_neg_of_neg_of_pos (neg_neg_of_pos hS) (hk i)).ne
  have hr : ∀ v, flagVertex (tangentWeights P Q) 1 (Γ.genus (Sum.inr v))
      (fun i : {i // (Γ.ends i).2 = v} => tangentWeights P Q 1 0 / (Γ.degree i : ℕ))
      (Multiset.replicate #{i | mark i = Sum.inr v} 0) =
      flagSum P Q μ Γ (Sum.inr v) ^ #{i | mark i = Sum.inr v} *
        flagVertex (tangentWeights P Q) 1 (Γ.genus (Sum.inr v))
          fun i : {i // (Γ.ends i).2 = v} => tangentWeights P Q 1 0 / (Γ.degree i : ℕ) := by
    intro v
    have := Γ.nonempty_edges v
    have hpos : ∀ i, (0 : ℚ) < tangentWeights P Q 1 0 / (Γ.degree i : ℕ) := fun i =>
      div_pos hS (hk i)
    rw [flagVertex_replicate_zero _ _ _ _ _ (fun i => (hpos _).ne')
      fun _ _ => (sum_pos (fun i _ => hpos _) univ_nonempty).ne']
    simp [flagSum, tangentWeights, inv_div]
  have hfib : ∀ f : Fin a ⊕ Fin b → ℚ, ∏ v, f v ^ #{i | mark i = v} = ∏ i, f (mark i) :=
    fun f => by
      rw [← prod_fiberwise (univ : Finset ι) mark fun i => f (mark i)]
      refine prod_congr rfl fun v _ => ?_
      rw [prod_congr rfl (g := fun _ => f v) fun i hi => by rw [(mem_filter.1 hi).2], prod_const]
  simp only [FixedGraph.weight]
  simp only [hl, hr, Pi.zero_apply, prod_mul_distrib]
  rw [← hfib, Fintype.prod_sum_type]
  ring

/-- The flags of the edges cancel: a class with the values `x` at `p₀` and `y` at `p₁` gets
`x ∑ μ_j + (y - x) d / (P + Q)` over a graph. -/
theorem sum_flagSum_mul (μ : Fin n → ℕ) (Γ : FixedGraph g d n a b e) (c : Fin 2 → ℚ) :
    ∑ v, flagSum P Q μ Γ v * c (vertexPlace v) =
      c 0 * ∑ j, (μ j : ℚ) + (c 1 - c 0) * d / ((P : ℚ) + Q) := by
  have hfib : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → ℚ) (p : ι → κ),
      ∑ u, ∑ i : {i // p i = u}, f i = ∑ i, f i := fun f p => by
    rw [← sum_fiberwise univ p]
    exact sum_congr rfl fun u _ => (sum_subtype (p := fun i => p i = u) _ (fun i => by simp) f).symm
  have hd : ∑ i, ((Γ.degree i : ℕ) : ℚ) = d := by exact_mod_cast Γ.degree_sum
  simp only [Fintype.sum_sum_type, flagSum, Sum.elim_inl, Sum.elim_inr, vertexPlace, sub_mul,
    sum_sub_distrib, ← sum_mul]
  rw [hfib (fun j => (μ j : ℚ)) Γ.leg,
    hfib (fun i => ((Γ.degree i : ℕ) : ℚ) / ((P : ℚ) + Q)) fun i => (Γ.ends i).1,
    hfib (fun i => ((Γ.degree i : ℕ) : ℚ) / ((P : ℚ) + Q)) fun i => (Γ.ends i).2, ← sum_div, hd]
  ring

/-- **The open invariant with insertions**: a class `γ` without `ψ` multiplies the invariant of
degree `d` with windings `μ` by `γ(p₀) ∑ μ_j + (γ(p₁) - γ(p₀)) d / (P + Q)`. -/
theorem openInvariant_insertions (hP : 0 < P) (hQ : 0 < Q) {μ : Fin (n + 1) → ℕ}
    (hμ : ∀ j, 0 < μ j) (γ : List (Fin 2 → ℚ)) :
    openInvariant P Q g d μ γ =
      (γ.map fun c => c 0 * ∑ j, (μ j : ℚ) + (c 1 - c 0) * d / ((P : ℚ) + Q)).prod *
        openInvariant P Q g d μ := by
  set s : (Fin 2 → ℚ) → ℚ := fun c => c 0 * ∑ j, (μ j : ℚ) + (c 1 - c 0) * d / ((P : ℚ) + Q)
    with hs
  suffices h : closedGraphSum P Q g d 1 (γ.map fun c => (0, c)) _ (fun j => 1 / (μ j : ℚ)) =
      (γ.map s).prod * closedGraphSum P Q g d 1 [] _ fun j => 1 / (μ j : ℚ) by
    rw [openInvariant_eq_mul hP hQ hμ, openInvariant_nil hP hQ g d hμ, h]
    ring
  rw [closedGraphSum_nil, closedGraphSum_one, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_div_assoc, mul_sum]
  refine congrArg (· / _) (sum_congr rfl fun Γ _ => ?_)
  simp only [List.get_eq_getElem, List.getElem_map, Multiset.map_const', card_val]
  simp only [weight_insertions hP hQ hμ Γ, mul_assoc, ← prod_mul_distrib, ← mul_sum]
  rw [mul_comm, ← Fintype.prod_sum fun (i : Fin (γ.map fun c => (0, c)).length) v =>
    flagSum P Q μ Γ v * (γ[(i : ℕ)]'(by simpa using i.2)) (vertexPlace v)]
  simp only [sum_flagSum_mul]
  refine congrArg (· * _) ?_
  rw [← Fin.prod_univ_fun_getElem]
  exact Fintype.prod_equiv (finCongr (by simp)) _ _ fun i => rfl

end FurtherTheory.TorusKnotBrane
