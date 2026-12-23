/-
The insertions of the discs in terms of descendants.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.MarkedGraphs

/-!
# The insertions `[p₀] / (y - ψ)`

A disc attached to a fixed map inserts `[p₀] / (y - ψ)`, which is the sum over `k` of the
descendants `τ_k([p₀]) / y^(k+1)`.

## Main results

* `FurtherTheory.TorusKnotBrane.hasSum_closedGraphSum`: one disc, in every degree.
* `FurtherTheory.TorusKnotBrane.closedGraphSum_degree_zero_eq_sum`: all discs, in degree zero.
-/

noncomputable section

open Finset GromovWitten GromovWitten.TorusKnotBrane

namespace FurtherTheory.TorusKnotBrane

variable {K : Type*} [Field K] [Algebra ℚ K] {P Q g d n a b e : ℕ} {w : Fin 2 → Fin 3 → K}

/-- One more disc: it is attached to any vertex at `p₀`. -/
def addLeg (g d n a b e : ℕ) : FixedGraph g d n a b e × Fin a ≃ FixedGraph g d (n + 1) a b e where
  toFun x :=
    { genus := x.1.genus
      ends := x.1.ends
      degree := x.1.degree
      leg := Fin.cons x.2 x.1.leg
      connected := x.1.connected
      degree_pos := x.1.degree_pos
      degree_sum := x.1.degree_sum
      genus_eq := x.1.genus_eq }
  invFun Γ :=
    ({ genus := Γ.genus
       ends := Γ.ends
       degree := Γ.degree
       leg := fun j => Γ.leg j.succ
       connected := Γ.connected
       degree_pos := Γ.degree_pos
       degree_sum := Γ.degree_sum
       genus_eq := Γ.genus_eq }, Γ.leg 0)
  left_inv x := rfl
  right_inv Γ := by
    cases Γ
    simp only [FixedGraph.mk.injEq, true_and]
    exact Fin.cons_self_tail _

/-- The discs at a vertex to which the new one is not attached. -/
def legEquiv {k l : ℕ} (p : Fin k → Fin l) {u v : Fin l} (h : u ≠ v) :
    {j // p j = v} ≃ {j // (Fin.cons u p : Fin (k + 1) → Fin l) j = v} :=
  Equiv.ofBijective (fun j => ⟨j.1.succ, j.2⟩) ⟨fun i j h => Subtype.ext
    (Fin.succ_injective _ (congrArg Subtype.val h)), fun ⟨j, hj⟩ => by
      revert hj
      exact Fin.cases (fun hj => absurd hj h) (fun j hj => ⟨⟨j, hj⟩, rfl⟩) j⟩

/-- The discs at the vertex to which the new one is attached. -/
def newLegEquiv {k l : ℕ} (p : Fin k → Fin l) (u : Fin l) (β : Type) :
    Option ({j // p j = u} ⊕ β) ≃ {j // (Fin.cons u p : Fin (k + 1) → Fin l) j = u} ⊕ β :=
  Equiv.ofBijective (fun x => x.elim (Sum.inl ⟨0, rfl⟩) (Sum.map (fun j => ⟨j.1.succ, j.2⟩) id))
    ⟨by
      rintro (_ | i | i) (_ | j | j) h
      · rfl
      · simp [Subtype.ext_iff, Fin.ext_iff] at h
      · simp at h
      · simp [Subtype.ext_iff, Fin.ext_iff] at h
      · simpa [Subtype.ext_iff] using h
      · simp at h
      · simp at h
      · simp at h
      · simpa using h, by
      rintro (⟨j, hj⟩ | i)
      · revert hj
        exact Fin.cases (fun _ => ⟨none, rfl⟩) (fun j hj => ⟨some (Sum.inl ⟨j, hj⟩), rfl⟩) j
      · exact ⟨some (Sum.inr i), rfl⟩⟩

/-- The vertices to which the new disc is not attached keep their factors. -/
theorem vertexFactor_addLeg_of_ne (z : Fin n → K) (y : K) (Γ : FixedGraph g d n a b e) {u : Fin a}
    {v : Fin a ⊕ Fin b} (hv : v ≠ Sum.inl u) (c : Multiset ℕ) :
    vertexFactor w (Fin.cons y z : Fin (n + 1) → K) (addLeg g d n a b e (Γ, u)) v c =
      vertexFactor w z Γ v c := by
  rcases v with v | v
  · exact flagVertex_congr w 0 _ ((legEquiv Γ.leg fun h => hv (congrArg _ h.symm)).sumCongr
      (Equiv.refl _)) (by rintro (j | i) <;> rfl) c
  · rfl

/-- The vertex to which the new disc is attached. -/
theorem vertexFactor_addLeg (z : Fin n → K) (y : K) (Γ : FixedGraph g d n a b e) (u : Fin a)
    (c : Multiset ℕ) :
    vertexFactor w (Fin.cons y z : Fin (n + 1) → K) (addLeg g d n a b e (Γ, u)) (Sum.inl u) c =
      markedVertexContribution (Γ.genus (Sum.inl u)) (w 0) (Fin.cons y fun j =>
        Sum.elim (fun j : {j // Γ.leg j = u} => z j)
          (fun i : {i // (Γ.ends i).1 = u} => w 0 0 / (Γ.degree i : ℕ))
          ((Fintype.equivFin _).symm j)) c :=
  flagVertex_option w 0 _ (newLegEquiv Γ.leg u _) rfl (by rintro (i | i) <;> rfl) c

/-- The Euler class at `p₀` is not zero. -/
theorem prod_weightsAt_ne_zero (hP : 0 < P) (hQ : 0 < Q) {v : K} (hv : v ≠ 0) :
    ∏ i, weightsAt P Q v 0 i ≠ 0 := by
  have hS : -((P : ℚ) + Q) ≠ 0 := neg_ne_zero.2 (by positivity)
  refine prod_ne_zero_iff.2 fun i _ => smul_ne_zero ?_ hv
  fin_cases i
  exacts [hS, Nat.cast_ne_zero (R := ℚ).2 hP.ne', Nat.cast_ne_zero (R := ℚ).2 hQ.ne']

/-- **The insertion `[p₀] / (y - ψ)`** is the generating series of the descendants of the class of
the fixed point: for every `y` that is large against the weights `(P + Q) v / k` of the lines. -/
theorem hasSum_closedGraphSum (hP : 0 < P) (hQ : 0 < Q) {v : ℚ} (hv : v ≠ 0) (z : Fin n → ℚ)
    (γ : List (ℕ × (Fin 2 → ℚ))) (hs : 2 ≤ 2 * (g + d) + n + γ.length) {y : ℚ} (hy0 : y ≠ 0)
    (hy : 0 < d → ((P : ℚ) + Q) * |v| < |y|) :
    HasSum (fun k => y⁻¹ ^ (k + 1) *
        closedGraphSum P Q g d v ((k, ![∏ i, weightsAt P Q v 0 i, 0]) :: γ) n z)
      (closedGraphSum P Q g d v γ (n + 1) (Fin.cons y z)) := by
  simp only [closedGraphSum_cons, mul_sum, ← mul_div_assoc]
  simp only [closedGraphSum, sumFixedGraph, FixedGraph.markedWeight]
  refine hasSum_sum fun e _ => hasSum_sum fun a _ => hasSum_sum fun b _ => HasSum.div_const ?_ _
  rw [← (addLeg g d n a b e).sum_comp, Fintype.sum_prod_type]
  refine hasSum_sum fun Γ _ => ?_
  rw [sum_comm]
  refine hasSum_sum fun mark _ => ?_
  simp only [Fintype.sum_sum_type]
  set c := markPowers γ mark with hc
  set M := ∏ i, (γ.get i).2 (vertexPlace (mark i)) with hM
  have hr : ∀ k, ∑ u : Fin b, y⁻¹ ^ (k + 1) * (Γ.weight (weightsAt P Q v) z
      (Function.update c (Sum.inr u) (k ::ₘ c (Sum.inr u))) *
        ((![∏ i, weightsAt P Q v 0 i, 0] : Fin 2 → ℚ)
          (vertexPlace (Sum.inr u : Fin a ⊕ Fin b)) * M)) = 0 := fun k =>
    sum_eq_zero fun u _ => by simp [vertexPlace]
  simp only [hr, add_zero]
  refine hasSum_sum fun u _ => ?_
  set R := ∏ x ∈ univ \ {Sum.inl u}, vertexFactor (weightsAt P Q v) z Γ x (c x) with hR
  have hw : (addLeg g d n a b e (Γ, u)).weight (weightsAt P Q v)
      (Fin.cons y z : Fin (n + 1) → ℚ) c = edgeProduct (weightsAt P Q v) Γ *
        (vertexFactor (weightsAt P Q v) (Fin.cons y z : Fin (n + 1) → ℚ)
          (addLeg g d n a b e (Γ, u)) (Sum.inl u) (c (Sum.inl u)) * R) := by
    rw [weight_eq, prod_eq_mul_prod_sdiff_singleton (Sum.inl u) _ fun h => absurd (mem_univ _) h]
    refine congrArg₂ (· * ·) rfl (congrArg (_ * ·) (prod_congr rfl fun x hx => ?_))
    exact vertexFactor_addLeg_of_ne z y Γ (by simpa using hx) _
  have hS : (0 : ℚ) < (P : ℚ) + Q := by exact_mod_cast (by omega : 0 < P + Q)
  have hΔ : ∏ i, weightsAt P Q v 0 i ≠ 0 := prod_weightsAt_ne_zero hP hQ hv
  set F := Sum.elim (fun j : {j // Γ.leg j = u} => z j)
    fun i : {i // (Γ.ends i).1 = u} => weightsAt P Q v 0 0 / (Γ.degree i : ℕ) with hF
  have hcard : Fintype.card ({j // Γ.leg j = u} ⊕ {i // (Γ.ends i).1 = u}) =
      valence Γ (Sum.inl u) := by
    rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
    rfl
  have h0 : ¬((Γ.genus (Sum.inl u) : ℕ) = 0 ∧
      Fintype.card ({j // Γ.leg j = u} ⊕ {i // (Γ.ends i).1 = u}) = 0 ∧
        (c (Sum.inl u)).card ≤ 1) := by
    rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5, h6, h7⟩ := of_no_edge Γ (no_edge_of_valence Γ (hcard.symm.trans h2))
    rw [hc, h7] at h3
    omega
  have h1 : (Γ.genus (Sum.inl u) : ℕ) = 0 →
      Fintype.card ({j // Γ.leg j = u} ⊕ {i // (Γ.ends i).1 = u}) = 1 → c (Sum.inl u) = 0 →
        ∀ j, F ((Fintype.equivFin _).symm j) ≠ 0 ∧ |F ((Fintype.equivFin _).symm j)| < |y| := by
    intro h1 h2 h3 j
    rcases (Fintype.equivFin ({j // Γ.leg j = u} ⊕ {i // (Γ.ends i).1 = u})).symm j with j | i
    · exfalso
      obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h2
      obtain ⟨h4, h5, h6, h7⟩ := of_no_edge Γ (u := Sum.inl u) fun i => ⟨fun h =>
        Sum.inl_ne_inr ((hx (Sum.inl j)).trans (hx (Sum.inr ⟨i, Sum.inl_injective h⟩)).symm),
          Sum.inr_ne_inl⟩
      have h8 := h7 γ mark
      rw [← hc, h3, Multiset.card_zero] at h8
      omega
    · have hi := Γ.degree_pos i
      have hd : 0 < d := by
        rw [← Γ.degree_sum]
        exact hi.trans_le (single_le_sum (f := fun i => (Γ.degree i : ℕ)) (fun _ _ => Nat.zero_le _)
          (mem_univ i.1))
      refine ⟨div_ne_zero (prod_ne_zero_iff.1 hΔ 0 (mem_univ 0)) (Nat.cast_ne_zero.2 hi.ne'),
        lt_of_le_of_lt ?_ (hy hd)⟩
      simp only [hF, Sum.elim_inr, tangentWeights, if_true, Matrix.cons_val_zero, smul_eq_mul]
      rw [abs_div, abs_mul, abs_neg, abs_of_pos hS, Nat.abs_cast]
      exact div_le_self (by positivity) (by exact_mod_cast hi)
  have hs := hasSum_markedVertexContribution hΔ hy0 h0 h1
  rw [hF, ← vertexFactor_addLeg z y Γ u] at hs
  refine (congrArg₂ (fun (f : ℕ → ℚ) x => HasSum f x) (funext fun k => ?_) ?_).mpr
    (hs.mul_left (edgeProduct (weightsAt P Q v) Γ * R * M))
  · rw [weight_update, ← hR, show (![∏ i, weightsAt P Q v 0 i, 0] : Fin 2 → ℚ)
      (vertexPlace (Sum.inl u : Fin a ⊕ Fin b)) = ∏ i, weightsAt P Q v 0 i from rfl]
    simp only [vertexFactor, flagVertex]
    ring
  · refine (congrArg (· * M) hw).trans ?_
    ring

/-- **The insertions of the discs in degree zero**, all at once: the sum over the descendants is
finite. -/
theorem closedGraphSum_degree_zero_eq_sum (hP : 0 < P) (hQ : 0 < Q) {v : K} (hv : v ≠ 0)
    (z : Fin (n + 1) → K) (γ : List (ℕ × (Fin 2 → K))) (hs : 2 < 2 * g + (n + 1) + γ.length) {N : ℕ}
    (hN : 3 * g + (n + 1) + γ.length < N) :
    closedGraphSum P Q g 0 v γ (n + 1) z =
      ∑ k : Fin (n + 1) → Fin N, (∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1)) * closedGraphSum P Q g 0 v
        (γ ++ List.ofFn fun j => ((k j : ℕ), ![∏ i, weightsAt P Q v 0 i, 0])) := by
  have hΔ : ∏ i, weightsAt P Q v 0 i ≠ 0 := prod_weightsAt_ne_zero hP hQ hv
  have hc : ((γ.map Prod.fst : List ℕ) : Multiset ℕ).card = γ.length := by simp
  rw [closedGraphSum_degree_zero_disc, markedVertexContribution_eq_stableSum (N := N)
    (by rw [hc]; omega) (by rw [← Multiset.card_eq_zero, hc]; omega) (by rw [hc]; omega),
    ← sum_fin_eq_stableSum, mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have h : univ.val.map (fun j => (k j : ℕ)) + ((γ.map Prod.fst : List ℕ) : Multiset ℕ) =
      ((γ ++ List.ofFn fun j => ((k j : ℕ), (![∏ i, weightsAt P Q v 0 i, 0] : Fin 2 → K))).map
        Prod.fst : List ℕ) := by
    rw [List.map_append, List.map_ofFn, ← Multiset.coe_add, add_comm, Fin.univ_val_map]
    rfl
  rw [closedGraphSum_degree_zero, Fin.sum_univ_two, ← h]
  simp [Function.comp_def, pow_succ]
  field_simp

end FurtherTheory.TorusKnotBrane
