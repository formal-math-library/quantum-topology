/-
The invariants of the torus-knot branes as sums over graphs of products of Hodge integrals.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.VertexInsertions
import Canon.Lemmas.Homfly.FangZong.GraphSum
import Canon.Lemmas.FurtherNotions.FixedLocus.Cover
import Canon.Lemmas.FurtherNotions.FixedLocus.Parameters
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.DiscContribution

/-!
# The integrals over the fixed loci as products over the graphs

The space of the fixed maps with a given graph is a product over the vertices, so the integral over it
is the product of the Hodge integrals of the vertices and of the factors of the edges and discs.

## Main results

* `GromovWitten.TorusKnotBrane.discClass_one_div`: a disc.
* `GromovWitten.TorusKnotBrane.FixedGraph.integral_eq`: a graph.
* `GromovWitten.TorusKnotBrane.fixedPointInvariant_eq`: the closed invariants.
* `GromovWitten.TorusKnotBrane.openInvariant_eq_mul`: the open invariants.
-/

noncomputable section

open Finset FurtherTheory.TorusKnotBrane FurtherNotions FurtherNotions.TorusKnotBrane

namespace GromovWitten.TorusKnotBrane

variable {P Q : ℕ}

/-- **The contribution of a disc** is `D(μ)`. -/
theorem discClass_one_div (hP : 0 < P) (hQ : 0 < Q) {μ : ℕ} (hμ : 0 < μ) :
    discClass P Q μ 1 / μ = diskFactor P Q μ := by
  have hf : ∀ k, ((P * μ + k).factorial : ℂ) =
      (P * μ).factorial * ∏ m ∈ Icc 1 k, ((P * μ + m : ℕ) : ℂ) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_Icc_succ_top (by omega), ← mul_assoc, ← ih, ← add_assoc, Nat.factorial_succ,
        Nat.cast_mul, mul_comm]
  rw [discClass, mul_div_assoc, mul_div_assoc, movingEuler_disc hP hQ hμ, div_div,
    one_div_mul_cancel (Nat.cast_ne_zero.2 hμ.ne'), div_one,
    show ((P + Q) * μ - 1).factorial = (P * μ + (Q * μ - 1)).factorial by
      rw [add_mul, Nat.add_sub_assoc (Nat.mul_pos hQ hμ)],
    hf, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), diskFactor]
  push_cast
  ring

/-! ### Vertices -/

/-- The values at the numbers with a property. -/
theorem coe_map_filter_finRange {α : Type*} {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (f : Fin n → α) : (((List.finRange n).filter p).map f : Multiset α) =
      (univ : Finset {j // p j}).val.map fun j : {j // p j} => f j := by
  rw [← Finset.subtype_univ, ← Function.comp_def f, ← Multiset.map_map]
  exact congrArg (fun s => s.map f) (congrArg val (subtype_map p (s := univ))).symm

variable {K : Type*} [Field K] [Algebra ℚ K] {g d n a b e : ℕ}

/-- A vertex with its flags in a list. -/
theorem markedVertexContribution_getElem (w : Fin 2 → Fin 3 → K) (α : Fin 2) (h : ℕ) {ι : Type}
    [Fintype ι] {L : List K} {z : ι → K} (hL : (L : Multiset K) = univ.val.map z)
    (c : Multiset ℕ) :
    markedVertexContribution h (w α) (fun j : Fin L.length => L[j]) c = flagVertex w α h z c := by
  obtain ⟨e, he⟩ := Homfly.TorusKnot.exists_equiv_of_map_eq (w := fun j : Fin L.length => L[j])
    (w' := z) (by
      rw [← hL, Fin.univ_val_map]
      exact congrArg _ List.ofFn_getElem)
  rw [flagVertex_eq w α h e]
  simp only [he]

/-- The weights of the tangent lines at a vertex of the discs of windings `μ` and of the covers of
the base line. -/
def FixedGraph.flags (P Q : ℕ) (v : ℂ) (μ : Fin n → ℕ) (Γ : FixedGraph g d n a b e)
    (u : Fin a ⊕ Fin b) : List ℂ :=
  ((List.finRange n).filter fun j => Sum.inl (Γ.leg j) = u).map (fun j => v / μ j) ++
    ((List.finRange e).filter fun j => Sum.inl (Γ.ends j).1 = u ∨ Sum.inr (Γ.ends j).2 = u).map
      fun j => tangentWeights P Q (vertexPlace u) 0 * v / Γ.degree j

/-- **The integral over the locus of a graph** is the product of the contributions of its edges and
vertices, for any tangent weights `w` at the fixed points and any weights `x` of the discs. -/
theorem FixedGraph.fixedLocus_integral_eq {w : Fin 2 → Fin 3 → ℂ} (hw : ∀ α, w α 0 ≠ 0)
    {x : Fin n → ℂ} (hx : ∀ j, x j ≠ 0) (Γ : FixedGraph g d n a b e)
    (c : Fin a ⊕ Fin b → List ℕ) :
    FixedLocus.integral (fun i => Γ.genus (finSumFinEquiv.symm i))
        (fun i => w (vertexPlace (finSumFinEquiv.symm i)))
        (fun j s => (finSumFinEquiv (bif s then .inr (Γ.ends j).2 else .inl (Γ.ends j).1), 0))
        (fun _ => ![2, -1, -1]) (fun j => Γ.degree j) (fun i => c (finSumFinEquiv.symm i))
        (fun i => ((List.finRange n).filter fun j =>
          .inl (Γ.leg j) = finSumFinEquiv.symm i).map x) = Γ.weight w x fun u => c u := by
  let L (u : Fin a ⊕ Fin b) : List ℂ :=
    ((List.finRange n).filter fun j => Sum.inl (Γ.leg j) = u).map x ++
      ((List.finRange e).filter fun j => Sum.inl (Γ.ends j).1 = u ∨ Sum.inr (Γ.ends j).2 = u).map
        fun j => w (vertexPlace u) 0 / Γ.degree j
  have hL0 (u : Fin a) : (L (.inl u) : Multiset ℂ) = univ.val.map
      (Sum.elim (fun j : {j // Γ.leg j = u} => x j)
        fun i : {i // (Γ.ends i).1 = u} => w 0 0 / (Γ.degree i : ℕ)) := by
    rw [← univ_disjSum_univ, val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map,
      Multiset.map_map]
    simp only [L, Sum.inl.injEq, reduceCtorEq, or_false, ← Multiset.coe_add,
      coe_map_filter_finRange]
    rfl
  have hL1 (u : Fin b) : (L (.inr u) : Multiset ℂ) = univ.val.map
      fun i : {i // (Γ.ends i).2 = u} => w 1 0 / (Γ.degree i : ℕ) := by
    simp only [L, Sum.inr.injEq, reduceCtorEq, false_or, decide_false, List.filter_false,
      List.map_nil, List.nil_append, coe_map_filter_finRange]
    rfl
  have hd : ∀ j, ((Γ.degree j : ℕ) : ℂ) ≠ 0 := fun j => Nat.cast_ne_zero.2 (Γ.degree_pos j).ne'
  have hz : ∀ u, ∀ y ∈ L u, y ≠ 0 := fun u y hy => by
    rw [List.mem_append, List.mem_map, List.mem_map] at hy
    obtain ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ := hy
    exacts [hx j, div_ne_zero (hw _) (hd j)]
  have hc : ∀ j, coverClass (w 0 0) (w 0) ![2, -1, -1] (Γ.degree j) =
      (Γ.degree j : ℕ) * edgeContribution (w 0 0) (w 0 1) (w 0 2) (-1) (-1) (Γ.degree j) :=
        fun j => by
    have hl : ∀ i ≠ 0, (![2, -1, -1] : Fin 3 → ℤ) i = -1 := by decide
    refine coverClass_eq_edgeContribution (hw 0) rfl (Γ.degree_pos j).ne' fun i hi k hk => ?_
    have := Γ.degree_pos j
    rw [hl i hi, mem_Icc] at hk
    omega
  rw [FixedLocus.integral_eq_prod _ _ _ (FixedLocus.branches_bipartite _ _ _ _ _) fun i => hz _]
  have hp := finSumFinEquiv.symm.prod_comp fun u => markedVertexContribution (Γ.genus u)
    (w (vertexPlace u)) (fun j : Fin (L u).length => (L u)[j]) (c u)
  have h0 := fun u => markedVertexContribution_getElem w 0 (Γ.genus (.inl u)) (hL0 u) (c (.inl u))
  have h1 := fun u => markedVertexContribution_getElem w 1 (Γ.genus (.inr u)) (hL1 u) (c (.inr u))
  have hd0 := prod_ne_zero_iff.2 fun j (_ : j ∈ univ) => hd j
  refine (congrArg (fun y => _ * y / _) hp).trans ?_
  have hp0 (j : Fin e) : vertexPlace (Sum.inl (Γ.ends j).1 : Fin a ⊕ Fin b) = 0 := rfl
  rw [Fintype.prod_sum_type, FixedGraph.weight]
  simp only [← h0, ← h1, cond_false, Equiv.symm_apply_apply, hp0, hc, prod_mul_distrib, mul_assoc]
  rw [mul_div_cancel_left₀ _ hd0]
  rfl

/-- **The integral over the locus of a graph** is the product of the contributions of its discs,
edges and vertices. -/
theorem FixedGraph.integral_eq (hPQ : 0 < P + Q) {v : ℂ} (hv : v ≠ 0) {μ : Fin n → ℕ}
    (hμ : ∀ j, 0 < μ j) (Γ : FixedGraph g d n a b e) (c : Fin a ⊕ Fin b → List ℕ) :
    Γ.integral P Q v μ c = (∏ j, discClass P Q (μ j) v / μ j) *
      Γ.weight (fun α i => tangentWeights P Q α i • v) (fun j => v / μ j) fun u => c u := by
  have hS : (P : ℚ) + Q ≠ 0 := by exact_mod_cast hPQ.ne'
  have ht (α : Fin 2) : tangentWeights P Q α 0 ≠ 0 := by
    rw [tangentWeights]
    split_ifs
    exacts [neg_ne_zero.2 hS, hS]
  rw [← FixedGraph.fixedLocus_integral_eq (fun α => smul_ne_zero (ht α) hv)
    fun j => div_ne_zero hv (Nat.cast_ne_zero.2 (hμ j).ne')]
  simp only [Rat.smul_def]
  rfl

/-! ### The invariants -/

omit [Algebra ℚ K] in
/-- A factor that all graphs have in common. -/
theorem sumFixedGraph_mul (x : K) (f : ∀ {a b e : ℕ}, FixedGraph g d n a b e → K) :
    sumFixedGraph g d n (fun Γ => x * f Γ) = x * sumFixedGraph g d n f := by
  simp only [sumFixedGraph, ← mul_sum, mul_div_assoc]

/-- The integral over all loci is the sum over the graphs. -/
theorem fixedIntegral_eq (hPQ : 0 < P + Q) {v : ℂ} (hv : v ≠ 0) {μ : Fin n → ℕ} (hμ : ∀ j, 0 < μ j)
    (γ : List (ℕ × (Fin 2 → ℂ))) :
    fixedIntegral P Q g d v μ γ = (∏ j, discClass P Q (μ j) v / μ j) *
      closedGraphSum P Q g d v γ n fun j => v / μ j := by
  rw [fixedIntegral, closedGraphSum, ← sumFixedGraph_mul]
  refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    congrArg (· / _) (sum_congr rfl fun Γ _ => ?_)
  refine (sum_congr rfl fun m _ => ?_).trans (mul_sum _ _ _).symm
  rw [Γ.integral_eq hPQ hv hμ, mul_left_comm]
  exact congrArg (_ * ·) (mul_comm _ _)

/-- **The closed invariants are the sums over the graphs.** -/
theorem fixedPointInvariant_eq (hPQ : 0 < P + Q) {v : ℂ} (hv : v ≠ 0) (γ : List (ℕ × (Fin 2 → ℂ))) :
    fixedPointInvariant P Q g d v γ = closedGraphSum P Q g d v γ := by
  rw [fixedPointInvariant, fixedIntegral_eq hPQ hv fun j => j.elim0, univ_eq_empty, prod_empty,
    one_mul]
  exact congrArg _ (Subsingleton.elim _ _)

variable {L : Type*} [Field L] [Algebra ℚ L] (φ : K →+* L)

/-- A homomorphism of fields carries the product of a graph to that of the images. -/
theorem FixedGraph.map_weight (w : Fin 2 → Fin 3 → K) (z : Fin n → K) (Γ : FixedGraph g d n a b e)
    (c : Fin a ⊕ Fin b → Multiset ℕ) :
    φ (Γ.weight w z c) = Γ.weight (fun α i => φ (w α i)) (fun j => φ (z j)) c := by
  simp only [FixedGraph.weight, flagVertex, map_mul, map_prod, FixedLocus.map_edgeContribution,
    FixedLocus.map_markedVertexContribution, map_div₀, map_natCast]
  refine congrArg₂ _ (congrArg _ (prod_congr rfl fun u _ => ?_)) rfl
  refine congrArg (markedVertexContribution _ _ · _) (funext fun j => ?_)
  rcases (Fintype.equivFin ({j // Γ.leg j = u} ⊕ {i // (Γ.ends i).1 = u})).symm j with x | x
  · rfl
  · simp

/-- A homomorphism of fields carries the sum over the places of the marked points to that of the
images. -/
theorem FixedGraph.map_markedWeight (w : Fin 2 → Fin 3 → K) (z : Fin n → K)
    (γ : List (ℕ × (Fin 2 → K))) (Γ : FixedGraph g d n a b e) :
    φ (Γ.markedWeight w z γ) = Γ.markedWeight (fun α i => φ (w α i)) (fun j => φ (z j))
      (γ.map fun c => (c.1, fun α => φ (c.2 α))) := by
  have key : ∀ {m k : ℕ} (h : m = k) (c : Fin k → ℕ × (Fin 2 → L)),
      ∑ p : Fin m → Fin a ⊕ Fin b, Γ.weight (fun α i => φ (w α i)) (fun j => φ (z j))
        (fun u => ({i | p i = u} : Finset _).val.map fun i => (c (i.cast h)).1) *
          ∏ i, (c (i.cast h)).2 (vertexPlace (p i)) =
      ∑ p : Fin k → Fin a ⊕ Fin b, Γ.weight (fun α i => φ (w α i)) (fun j => φ (z j))
        (fun u => ({i | p i = u} : Finset _).val.map fun i => (c i).1) *
          ∏ i, (c i).2 (vertexPlace (p i)) := by
    rintro m _ rfl c
    rfl
  simp only [FixedGraph.markedWeight, map_sum, map_mul, map_prod, Γ.map_weight φ]
  refine (key (List.length_map fun c : ℕ × (Fin 2 → K) => (c.1, fun α => φ (c.2 α)))
    fun i => ((γ.get i).1, fun α => φ ((γ.get i).2 α))).symm.trans ?_
  simp

/-- A homomorphism of fields carries the sum over the graphs to that of the images. -/
theorem map_closedGraphSum (v : K) (γ : List (ℕ × (Fin 2 → K))) (z : Fin n → K) :
    φ (closedGraphSum P Q g d v γ n z) =
      closedGraphSum P Q g d (φ v) (γ.map fun c => (c.1, fun α => φ (c.2 α))) n fun j => φ (z j) := by
  simp only [closedGraphSum, sumFixedGraph, map_sum, map_div₀, map_natCast,
    FixedGraph.map_markedWeight φ, map_rat_smul]

/-- **The localisation formula**: the open invariant is the product of the contributions of the
discs with the sum over the graphs that has the insertions `[p₀] / (1/μ_j - ψ_j)` at their nodes. -/
theorem openInvariant_eq_mul (hP : 0 < P) (hQ : 0 < Q) {μ : Fin n → ℕ} (hμ : ∀ j, 0 < μ j)
    (γ : List (Fin 2 → ℚ)) :
    openInvariant P Q g d μ γ = (∏ j, diskFactor P Q (μ j)) *
      closedGraphSum P Q g d 1 (γ.map fun c => (0, c)) n fun j => 1 / (μ j : ℚ) := by
  have h := map_closedGraphSum (P := P) (Q := Q) (g := g) (d := d) (Rat.castHom ℂ) 1
    (γ.map fun c => (0, c)) fun j => 1 / (μ j : ℚ)
  refine ((existsUnique_ratCast_eq_fixedIntegral P Q g d μ γ).choose_spec.2 _ ?_).symm
  rw [fixedIntegral_eq (Nat.add_pos_left hP Q) one_ne_zero hμ,
    prod_congr rfl fun j _ => discClass_one_div hP hQ (hμ j)]
  beta_reduce
  rw [Rat.cast_mul, Rat.cast_prod]
  refine congrArg (_ * ·) (h.trans ?_)
  simp [Function.comp_def]

end GromovWitten.TorusKnotBrane
