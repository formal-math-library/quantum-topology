/-
Markings on the graphs of the closed invariants of the resolved conifold.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.VertexInsertions

/-!
# The dilaton equation and the invariants of degree zero

An insertion of `ψ` with the class `1` counts at each vertex of a graph its flags and markings, up
to `2h - 2`; over the graph the flags of the edges turn the genera of the vertices into the genus of
the curve.  In degree zero the graphs are the two fixed points.

## Main results

* `FurtherTheory.TorusKnotBrane.closedGraphSum_dilaton`: the dilaton equation.
* `FurtherTheory.TorusKnotBrane.closedGraphSum_degree_zero`: the invariants of degree zero.
-/

noncomputable section

open Finset GromovWitten GromovWitten.TorusKnotBrane

namespace FurtherTheory.TorusKnotBrane

variable {K : Type*} [Field K] [Algebra ℚ K] {P Q g d n a b e : ℕ} {w : Fin 2 → Fin 3 → K} {v : K}

/-- The factor of a vertex in the weight of a graph, by the powers at its markings. -/
def vertexFactor (w : Fin 2 → Fin 3 → K) (z : Fin n → K) (Γ : FixedGraph g d n a b e) :
    Fin a ⊕ Fin b → Multiset ℕ → K
  | Sum.inl v, c => flagVertex w 0 (Γ.genus (Sum.inl v))
      (Sum.elim (fun j : {j // Γ.leg j = v} => z j)
        fun i : {i // (Γ.ends i).1 = v} => w 0 0 / (Γ.degree i : ℕ)) c
  | Sum.inr v, c => flagVertex w 1 (Γ.genus (Sum.inr v))
      (fun i : {i // (Γ.ends i).2 = v} => w 1 0 / (Γ.degree i : ℕ)) c

/-- The product of the edges in the weight of a graph. -/
def edgeProduct (w : Fin 2 → Fin 3 → K) (Γ : FixedGraph g d n a b e) : K :=
  ∏ i, edgeContribution (w 0 0) (w 0 1) (w 0 2) (-1) (-1) (Γ.degree i)

/-- The tangent weights at the equivariant parameter `v`. -/
abbrev weightsAt (P Q : ℕ) (v : K) : Fin 2 → Fin 3 → K := fun α i => tangentWeights P Q α i • v

/-- At the parameter `1` these are `tangentWeights`. -/
theorem weightsAt_one (P Q : ℕ) : weightsAt P Q (1 : ℚ) = tangentWeights P Q :=
  funext fun _ => funext fun _ => mul_one _

/-- The weight of a graph is a product over its edges and vertices. -/
theorem weight_eq (z : Fin n → K) (Γ : FixedGraph g d n a b e) (c : Fin a ⊕ Fin b → Multiset ℕ) :
    Γ.weight w z c = edgeProduct w Γ * ∏ v, vertexFactor w z Γ v (c v) := by
  rw [FixedGraph.weight, Fintype.prod_sum_type, mul_assoc]
  rfl

/-- One more marking changes the factor of one vertex. -/
theorem weight_update (z : Fin n → K) (Γ : FixedGraph g d n a b e) (c : Fin a ⊕ Fin b → Multiset ℕ)
    (u : Fin a ⊕ Fin b) (s : Multiset ℕ) :
    Γ.weight w z (Function.update c u s) = edgeProduct w Γ *
      (vertexFactor w z Γ u s * ∏ v ∈ univ \ {u}, vertexFactor w z Γ v (c v)) := by
  rw [weight_eq]
  simp only [Function.apply_update (fun v => vertexFactor w z Γ v) c u s]
  rw [prod_update_of_mem (mem_univ u)]

/-- The powers of the cotangent classes at the vertices, for markings put on them. -/
def markPowers {V : Type} [DecidableEq V] (γ : List (ℕ × (Fin 2 → K))) (mark : Fin γ.length → V)
    (v : V) : Multiset ℕ :=
  (univ.filter fun i => mark i = v).val.map fun i => (γ.get i).1

omit [Field K] [Algebra ℚ K] in
/-- One more marking adds its power at the vertex where it lies. -/
theorem markPowers_cons {V : Type} [DecidableEq V] (x : ℕ × (Fin 2 → K))
    (γ : List (ℕ × (Fin 2 → K))) (u : V) (mark : Fin γ.length → V) :
    markPowers (x :: γ) (Fin.cons u mark : Fin (γ.length + 1) → V) =
      Function.update (markPowers γ mark) u (x.1 ::ₘ markPowers γ mark u) := by
  funext v
  have h : (univ.filter fun i : Fin (γ.length + 1) => (Fin.cons u mark : Fin _ → V) i = v) =
      if u = v then Finset.cons 0 ((univ.filter fun i => mark i = v).map (Fin.succEmb _))
        (by simp) else (univ.filter fun i => mark i = v).map (Fin.succEmb _) := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> split_ifs with h <;> simp [h]
  change Multiset.map _ (univ.filter fun i : Fin (γ.length + 1) =>
    (Fin.cons u mark : Fin _ → V) i = v).val = _
  rw [h]
  split_ifs with h
  · subst h
    simp [markPowers]
  · rw [Function.update_of_ne (Ne.symm h)]
    simp [markPowers]

/-- Without marked points the invariant is the sum of the weights of the graphs. -/
theorem closedGraphSum_no_marking (z : Fin n → K) :
    closedGraphSum P Q g d v [] n z =
      ∑ e ∈ range (d + 1), ∑ a ∈ range (e + 2), ∑ b ∈ range (e + 2),
        (∑ Γ : FixedGraph g d n a b e, Γ.weight (weightsAt P Q v) z) /
          ((a.factorial * b.factorial * e.factorial : ℕ) : K) := by
  simp [closedGraphSum, sumFixedGraph, FixedGraph.markedWeight, Pi.zero_def]

/-- One more insertion: its marking lies on any vertex. -/
theorem closedGraphSum_cons (z : Fin n → K) (x : ℕ × (Fin 2 → K))
    (γ : List (ℕ × (Fin 2 → K))) :
    closedGraphSum P Q g d v (x :: γ) n z =
      ∑ e ∈ range (d + 1), ∑ a ∈ range (e + 2), ∑ b ∈ range (e + 2),
        (∑ Γ : FixedGraph g d n a b e, ∑ mark : Fin γ.length → Fin a ⊕ Fin b,
          ∑ u, Γ.weight (weightsAt P Q v) z
            (Function.update (markPowers γ mark) u (x.1 ::ₘ markPowers γ mark u)) *
              (x.2 (vertexPlace u) * ∏ i, (γ.get i).2 (vertexPlace (mark i)))) /
          ((a.factorial * b.factorial * e.factorial : ℕ) : K) := by
  rw [closedGraphSum, sumFixedGraph]
  refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    congrArg (· / _) (sum_congr rfl fun Γ _ => ?_)
  refine ((Fin.consEquiv fun _ : Fin (γ.length + 1) => Fin a ⊕ Fin b).sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun mark _ => sum_congr rfl fun u _ => ?_
  rw [← markPowers_cons]
  exact congrArg₂ (· * ·) rfl (Fin.prod_univ_succ _)

/-- The number of flags at a vertex. -/
def valence (Γ : FixedGraph g d n a b e) : Fin a ⊕ Fin b → ℕ
  | Sum.inl v => #{j | Γ.leg j = v} + #{i | (Γ.ends i).1 = v}
  | Sum.inr v => #{i | (Γ.ends i).2 = v}

/-- Each disc is one flag, each edge two. -/
theorem sum_valence (Γ : FixedGraph g d n a b e) : ∑ v, valence Γ v = n + 2 * e := by
  have h : ∀ {k l : ℕ} (p : Fin k → Fin l), ∑ v, #{i | p i = v} = k := fun p => by
    rw [← card_eq_sum_card_fiberwise fun i _ => mem_coe.2 (mem_univ (p i)), card_univ,
      Fintype.card_fin]
  rw [Fintype.sum_sum_type]
  simp only [valence, sum_add_distrib, h]
  ring

/-- A vertex without edges is the only one. -/
theorem eq_of_no_edge (Γ : FixedGraph g d n a b e) {u : Fin a ⊕ Fin b}
    (hu : ∀ i, Sum.inl (Γ.ends i).1 ≠ u ∧ Sum.inr (Γ.ends i).2 ≠ u) (v : Fin a ⊕ Fin b) :
    v = u := by
  by_contra hv
  obtain ⟨w, hw, -⟩ := (Γ.connected.preconnected u v).exists_isPath.choose.exists_eq_cons_of_ne
    (Ne.symm hv)
  simp only [incidenceGraph, SimpleGraph.fromRel_adj] at hw
  obtain ⟨-, ⟨i, h, -⟩ | ⟨i, -, h⟩⟩ := hw
  · exact (hu i).1 h.symm
  · exact (hu i).2 h.symm

/-- A vertex without flags has no edge. -/
theorem no_edge_of_valence (Γ : FixedGraph g d n a b e) {u : Fin a ⊕ Fin b} (hu : valence Γ u = 0)
    (i : Fin e) : Sum.inl (Γ.ends i).1 ≠ u ∧ Sum.inr (Γ.ends i).2 ≠ u := by
  constructor
  · rintro rfl
    simp only [valence, Nat.add_eq_zero_iff, card_eq_zero, filter_eq_empty_iff] at hu
    exact hu.2 (mem_univ i) rfl
  · rintro rfl
    simp only [valence, card_eq_zero, filter_eq_empty_iff] at hu
    exact hu (mem_univ i) rfl

omit [Field K] [Algebra ℚ K] in
/-- A graph with a vertex without edges is that vertex, which carries everything, in degree zero. -/
theorem of_no_edge (Γ : FixedGraph g d n a b e) {u : Fin a ⊕ Fin b}
    (hu : ∀ i, Sum.inl (Γ.ends i).1 ≠ u ∧ Sum.inr (Γ.ends i).2 ≠ u) :
    d = 0 ∧ g = Γ.genus u ∧ n = valence Γ u ∧ ∀ (γ : List (ℕ × (Fin 2 → K)))
      (mark : Fin γ.length → Fin a ⊕ Fin b), (markPowers γ mark u).card = γ.length := by
  have h1 := eq_of_no_edge Γ hu
  have he : IsEmpty (Fin e) := ⟨fun i => (hu i).1 (h1 _)⟩
  obtain rfl : e = 0 := (Fintype.card_fin e).symm.trans Fintype.card_eq_zero
  have hc := Fintype.card_eq_one_iff.2 ⟨u, h1⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc
  have h2 := Γ.genus_eq
  have h3 := sum_valence Γ
  rw [Fintype.sum_eq_single u fun v hv => absurd (h1 v) hv] at h2 h3
  refine ⟨by simpa using Γ.degree_sum.symm, by omega, by omega, fun γ mark => ?_⟩
  rw [markPowers, filter_true_of_mem fun i _ => h1 (mark i)]
  simp

/-- The dilaton equation at a vertex of a graph. -/
theorem vertexFactor_one_cons (z : Fin n → K) (Γ : FixedGraph g d n a b e) (v : Fin a ⊕ Fin b)
    (c : Multiset ℕ) (he : ¬((Γ.genus v : ℕ) = 1 ∧ valence Γ v = 0 ∧ c = 0)) :
    vertexFactor w z Γ v (1 ::ₘ c) =
      (2 * (Γ.genus v : ℕ) - 2 + (valence Γ v + c.card : K)) * vertexFactor w z Γ v c := by
  rcases v with v | v
  · have hv : valence Γ (Sum.inl v) =
        Fintype.card ({j // Γ.leg j = v} ⊕ {i // (Γ.ends i).1 = v}) := by
      rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
      rfl
    rw [hv] at he ⊢
    exact markedVertexContribution_one_cons he
  · have hv : valence Γ (Sum.inr v) = Fintype.card {i // (Γ.ends i).2 = v} := by
      rw [Fintype.card_subtype]
      rfl
    rw [hv] at he ⊢
    exact markedVertexContribution_one_cons he

/-- **The dilaton equation**: an insertion of `ψ` with the class `1` multiplies the invariant by
`2g - 2` plus the number of the other insertions. -/
theorem closedGraphSum_dilaton (z : Fin n → K) (γ : List (ℕ × (Fin 2 → K)))
    (h : 0 < n + γ.length + d) :
    closedGraphSum P Q g d v ((1, 1) :: γ) n z =
      (2 * g - 2 + (n + γ.length : K)) * closedGraphSum P Q g d v γ n z := by
  rw [closedGraphSum_cons, closedGraphSum, sumFixedGraph, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_div_assoc, mul_sum]
  refine congrArg (· / _) (sum_congr rfl fun Γ _ => ?_)
  rw [FixedGraph.markedWeight, mul_sum]
  refine sum_congr rfl fun mark _ => ?_
  set c := markPowers γ mark with hc
  have he : ∀ u, ¬((Γ.genus u : ℕ) = 1 ∧ valence Γ u = 0 ∧ c u = 0) := by
    rintro u ⟨-, hv, hu⟩
    obtain ⟨h1, -, h2, h3⟩ := of_no_edge (K := K) Γ (no_edge_of_valence Γ hv)
    have h4 := h3 γ mark
    rw [← hc, hu, Multiset.card_zero] at h4
    omega
  have ht : ∀ u, Γ.weight (weightsAt P Q v) z (Function.update c u (1 ::ₘ c u)) =
      (2 * (Γ.genus u : ℕ) - 2 + (valence Γ u + (c u).card : K)) *
        Γ.weight (weightsAt P Q v) z c := fun u => by
    rw [weight_update, vertexFactor_one_cons z Γ u _ (he u), weight_eq,
      prod_eq_mul_prod_sdiff_singleton u _ fun h => absurd (mem_univ u) h]
    ring
  simp only [ht, Pi.one_apply, one_mul, ← sum_mul]
  rw [← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg (· * _) ?_) rfl
  have : CharZero K := algebraRat.charZero K
  have h1 : ∑ u, ((valence Γ u : ℕ) : K) = n + 2 * e := by exact_mod_cast sum_valence Γ
  have h2 : ∑ u, ((c u).card : K) = γ.length := by
    simp only [hc, markPowers, Multiset.card_map, card_val]
    have := card_eq_sum_card_fiberwise (s := univ) (t := univ) fun i _ =>
      mem_coe.2 (mem_univ (mark i))
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  have h3 : (∑ u, ((Γ.genus u : ℕ) : K)) + e + 1 = g + a + b := by exact_mod_cast Γ.genus_eq
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, sum_const, card_univ,
    Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linear_combination 2 * h3

/-! ### Degree zero -/

/-- In degree zero a graph is one vertex, which carries all discs and markings. -/
theorem sum_point (z : Fin n → K) (γ : List (ℕ × (Fin 2 → K))) (Γ₀ : FixedGraph g 0 n a b 0)
    (u : Fin a ⊕ Fin b) :
    ∑ Γ : FixedGraph g 0 n a b 0, ∑ mark : Fin γ.length → Fin a ⊕ Fin b,
      Γ.weight w z (markPowers γ mark) * ∏ i, (γ.get i).2 (vertexPlace (mark i)) =
      vertexFactor w z Γ₀ u (γ.map Prod.fst : List ℕ) *
        (γ.map fun x => x.2 (vertexPlace u)).prod := by
  have h1 : ∀ v, v = u := eq_of_no_edge Γ₀ fun i => i.elim0
  have hΓ : ∀ Γ : FixedGraph g 0 n a b 0, Γ = Γ₀ := fun Γ => by
    have h : ∀ v, Γ.genus v = Γ₀.genus v := fun v => Fin.ext (by
      rw [← (of_no_edge (K := K) Γ (u := v) fun i => i.elim0).2.1,
        ← (of_no_edge (K := K) Γ₀ (u := v) fun i => i.elim0).2.1])
    obtain ⟨_, _, _, _, _, _, _, _⟩ := Γ
    obtain ⟨_, _, _, _, _, _, _, _⟩ := Γ₀
    simp only [FixedGraph.mk.injEq]
    exact ⟨funext h, funext fun i => i.elim0, funext fun i => i.elim0, funext fun i =>
      Sum.inl_injective ((h1 _).trans (h1 _).symm)⟩
  have hc : markPowers γ (fun _ => u) u = (γ.map Prod.fst : List ℕ) := by
    rw [markPowers, filter_true_of_mem fun _ _ => rfl, Fin.univ_val_map]
    exact congrArg _ (List.ext_get (by simp) fun i _ _ => by simp)
  rw [Fintype.sum_eq_single Γ₀ fun Γ h => absurd (hΓ Γ) h,
    Fintype.sum_eq_single (fun _ => u) fun m hm => absurd (funext fun i => h1 (m i)) hm, weight_eq,
    Fintype.prod_eq_single u fun v hv => absurd (h1 v) hv, hc, ← Fin.prod_univ_fun_getElem,
    edgeProduct, Fintype.prod_empty, one_mul]
  rfl

/-- In degree zero the invariant is a sum over the two fixed points. -/
theorem closedGraphSum_degree_zero_eq (z : Fin n → K) (γ : List (ℕ × (Fin 2 → K))) :
    closedGraphSum P Q g 0 v γ n z =
      (∑ Γ : FixedGraph g 0 n 1 0 0, ∑ mark : Fin γ.length → Fin 1 ⊕ Fin 0,
        Γ.weight (weightsAt P Q v) z (markPowers γ mark) *
          ∏ i, (γ.get i).2 (vertexPlace (mark i))) +
      ∑ Γ : FixedGraph g 0 n 0 1 0, ∑ mark : Fin γ.length → Fin 0 ⊕ Fin 1,
        Γ.weight (weightsAt P Q v) z (markPowers γ mark) *
          ∏ i, (γ.get i).2 (vertexPlace (mark i)) := by
  have h0 : ∀ a b, a + b ≠ 1 → ∑ Γ : FixedGraph g 0 n a b 0,
      ∑ mark : Fin γ.length → Fin a ⊕ Fin b,
        Γ.weight (weightsAt P Q v) z (markPowers γ mark) *
          ∏ i, (γ.get i).2 (vertexPlace (mark i)) = 0 :=
    fun a b hab => sum_eq_zero fun Γ _ => absurd (by
      obtain ⟨u⟩ := Γ.connected.nonempty
      simpa using Fintype.card_eq_one_iff.2 ⟨u, eq_of_no_edge Γ fun i => i.elim0⟩) hab
  change ∑ e ∈ range 1, ∑ a ∈ range (e + 2), ∑ b ∈ range (e + 2),
    (∑ Γ : FixedGraph g 0 n a b e, ∑ mark : Fin γ.length → Fin a ⊕ Fin b,
      Γ.weight (weightsAt P Q v) z (markPowers γ mark) *
        ∏ i, (γ.get i).2 (vertexPlace (mark i))) / _ = _
  simp only [sum_range_succ, sum_range_zero, zero_add, h0 0 0 (by simp), h0 1 1 (by simp)]
  simp [add_comm]

/-- The graph of a constant map of a curve of genus `g`. -/
def constantGraph (g : ℕ) {n a b : ℕ} (h : a + b = 1) (leg : Fin n → Fin a) :
    FixedGraph g 0 n a b 0 where
  genus := fun _ => Fin.last g
  ends := Fin.elim0
  degree := Fin.elim0
  leg := leg
  connected := by
    have : Subsingleton (Fin a ⊕ Fin b) :=
      Fintype.card_le_one_iff_subsingleton.1 (by simp [h])
    have : Nonempty (Fin a ⊕ Fin b) := Fintype.card_pos_iff.1 (by simp [h])
    exact ⟨fun u v => by rw [Subsingleton.elim u v]⟩
  degree_pos := fun i => i.elim0
  degree_sum := by simp
  genus_eq := by simp [h, add_assoc]

/-- The vertex of a constant map to `p₀`. -/
theorem vertexFactor_constantGraph (z : Fin n → K) (c : Multiset ℕ) :
    vertexFactor w z (constantGraph g (by simp : 1 + 0 = 1) fun _ => 0) (Sum.inl 0) c =
      markedVertexContribution g (w 0) z c := by
  have : IsEmpty {i // ((constantGraph g (by simp : 1 + 0 = 1) fun _ : Fin n => 0).ends i).1 = 0} :=
    ⟨fun i => i.1.elim0⟩
  exact flagVertex_eq w 0 g (((Equiv.subtypeUnivEquiv fun _ => rfl).symm).trans
    (Equiv.sumEmpty _ _).symm) _ c

/-- **The invariants of degree zero without discs** are integrals of the insertions against the
Hodge classes of the two fixed points. -/
theorem closedGraphSum_degree_zero (z : Fin 0 → K) (γ : List (ℕ × (Fin 2 → K))) :
    closedGraphSum P Q g 0 v γ 0 z = ∑ α, (∏ i, weightsAt P Q v α i)⁻¹ *
      hodgeIntegral g (γ.map Prod.fst : List ℕ)
        (∏ i, dualHodgePolynomial g (weightsAt P Q v α i)) * (γ.map fun x => x.2 α).prod := by
  have h : ∀ c, vertexFactor (weightsAt P Q v) z
      (constantGraph g (by simp : 0 + 1 = 1) Fin.elim0) (Sum.inr 0) c =
      markedVertexContribution g (weightsAt P Q v 1) z c := fun c => by
    have : IsEmpty {i // ((constantGraph g (by simp : 0 + 1 = 1) Fin.elim0).ends i).2 = 0} :=
      ⟨fun i => i.1.elim0⟩
    rw [vertexFactor, flagVertex_eq _ 1 _ (Equiv.equivOfIsEmpty (Fin 0) _)]
    exact congrArg (markedVertexContribution g _ · c) (Subsingleton.elim _ _)
  rw [closedGraphSum_degree_zero_eq, sum_point z γ (constantGraph g (by simp) fun _ => 0)
    (Sum.inl 0), sum_point z γ (constantGraph g (by simp) Fin.elim0) (Sum.inr 0),
    vertexFactor_constantGraph, h, markedVertexContribution_no_flag,
    markedVertexContribution_no_flag, Fin.sum_univ_two]
  rfl

/-- **The invariants of degree zero with discs** have one vertex, at `p₀`. -/
theorem closedGraphSum_degree_zero_disc (z : Fin (n + 1) → K) (γ : List (ℕ × (Fin 2 → K))) :
    closedGraphSum P Q g 0 v γ (n + 1) z =
      markedVertexContribution g (weightsAt P Q v 0) z (γ.map Prod.fst : List ℕ) *
        (γ.map fun x => x.2 0).prod := by
  have : IsEmpty (FixedGraph g 0 (n + 1) 0 1 0) := ⟨fun Γ => (Γ.leg 0).elim0⟩
  rw [closedGraphSum_degree_zero_eq, sum_point z γ (constantGraph g (by simp) fun _ => 0)
    (Sum.inl 0), vertexFactor_constantGraph, Fintype.sum_empty, add_zero]
  rfl

end FurtherTheory.TorusKnotBrane
