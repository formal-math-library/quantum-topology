/-
The counting network of a formula on two-colour spins.
-/
import Canon.Lemmas.JonesDichotomy.CodeOps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The counting network of a formula on two-colour spins

On the hyperbola `(x - 1) * (y - 1) = 2` the Tutte polynomial of a multigraph is a sum over the
colourings of its vertices by two colours (the Ising model). This file writes, for a formula in
conjunctive normal form, a list of edges with weights from six classes whose sum over the
two-colourings is a nonzero monomial times the number of satisfying assignments of the formula.
No planarity is involved.

The vertices are natural numbers: the variables `0, …, V - 1`, the reference vertex `V`, and
then, clause by clause, a hidden vertex of the clause followed by one hidden vertex for each of
its literals. The bit of a vertex is `true` when its colour differs from that of the reference
vertex. An edge `(u, v, c)` of the class `c` has the factor `1 + weight c` when `u` and `v` have
the same colour and `1` otherwise. The six weights are `1`, `-5/4`, `-5`, `-1/2`, `3/2`, `-2`:

* the hidden vertex `g` of an occurrence of a literal `l` in a clause with the hidden vertex `h`
  is joined to `h` (class `0`), to the variable of `l` (class `1` for a variable, `2` for a
  negated variable) and to the reference vertex (class `3`), and `h` is joined to the reference
  vertex (class `4`). Summing over the colour of `g` leaves, on the bits of `h` and of the
  variable, `15/8` times the matrix `[[1, 1], [1, 0]]`, resp. `-15/2` times `[[1, 1], [0, 1]]`:
  the bit `true` of `h` forces the literal to fail;
* `h` is joined once more to the reference vertex (class `5`), which gives the sign `-1` to its
  bit `false`. Summing over the colour of `h` leaves minus the product of the constants of the
  literals when the clause holds and `0` otherwise.

## Main definitions

* `Graph.SpinNetwork.netEdges`, `Graph.SpinNetwork.netSize`: the edges and the number of
  vertices of the network of a formula.
* `Graph.SpinNetwork.weight`, `Graph.SpinNetwork.edgesProd`: the weights of the classes and the
  product of the factors of a list of edges in a colouring.
* `Graph.SpinNetwork.netScalar`: the monomial of the network.

## Main statements

* `Graph.SpinNetwork.sum_edgesProd_netEdges`: the sum over the two-colourings of the product of
  the factors of the edges of the network is `2 * netScalar * numSat`.
* `Graph.SpinNetwork.netScalar_eq`, `Graph.SpinNetwork.netScalar_ne_zero`: the monomial.
* `Graph.SpinNetwork.lt_of_mem_netEdges`: the ends of the edges are vertices of the network and
  their classes are below `6`.
* `Graph.SpinNetwork.netEdges_eq`, `Graph.SpinNetwork.litsEdges_eq`: the edges of the network
  clause by clause and literal by literal, without a running vertex.
-/

namespace Graph.SpinNetwork

open JonesDichotomy

variable {K : Type*} [Field K]

/-! ## Sums over colourings -/

/-- The colouring of all natural numbers that extends a colouring of `Fin n` by `false`. -/
def extendSpin {n : ℕ} (σ : Fin n → Bool) (u : ℕ) : Bool :=
  if h : u < n then σ ⟨u, h⟩ else false

/-- The sum of a function of colourings over the colourings of the vertices `0, …, n - 1`. -/
def spinSum (n : ℕ) (F : (ℕ → Bool) → K) : K :=
  ∑ σ : Fin n → Bool, F (extendSpin σ)

/-- A colouring of `n` vertices with one more colour at the end, extended to all numbers. -/
theorem extendSpin_snoc {n : ℕ} (σ : Fin n → Bool) (b : Bool) :
    extendSpin (Fin.snoc σ b : Fin (n + 1) → Bool) = Function.update (extendSpin σ) n b := by
  funext u
  unfold extendSpin
  rcases lt_trichotomy u n with h | rfl | h
  · rw [dif_pos (by omega), Function.update_of_ne (by omega), dif_pos h]
    exact Fin.snoc_castSucc (α := fun _ => Bool) b σ ⟨u, h⟩
  · rw [dif_pos (by omega), Function.update_self]
    exact Fin.snoc_last (α := fun _ => Bool) b σ
  · rw [dif_neg (by omega), Function.update_of_ne (by omega), dif_neg (by omega)]

/-- The sum over the colourings of `n + 1` vertices: the colour of the last vertex is summed
first. -/
theorem spinSum_succ (n : ℕ) (F : (ℕ → Bool) → K) :
    spinSum (n + 1) F =
      spinSum n fun σ => F (Function.update σ n false) + F (Function.update σ n true) := by
  unfold spinSum
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : ∀ b : Bool, (Fin.snocEquiv fun _ : Fin (n + 1) => Bool) (b, σ) = Fin.snoc σ b :=
    fun b => rfl
  rw [h, h, extendSpin_snoc, extendSpin_snoc, add_comm]

/-- The function `F` of colourings does not see the colours of the vertices `u ≥ g`. -/
def DependsBelow (g : ℕ) (F : (ℕ → Bool) → K) : Prop :=
  ∀ (σ : ℕ → Bool) (u : ℕ) (b : Bool), g ≤ u → F (Function.update σ u b) = F σ

/-- A product of two functions that do not see the vertices from `g` on does not see them. -/
theorem DependsBelow.mul {g : ℕ} {F G : (ℕ → Bool) → K} (hF : DependsBelow g F)
    (hG : DependsBelow g G) : DependsBelow g fun σ => F σ * G σ :=
  fun σ u b hu => by
    change F (Function.update σ u b) * G (Function.update σ u b) = F σ * G σ
    rw [hF σ u b hu, hG σ u b hu]

/-- Summing out the last vertex under a factor that does not see it. -/
theorem spinSum_succ_mul (g : ℕ) {H : (ℕ → Bool) → K} (G : (ℕ → Bool) → K)
    (hH : DependsBelow g H) :
    spinSum (g + 1) (fun σ => H σ * G σ) =
      spinSum g fun σ => H σ * (G (Function.update σ g false) + G (Function.update σ g true)) := by
  rw [spinSum_succ]
  unfold spinSum
  refine Finset.sum_congr rfl fun τ _ => ?_
  beta_reduce
  rw [hH _ g false le_rfl, hH _ g true le_rfl, mul_add]

/-! ## Edges and their factors -/

/-- The weight of an edge of the class `c`: `1`, `-5/4`, `-5`, `-1/2`, `3/2` for the classes
`0, …, 4` and `-2` for the class `5` (and every other number). -/
def weight (K : Type*) [Field K] (c : ℕ) : K :=
  if c = 0 then 1 else if c = 1 then -5 / 4 else if c = 2 then -5 else if c = 3 then -1 / 2
  else if c = 4 then 3 / 2 else -2

/-- The factor of an edge `(u, v, c)` in a colouring: `1 + weight c` when the two ends have the
same colour, `1` otherwise. -/
def edgeFactor (σ : ℕ → Bool) (e : ℕ × ℕ × ℕ) : K :=
  1 + if σ e.1 = σ e.2.1 then weight K e.2.2 else 0

/-- The product of the factors of a list of edges in a colouring. -/
def edgesProd (σ : ℕ → Bool) (es : List (ℕ × ℕ × ℕ)) : K :=
  (es.map (edgeFactor σ)).prod

/-- The product of the factors of a list of edges with one more edge in front. -/
theorem edgesProd_cons (σ : ℕ → Bool) (e : ℕ × ℕ × ℕ) (es : List (ℕ × ℕ × ℕ)) :
    edgesProd (K := K) σ (e :: es) = edgeFactor σ e * edgesProd σ es := by
  rw [edgesProd, List.map_cons, List.prod_cons, edgesProd]

/-- The product of the factors of two lists of edges, one after the other. -/
theorem edgesProd_append (σ : ℕ → Bool) (es es' : List (ℕ × ℕ × ℕ)) :
    edgesProd (K := K) σ (es ++ es') = edgesProd σ es * edgesProd σ es' := by
  rw [edgesProd, List.map_append, List.prod_append, edgesProd, edgesProd]

/-- The product of the factors of a list of edges does not see the colours of the vertices above
the ends of its edges. -/
theorem dependsBelow_edgesProd {g : ℕ} {es : List (ℕ × ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < g ∧ e.2.1 < g) : DependsBelow (K := K) g fun σ => edgesProd σ es := by
  intro σ u b hu
  unfold edgesProd
  refine congrArg List.prod (List.map_congr_left fun e he => ?_)
  unfold edgeFactor
  rw [Function.update_of_ne (by have := (hes e he).1; omega),
    Function.update_of_ne (by have := (hes e he).2; omega)]

/-! ## The network -/

/-- The edges of an occurrence of the literal `l` in the clause with the hidden vertex `h`,
through the hidden vertex `g`; `V` is the reference vertex. -/
def litEdges (V h g : ℕ) (l : ℕ × Bool) : List (ℕ × ℕ × ℕ) :=
  [(h, g, 0), (g, l.1, if l.2 then 1 else 2), (g, V, 3), (h, V, 4)]

/-- The edges of the literals of a clause with the hidden vertex `h`, the hidden vertices of the
literals being `g`, `g + 1`, …. -/
def litsEdges (V h : ℕ) : ℕ → List (ℕ × Bool) → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | g, l :: c => litEdges V h g l ++ litsEdges V h (g + 1) c

/-- The edges of a clause with the hidden vertex `h`; the hidden vertices of its literals are
`h + 1`, `h + 2`, …. -/
def clauseEdges (V h : ℕ) (c : List (ℕ × Bool)) : List (ℕ × ℕ × ℕ) :=
  (h, V, 5) :: litsEdges V h (h + 1) c

/-- The edges of the clauses of a formula, the first clause having the hidden vertex `h`. -/
def netFrom (V : ℕ) : ℕ → CNF → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | h, c :: Φ => clauseEdges V h c ++ netFrom V (h + 1 + c.length) Φ

/-- The number of vertices of the network of a formula on `V` variables. -/
def netSize (V : ℕ) (Φ : CNF) : ℕ := V + 1 + Φ.length + Φ.flatten.length

/-- The edges of the network of a formula on `V` variables: the variables are the vertices
`0, …, V - 1`, the reference vertex is `V`, then come the hidden vertices of the clauses. -/
def netEdges (V : ℕ) (Φ : CNF) : List (ℕ × ℕ × ℕ) := netFrom V (V + 1) Φ

/-- The ends of the edges of an occurrence of a literal, and their classes. -/
theorem lt_of_mem_litEdges {V h g : ℕ} {l : ℕ × Bool} {n : ℕ} (hh : h < n) (hg : g < n)
    (hl : l.1 < n) (hV : V < n) : ∀ e ∈ litEdges V h g l, e.1 < n ∧ e.2.1 < n ∧ e.2.2 < 6 := by
  intro e he
  simp only [litEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨hh, hg, show 0 < 6 by omega⟩
  · exact ⟨hg, hl, by change (if l.2 = true then 1 else 2) < 6; split_ifs <;> omega⟩
  · exact ⟨hg, hV, show 3 < 6 by omega⟩
  · exact ⟨hh, hV, show 4 < 6 by omega⟩

/-- The ends of the edges of the literals of a clause, and their classes. -/
theorem lt_of_mem_litsEdges (V h : ℕ) (c : List (ℕ × Bool)) :
    ∀ g : ℕ, h < g → V < g → (∀ l ∈ c, l.1 < g) →
      ∀ e ∈ litsEdges V h g c, e.1 < g + c.length ∧ e.2.1 < g + c.length ∧ e.2.2 < 6 := by
  induction c with
  | nil =>
    intro g _ _ _ e he
    simp [litsEdges] at he
  | cons l c ih =>
    intro g hh hV hc e he
    rw [litsEdges, List.mem_append] at he
    rw [List.length_cons]
    rcases he with he | he
    · have hl := hc l List.mem_cons_self
      exact lt_of_mem_litEdges (by omega) (by omega) (by omega) (by omega) e he
    · have := ih (g + 1) (by omega) (by omega)
        (fun l' hl' => (hc l' (List.mem_cons_of_mem _ hl')).trans (Nat.lt_succ_self g)) e he
      omega

/-- The ends of the edges of a clause, and their classes. -/
theorem lt_of_mem_clauseEdges {V h : ℕ} {c : List (ℕ × Bool)} (hV : V < h)
    (hc : ∀ l ∈ c, l.1 < h) :
    ∀ e ∈ clauseEdges V h c,
      e.1 < h + 1 + c.length ∧ e.2.1 < h + 1 + c.length ∧ e.2.2 < 6 := by
  intro e he
  rw [clauseEdges, List.mem_cons] at he
  rcases he with rfl | he
  · exact ⟨show h < h + 1 + c.length by omega, show V < h + 1 + c.length by omega,
      show 5 < 6 by omega⟩
  · exact lt_of_mem_litsEdges V h c (h + 1) (by omega) (by omega)
      (fun l hl => (hc l hl).trans (Nat.lt_succ_self h)) e he

/-- The ends of the edges of the clauses of a formula, and their classes. -/
theorem lt_of_mem_netFrom (V : ℕ) (Φ : CNF) :
    ∀ h : ℕ, V < h → (∀ c ∈ Φ, ∀ l ∈ c, l.1 < h) →
      ∀ e ∈ netFrom V h Φ, e.1 < h + Φ.length + Φ.flatten.length ∧
        e.2.1 < h + Φ.length + Φ.flatten.length ∧ e.2.2 < 6 := by
  induction Φ with
  | nil =>
    intro h _ _ e he
    simp [netFrom] at he
  | cons c Φ ih =>
    intro h hV hΦ e he
    rw [netFrom, List.mem_append] at he
    rw [List.length_cons, List.flatten_cons, List.length_append]
    rcases he with he | he
    · have := lt_of_mem_clauseEdges hV (hΦ c List.mem_cons_self) e he
      omega
    · have := ih (h + 1 + c.length) (by omega)
        (fun c' hc' l hl => by
          have := hΦ c' (List.mem_cons_of_mem _ hc') l hl
          omega) e he
      omega

/-- The ends of the edges of the network of a formula whose variables are below `V` are vertices
of the network, and their classes are below `6`. -/
theorem lt_of_mem_netEdges {V : ℕ} {Φ : CNF} (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    ∀ e ∈ netEdges V Φ, e.1 < netSize V Φ ∧ e.2.1 < netSize V Φ ∧ e.2.2 < 6 :=
  lt_of_mem_netFrom V Φ (V + 1) (Nat.lt_succ_self V)
    fun c hc l hl => (hΦ c hc l hl).trans (Nat.lt_succ_self V)

/-- The edges of the literals of a clause, literal by literal: the literal at the place `j`
has the hidden vertex `g + j`. -/
theorem litsEdges_eq (V h g : ℕ) (c : List (ℕ × Bool)) :
    litsEdges V h g c = c.zipIdx.flatMap fun p => litEdges V h (g + p.2) p.1 := by
  have key : ∀ k : ℕ, litsEdges V h (g + k) c =
      (c.zipIdx k).flatMap fun p => litEdges V h (g + p.2) p.1 := by
    induction c with
    | nil =>
      intro k
      rfl
    | cons l c ih =>
      intro k
      rw [litsEdges, List.zipIdx_cons, List.flatMap_cons]
      exact congrArg _ (ih (k + 1))
  exact key 0

/-- The edges of the clauses of a formula, clause by clause: the hidden vertex of the clause
number `k` comes after those of the clauses before it and of their literals. -/
theorem netFrom_eq (V : ℕ) (Φ : CNF) :
    ∀ h : ℕ, netFrom V h Φ = (List.range Φ.length).flatMap fun k =>
      clauseEdges V (h + k + (Φ.take k).flatten.length) (Φ.getD k []) := by
  induction Φ with
  | nil =>
    intro h
    rfl
  | cons c Φ ih =>
    intro h
    rw [netFrom, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      ih (h + 1 + c.length)]
    refine congrArg₂ _ rfl (List.flatMap_congr fun k _ => ?_)
    have e : h + 1 + c.length + k + (Φ.take k).flatten.length =
        h + (k + 1) + ((c :: Φ).take (k + 1)).flatten.length := by
      rw [List.take_succ_cons, List.flatten_cons, List.length_append]
      omega
    rw [e, List.getD_cons_succ]

/-- The edges of the network of a formula, clause by clause. -/
theorem netEdges_eq (V : ℕ) (Φ : CNF) :
    netEdges V Φ = (List.range Φ.length).flatMap fun k =>
      clauseEdges V (V + 1 + k + (Φ.take k).flatten.length) (Φ.getD k []) :=
  netFrom_eq V Φ (V + 1)

/-! ## Literals and clauses in a colouring -/

/-- The constant of a literal: `15 / 8` for a variable, `-15 / 2` for a negated variable. -/
def kappa (K : Type*) [Field K] (pol : Bool) : K := if pol then 15 / 8 else -15 / 2

/-- The value of a literal in a colouring: the bit of a vertex says whether its colour differs
from that of the reference vertex `V`. -/
def litHolds (V : ℕ) (σ : ℕ → Bool) (l : ℕ × Bool) : Bool := (σ l.1 != σ V) == l.2

/-- The factor that an occurrence of a literal leaves after its hidden vertex is summed out. -/
def litTerm (V h : ℕ) (σ : ℕ → Bool) (l : ℕ × Bool) : K :=
  kappa K l.2 * if σ h = σ V then 1 else if litHolds V σ l then 0 else 1

/-- The factor of a clause after its hidden vertices are summed out: minus the product of the
constants of its literals when one of them holds, `0` otherwise. -/
def clauseVal (V : ℕ) (σ : ℕ → Bool) (c : List (ℕ × Bool)) : K :=
  -(c.map fun l => kappa K l.2).prod * if ∃ l ∈ c, litHolds V σ l = true then 1 else 0

/-- The monomial of the network of a formula: the product over the clauses of minus the product
of the constants of their literals. -/
def netScalar (K : Type*) [Field K] (Φ : CNF) : K :=
  (Φ.map fun c => -(c.map fun l => kappa K l.2).prod).prod

/-- The value of a literal does not see the colour of a vertex other than its variable and the
reference vertex. -/
theorem litHolds_update {V u : ℕ} {l : ℕ × Bool} (hl : l.1 ≠ u) (hV : V ≠ u) (σ : ℕ → Bool)
    (b : Bool) : litHolds V (Function.update σ u b) l = litHolds V σ l := by
  unfold litHolds
  rw [Function.update_of_ne hl, Function.update_of_ne hV]

/-- The factors left by the literals of a clause do not see the colours of the vertices above
the hidden vertex of the clause. -/
theorem dependsBelow_litTerms {V h g : ℕ} {c : List (ℕ × Bool)} (hh : h < g) (hV : V < g)
    (hc : ∀ l ∈ c, l.1 < g) :
    DependsBelow (K := K) g fun σ => (c.map (litTerm V h σ)).prod := by
  intro σ u b hu
  refine congrArg List.prod (List.map_congr_left fun l hl => ?_)
  unfold litTerm
  rw [litHolds_update (by have := hc l hl; omega) (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

/-- The factors of the clauses of a formula do not see the colours of the hidden vertices. -/
theorem dependsBelow_clauseVals {V h : ℕ} {Φ : CNF} (hV : V < h)
    (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < h) :
    DependsBelow (K := K) h fun σ => (Φ.map (clauseVal V σ)).prod := by
  intro σ u b hu
  refine congrArg List.prod (List.map_congr_left fun c hc => ?_)
  have h' : ∀ l ∈ c, litHolds V (Function.update σ u b) l = litHolds V σ l := fun l hl =>
    litHolds_update (by have := hΦ c hc l hl; omega) (by omega) σ b
  unfold clauseVal
  congr 1
  exact if_congr ⟨fun ⟨l, hl, h''⟩ => ⟨l, hl, by rw [← h' l hl]; exact h''⟩,
    fun ⟨l, hl, h''⟩ => ⟨l, hl, by rw [h' l hl]; exact h''⟩⟩ rfl rfl

/-- The product over the literals of a clause of `0` for a literal that holds and `1` for one
that fails. -/
theorem prod_map_ite_litHolds (V : ℕ) (σ : ℕ → Bool) (c : List (ℕ × Bool)) :
    (c.map fun l => if litHolds V σ l then (0 : K) else 1).prod =
      if ∃ l ∈ c, litHolds V σ l = true then 0 else 1 := by
  induction c with
  | nil => simp
  | cons l c ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : litHolds V σ l = true
    · rw [if_pos h, zero_mul, if_pos ⟨l, List.mem_cons_self, h⟩]
    · rw [if_neg h, one_mul]
      refine if_congr ⟨fun ⟨l', hl', h'⟩ => ⟨l', List.mem_cons_of_mem _ hl', h'⟩,
        fun ⟨l', hl', h'⟩ => ?_⟩ rfl rfl
      rcases List.mem_cons.1 hl' with rfl | hl'
      · exact absurd h' h
      · exact ⟨l', hl', h'⟩

/-- The monomial of a formula with one more clause in front. -/
theorem netScalar_cons (c : List (ℕ × Bool)) (Φ : CNF) :
    netScalar K (c :: Φ) = -(c.map fun l => kappa K l.2).prod * netScalar K Φ := by
  rw [netScalar, List.map_cons, List.prod_cons, netScalar]

/-- The product of the factors of the clauses of a formula: the monomial of the network when
every clause holds, `0` otherwise. -/
theorem prod_map_clauseVal (V : ℕ) (σ : ℕ → Bool) (Φ : CNF) :
    (Φ.map (clauseVal (K := K) V σ)).prod =
      netScalar K Φ * if ∀ c ∈ Φ, ∃ l ∈ c, litHolds V σ l = true then 1 else 0 := by
  induction Φ with
  | nil => simp [netScalar]
  | cons c Φ ih =>
    rw [List.map_cons, List.prod_cons, ih, netScalar_cons, clauseVal]
    by_cases h : ∃ l ∈ c, litHolds V σ l = true
    · rw [if_pos h, mul_one]
      have : (∀ c' ∈ c :: Φ, ∃ l ∈ c', litHolds V σ l = true) ↔
          ∀ c' ∈ Φ, ∃ l ∈ c', litHolds V σ l = true := by
        rw [List.forall_mem_cons]
        exact and_iff_right h
      rw [if_congr this rfl rfl, mul_assoc]
    · rw [if_neg h, mul_zero, zero_mul, if_neg fun h' => h (h' c List.mem_cons_self), mul_zero]

/-- The product of the constants of the literals of a clause. -/
theorem prod_map_kappa (c : List (ℕ × Bool)) :
    (c.map fun l => kappa K l.2).prod =
      (15 / 8) ^ (c.countP fun l => l.2) * (-15 / 2) ^ (c.countP fun l => !l.2) := by
  induction c with
  | nil => simp
  | cons l c ih =>
    rw [List.map_cons, List.prod_cons, ih, List.countP_cons, List.countP_cons, kappa]
    cases l.2 <;> simp [pow_succ] <;> ring

/-- **The monomial of the network**: with `C` clauses, `P` occurrences of variables and `N` of
negated variables it is `(-1) ^ C * (15 / 8) ^ P * (-15 / 2) ^ N`. -/
theorem netScalar_eq (Φ : CNF) :
    netScalar K Φ = (-1) ^ Φ.length * (15 / 8) ^ (Φ.flatten.countP fun l => l.2) *
      (-15 / 2) ^ (Φ.flatten.countP fun l => !l.2) := by
  induction Φ with
  | nil => simp [netScalar]
  | cons c Φ ih =>
    rw [netScalar_cons, ih, prod_map_kappa, List.length_cons, List.flatten_cons,
      List.countP_append, List.countP_append, pow_succ, pow_add, pow_add]
    ring

section CharZero

variable [CharZero K]

/-- The monomial of the network is not zero. -/
theorem netScalar_ne_zero (Φ : CNF) : netScalar K Φ ≠ 0 := by
  rw [netScalar_eq]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
    (pow_ne_zero _ (by norm_num))

/-- Summing out the hidden vertex `g` of an occurrence of a literal: `15 / 8`, resp. `-15 / 2`,
times `0` when the bit of `h` is `true` and the literal holds, and times `1` otherwise. -/
theorem litEdges_sum {V h g : ℕ} {l : ℕ × Bool} (hh : h ≠ g) (hl : l.1 ≠ g) (hV : V ≠ g)
    (σ : ℕ → Bool) :
    edgesProd (K := K) (Function.update σ g false) (litEdges V h g l) +
        edgesProd (Function.update σ g true) (litEdges V h g l) = litTerm V h σ l := by
  obtain ⟨x, pol⟩ := l
  simp only at hl
  rcases ha : σ h with _ | _ <;> rcases hb : σ x with _ | _ <;> rcases hr : σ V with _ | _ <;>
    cases pol <;>
    simp only [edgesProd, litEdges, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      edgeFactor, Function.update_self, Function.update_of_ne hh, Function.update_of_ne hl,
      Function.update_of_ne hV, litTerm, litHolds, kappa, weight, ha, hb, hr] <;>
    norm_num

/-- Summing out the hidden vertices of the literals of a clause. -/
theorem spinSum_lits (V h : ℕ) (c : List (ℕ × Bool)) :
    ∀ (g : ℕ) (H : (ℕ → Bool) → K), DependsBelow g H → h < g → V < g → (∀ l ∈ c, l.1 < g) →
      spinSum (g + c.length) (fun σ => H σ * edgesProd σ (litsEdges V h g c)) =
        spinSum g fun σ => H σ * (c.map (litTerm V h σ)).prod := by
  induction c with
  | nil =>
    intro g H _ _ _ _
    simp [litsEdges, edgesProd]
  | cons l c ih =>
    intro g H hH hh hV hc
    have hl : l.1 < g := hc l List.mem_cons_self
    have hc' : ∀ l' ∈ c, l'.1 < g + 1 := fun l' hl' =>
      (hc l' (List.mem_cons_of_mem _ hl')).trans (Nat.lt_succ_self g)
    have e : g + (l :: c).length = g + 1 + c.length := by
      rw [List.length_cons]
      omega
    have hH' : DependsBelow (g + 1) fun σ => H σ * edgesProd σ (litEdges V h g l) :=
      DependsBelow.mul (fun σ u b hu => hH σ u b (by omega))
        (dependsBelow_edgesProd fun e he =>
          ⟨(lt_of_mem_litEdges (n := g + 1) (by omega) (by omega) (by omega) (by omega) e he).1,
            (lt_of_mem_litEdges (n := g + 1) (by omega) (by omega) (by omega) (by omega)
              e he).2.1⟩)
    have h1 := ih (g + 1) _ hH' (by omega) (by omega) hc'
    rw [e]
    simp only [litsEdges, edgesProd_append, ← mul_assoc]
    rw [h1]
    have h2 := spinSum_succ_mul g
      (fun σ => edgesProd σ (litEdges V h g l) * (c.map (litTerm V h σ)).prod) hH
    simp only [← mul_assoc] at h2
    rw [h2]
    unfold spinSum
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h3 : ∀ b : Bool,
        (c.map (litTerm (K := K) V h (Function.update (extendSpin τ) g b))).prod =
          (c.map (litTerm V h (extendSpin τ))).prod := fun b =>
      dependsBelow_litTerms (K := K) (c := c) hh hV (fun l' hl' =>
        hc l' (List.mem_cons_of_mem _ hl')) _ g b le_rfl
    beta_reduce
    rw [h3, h3, ← add_mul, litEdges_sum (by omega) (by omega) (by omega), List.map_cons,
      List.prod_cons]

/-- Summing out the hidden vertices of a clause. -/
theorem spinSum_clause (V h : ℕ) (c : List (ℕ × Bool)) (H : (ℕ → Bool) → K)
    (hH : DependsBelow h H) (hV : V < h) (hc : ∀ l ∈ c, l.1 < h) :
    spinSum (h + 1 + c.length) (fun σ => H σ * edgesProd σ (clauseEdges V h c)) =
      spinSum h fun σ => H σ * clauseVal V σ c := by
  have hH' : DependsBelow (g := h + 1) fun σ => H σ * edgeFactor σ (h, V, 5) := by
    refine DependsBelow.mul (fun σ u b hu => hH σ u b (by omega)) fun σ u b hu => ?_
    change (1 + if Function.update σ u b h = Function.update σ u b V then weight K 5 else 0) =
      1 + if σ h = σ V then weight K 5 else 0
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have h1 := spinSum_lits V h c (h + 1) _ hH' (by omega) (by omega)
    fun l hl => (hc l hl).trans (Nat.lt_succ_self h)
  simp only [clauseEdges, edgesProd_cons, ← mul_assoc]
  rw [h1]
  have h2 := spinSum_succ_mul h
    (fun σ => edgeFactor σ (h, V, 5) * (c.map (litTerm V h σ)).prod) hH
  simp only [← mul_assoc] at h2
  rw [h2]
  unfold spinSum
  refine Finset.sum_congr rfl fun τ _ => ?_
  beta_reduce
  congr 1
  generalize extendSpin τ = σ
  have hterm : ∀ b : Bool, (c.map (litTerm (K := K) V h (Function.update σ h b))).prod =
      (c.map fun l => kappa K l.2).prod *
        if b = σ V then 1 else if ∃ l ∈ c, litHolds V σ l = true then 0 else 1 := by
    intro b
    by_cases hb : b = σ V
    · rw [if_pos hb, mul_one]
      refine congrArg List.prod (List.map_congr_left fun l hl => ?_)
      unfold litTerm
      rw [Function.update_self, Function.update_of_ne (by omega), if_pos hb, mul_one]
    · rw [if_neg hb, ← prod_map_ite_litHolds, ← List.prod_map_mul]
      refine congrArg List.prod (List.map_congr_left fun l hl => ?_)
      unfold litTerm
      rw [Function.update_self, Function.update_of_ne (by omega), if_neg hb,
        litHolds_update (by have := hc l hl; omega) (by omega)]
  rw [hterm, hterm]
  unfold edgeFactor clauseVal
  simp only [Function.update_self, Function.update_of_ne (Nat.ne_of_lt hV), weight]
  rcases hr : σ V with _ | _ <;> by_cases hex : ∃ l ∈ c, litHolds V σ l = true <;>
    simp [hex] <;> ring

/-- Summing out the hidden vertices of the clauses of a formula. -/
theorem spinSum_net (V : ℕ) (Φ : CNF) :
    ∀ (h : ℕ) (H : (ℕ → Bool) → K), DependsBelow h H → V < h → (∀ c ∈ Φ, ∀ l ∈ c, l.1 < h) →
      spinSum (h + Φ.length + Φ.flatten.length) (fun σ => H σ * edgesProd σ (netFrom V h Φ)) =
        spinSum h fun σ => H σ * (Φ.map (clauseVal V σ)).prod := by
  induction Φ with
  | nil =>
    intro h H _ _ _
    simp [netFrom, edgesProd]
  | cons c Φ ih =>
    intro h H hH hV hΦ
    have hc : ∀ l ∈ c, l.1 < h := hΦ c List.mem_cons_self
    have hΦ' : ∀ c' ∈ Φ, ∀ l ∈ c', l.1 < h := fun c' hc' => hΦ c' (List.mem_cons_of_mem _ hc')
    have e : h + (c :: Φ).length + (c :: Φ).flatten.length =
        h + 1 + c.length + Φ.length + Φ.flatten.length := by
      rw [List.length_cons, List.flatten_cons, List.length_append]
      omega
    have hH' : DependsBelow (h + 1 + c.length) fun σ => H σ * edgesProd σ (clauseEdges V h c) :=
      DependsBelow.mul (fun σ u b hu => hH σ u b (by omega))
        (dependsBelow_edgesProd fun e he =>
          ⟨(lt_of_mem_clauseEdges hV hc e he).1, (lt_of_mem_clauseEdges hV hc e he).2.1⟩)
    have h1 := ih (h + 1 + c.length) _ hH' (by omega)
      fun c' hc' l hl => by have := hΦ' c' hc' l hl; omega
    rw [e]
    simp only [netFrom, edgesProd_append, ← mul_assoc]
    rw [h1]
    have hH'' : DependsBelow h fun σ => H σ * (Φ.map (clauseVal V σ)).prod :=
      DependsBelow.mul hH (dependsBelow_clauseVals hV hΦ')
    calc spinSum (h + 1 + c.length)
          (fun σ => H σ * edgesProd σ (clauseEdges V h c) * (Φ.map (clauseVal V σ)).prod)
        = spinSum (h + 1 + c.length)
          (fun σ => H σ * (Φ.map (clauseVal V σ)).prod * edgesProd σ (clauseEdges V h c)) := by
          congr 1
          funext σ
          ring
      _ = spinSum h fun σ => H σ * (Φ.map (clauseVal V σ)).prod * clauseVal V σ c :=
          spinSum_clause V h c _ hH'' hV hc
      _ = spinSum h fun σ => H σ * ((c :: Φ).map (clauseVal V σ)).prod := by
          congr 1
          funext σ
          rw [List.map_cons, List.prod_cons]
          ring

/-- **The value of the network.** For a formula whose variables are below `V`, the sum over the
two-colourings of the vertices of its network of the product of the factors of the edges is
twice the monomial of the network times the number of satisfying assignments of the formula. -/
theorem sum_edgesProd_netEdges (V : ℕ) (Φ : CNF) (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    ∑ σ : Fin (netSize V Φ) → Bool, edgesProd (K := K) (extendSpin σ) (netEdges V Φ) =
      2 * netScalar K Φ * numSat V Φ := by
  have h1 := spinSum_net (K := K) V Φ (V + 1) (fun _ => 1) (fun _ _ _ _ => rfl) (by omega)
    fun c hc l hl => (hΦ c hc l hl).trans (Nat.lt_succ_self V)
  simp only [one_mul] at h1
  have h2 : ∑ σ : Fin (netSize V Φ) → Bool, edgesProd (K := K) (extendSpin σ) (netEdges V Φ) =
      spinSum (V + 1 + Φ.length + Φ.flatten.length) fun σ => edgesProd σ (netFrom V (V + 1) Φ) :=
    rfl
  rw [h2, h1, spinSum_succ]
  simp only [prod_map_clauseVal]
  unfold spinSum
  have hsat : ∀ (τ : Fin V → Bool) (ρ : Bool),
      (∀ c ∈ Φ, ∃ l ∈ c, litHolds V (Function.update (extendSpin τ) V ρ) l = true) ↔
        ∀ c ∈ Φ, ∃ l ∈ c, ∃ h : l.1 < V, (τ ⟨l.1, h⟩ != ρ) = l.2 := by
    intro τ ρ
    refine forall₂_congr fun c hc => exists_congr fun l => and_congr_right fun hl => ?_
    have hlt := hΦ c hc l hl
    unfold litHolds
    rw [Function.update_of_ne (Nat.ne_of_lt hlt), Function.update_self, extendSpin, dif_pos hlt,
      beq_iff_eq]
    exact ⟨fun h => ⟨hlt, h⟩, fun ⟨_, h⟩ => h⟩
  have hfalse : ∀ τ : Fin V → Bool,
      (∀ c ∈ Φ, ∃ l ∈ c, ∃ h : l.1 < V, (τ ⟨l.1, h⟩ != false) = l.2) ↔
        ∀ c ∈ Φ, ∃ l ∈ c, ∃ h : l.1 < V, τ ⟨l.1, h⟩ = l.2 := by
    intro τ
    simp
  have htrue : ∀ τ : Fin V → Bool,
      (∀ c ∈ Φ, ∃ l ∈ c, ∃ h : l.1 < V, (τ ⟨l.1, h⟩ != true) = l.2) ↔
        ∀ c ∈ Φ, ∃ l ∈ c, ∃ h : l.1 < V,
          (Equiv.piCongrRight fun _ : Fin V => Equiv.boolNot) τ ⟨l.1, h⟩ = l.2 := by
    intro τ
    simp
  simp only [hsat, hfalse, htrue]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    (Equiv.piCongrRight fun _ : Fin V => Equiv.boolNot).sum_comp
      (fun τ : Fin V → Bool =>
        if ∀ c ∈ Φ, ∃ l ∈ c, ∃ h : l.1 < V, τ ⟨l.1, h⟩ = l.2 then (1 : K) else 0),
    Finset.sum_boole]
  unfold numSat
  ring

end CharZero

end Graph.SpinNetwork
