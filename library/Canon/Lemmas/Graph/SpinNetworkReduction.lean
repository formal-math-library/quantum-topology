import Canon.Lemmas.Complexity.ScaledQuestion
import Canon.Lemmas.Graph.Classed.Models
import Canon.Lemmas.Graph.Classed.Raw
import Canon.Lemmas.Graph.Classed.Read
import Canon.Lemmas.Graph.EdgeListOrbits
import Canon.Lemmas.Graph.SpinNetworkProgram
import Canon.Lemmas.JonesDichotomy.VerifierCNF

/-!
# Counting reduces to the two-colour cluster sum

The counting network of a formula on two-colour spins (`Graph.SpinNetwork.netEdges`) is a
multigraph with six classes of edges, and the sum over its two-colourings is `2 ^ k` times its
cluster sum `Graph.Classed.pottsConn` at `q = 2`, where `k` is its number of components. So the
number of satisfying assignments of the formula is the cluster sum times a factor computed in
polynomial time, and every function in #P is computed from the answer to one question about the
cluster sum at `q = 2` with the six weights of the network.

* `Graph.SpinNetwork.classed`: the network as a multigraph with classes.
* `Graph.SpinNetwork.two_pow_mul_pottsConn_classed`: its cluster sum.
* `Graph.SpinNetwork.queryReducible_pottsConn`: the reduction by one question.
-/

namespace Graph.SpinNetwork

open JonesDichotomy Complexity Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- A formula on `V` variables has fewer than `2 ^ (V + 1)` satisfying assignments. -/
theorem _root_.JonesDichotomy.numSat_lt_two_pow (V : ℕ) (Φ : CNF) : numSat V Φ < 2 ^ (V + 1) := by
  have h : numSat V Φ ≤ 2 ^ V := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  exact h.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self V))

section Value

variable {K : Type*} [Field K]

/-- The network of a formula on `V` variables as a multigraph with six classes of edges. -/
def classed (V : ℕ) (Φ : CNF) (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) : Classed 6 :=
  Classed.ofRaw (netSize V Φ) (netEdges V Φ) (lt_of_mem_netEdges hΦ)

/-- The extension of a colouring has the colours of the colouring at the vertices. -/
theorem extendSpin_val {n : ℕ} (σ : Fin n → Bool) (u : Fin n) : extendSpin σ u = σ u := by
  unfold extendSpin
  rw [dif_pos u.2]

/-- The product of the factors of the edges of the network as a multigraph with classes is the
product of the factors of its list of edges. -/
theorem prod_map_classed (V : ℕ) (Φ : CNF) (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V)
    (σ : Fin (netSize V Φ) → Bool) :
    ((classed V Φ hΦ).2.map fun e =>
        (1 : K) + if σ e.1.1 = σ e.1.2 then weight K e.2 else 0).prod =
      edgesProd (extendSpin σ) (netEdges V Φ) := by
  rw [edgesProd]
  exact congrArg List.prod (Classed.map_ofRaw_of_eq (netSize V Φ) (netEdges V Φ)
    (lt_of_mem_netEdges hΦ) _ (edgeFactor (extendSpin σ)) fun e => by
      rw [edgeFactor, extendSpin_val, extendSpin_val])

/-- The number of components of the network is counted by the labels of its list of pairs of
ends. -/
theorem edgeListComponents_classed (V : ℕ) (Φ : CNF) (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    edgeListComponents (classed V Φ hΦ).edges Finset.univ =
      componentCount (netSize V Φ) ((netEdges V Φ).map fun e => (e.1, e.2.1)) := by
  rw [← numComponentsB_toGraph, numComponentsB_toGraph_eq_componentCount, classed,
    Classed.map_edges_ofRaw]
  rfl

/-- **The cluster sum of the network.** For a formula on `V` variables, `2 ^ k` times the
cluster sum at `q = 2` of its network, with the six weights of the classes, is `2` times the
monomial of the network times the number of satisfying assignments; `k` is the number of
components of the network. -/
theorem two_pow_mul_pottsConn_classed [CharZero K] (V : ℕ) (Φ : CNF)
    (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    (2 : K) ^ componentCount (netSize V Φ) ((netEdges V Φ).map fun e => (e.1, e.2.1)) *
        (classed V Φ hΦ).pottsConn 2 (fun c => weight K c) =
      2 * netScalar K Φ * numSat V Φ := by
  have h := Classed.sum_prod_eq_pow_mul_pottsConn Bool (fun c : Fin 6 => weight K c)
    (classed V Φ hΦ)
  rw [Fintype.card_bool, Nat.cast_ofNat, edgeListComponents_classed] at h
  rw [← h, ← sum_edgesProd_netEdges V Φ hΦ]
  exact Finset.sum_congr rfl fun σ _ => prod_map_classed V Φ hΦ σ

end Value

section Reduction

variable {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}

/-- **Counting reduces to the two-colour cluster sum by one question.** Let `K` be a field with
a finite basis `b` over `ℚ` and `P` a property of multigraphs with six classes of edges that
the networks of formulas have. Every function in #P is computed from the answer to one
question to the problem of writing, in the basis `b`, the cluster sum at `q = 2` of a
multigraph with the property `P`, with the six weights of the classes of the network. -/
theorem queryReducible_pottsConn (b : Module.Basis (Fin n) ℚ K) (P : Classed 6 → Prop)
    (hP : ∀ V Φ hΦ, P (classed V Φ hΦ)) {g : List Bool → ℕ} (hg : SharpP g) :
    QueryReducible g (fun G : {G : Classed 6 // P G} => G.1.code) (coordinateCode b)
      fun G => G.1.pottsConn 2 fun c => weight K c := by
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨Φ, V, hΦ, hV, hspec⟩ := exists_cnf_of_sharpP hg
  have hlt : ∀ x, ∀ c ∈ Φ x, ∀ l ∈ c, l.1 < V x := fun x c hc => ((hspec x).2.1 c hc).2
  have hsize := polyTime_netSize hV hΦ
  have hedges := polyTime_netEdges (PolyTime.of_unary hV) hΦ
  -- the question
  have hnat : PolyTime fun l : List ℕ => natListCode l := by
    have hbit : PolyTime Γ'.bit := PolyTime.of_bool _
    have h : PolyTime fun l : List ℕ => l.flatMap fun n =>
        (if n = 0 then [Γ'.bit false] else (n.bits.map Γ'.bit).reverse) ++ [Γ'.comma] := by
      fun_prop
    exact h
  have hq : PolyTime fun x => natListCode (netSize (V x) (Φ x) ::
      (netEdges (V x) (Φ x)).flatMap fun e => [e.1, e.2.1, e.2.2]) :=
    hnat.comp ((PolyTime.of_unary hsize).cons
      (PolyTime.flatMap (g := fun _ (e : ℕ × ℕ × ℕ) => [e.1, e.2.1, e.2.2]) (by fun_prop)
        hedges))
  -- the factor
  have hpairs : PolyTime fun x => (netEdges (V x) (Φ x)).map fun e => (e.1, e.2.1) :=
    PolyTime.map (g := fun _ (e : ℕ × ℕ × ℕ) => (e.1, e.2.1)) (by fun_prop) hedges
  have hk : PolyTime fun x => List.replicate (componentCount (netSize (V x) (Φ x))
      ((netEdges (V x) (Φ x)).map fun e => (e.1, e.2.1))) () :=
    (polyTime_replicate_componentCount.comp (hsize.prodMk hpairs)).congr fun x => by
      rw [List.length_replicate]
  have hflat : PolyTime fun x => (Φ x).flatMap id :=
    PolyTime.flatMap (g := fun _ (a : List (ℕ × Bool)) => id a) (by fun_prop) hΦ
  have hpos : PolyTime fun x => List.replicate ((Φ x).flatten.countP fun l => l.2) () :=
    (PolyTime.filter (p := fun _ (l : ℕ × Bool) => l.2) (by fun_prop) hflat).length.congr
      fun x => by rw [List.countP_eq_length_filter, List.flatten_eq_flatMap]
  have hneg : PolyTime fun x => List.replicate ((Φ x).flatten.countP fun l => !l.2) () :=
    (PolyTime.filter (p := fun _ (l : ℕ × Bool) => !l.2) (by fun_prop) hflat).length.congr
      fun x => by rw [List.countP_eq_length_filter, List.flatten_eq_flatMap]
  have hscal : FieldPolyTime b fun x => netScalar K (Φ x) := by
    simp only [netScalar_eq]
    exact (((FieldPolyTime.const b (-1 : K)).pow hΦ.length).mul
      ((FieldPolyTime.const b (15 / 8 : K)).pow hpos)).mul
      ((FieldPolyTime.const b (-15 / 2 : K)).pow hneg)
  have hc : FieldPolyTime b fun x =>
      (2 : K) ^ componentCount (netSize (V x) (Φ x))
          ((netEdges (V x) (Φ x)).map fun e => (e.1, e.2.1)) *
        (2 * netScalar K (Φ x))⁻¹ :=
    ((FieldPolyTime.const b (2 : K)).pow hk).mul ((FieldPolyTime.const b (2 : K)).mul hscal).inv
  -- the instance of a question is the network
  have heq : ∀ x (a : {G : Classed 6 // P G}),
      a.1.code = natListCode (netSize (V x) (Φ x) ::
        (netEdges (V x) (Φ x)).flatMap fun e => [e.1, e.2.1, e.2.2]) →
      a.1 = classed (V x) (Φ x) (hlt x) := fun x a ha =>
    Classed.code_injective 6 (ha.trans (Classed.code_ofRaw _ _ _).symm)
  -- the length of the answer
  obtain ⟨C, hC⟩ := exists_length_coordinateCode_prod_mul_natCast_le b
    [(2 : K), -1, 15 / 8, -15 / 2, 2⁻¹]
  obtain ⟨qo, hqo⟩ := hsize.size_le
  refine QueryReducible.of_scaled_question b hq
    (fun x => ⟨⟨classed (V x) (Φ x) (hlt x), hP _ _ _⟩, Classed.code_ofRaw _ _ _⟩) hc
    (Polynomial.C C * (Polynomial.C 4 * qo.comp (Polynomial.C 2 * Polynomial.X) + 1))
    (fun x a ha => ?_) fun x a ha => ?_
  · have hval := two_pow_mul_pottsConn_classed (K := K) (V x) (Φ x) (hlt x)
    rw [heq x a ha]
    have h2k : (2 : K) ^ componentCount (netSize (V x) (Φ x))
        ((netEdges (V x) (Φ x)).map fun e => (e.1, e.2.1)) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hw : (classed (V x) (Φ x) (hlt x)).pottsConn 2 (fun c => weight K c) =
        ((2 : K) :: (List.replicate (Φ x).length (-1) ++
          (List.replicate ((Φ x).flatten.countP fun l => l.2) (15 / 8) ++
            (List.replicate ((Φ x).flatten.countP fun l => !l.2) (-15 / 2) ++
              List.replicate (componentCount (netSize (V x) (Φ x))
                ((netEdges (V x) (Φ x)).map fun e => (e.1, e.2.1))) 2⁻¹)))).prod *
          numSat (V x) (Φ x) := by
      refine mul_left_cancel₀ h2k ?_
      rw [hval, netScalar_eq, List.prod_cons, List.prod_append, List.prod_append,
        List.prod_append, List.prod_replicate, List.prod_replicate, List.prod_replicate,
        List.prod_replicate, inv_pow]
      field_simp
    rw [hw]
    refine (hC _ _ (V x + 1) (fun y hy => ?_) (numSat_lt_two_pow _ _)).trans ?_
    · simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
        or_false] at hy ⊢
      tauto
    · have h1 := hqo x
      rw [size_replicate_unit, size_list_bool] at h1
      have h2 := componentCount_le (netSize (V x) (Φ x))
        ((netEdges (V x) (Φ x)).map fun e => (e.1, e.2.1))
      have h3 : ((Φ x).flatten.countP fun l => l.2) ≤ (Φ x).flatten.length :=
        List.countP_le_length
      have h4 : ((Φ x).flatten.countP fun l => !l.2) ≤ (Φ x).flatten.length :=
        List.countP_le_length
      have h5 : netSize (V x) (Φ x) = V x + 1 + (Φ x).length + (Φ x).flatten.length := rfl
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one, List.length_cons,
        List.length_append, List.length_replicate]
      exact Nat.mul_le_mul_left _ (by omega)
  · have hval := two_pow_mul_pottsConn_classed (K := K) (V x) (Φ x) (hlt x)
    have hne : (2 : K) * netScalar K (Φ x) ≠ 0 :=
      mul_ne_zero two_ne_zero (netScalar_ne_zero _)
    rw [heq x a ha, mul_right_comm, hval, mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul,
      (hspec x).2.2]

end Reduction

end Graph.SpinNetwork
