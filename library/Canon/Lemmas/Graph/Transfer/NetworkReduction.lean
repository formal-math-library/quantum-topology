import Canon.Lemmas.Graph.Classed.Source
import Canon.Lemmas.Graph.Planar.Double
import Canon.Lemmas.Graph.Planar.Subdivide
import Canon.Lemmas.Graph.Transfer.NetworkGraphDual
import Canon.Lemmas.Graph.Transfer.Potts
import Canon.Lemmas.Graph.Transfer.Separate
import Canon.Lemmas.JonesDichotomy.Scalars
import Canon.Lemmas.JonesDichotomy.VerifierCNF

/-!
# Counting reduces to the Tutte polynomial of planar multigraphs through a table of cell words

Let `T` be a table of cell words (`Graph.Transfer.netWord`) with a pair of nonzero weights for
every class of letters and a nonzero factor for every kind of code operator, such that at
`(q, 1)` the operator of the word of the network of every formula multiplies the partition with
one block by the product of the factors of the operators of the network times the monomial of
the network at the loop value `2` times the number of satisfying assignments of the formula.
Then every function in #P is computed by questions about the Tutte polynomial of planar
multigraphs at every point `(a, b)` with `(a - 1) * (b - 1) = q`, `b ≠ 1`, that is not special
and, when `q = 0`, at every point `(a, 1)` with `a ≠ 1`.

The question is the multigraph of the word of the network of a formula computed in polynomial
time from the input (`JonesDichotomy.exists_cnf_of_sharpP`): it is planar, its word is written
in polynomial time, and the value of the word is the product of the weights of absence of its
edges times its cluster sum (`Graph.Transfer.wordValue_top_eq_prod_mul_pottsConn`). On the line
`b = 1` the question is the multigraph of the dual word on the gaps between the sites, whose
value from the partition into single gaps is the same scalar
(`Graph.Transfer.wordValue_netLettersDual_bot`) and is the product of the weights of absence
times the sum over the forests (`Graph.Transfer.wordValue_bot_eq_prod_mul_pottsForest`).

* `Graph.Transfer.queryReducible_tutte_planar_of_table`: the points with `b ≠ 1`.
* `Graph.Transfer.queryReducible_tutte_planar_of_table_dual`: the line `b = 1`.
-/

namespace Graph.Transfer

open Complexity Computability MvPolynomial JonesDichotomy

attribute [local instance] Complexity.instPCodeMachineLetter

/-- The partition with one block of a nonempty type has one block. -/
theorem natCard_quotient_top (σ : Type*) [Nonempty σ] :
    Nat.card (Quotient (⊤ : Setoid σ)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ (Classical.arbitrary σ)⟩⟩
  induction a using Quotient.ind
  induction b using Quotient.ind
  exact Quotient.sound trivial

/-- The value of a word on the partition with one block, when the operator of the word
multiplies this partition by a scalar, is the scalar. -/
theorem wordValue_top_of_wordOp {σ ι K : Type*} [CommSemiring K] [Nonempty σ] (c d : K)
    (wt : ι → K × K) (w : List (Letter σ ι)) {x : K}
    (h : wordOp c d wt w (Finsupp.single ⊤ 1) = x • Finsupp.single ⊤ 1) :
    wordValue c d wt w ⊤ = x := by
  rw [wordValue_eq_endValue_wordOp, h, map_smul, endValue_single, natCard_quotient_top,
    Nat.sub_self, pow_zero, mul_one, smul_eq_mul, mul_one]

/-- The product of the nonzero factors of the operators of a network, times the monomial of the
network at the loop value `2`, is not zero. -/
theorem prod_map_mul_netScalar_ne_zero {K : Type*} [Field K] [CharZero K] {κ : Fin 8 → K}
    (hκ : ∀ k, κ k ≠ 0) (V : ℕ) (Φ : CNF) :
    ((cnfNet V Φ).2.map fun op => κ op.1).prod * netScalar 2 V Φ ≠ 0 :=
  mul_ne_zero (List.prod_ne_zero fun h => by
    obtain ⟨op, -, hop⟩ := List.mem_map.1 h
    exact hκ _ hop) (netScalar_ne_zero two_ne_zero (by norm_num) (by norm_num) _ _)

variable {K : Type} [Field K] [Algebra ℚ K] {m r : ℕ}

/-- **The counting network in a table of cell words.** Let `(a, b)` be a point of a field `K`
with a finite basis `β` over `ℚ`, off the hyperbola `(a - 1) * (b - 1) = 1`, not special, with
`b ≠ 1`. Let `T` be a table of cell words with `r` classes of letters, every class with a pair
of nonzero weights, and `κ` nonzero factors of the eight kinds of code operators, such that
at `((a - 1) * (b - 1), 1)` the operator of the word of the network of every formula multiplies
the partition with one block by the product of the factors of the operators of the network
times its monomial at the loop value `2` times the number of satisfying assignments. Then every
function in #P is computed by questions about the value at `(a, b)` of the Tutte polynomial of
a planar multigraph. -/
theorem queryReducible_tutte_planar_of_table [NeZero r] (β : Module.Basis (Fin m) ℚ K)
    (ι : K →+* ℂ) (a b : K) (hq : (a - 1) * (b - 1) ≠ 1) (hs : (ι a, ι b) ∉ tutteSpecialPoints)
    (hb : b ≠ 1) (T : Fin 9 → List RawLetter)
    (hT₁ : ∀ k : Fin 9, k.val < 6 → ∀ l ∈ T k, l.2.1 ≤ 1) (hT₂ : ∀ k, ∀ l ∈ T k, l.2.1 ≤ 3)
    (hT : ∀ k, ∀ l ∈ T k, l.2.2 < r) (wt : Fin r → K × K) (hwt₁ : ∀ x, (wt x).1 ≠ 0)
    (hwt₂ : ∀ x, (wt x).2 ≠ 0) (κ : Fin 8 → K) (hκ : ∀ k, κ k ≠ 0)
    (hvec : ∀ (V : ℕ) (Φ : CNF), 0 < V → (∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) →
      wordOp ((a - 1) * (b - 1)) 1 wt (netLetters T r V Φ) (Finsupp.single ⊤ 1) =
        (((cnfNet V Φ).2.map fun op => κ op.1).prod * (netScalar 2 V Φ * (numSat V Φ : K))) •
          Finsupp.single ⊤ 1)
    {g : List Bool → ℕ} (hg : SharpP g) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // IsPlanarInstance G} =>
        (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨Φ, V, hΦ, hV, hspec⟩ := exists_cnf_of_sharpP hg
  have hlt : ∀ x, ∀ c ∈ Φ x, ∀ l ∈ c, l.1 < V x := fun x c hc => ((hspec x).2.1 c hc).2
  obtain ⟨s, hs₁, hs₂⟩ := Classed.exists_fieldPolyTime_prod_weight β fun x => (wt x).2
  have hG := polyTime_code_netGraph T hT hV hΦ
  have hc : FieldPolyTime β fun x => s (netGraph T hT (V x) (Φ x)).code *
      (((cnfNet (V x) (Φ x)).2.map fun op => κ op.1).prod * netScalar 2 (V x) (Φ x))⁻¹ :=
    (hs₁.comp hG).mul (((fieldPolyTime_prod_map_fst β κ (polyTime_cnfNet hV hΦ).1).mul
      (fieldPolyTime_netScalar β 2 hV hΦ)).inv)
  refine queryReducible_tutte_of_scaled_pottsConn β ι a b hq hs hb
    (fun x => (wt x).1 / (wt x).2) (fun x => div_ne_zero (hwt₁ x) (hwt₂ x)) IsPlanarInstance
    (fun G i h => Classed.isPlanarInstance_double G i h)
    (fun G i h => Classed.isPlanarInstance_subdivide G i h) hG
    (fun x => isPlanarInstance_toSym_netGraph hT₁ hT₂ hT (hlt x)) hc fun x => ?_
  have h := wordValue_top_eq_prod_mul_pottsConn ((a - 1) * (b - 1)) wt hwt₂
    (netLetters T r (V x) (Φ x)) (cut_notMem_netLetters T r (V x) (Φ x))
    (netGraph T hT (V x) (Φ x)) (netGraph_fst hT (V x) (Φ x))
    (wordEdges_netLetters hT₁ hT₂ hT (hlt x))
  rw [wordValue_top_of_wordOp _ _ _ _ (hvec (V x) (Φ x) (hspec x).1 (hlt x)),
    Classed.prod_univ_eq_prod_range, ← hs₂, ← mul_assoc] at h
  rw [mul_right_comm, ← h, (hspec x).2.2, mul_comm, ← mul_assoc,
    inv_mul_cancel₀ (prod_map_mul_netScalar_ne_zero hκ _ _), one_mul]

/-- **The counting network in the dual of a table of cell words.** Let `(a, 1)` be a point of a
field `K` with a finite basis `β` over `ℚ`, with `a ≠ 1`. Let `T` be a table of cell words with
`r` classes of letters, every class with a pair of nonzero weights, no cell word with a new
vertex over the first site, and `κ` nonzero factors of the eight kinds of code operators, such
that at `(0, 1)` the operator of the word of the network of every formula multiplies the
partition with one block by the product of the factors of the operators of the network times
its monomial at the loop value `2` times the number of satisfying assignments. Then every
function in #P is computed by questions about the value at `(a, 1)` of the Tutte polynomial of
a planar multigraph. -/
theorem queryReducible_tutte_planar_of_table_dual [NeZero r] (β : Module.Basis (Fin m) ℚ K)
    (ι : K →+* ℂ) (a : K) (hs : (ι a, ι 1) ∉ tutteSpecialPoints) (ha : a ≠ 1)
    (T : Fin 9 → List RawLetter)
    (hT₁ : ∀ k : Fin 9, k.val < 6 → ∀ l ∈ T k, l.2.1 ≤ 1) (hT₂ : ∀ k, ∀ l ∈ T k, l.2.1 ≤ 3)
    (hT : ∀ k, ∀ l ∈ T k, l.2.2 < r) (hT₀ : ∀ k, ∀ l ∈ T k, l.1 = true → 1 ≤ l.2.1)
    (wt : Fin r → K × K) (hwt₁ : ∀ x, (wt x).1 ≠ 0) (hwt₂ : ∀ x, (wt x).2 ≠ 0) (κ : Fin 8 → K)
    (hκ : ∀ k, κ k ≠ 0)
    (hvec : ∀ (V : ℕ) (Φ : CNF), 0 < V → (∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) →
      wordOp 0 1 wt (netLetters T r V Φ) (Finsupp.single ⊤ 1) =
        (((cnfNet V Φ).2.map fun op => κ op.1).prod * (netScalar 2 V Φ * (numSat V Φ : K))) •
          Finsupp.single ⊤ 1)
    {g : List Bool → ℕ} (hg : SharpP g) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // IsPlanarInstance G} =>
        (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, 1] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨Φ, V, hΦ, hV, hspec⟩ := exists_cnf_of_sharpP hg
  have hlt : ∀ x, ∀ c ∈ Φ x, ∀ l ∈ c, l.1 < V x := fun x c hc => ((hspec x).2.1 c hc).2
  obtain ⟨s, hs₁, hs₂⟩ := Classed.exists_fieldPolyTime_prod_weight β fun x => (wt x).1
  have hG := polyTime_code_netGraphDual T hT₀ hT₁ hT₂ hT hV hΦ hlt
  have hc : FieldPolyTime β fun x => s (netGraphDual T hT₀ hT₁ hT₂ hT (hlt x)).code *
      (((cnfNet (V x) (Φ x)).2.map fun op => κ op.1).prod * netScalar 2 (V x) (Φ x))⁻¹ :=
    (hs₁.comp hG).mul (((fieldPolyTime_prod_map_fst β κ (polyTime_cnfNet hV hΦ).1).mul
      (fieldPolyTime_netScalar β 2 hV hΦ)).inv)
  have h0 : (a - 1) * ((1 : K) - 1) = 0 := by rw [sub_self, mul_zero]
  refine queryReducible_tutte_of_scaled_pottsForest β ι a 1 (by rw [h0]; exact zero_ne_one) hs
    ha (fun x => (wt x).2 / (wt x).1) (fun x => div_ne_zero (hwt₂ x) (hwt₁ x)) IsPlanarInstance
    (fun G i h => Classed.isPlanarInstance_double G i h)
    (fun G i h => Classed.isPlanarInstance_subdivide G i h) hG
    (fun x => haveI := neZero_two_mul_fst_cnfNet (hspec x).1 (Φ x)
      isPlanarInstance_toSym_netGraphDual hT₀ hT₁ hT₂ hT (hlt x)) hc fun x => ?_
  have hB := neZero_two_mul_fst_cnfNet (hspec x).1 (Φ x)
  have hd := wordValue_netLettersDual_bot hT₀ hT₁ hT₂ (hlt x) wt
    (hvec (V x) (Φ x) (hspec x).1 (hlt x))
  have h := wordValue_bot_eq_prod_mul_pottsForest (fun i => (wt i).swap) (fun i => hwt₁ i)
    (netLettersDual T r (V x) (Φ x)) (netGraphDual T hT₀ hT₁ hT₂ hT (hlt x))
    (netGraphDual_fst hT₀ hT₁ hT₂ hT (hlt x)) (edgesFrom_netLettersDual hT₀ hT₁ hT₂ hT (hlt x))
  rw [hd] at h
  simp only [Prod.fst_swap, Prod.snd_swap] at h
  rw [Classed.prod_univ_eq_prod_range, ← hs₂, ← mul_assoc] at h
  rw [h0, mul_right_comm, ← h, (hspec x).2.2, mul_comm, ← mul_assoc,
    inv_mul_cancel₀ (prod_map_mul_netScalar_ne_zero hκ _ _), one_mul]

end Graph.Transfer
