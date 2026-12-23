import Canon.Lemmas.Graph.Transfer.CodeFold
import Canon.Lemmas.Graph.Transfer.NetworkReduction
import Canon.Lemmas.Graph.Transfer.ZeroCellActs

/-!
# The Tutte polynomial of planar multigraphs on the lines `a = 1` and `b = 1`

At a point `(a, b)` of a number field with `(a - 1) * (b - 1) = 0` other than `(1, 1)`, every
function in #P is computed by questions about the value at `(a, b)` of the Tutte polynomial of
a planar multigraph. The counting network of a formula is written as a word of letters on a row
of sites with the table of cell words `Graph.Transfer.zeroCell`; in the model of the connected
spanning sets of edges the operator of this word multiplies the partition with one block by a
known factor times the number of satisfying assignments
(`Graph.Transfer.wordOp_netWord_cnfNet`). On the line `a = 1` the multigraph of the word is the
question, and on the line `b = 1` the multigraph of the dual word on the gaps between the sites
(`Graph.Transfer.queryReducible_tutte_planar_of_table`,
`Graph.Transfer.queryReducible_tutte_planar_of_table_dual`).

* `Graph.queryReducible_tutte_planar_of_eq_zero`: the reduction.
-/

namespace Graph

open Complexity Computability MvPolynomial Transfer JonesDichotomy

attribute [local instance] Complexity.instPCodeMachineLetter

variable {K : Subfield ℂ} {m : ℕ}

/-- **The lines `a = 1` and `b = 1`, planar multigraphs.** Let `K` be a subfield of `ℂ` with a
finite basis `β` over `ℚ` and `(a, b)` a point of `K` with `(a - 1) * (b - 1) = 0` that is not
special, that is, other than `(1, 1)`. Every function in #P is computed by questions about the
value at `(a, b)`, written in the basis `β`, of the Tutte polynomial of a planar multigraph
given by its list of edges. -/
theorem queryReducible_tutte_planar_of_eq_zero (β : Module.Basis (Fin m) ℚ K) (a b : K)
    (hq : (a - 1) * (b - 1) = 0) (hs : ((a : ℂ), (b : ℂ)) ∉ tutteSpecialPoints)
    {g : List Bool → ℕ} (hg : SharpP g) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // IsPlanarInstance G} =>
        (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  have hvec : ∀ (V : ℕ) (Φ : CNF), 0 < V → (∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) →
      wordOp 0 1 (zeroPair K) (netLetters zeroCell 14 V Φ) (Finsupp.single ⊤ 1) =
        (((cnfNet V Φ).2.map fun op => zeroFactor K op.1).prod *
          (netScalar 2 V Φ * (numSat V Φ : K))) • Finsupp.single ⊤ 1 := fun V Φ _ hΦ =>
    wordOp_netWord_cnfNet 0 1 (zeroPair K) 2 two_ne_zero (by norm_num) zeroCell (zeroFactor K)
      zeroCell_fst_le_one zeroCell_fst_le_three zeroCell_one_le_fst (actsOnCode_zeroCell_bit 0)
      (actsOnCode_zeroCell_bit 1) (actsOnCode_zeroCell_bit 2) (actsOnCode_zeroCell_bit 3)
      (actsOnCode_zeroCell_bit 4) (actsOnCode_zeroCell_bit 5) actsOnCode_zeroCell_eq
      actsOnCode_zeroCell_or actsOnCode_zeroCell_swap V Φ hΦ
  by_cases hb : b = 1
  · subst hb
    have ha : a ≠ 1 := fun h => hs (by
      rw [h]
      exact Set.mem_insert _ _)
    exact queryReducible_tutte_planar_of_table_dual β K.subtype a hs ha zeroCell
      zeroCell_fst_le_one zeroCell_fst_le_three zeroCell_snd_lt zeroCell_one_le_fst (zeroPair K)
      (fun x => (zeroPair_ne_zero K x).1) (fun x => (zeroPair_ne_zero K x).2) (zeroFactor K)
      (zeroFactor_ne_zero K) hvec hg
  · have h1 : (a - 1) * (b - 1) ≠ 1 := by
      rw [hq]
      exact zero_ne_one
    refine queryReducible_tutte_planar_of_table β K.subtype a b h1 hs hb zeroCell
      zeroCell_fst_le_one zeroCell_fst_le_three zeroCell_snd_lt (zeroPair K)
      (fun x => (zeroPair_ne_zero K x).1) (fun x => (zeroPair_ne_zero K x).2) (zeroFactor K)
      (zeroFactor_ne_zero K) (fun V Φ hV hΦ => ?_) hg
    rw [hq]
    exact hvec V Φ hV hΦ

end Graph
