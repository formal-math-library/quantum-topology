import Canon.Lemmas.Graph.Classed.Reduction
import Canon.Lemmas.Graph.SpinNetworkReduction

/-!
# The Tutte polynomial on the hyperbola `(a - 1) * (b - 1) = 2`

At a point `(a, b)` of a number field with `(a - 1) * (b - 1) = 2` that is not special, every
function in #P is computed by questions about the value at `(a, b)` of the Tutte polynomial of
a multigraph. The number of satisfying assignments of a formula is, up to a factor computed in
polynomial time, the cluster sum at `q = 2` of the counting network of the formula on
two-colour spins, a multigraph with six classes of edges whose weights are fixed and nonzero
(`Graph.SpinNetwork.queryReducible_pottsConn`); and the cluster sum with fixed nonzero weights
of the classes is found from the values of the Tutte polynomial at `(a, b)` of the multigraphs
in which every edge is replaced by parallel edges or by a path
(`Graph.queryReducible_tutte_of_pottsConn`).

* `Graph.SpinNetwork.weight_ne_zero`: the weights of the six classes are not zero.
* `Graph.queryReducible_tutte_of_eq_two`: the reduction.
-/

namespace Graph

open Complexity Computability MvPolynomial

attribute [local instance] Complexity.instPCodeMachineLetter

/-- The weights of the classes of the network of a formula are not zero. -/
theorem SpinNetwork.weight_ne_zero {K : Type*} [Field K] [CharZero K] (c : ℕ) :
    SpinNetwork.weight K c ≠ 0 := by
  unfold SpinNetwork.weight
  split_ifs <;> norm_num

variable {K : Subfield ℂ} {m : ℕ}

/-- **The hyperbola `(a - 1) * (b - 1) = 2`.** Let `K` be a subfield of `ℂ` with a finite basis
`β` over `ℚ` and `(a, b)` a point of `K` with `(a - 1) * (b - 1) = 2` that is not special.
Every function in #P is computed by questions about the value at `(a, b)`, written in the basis
`β`, of the Tutte polynomial of a multigraph given by its list of edges. -/
theorem queryReducible_tutte_of_eq_two (β : Module.Basis (Fin m) ℚ K) (a b : K)
    (hq : (a - 1) * (b - 1) = 2) (hs : ((a : ℂ), (b : ℂ)) ∉ tutteSpecialPoints)
    {g : List Bool → ℕ} (hg : SharpP g) :
    QueryReducible g
      (fun G : {_G : Σ n : ℕ, List (Sym2 (Fin n)) // True} => (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  have hb : b ≠ 1 := fun h => by
    rw [h, sub_self, mul_zero] at hq
    exact two_ne_zero hq.symm
  have h1 : (a - 1) * (b - 1) ≠ 1 := by
    rw [hq]
    norm_num
  have h := SpinNetwork.queryReducible_pottsConn β (fun _ : Classed 6 => True)
    (fun _ _ _ => trivial) hg
  rw [← hq] at h
  exact queryReducible_tutte_of_pottsConn β K.subtype a b h1 hs hb
    (fun c : Fin 6 => SpinNetwork.weight K c) (fun c => SpinNetwork.weight_ne_zero c)
    (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial) h

end Graph
