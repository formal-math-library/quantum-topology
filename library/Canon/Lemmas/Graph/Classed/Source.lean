import Canon.Lemmas.Complexity.ScaledQuestion
import Canon.Lemmas.Graph.Classed.PottsConn
import Canon.Lemmas.Graph.Classed.Reduction

/-!
# Hardness of the Tutte polynomial from one multigraph with classes for every input

A block of the reductions to the Tutte polynomial often has one shape: from the input `x` a
multigraph `G x` with classes of edges is written in polynomial time, and the value `g x` of the
function to be reduced is a factor `c x`, computed in polynomial time, times a cluster sum of
`G x` with fixed weights of the classes. This file turns such a source into a reduction by
questions about the cluster sum (`Graph.Classed.queryReducible_pottsConn_of_scaled`,
`Graph.Classed.queryReducible_pottsForest_of_scaled`: one question, and the words of the values
are short) and, through `Graph.queryReducible_tutte_of_pottsConn` and
`Graph.queryReducible_tutte_of_pottsForest`, into a reduction by questions about the value of
the Tutte polynomial at a point of the hyperbola (`Graph.queryReducible_tutte_of_scaled_pottsConn`,
`Graph.queryReducible_tutte_of_scaled_pottsForest`).
-/

namespace Graph

open Complexity Computability MvPolynomial PCode

attribute [local instance] Complexity.instPCodeMachineLetter

namespace Classed

variable {r : ℕ}

/-- The word of a list of natural numbers has at least as many letters as the list has
members. -/
theorem length_le_length_natListCode (l : List ℕ) : l.length ≤ (natListCode l).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have h : natListCode (a :: l) = (binaryNat a ++ [Γ'.comma]) ++ natListCode l :=
      List.flatMap_cons
    rw [h, List.length_append, List.length_append, List.length_cons, List.length_singleton]
    omega

/-- The word of a multigraph with classes has at least as many letters as the multigraph has
edges. -/
theorem length_le_length_code (G : Classed r) : G.2.length ≤ G.code.length := by
  refine le_trans ?_ (length_le_length_natListCode _)
  rw [List.length_cons, List.length_flatMap]
  have h : (G.2.map fun e : (Fin G.1 × Fin G.1) × Fin r =>
      [(e.1.1 : ℕ), (e.1.2 : ℕ), (e.2 : ℕ)].length) = List.replicate G.2.length 3 := by
    rw [List.eq_replicate_iff]
    exact ⟨List.length_map _, fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      rfl⟩
  rw [h, List.sum_replicate, smul_eq_mul]
  omega

variable {K : Type} [Field K] [Algebra ℚ K] {m : ℕ} {g : List Bool → ℕ}

/-- **One question about a function of multigraphs with classes.** Let `f` be a function of
multigraphs with classes into a field `K` with a finite basis `β` over `ℚ`, the words of whose
values are no longer than a polynomial in the number of edges. Let `G x` be a multigraph with
classes with a property `P`, its word computed in polynomial time from `x`, and `c x` an
element of `K` computed in polynomial time with `c x * f (G x) = g x`. Then `g` is computed by
one question about `f` on the multigraphs with the property `P`. -/
theorem queryReducible_of_scaled (β : Module.Basis (Fin m) ℚ K) (P : Classed r → Prop)
    {f : Classed r → K} {B : Polynomial ℕ}
    (hB : ∀ G : Classed r, (coordinateCode β (f G)).length ≤ B.eval G.2.length)
    {G : List Bool → Classed r} (hG : PolyTime fun x => (G x).code) (hPG : ∀ x, P (G x))
    {c : List Bool → K} (hc : FieldPolyTime β c) (hval : ∀ x, c x * f (G x) = g x) :
    QueryReducible g (fun G : {G : Classed r // P G} => G.1.code) (coordinateCode β)
      fun G => f G.1 := by
  obtain ⟨qs, hqs⟩ := hG.size_le
  have heq : ∀ x (a : {G : Classed r // P G}), a.1.code = (G x).code → a.1 = G x :=
    fun x a ha => code_injective r ha
  refine QueryReducible.of_scaled_question β hG (fun x => ⟨⟨G x, hPG x⟩, rfl⟩) hc
    (B.comp (qs.comp (Polynomial.C 2 * Polynomial.X))) (fun x a ha => ?_) fun x a ha => ?_
  · rw [heq x a ha]
    refine (hB (G x)).trans ?_
    rw [Polynomial.eval_comp]
    refine Polynomial.eval_mono_nat B ?_
    have h₁ := hqs x
    have h₂ := length_le_length_code (G x)
    rw [size_machineWord, size_list_bool] at h₁
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  · rw [heq x a ha]
    exact hval x

/-- **One question about the cluster sum.** If the value `g x` is a factor `c x`, computed in
polynomial time, times the cluster sum at `q` with the weights `v` of a multigraph `G x` with
classes with the property `P`, whose word is computed in polynomial time from `x`, then `g` is
computed by one question about the cluster sum of the multigraphs with the property `P`. -/
theorem queryReducible_pottsConn_of_scaled (β : Module.Basis (Fin m) ℚ K) (q : K)
    (v : Fin r → K) (P : Classed r → Prop) {G : List Bool → Classed r}
    (hG : PolyTime fun x => (G x).code) (hPG : ∀ x, P (G x)) {c : List Bool → K}
    (hc : FieldPolyTime β c) (hval : ∀ x, c x * (G x).pottsConn q v = g x) :
    QueryReducible g (fun G : {G : Classed r // P G} => G.1.code) (coordinateCode β)
      fun G => G.1.pottsConn q v := by
  obtain ⟨B, hB⟩ := exists_polynomial_length_coordinateCode_pottsConn_le β q v
  exact queryReducible_of_scaled β P hB hG hPG hc hval

/-- **One question about the cluster sum in its nullity form.** The same for the cluster sum
`Graph.Classed.pottsForest`. -/
theorem queryReducible_pottsForest_of_scaled (β : Module.Basis (Fin m) ℚ K) (q : K)
    (w : Fin r → K) (P : Classed r → Prop) {G : List Bool → Classed r}
    (hG : PolyTime fun x => (G x).code) (hPG : ∀ x, P (G x)) {c : List Bool → K}
    (hc : FieldPolyTime β c) (hval : ∀ x, c x * (G x).pottsForest q w = g x) :
    QueryReducible g (fun G : {G : Classed r // P G} => G.1.code) (coordinateCode β)
      fun G => G.1.pottsForest q w := by
  obtain ⟨B, hB⟩ := exists_polynomial_length_coordinateCode_pottsForest_le β q w
  exact queryReducible_of_scaled β P hB hG hPG hc hval

end Classed

variable {K : Type} [Field K] [Algebra ℚ K] {m : ℕ} {r : ℕ} {g : List Bool → ℕ}

/-- **The Tutte polynomial from one cluster sum for every input.** Let `(a, b)` be a point of a
field `K` with a finite basis over `ℚ`, off the hyperbola `(a - 1) * (b - 1) = 1`, not special,
with `b ≠ 1`, let `v` be nonzero weights of the classes and `P` a property of instances kept
when an edge is doubled and when an edge is cut in two. If the value `g x` is a factor `c x`,
computed in polynomial time, times the cluster sum at `q = (a - 1) * (b - 1)` with the weights
`v` of a multigraph `G x` with classes, which has the property `P` and whose word is computed
in polynomial time from `x`, then `g` is computed by questions about the value at `(a, b)` of
the Tutte polynomial of the multigraphs with the property `P`. -/
theorem queryReducible_tutte_of_scaled_pottsConn (β : Module.Basis (Fin m) ℚ K) (ι : K →+* ℂ)
    (a b : K) (hq : (a - 1) * (b - 1) ≠ 1) (hs : (ι a, ι b) ∉ tutteSpecialPoints) (hb : b ≠ 1)
    (v : Fin r → K) (hv : ∀ c, v c ≠ 0) (P : (Σ n : ℕ, List (Sym2 (Fin n))) → Prop)
    (hP₁ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.double i).toSym)
    (hP₂ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.subdivide i).toSym)
    {G : List Bool → Classed r} (hG : PolyTime fun x => (G x).code)
    (hPG : ∀ x, P (G x).toSym) {c : List Bool → K} (hc : FieldPolyTime β c)
    (hval : ∀ x, c x * (G x).pottsConn ((a - 1) * (b - 1)) v = g x) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // P G} => (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB :=
  queryReducible_tutte_of_pottsConn β ι a b hq hs hb v hv P hP₁ hP₂
    (Classed.queryReducible_pottsConn_of_scaled β _ v (fun G => P G.toSym) hG hPG hc hval)

/-- **The Tutte polynomial from one cluster sum in its nullity form for every input.** The same
with `a ≠ 1` and the cluster sum `Graph.Classed.pottsForest`; on the line `b = 1` it is the sum
over the forests. -/
theorem queryReducible_tutte_of_scaled_pottsForest (β : Module.Basis (Fin m) ℚ K)
    (ι : K →+* ℂ) (a b : K) (hq : (a - 1) * (b - 1) ≠ 1) (hs : (ι a, ι b) ∉ tutteSpecialPoints)
    (ha : a ≠ 1) (w : Fin r → K) (hw : ∀ c, w c ≠ 0)
    (P : (Σ n : ℕ, List (Sym2 (Fin n))) → Prop)
    (hP₁ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.double i).toSym)
    (hP₂ : ∀ (G : Classed r) (i : ℕ), P G.toSym → P (G.subdivide i).toSym)
    {G : List Bool → Classed r} (hG : PolyTime fun x => (G x).code)
    (hPG : ∀ x, P (G x).toSym) {c : List Bool → K} (hc : FieldPolyTime β c)
    (hval : ∀ x, c x * (G x).pottsForest ((a - 1) * (b - 1)) w = g x) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // P G} => (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB :=
  queryReducible_tutte_of_pottsForest β ι a b hq hs ha w hw P hP₁ hP₂
    (Classed.queryReducible_pottsForest_of_scaled β _ w (fun G => P G.toSym) hG hPG hc hval)

end Graph
