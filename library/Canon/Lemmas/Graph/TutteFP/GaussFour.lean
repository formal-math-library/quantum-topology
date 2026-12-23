import Canon.Lemmas.Graph.EdgeListOrbits
import Canon.Lemmas.Graph.EdgeListPotts
import Canon.Lemmas.JonesCounting.GaussFourField
import Canon.Lemmas.JonesCounting.LaplacianTables
import Canon.Lemmas.LinkPoly.TaitLaplacian

/-!
# The Tutte polynomial at `(i, -i)` and `(-i, i)` in polynomial time

At a point `(ι, -ι)` with `ι ^ 2 = -1` the Tutte polynomial of a multigraph is, up to a monomial
in `ι` and `1 + ι`, the Gauss sum modulo four of the Laplacian of the graph: the sum over the
colourings of the vertices by two colours of `ι` to the number of the edges whose ends get
different colours. This is the case of two colours of the identity of Fortuin and Kasteleyn at
the weight `-ι - 1`, and the Gauss sum is the one that `JonesCounting.gaussFour` computes by
elimination. So the value is computed in polynomial time from the list of the edges.

* `Graph.sum_prod_eq_pow_mul_gaussFour`: the sum over the colourings as a Gauss sum.
* `Graph.tutteFourthRootValue`: the value, as a function of the typed form of the edge list and
  of the number of components.
* `Graph.aeval_tuttePolynomial_toGraph_of_sq_eq_neg_one`: it is the value of the Tutte
  polynomial of the multigraph of the edge list at `(ι, -ι)`.
* `Graph.fieldPolyTime_tutteFourthRootValue`: it is computed in polynomial time.
* `Graph.exists_fieldPolyTime_tutte_of_sq_eq_neg_one`: the value at `(ι, -ι)` of the Tutte
  polynomial is computed in polynomial time from the typed form of the edge list.
-/

namespace Graph

open MvPolynomial JonesCounting Matrix Complexity

/-- **The sum over the colourings by two colours at the weight `-ι - 1`.** For an edge list on
`n` vertices and a square root `ι` of `-1` in a commutative ring, the sum over the colourings
`σ` of the vertices by two colours of the product over the edges of `-ι` for an edge with ends
of one colour and `1` for the others is `(-ι) ^ m`, for the number `m` of edges, times the Gauss
sum modulo four of the Laplacian, as `JonesCounting.gaussFour` writes it. -/
theorem sum_prod_eq_pow_mul_gaussFour {R : Type*} [CommRing R] {ι : R} (hι : ι ^ 2 = -1) {n : ℕ}
    (es : List (Fin n × Fin n)) :
    ∑ σ : Fin n → Bool, ∏ i : Fin es.length,
        (1 + if σ es[i].1 = σ es[i].2 then -ι - 1 else 0) =
      (-ι) ^ es.length *
        if (gaussFour (lapFour (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ), true)) n)).1 = true then
          ι ^ ((gaussFour (lapFour (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ), true)) n)).2.1 : ℕ) *
            (1 + ι) ^
              (gaussFour (lapFour (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ), true)) n)).2.2.length
        else 0 := by
  have h4 : ι ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hι, neg_one_sq]
  obtain ⟨T, hT, hval⟩ := lapFour_eq (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ), true)) n
  have hinj : ∀ a b : Fin 4, ((a : ℕ) : ZMod 4) = ((b : ℕ) : ZMod 4) → a = b := by decide
  have hsymm : ∀ i j, T i j = T j i := fun i j =>
    hinj _ _ (by rw [hval, hval, lapEntry_comm])
  have hM : (Matrix.of fun i j => ((T i j : ℕ) : ZMod 4)) =
      (Matrix.of fun i j : Fin n =>
        lapEntry (List.ofFn fun c : Fin es.length => ((es[c].1 : ℕ), (es[c].2 : ℕ), true))
          i j).map (Int.cast : ℤ → ZMod 4) := by
    ext i j
    rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, hval, ← List.ofFn_getElem_eq_map]
    rfl
  rw [hT, ← sum_pow_dotProduct_eq_gaussFour hι T hsymm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hM, dotProduct_map_lapEntry_mulVec (fun c : Fin es.length => es[c].1)
    (fun c : Fin es.length => es[c].2) (fun _ => true), pow_val_sum h4]
  have hm : (-ι) ^ es.length = ∏ _c : Fin es.length, (-ι) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hι' : ι * ι = -1 := by rw [← pow_two, hι]
  have key : ∀ p q : Bool, (1 + if p = q then -ι - 1 else 0) =
      -ι * ι ^ (((if p = true then (1 : ZMod 4) else 0) -
        (if q = true then 1 else 0)) ^ 2).val := by
    have h00 : ((((0 : ZMod 4) - 0) ^ 2).val) = 0 := by decide
    have h10 : ((((1 : ZMod 4) - 0) ^ 2).val) = 1 := by decide
    have h01 : ((((0 : ZMod 4) - 1) ^ 2).val) = 1 := by decide
    have h11 : ((((1 : ZMod 4) - 1) ^ 2).val) = 0 := by decide
    intro p q
    cases p <;> cases q
    · simp only [if_true, Bool.false_eq_true, if_false, h00, pow_zero]
      ring
    · simp only [Bool.false_eq_true, if_false, if_true, h01, pow_one, add_zero]
      rw [neg_mul, hι', neg_neg]
    · simp only [Bool.false_eq_true, if_false, if_true, h10, pow_one, add_zero, reduceCtorEq]
      rw [neg_mul, hι', neg_neg]
    · simp only [if_true, h11, pow_zero]
      ring
  rw [key, if_pos rfl, one_mul]

variable {K : Type*} [Field K]

/-- The value at `(ι, -ι)` of the Tutte polynomial of a multigraph, from the typed form `p` of
its edge list (the number `n` of vertices in unary and the `m` pairs of the numbers of the
ends) and its number `k` of components: `(-ι) ^ m * (-(1 + ι) / 2) ^ k * ((ι - 1) / 2) ^ n`
times the Gauss sum modulo four of the Laplacian, which is zero or `ι ^ u * (1 + ι) ^ e` for the
number `u` and the list of `e` units that `JonesCounting.gaussFour` gives on the table
`JonesCounting.lapFour` of the Laplacian. -/
def tutteFourthRootValue (ι : K) (p : List Unit × List (ℕ × ℕ)) (k : ℕ) : K :=
  (-ι) ^ p.2.length * (-(1 + ι) / 2) ^ k * ((ι - 1) / 2) ^ p.1.length *
    if (gaussFour (lapFour (p.2.map fun e => (e.1, e.2, true)) p.1.length)).1 = true then
      ι ^ ((gaussFour (lapFour (p.2.map fun e => (e.1, e.2, true)) p.1.length)).2.1 : ℕ) *
        (1 + ι) ^ (gaussFour (lapFour (p.2.map fun e => (e.1, e.2, true)) p.1.length)).2.2.length
    else 0

/-- **The Tutte polynomial at `(ι, -ι)` with `ι ^ 2 = -1`.** In a field of characteristic zero
with a square root `ι` of `-1`, the value at `(ι, -ι)` of the Tutte polynomial of the multigraph
of an edge list is `Graph.tutteFourthRootValue` of the typed form of the list and of the number
of components of the graph. With `-ι` in the place of `ι` this is the value at `(-ι, ι)`. -/
theorem aeval_tuttePolynomial_toGraph_of_sq_eq_neg_one [CharZero K] {ι : K}
    (hι : ι ^ 2 = -1) {n : ℕ} (es : List (Fin n × Fin n)) :
    aeval ![ι, -ι] (Code.toGraph es).tuttePolynomialB =
      tutteFourthRootValue ι (List.replicate n (), es.map fun p => ((p.1 : ℕ), (p.2 : ℕ)))
        (Code.toGraph es).numComponentsB := by
  have hq : (ι - 1) * (-ι - 1) = ((Fintype.card Bool : ℕ) : K) := by
    rw [Fintype.card_bool]
    push_cast
    linear_combination -hι
  have h := pow_mul_pow_mul_aeval_tuttePolynomial_toGraph es Bool ι (-ι) hq
  rw [sum_prod_eq_pow_mul_gaussFour hι] at h
  have h1 : (-(1 + ι) / 2) * (ι - 1) = 1 := by
    field_simp
    linear_combination -hι
  have h2 : ((ι - 1) / 2) * (-ι - 1) = 1 := by
    field_simp
    linear_combination -hι
  unfold tutteFourthRootValue
  simp only [List.length_replicate, List.length_map, List.map_map]
  calc aeval ![ι, -ι] (Code.toGraph es).tuttePolynomialB
      = ((-(1 + ι) / 2) * (ι - 1)) ^ (Code.toGraph es).numComponentsB *
          (((ι - 1) / 2) * (-ι - 1)) ^ n *
            aeval ![ι, -ι] (Code.toGraph es).tuttePolynomialB := by
        rw [h1, h2, one_pow, one_pow, one_mul, one_mul]
    _ = (-(1 + ι) / 2) ^ (Code.toGraph es).numComponentsB * ((ι - 1) / 2) ^ n *
          ((ι - 1) ^ (Code.toGraph es).numComponentsB * (-ι - 1) ^ n *
            aeval ![ι, -ι] (Code.toGraph es).tuttePolynomialB) := by
        rw [mul_pow, mul_pow]
        ring
    _ = _ := by
        rw [h]
        ring_nf
        rfl

variable [Algebra ℚ K] {d : ℕ}

/-- The value `Graph.tutteFourthRootValue` is computed in polynomial time from a typed edge
list computed in polynomial time and a number of components computed in unary. -/
theorem fieldPolyTime_tutteFourthRootValue {α : Type} [PCode α] (β : Module.Basis (Fin d) ℚ K)
    (ι : K) {p : α → List Unit × List (ℕ × ℕ)} {k : α → ℕ} (hp : PolyTime p)
    (hk : PolyTime fun a => List.replicate (k a) ()) :
    FieldPolyTime β fun a => tutteFourthRootValue ι (p a) (k a) := by
  have hm : PolyTime fun a => List.replicate (p a).2.length () := hp.snd.length
  have hn : PolyTime fun a => List.replicate (p a).1.length () :=
    PolyTime.unary_of_length hp.fst fun _ => rfl
  have hes : PolyTime fun a => (p a).2.map fun e => (e.1, e.2, true) :=
    PolyTime.map (g := fun (_ : α) (e : ℕ × ℕ) => (e.1, e.2, true))
      (PolyTime.snd'.fst.prodMk (PolyTime.snd'.snd.prodMk (polyTime_const true))) hp.snd
  have hT : PolyTime fun a =>
      lapFour ((p a).2.map fun e => (e.1, e.2, true)) (p a).1.length :=
    polyTime_lapFour.comp (hes.prodMk hp.fst)
  exact ((((FieldPolyTime.const β (-ι)).pow hm).mul ((FieldPolyTime.const β _).pow hk)).mul
    ((FieldPolyTime.const β _).pow hn)).mul (fieldPolyTime_gaussFour β ι hT)

/-- **The Tutte polynomial at `(a, -a)` with `a ^ 2 = -1`, in polynomial time.** In a field with
a basis over `ℚ` and a square root `a` of `-1`, the value at `(a, -a)` of the Tutte polynomial
of the multigraph of an edge list is a function, computed in polynomial time, of the typed form
`Graph.rawEdgeList` of the list: the number of vertices in unary and the pairs of the numbers
of the ends. This serves the two points `(i, -i)` and `(-i, i)`. -/
theorem exists_fieldPolyTime_tutte_of_sq_eq_neg_one (β : Module.Basis (Fin d) ℚ K) {a : K}
    (ha : a ^ 2 = -1) :
    ∃ F : List Unit × List (ℕ × ℕ) → K, FieldPolyTime β F ∧
      ∀ {n : ℕ} (es : List (Fin n × Fin n)),
        F (rawEdgeList es) = aeval ![a, -a] (Code.toGraph es).tuttePolynomialB := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  refine ⟨fun p => tutteFourthRootValue a p (componentCount p.1.length p.2),
    fieldPolyTime_tutteFourthRootValue β a polyTime_id polyTime_replicate_componentCount,
    fun {n} es => ?_⟩
  rw [aeval_tuttePolynomial_toGraph_of_sq_eq_neg_one ha es,
    numComponentsB_toGraph_eq_componentCount]
  simp only [rawEdgeList, List.length_replicate]

end Graph
