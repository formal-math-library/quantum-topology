/-
The Tutte polynomial of an edge list at `(-1, -1)` as a Gauss sum modulo four.
-/
import Canon.Lemmas.Graph.EdgeListPotts
import Canon.Lemmas.JonesCounting.GaussFour
import Canon.Lemmas.JonesCounting.LaplacianTables
import Canon.Lemmas.LinkPoly.TaitLaplacian

/-!
# The Tutte polynomial at `(-1, -1)` as a Gauss sum modulo `4`

The point `(-1, -1)` lies on the hyperbola `(a - 1) * (b - 1) = 4`, so the value of the Tutte
polynomial there is a Potts sum with the four colours `Bool × Bool`
(`Graph.pow_mul_pow_mul_aeval_tuttePolynomial_toGraph`), in which an edge has the weight `-1`
when its ends have the same colour and `1` otherwise. Write a colouring as two vectors of bits
`s`, `t`. For an edge `u w` put `d = s u - s w` and `d' = t u - t w`; the weight of the edge is
`-(-1) ^ (d ^ 2 + d' ^ 2 + d * d')`, and

`2 d ^ 2 + 2 d' ^ 2 + 2 d d' = 2 (s u - s w) ^ 2 + 2 (t u - t w) ^ 2 + (s u - t w) ^ 2 +`
`(s w - t u) ^ 2 - (s u - t u) ^ 2 - (s w - t w) ^ 2`

is the quadratic form of the signed Laplacian of eight signed edges on the two copies of the
vertices. So the Potts sum is, up to the sign `(-1) ^ |E|`, the Gauss sum modulo `4` of the
signed Laplacian of a list of `8 |E|` signed edges on `2 n` vertices, which
`JonesCounting.gaussFour` evaluates.

* `Graph.doubledEdges`: the list of the signed edges.
* `Graph.sum_prod_one_add_ite_eq_sum_pow`: the Potts sum with four colours as a Gauss sum.
* `Graph.negOneGauss`, `Graph.pow_mul_aeval_tuttePolynomial_neg_one_neg_one`: the value of the
  Tutte polynomial at `(-1, -1)`, multiplied by `(-2) ^ (k + n)`, from the elimination.
-/

namespace Graph

open JonesCounting Matrix Finset MvPolynomial

/-- The eight signed edges on the numbers below `2 n` that stand for the edge `e` of a
multigraph on the numbers below `n`: two positive edges between the first copies of its ends,
two between the second copies, one from the first copy of each end to the second copy of the
other, and one negative edge from the first to the second copy of each end. -/
def doubledEdge (n : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ × Bool) :=
  [(e.1, e.2, true), (e.1, e.2, true), (n + e.1, n + e.2, true), (n + e.1, n + e.2, true),
    (e.1, n + e.2, true), (e.2, n + e.1, true), (e.1, n + e.1, false), (e.2, n + e.2, false)]

/-- The list of signed edges on the numbers below `2 n` whose signed Laplacian carries the Potts
model with four colours of a list of edges on the numbers below `n`. -/
def doubledEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ × Bool) :=
  es.flatMap (doubledEdge n)

/-- A colouring with the four colours `Bool × Bool` as a vector of `2 n` bits: the first
components, then the second components. -/
def pairBits (n : ℕ) : (Fin n → Bool × Bool) ≃ (Fin (n + n) → Bool) where
  toFun σ := Fin.append (fun i => (σ i).1) (fun i => (σ i).2)
  invFun y := fun i => (y (Fin.castAdd n i), y (Fin.natAdd n i))
  left_inv σ := by
    funext i
    simp only [Fin.append_left, Fin.append_right]
  right_inv y := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]

/-- The sum of a function over a list made of the lists of the members of another list. -/
theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (f : α → List β)
    (g : β → M) : ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

variable {n : ℕ} (es : List (Fin n × Fin n))

/-- **The quadratic form of the doubled edges.** For a vector `y` on the two copies of the
vertices, the quadratic form of the signed Laplacian of the doubled edges is the sum over the
edges `u w` of `2 (y u - y w) ^ 2 + 2 (y u' - y w') ^ 2 + (y u - y w') ^ 2 + (y w - y u') ^ 2 -
(y u - y u') ^ 2 - (y w - y w') ^ 2`, where `u'` is the second copy of `u`. -/
theorem dotProduct_lapEntry_doubledEdges_mulVec {S : Type*} [CommRing S]
    (y : Fin (n + n) → S) :
    y ⬝ᵥ ((Matrix.of fun i j : Fin (n + n) =>
        lapEntry (doubledEdges n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))) i j).map
          (Int.cast : ℤ → S)) *ᵥ y =
      ∑ i : Fin es.length,
        (2 * (y (Fin.castAdd n es[i].1) - y (Fin.castAdd n es[i].2)) ^ 2 +
          2 * (y (Fin.natAdd n es[i].1) - y (Fin.natAdd n es[i].2)) ^ 2 +
          (y (Fin.castAdd n es[i].1) - y (Fin.natAdd n es[i].2)) ^ 2 +
          (y (Fin.castAdd n es[i].2) - y (Fin.natAdd n es[i].1)) ^ 2 -
          (y (Fin.castAdd n es[i].1) - y (Fin.natAdd n es[i].1)) ^ 2 -
          (y (Fin.castAdd n es[i].2) - y (Fin.natAdd n es[i].2)) ^ 2) := by
  -- the doubled edges with their ends in `Fin (n + n)`
  let F : Fin n × Fin n → List (Fin (n + n) × Fin (n + n) × Bool) := fun e =>
    [(Fin.castAdd n e.1, Fin.castAdd n e.2, true), (Fin.castAdd n e.1, Fin.castAdd n e.2, true),
      (Fin.natAdd n e.1, Fin.natAdd n e.2, true), (Fin.natAdd n e.1, Fin.natAdd n e.2, true),
      (Fin.castAdd n e.1, Fin.natAdd n e.2, true), (Fin.castAdd n e.2, Fin.natAdd n e.1, true),
      (Fin.castAdd n e.1, Fin.natAdd n e.1, false), (Fin.castAdd n e.2, Fin.natAdd n e.2, false)]
  have hF : doubledEdges n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) =
      (es.flatMap F).map fun e => ((e.1 : ℕ), (e.2.1 : ℕ), e.2.2) := by
    unfold doubledEdges
    rw [List.flatMap_map, List.map_flatMap]
    rfl
  rw [hF, ← List.ofFn_getElem_eq_map,
    dotProduct_map_lapEntry_mulVec (fun c => ((es.flatMap F)[(c : ℕ)]).1)
      (fun c => ((es.flatMap F)[(c : ℕ)]).2.1) (fun c => ((es.flatMap F)[(c : ℕ)]).2.2) y,
    Fin.sum_univ_fun_getElem (es.flatMap F)
      (fun e => (if e.2.2 = true then (1 : S) else -1) * (y e.1 - y e.2.1) ^ 2),
    sum_map_flatMap, ← Fin.sum_univ_fun_getElem es]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [F, Fin.getElem_fin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    if_true, Bool.false_eq_true, if_false]
  ring

variable {R : Type*} [CommRing R] {ι : R}

/-- The weight of an edge in the Potts model with four colours at `(-1, -1)`, as a sign times
the value of the character `a ↦ ι ^ a` at the summand of the edge in the quadratic form of the
doubled edges. -/
theorem one_add_ite_eq_neg_pow_val (hι : ι ^ 2 = -1) (a b : Bool × Bool) :
    (1 + if a = b then (-1 : R) - 1 else 0) =
      -1 * ι ^ (2 * ((if a.1 = true then (1 : ZMod 4) else 0) - (if b.1 = true then 1 else 0)) ^ 2 +
        2 * ((if a.2 = true then (1 : ZMod 4) else 0) - (if b.2 = true then 1 else 0)) ^ 2 +
        ((if a.1 = true then (1 : ZMod 4) else 0) - (if b.2 = true then 1 else 0)) ^ 2 +
        ((if b.1 = true then (1 : ZMod 4) else 0) - (if a.2 = true then 1 else 0)) ^ 2 -
        ((if a.1 = true then (1 : ZMod 4) else 0) - (if a.2 = true then 1 else 0)) ^ 2 -
        ((if b.1 = true then (1 : ZMod 4) else 0) - (if b.2 = true then 1 else 0)) ^ 2).val := by
  have hval : ∀ a b : Bool × Bool,
      (2 * ((if a.1 = true then (1 : ZMod 4) else 0) - (if b.1 = true then 1 else 0)) ^ 2 +
        2 * ((if a.2 = true then (1 : ZMod 4) else 0) - (if b.2 = true then 1 else 0)) ^ 2 +
        ((if a.1 = true then (1 : ZMod 4) else 0) - (if b.2 = true then 1 else 0)) ^ 2 +
        ((if b.1 = true then (1 : ZMod 4) else 0) - (if a.2 = true then 1 else 0)) ^ 2 -
        ((if a.1 = true then (1 : ZMod 4) else 0) - (if a.2 = true then 1 else 0)) ^ 2 -
        ((if b.1 = true then (1 : ZMod 4) else 0) - (if b.2 = true then 1 else 0)) ^ 2).val =
      if a = b then 0 else 2 := by decide
  rw [hval]
  by_cases hab : a = b
  · rw [if_pos hab, if_pos hab, pow_zero]
    ring
  · rw [if_neg hab, if_neg hab, hι]
    ring

/-- The signed Laplacian of the doubled edges of an edge list, with entries modulo `4`. -/
noncomputable def doubledLaplacian : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod 4) :=
  (Matrix.of fun i j : Fin (n + n) =>
    lapEntry (doubledEdges n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))) i j).map
      (Int.cast : ℤ → ZMod 4)

/-- **The Potts sum with four colours at `(-1, -1)` as a Gauss sum.** In a commutative ring with
a square root `ι` of `-1`, the sum over the colourings of the vertices with the colours
`Bool × Bool` of the product over the edges of `-1` for an edge whose ends have the same colour
and `1` for the other edges is `(-1) ^ |E|` times the sum over the vectors `y` of `2 n` bits of
`ι ^ (yᵀ L y)`, for the signed Laplacian `L` of the doubled edges modulo `4`. -/
theorem sum_prod_one_add_ite_eq_sum_pow (hι : ι ^ 2 = -1) :
    ∑ σ : Fin n → Bool × Bool, ∏ i : Fin es.length,
        (1 + if σ es[i].1 = σ es[i].2 then (-1 : R) - 1 else 0) =
      (-1) ^ es.length * ∑ y : Fin (n + n) → Bool,
        ι ^ ((fun i => if y i then (1 : ZMod 4) else 0) ⬝ᵥ doubledLaplacian es *ᵥ
          (fun i => if y i then (1 : ZMod 4) else 0)).val := by
  have h4 : ι ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hι, neg_one_sq]
  rw [mul_sum]
  refine Fintype.sum_equiv (pairBits n) _ _ fun σ => ?_
  rw [doubledLaplacian, dotProduct_lapEntry_doubledEdges_mulVec, pow_val_sum h4]
  have hm : (-1 : R) ^ es.length = ∏ _i : Fin es.length, (-1 : R) := by
    rw [prod_const, card_univ, Fintype.card_fin]
  rw [hm, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [one_add_ite_eq_neg_pow_val hι]
  simp only [pairBits, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right]

/-- The Gauss sum modulo `4` of the signed Laplacian of the doubled edges of a list of edges on
the numbers below `n`, as `JonesCounting.gaussFour` writes it: whether it is non-zero, and the
exponents `u` and `e` of `i ^ u * (1 + i) ^ e`, the second in unary. -/
def negOneGauss (n : ℕ) (es : List (ℕ × ℕ)) : Bool × Fin 4 × List Unit :=
  gaussFour (lapFour (doubledEdges n es) (n + n))

/-- The Gauss sum modulo `4` of the signed Laplacian of the doubled edges is the one that the
elimination finds. -/
theorem sum_pow_doubledLaplacian_eq_negOneGauss (hι : ι ^ 2 = -1) :
    ∑ y : Fin (n + n) → Bool,
        ι ^ ((fun i => if y i then (1 : ZMod 4) else 0) ⬝ᵥ doubledLaplacian es *ᵥ
          (fun i => if y i then (1 : ZMod 4) else 0)).val =
      if (negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))).1 = true then
        ι ^ ((negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))).2.1 : ℕ) *
          (1 + ι) ^ (negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))).2.2.length
      else 0 := by
  unfold negOneGauss
  obtain ⟨T, hT, hval⟩ := lapFour_eq (doubledEdges n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))))
    (n + n)
  have hinj : ∀ a b : Fin 4, ((a : ℕ) : ZMod 4) = ((b : ℕ) : ZMod 4) → a = b := by decide
  have hsymm : ∀ i j, T i j = T j i := fun i j =>
    hinj _ _ (by rw [hval, hval, lapEntry_comm])
  have hM : doubledLaplacian es = Matrix.of fun i j => ((T i j : ℕ) : ZMod 4) := by
    ext i j
    rw [doubledLaplacian, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, hval]
  rw [hT, hM]
  exact sum_pow_dotProduct_eq_gaussFour hι T hsymm

/-- **The Tutte polynomial at `(-1, -1)`.** In a commutative ring with a square root `ι` of
`-1`, the value at `(-1, -1)` of the Tutte polynomial of the multigraph of a list of edges on `n`
vertices, multiplied by `(-2) ^ (k + n)` for its number `k` of components, is `(-1) ^ |E|` times
the Gauss sum modulo `4` of the doubled edges: zero, or `ι ^ u * (1 + ι) ^ e` for the exponents
that `Graph.negOneGauss` finds. -/
theorem pow_mul_aeval_tuttePolynomial_neg_one_neg_one (hι : ι ^ 2 = -1) :
    (-2 : R) ^ ((Code.toGraph es).numComponentsB + n) *
        aeval ![(-1 : R), -1] (Code.toGraph es).tuttePolynomialB =
      (-1) ^ es.length *
        if (negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))).1 = true then
          ι ^ ((negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))).2.1 : ℕ) *
            (1 + ι) ^ (negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))).2.2.length
        else 0 := by
  have hq : ((-1 : R) - 1) * ((-1 : R) - 1) = (Fintype.card (Bool × Bool) : R) := by
    rw [Fintype.card_prod, Fintype.card_bool]
    norm_num
  have h := pow_mul_pow_mul_aeval_tuttePolynomial_toGraph es (Bool × Bool) (-1 : R) (-1) hq
  rw [← sum_pow_doubledLaplacian_eq_negOneGauss es hι, ← sum_prod_one_add_ite_eq_sum_pow es hι,
    ← h, pow_add]
  norm_num

/-- **The Tutte polynomial at `(-1, -1)`, in the Gaussian integers.** The value at `(-1, -1)` of
the Tutte polynomial of the multigraph of a list of `m` edges on `n` vertices with `k`
components, multiplied by `(-1) ^ (m + k + n) * 2 ^ (k + n)`, is the Gaussian integer that the
code `Graph.negOneGauss` of the Gauss sum of the doubled edges writes. -/
theorem intCast_mul_two_pow_eq_codeVal_negOneGauss :
    (((-1) ^ (es.length + ((Code.toGraph es).numComponentsB + n)) *
        aeval ![(-1 : ℤ), -1] (Code.toGraph es).tuttePolynomialB *
          2 ^ ((Code.toGraph es).numComponentsB + n) : ℤ) : GaussianInt) =
      codeVal (negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))) := by
  have hι : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by decide
  have h := pow_mul_aeval_tuttePolynomial_neg_one_neg_one es hι
  have hc : (if (negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))).1 = true then
      (⟨0, 1⟩ : GaussianInt) ^ ((negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))).2.1 : ℕ) *
        (1 + ⟨0, 1⟩) ^ (negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))).2.2.length
      else 0) = codeVal (negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))) := rfl
  have hcast : aeval ![(-1 : GaussianInt), -1] (Code.toGraph es).tuttePolynomialB =
      ((aeval ![(-1 : ℤ), -1] (Code.toGraph es).tuttePolynomialB : ℤ) : GaussianInt) := by
    have hv : ⇑(algebraMap ℤ GaussianInt) ∘ ![(-1 : ℤ), -1] = ![(-1 : GaussianInt), -1] := by
      funext i
      fin_cases i <;> simp
    rw [← hv, aeval_algebraMap_apply, eq_intCast]
  rw [hc, hcast] at h
  have h1 : ((-1 : GaussianInt)) ^ es.length * ((-1) ^ es.length *
      codeVal (negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))))) =
      codeVal (negOneGauss n (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ)))) := by
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [← h1, ← h]
  push_cast
  rw [pow_add (-1 : GaussianInt) es.length, ← neg_one_mul (2 : GaussianInt), mul_pow]
  ring

end Graph
