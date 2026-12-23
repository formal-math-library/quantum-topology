import Canon.Lemmas.Complexity.NumberField.Computable
import Canon.Lemmas.Graph.EdgeListOrbits
import Canon.Lemmas.Graph.EdgeListPotts
import Canon.Lemmas.JonesCounting.GaussThreePolyTime
import Canon.Lemmas.JonesCounting.LaplacianTables
import Canon.Lemmas.LinkPoly.JonesGaussThree

/-!
# The Tutte polynomial at the two special points of the hyperbola `(x - 1) (y - 1) = 3`

Let `b` be a primitive cube root of unity of a field of characteristic zero
(`b ^ 2 + b + 1 = 0`). At the point `(b ^ 2, b)` the Tutte polynomial of a multigraph given by
an edge list is, up to the factor `(b ^ 2 - 1) ^ k * (b - 1) ^ n`, a Potts sum with three
colours (`Graph.pow_mul_pow_mul_aeval_tuttePolynomial_toGraph`). Two colours modulo `3` are
equal exactly when the square of their difference vanishes, so the Potts sum is `b ^ |E|` times
the Gauss sum of the Laplacian modulo `3` at the cube root of unity `b ^ 2`, a sign times a
power of `1 + 2 b ^ 2` that `JonesCounting.gaussThree` finds from the table of the Laplacian.

* `Graph.edgeListLapThree`: the table of the Laplacian modulo `3` of a list of pairs of numbers.
* `Graph.sum_prod_potts_eq_gaussThree`: the Potts sum with three colours from the table.
* `Graph.tutteCubeRootValue`, `Graph.aeval_tuttePolynomial_toGraph_of_cube_root`: the value
  of the Tutte polynomial at `(b ^ 2, b)`.
* `Graph.fieldPolyTime_tutteCubeRootValue`: the value is computed in polynomial time from the
  pairs and the numbers of vertices and of components in unary.
* `Graph.exists_fieldPolyTime_tutte_of_cube_root`: for a primitive cube root of unity `a` the
  value at `(a, a ^ 2)` is computed in polynomial time from the typed form of the edge list.
-/

open Finset Matrix JonesCounting Complexity

namespace Graph

/-- The table modulo `3` of the Laplacian of the multigraph on the vertices `0, …, n - 1` given
by the list of the pairs of the numbers of the ends of its edges. -/
def edgeListLapThree (es : List (ℕ × ℕ)) (n : ℕ) : List (List (Fin 3)) :=
  lapThree (es.map fun e => (e.1, e.2, true)) n

/-- **The Potts sum with three colours of an edge list.** For `b` with `b ^ 2 + b + 1 = 0` in a
commutative ring and a list `es` of pairs of elements of `Fin n`, the sum over the colourings
`σ` of the vertices by the integers modulo `3` of the product over the edges of `b` when the
two ends have the same colour and of `1` otherwise is `b ^ |E|` times the sign times the power
of `1 + 2 b ^ 2` that `JonesCounting.gaussThree` gives on the table of the Laplacian. -/
theorem sum_prod_potts_eq_gaussThree {R : Type*} [CommRing R] {b : R} (hb : b ^ 2 + b + 1 = 0)
    {n : ℕ} (es : List (Fin n × Fin n)) :
    ∑ σ : Fin n → ZMod 3, ∏ i : Fin es.length,
        (1 + if σ es[i].1 = σ es[i].2 then b - 1 else 0) =
      b ^ es.length *
        ((if (gaussThree (edgeListLapThree (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) n)).1
            then -1 else 1) *
          (1 + 2 * b ^ 2) ^
            (gaussThree
              (edgeListLapThree (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) n)).2.length) := by
  have h3 : b ^ 3 = 1 := by linear_combination (b - 1) * hb
  have hζ : b * b ^ 2 = 1 := by linear_combination h3
  have hζ3 : (b ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
  have hω : (b ^ 2) ^ 2 + b ^ 2 + 1 = 0 := by linear_combination (b ^ 2 - b + 1) * hb
  set es' : List (ℕ × ℕ × Bool) :=
    List.ofFn fun c : Fin es.length => ((es[c].1 : ℕ), (es[c].2 : ℕ), true) with hes'
  have hmap :
      (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))).map (fun e => (e.1, e.2, true)) = es' := by
    rw [hes', List.map_map]
    exact (List.ofFn_getElem_eq_map es _).symm
  obtain ⟨T, hT, hval⟩ := lapThree_eq es' n
  set M : Matrix (Fin n) (Fin n) (ZMod 3) :=
    (Matrix.of fun i j : Fin n => lapEntry es' i j).map (Int.cast : ℤ → ZMod 3) with hM
  have hMsymm : M.IsSymm := IsSymm.ext fun i j => by
    rw [hM, map_apply, map_apply, of_apply, of_apply, lapEntry_comm]
  have hG := quadGaussSum_eq_gaussThree hω hMsymm (T := T) fun i j => hval i j
  rw [edgeListLapThree, hmap, hT, ← hG, quadGaussSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp := prod_ite_eq_pow_val_three hζ hζ3 (fun c : Fin es.length => es[c].1)
    (fun c => es[c].2) (fun _ => true) σ
  have hc1 : (univ.filter fun _ : Fin es.length => true = true).card = es.length := by simp
  have hc2 : (univ.filter fun _ : Fin es.length => true = false).card = 0 := by simp
  rw [hc1, hc2, pow_zero, mul_one] at hp
  rw [cubeChar, ← hp]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases h : σ es[c].1 = σ es[c].2
  · rw [if_pos h, if_pos h, if_pos rfl]
    ring
  · rw [if_neg h, if_neg h, add_zero]

/-- The sign bit and the exponent of the Gauss sum modulo `3` of the Laplacian of a list of
pairs are computed in polynomial time from the list and the number of vertices in unary. -/
theorem polyTime_gaussThree_edgeListLapThree :
    PolyTime fun p : List (ℕ × ℕ) × List Unit =>
      gaussThree (edgeListLapThree p.1 p.2.length) := by
  have hmap : PolyTime fun p : List (ℕ × ℕ) × List Unit =>
      (p.1.map fun e => (e.1, e.2, true), p.2) :=
    PolyTime.prodMk (PolyTime.map (g := fun (_ : List (ℕ × ℕ) × List Unit) (e : ℕ × ℕ) =>
      (e.1, e.2, true)) (by fun_prop) PolyTime.fst') PolyTime.snd'
  exact polyTime_gaussThree.comp (polyTime_lapThree.comp hmap)

section Field

variable {K : Type*} [Field K]

/-- The value at `(b ^ 2, b)`, for a primitive cube root of unity `b`, of the Tutte polynomial
of the multigraph of an edge list, from the list of the pairs of the numbers of the ends of the
edges, the number `n` of vertices and the number `k` of connected components:
`(b ^ 2 - 1)⁻¹ ^ k * (b - 1)⁻¹ ^ n * b ^ |E|` times the sign times the power of `1 + 2 b ^ 2` of
the Gauss sum modulo `3` of the Laplacian. -/
def tutteCubeRootValue (b : K) (pairs : List (ℕ × ℕ)) (n k : ℕ) : K :=
  (b ^ 2 - 1)⁻¹ ^ k * (b - 1)⁻¹ ^ n * (b ^ pairs.length *
    ((bif (gaussThree (edgeListLapThree pairs n)).1 then -1 else 1) *
      (1 + 2 * b ^ 2) ^ (gaussThree (edgeListLapThree pairs n)).2.length))

/-- **The Tutte polynomial at the special points of the hyperbola `(x - 1) (y - 1) = 3`.** For a
primitive cube root of unity `b` of a field of characteristic zero, the value at `(b ^ 2, b)` of
the Tutte polynomial of the multigraph of a list of pairs of elements of `Fin n` is
`Graph.tutteCubeRootValue` at the pairs of numbers, `n` and the number of components. -/
theorem aeval_tuttePolynomial_toGraph_of_cube_root [CharZero K] {b : K}
    (hb : b ^ 2 + b + 1 = 0) {n : ℕ} (es : List (Fin n × Fin n)) :
    MvPolynomial.aeval ![b ^ 2, b] (Code.toGraph es).tuttePolynomialB =
      tutteCubeRootValue b (es.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) n
        (Code.toGraph es).numComponentsB := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  have h1 : b - 1 ≠ 0 := fun h => h3 (by linear_combination hb - (b + 2) * h)
  have h2 : b ^ 2 - 1 ≠ 0 := fun h =>
    h3 (by linear_combination (b ^ 2 - b + 1) * hb - (b ^ 2 + 2) * h)
  have hq : (b ^ 2 - 1) * (b - 1) = (Fintype.card (ZMod 3) : K) := by
    rw [ZMod.card]
    push_cast
    linear_combination (b - 2) * hb
  have hbridge := pow_mul_pow_mul_aeval_tuttePolynomial_toGraph es (ZMod 3) (b ^ 2) b hq
  rw [sum_prod_potts_eq_gaussThree hb es] at hbridge
  rw [tutteCubeRootValue, List.length_map, Bool.cond_eq_ite, ← hbridge, inv_pow, inv_pow]
  field_simp

end Field

section PolyTime

variable {K : Type*} [Field K] [Algebra ℚ K] {d : ℕ} {α : Type} [PCode α]

/-- The value at `(b ^ 2, b)` of the Tutte polynomial of an edge list is computed in polynomial
time from the list of the pairs and the numbers of vertices and of components in unary. -/
theorem fieldPolyTime_tutteCubeRootValue (β : Module.Basis (Fin d) ℚ K) (b : K)
    {pairs : α → List (ℕ × ℕ)} {n k : α → ℕ} (hp : PolyTime pairs)
    (hn : PolyTime fun a => List.replicate (n a) ())
    (hk : PolyTime fun a => List.replicate (k a) ()) :
    FieldPolyTime β fun a => tutteCubeRootValue b (pairs a) (n a) (k a) := by
  have hG : PolyTime fun a => gaussThree (edgeListLapThree (pairs a) (n a)) :=
    (polyTime_gaussThree_edgeListLapThree.comp (hp.prodMk hn)).congr fun a => by
      rw [List.length_replicate]
  exact (((FieldPolyTime.const β _).pow hk).mul ((FieldPolyTime.const β _).pow hn)).mul
    (((FieldPolyTime.const β b).pow hp.length).mul
      ((FieldPolyTime.cond hG.fst (FieldPolyTime.const β (-1)) (FieldPolyTime.const β 1)).mul
        ((FieldPolyTime.const β _).pow hG.snd.length)))

/-- **The two special points of the hyperbola `(x - 1) (y - 1) = 3`, in polynomial time.** Let
`a` be a primitive cube root of unity of a field `K` with a finite basis over `ℚ`, and let `κ`
be a function, computed in unary in polynomial time, that gives the number of connected
components of the multigraph of an edge list from the number of its vertices in unary and the
pairs of the numbers of the ends of its edges. Then the value at `(a, a ^ 2)` of the Tutte
polynomial of the multigraph is a function of these data computed in polynomial time. -/
theorem exists_fieldPolyTime_tutte_of_cube_root_of_count (β : Module.Basis (Fin d) ℚ K) {a : K}
    (ha : a ^ 2 + a + 1 = 0) {κ : List Unit × List (ℕ × ℕ) → ℕ}
    (hκ : PolyTime fun x => List.replicate (κ x) ())
    (hκ' : ∀ {n : ℕ} (es : List (Fin n × Fin n)),
      κ (List.replicate n (), es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
        (Code.toGraph es).numComponentsB) :
    ∃ F : List Unit × List (ℕ × ℕ) → K, FieldPolyTime β F ∧
      ∀ {n : ℕ} (es : List (Fin n × Fin n)),
        F (List.replicate n (), es.map fun p => ((p.1 : ℕ), (p.2 : ℕ))) =
          MvPolynomial.aeval ![a, a ^ 2] (Code.toGraph es).tuttePolynomialB := by
  have : CharZero K := algebraRat.charZero K
  have hb : (a ^ 2) ^ 2 + a ^ 2 + 1 = 0 := by linear_combination (a ^ 2 - a + 1) * ha
  have h4 : (a ^ 2) ^ 2 = a := by linear_combination (a ^ 2 - a) * ha
  refine ⟨fun x => tutteCubeRootValue (a ^ 2) x.2 x.1.length (κ x),
    fieldPolyTime_tutteCubeRootValue β (a ^ 2) PolyTime.snd' PolyTime.fst'.length hκ,
    fun {n} es => ?_⟩
  have h := aeval_tuttePolynomial_toGraph_of_cube_root hb es
  rw [h4] at h
  change tutteCubeRootValue (a ^ 2) _ (List.replicate n ()).length _ = _
  rw [h, List.length_replicate, hκ' es]

/-- **The Tutte polynomial at the two special points of the hyperbola `(x - 1) (y - 1) = 3`, in
polynomial time.** For a primitive cube root of unity `a` of a field `K` with a finite basis
over `ℚ`, the value at `(a, a ^ 2)` of the Tutte polynomial of the multigraph of an edge list is
a function of the typed form of the list, the number of the vertices in unary and the pairs of
the numbers of the ends, that is computed in polynomial time. -/
theorem exists_fieldPolyTime_tutte_of_cube_root (β : Module.Basis (Fin d) ℚ K) {a : K}
    (ha : a ^ 2 + a + 1 = 0) :
    ∃ F : List Unit × List (ℕ × ℕ) → K, FieldPolyTime β F ∧
      ∀ {n : ℕ} (es : List (Fin n × Fin n)),
        F (rawEdgeList es) = MvPolynomial.aeval ![a, a ^ 2] (Code.toGraph es).tuttePolynomialB := by
  obtain ⟨k, hk, hk'⟩ := exists_polyTime_numComponents
  exact exists_fieldPolyTime_tutte_of_cube_root_of_count β ha hk hk'

end PolyTime

end Graph
