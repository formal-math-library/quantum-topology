import Canon.Complexity.Counting
import Canon.Complexity.Encoding
import Canon.Graph.EdgeList
import Canon.Graph.EdgeListCode
import Canon.Graph.Tutte
import Canon.Lemmas.Complexity.BitsFP
import Canon.Lemmas.Complexity.NumberField.Write
import Canon.Lemmas.Graph.EdgeListCompress
import Canon.Lemmas.Graph.EdgeListOrbits
import Canon.Lemmas.Graph.EdgeListRead
import Canon.Lemmas.Graph.TutteFP.Bipartite
import Canon.Lemmas.Graph.TutteFP.EvenDegrees
import Canon.Lemmas.Graph.TutteFP.GaussFour
import Canon.Lemmas.Graph.TutteFP.GaussThree
import Canon.Lemmas.Graph.TutteFP.Hyperbola
import Canon.Lemmas.Graph.TutteFP.NegOneNegOne
import Canon.Lemmas.Graph.TutteFP.Trees
import Canon.Lemmas.JonesCounting.RootsFP
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The polynomial-time side of the dichotomy for the Tutte polynomial

Fix a number field `K` inside `ℂ`, a basis `β` of `K` over `ℚ` and a point `(a, b)` of `K`. On
the hyperbola `(a - 1) * (b - 1) = 1` and at the eight special points `(1, 1)`, `(-1, -1)`,
`(0, -1)`, `(-1, 0)`, `(i, -i)`, `(-i, i)`, `(j, j²)`, `(j², j)`, with `j = exp (2 π i / 3)`,
the value at `(a, b)` of the Tutte polynomial of a multigraph, written in the basis `β`, is
computed by a machine from the edge-list code of the multigraph in polynomial time
(`Graph.inFP_tutte`): the second clause of the theorem of Jaeger, Vertigan and Welsh.

The machine reads the code (`Graph.exists_polyTime_readEdgeList`), renames the ends of the
edges by their first occurrence, so that the number of vertices, which the code writes in
binary, becomes at most twice the number of edges plus one (`Graph.exists_compressPairs_eq`),
computes the value as an element of `K` from the number of vertices in unary and the pairs of
the numbers of the ends, and writes its coordinates (`Complexity.FieldPolyTime.coordinateCode`);
this is `Graph.inFP_tutte_of_fieldPolyTime`. The values are:

* on the hyperbola, `(a - 1) ^ r(E) * b ^ |E|`
  (`Graph.exists_fieldPolyTime_tutte_of_hyperbola_of_count`);
* at `(1, 1)`, the number of maximal spanning forests, a determinant
  (`Graph.exists_fieldPolyTime_tutte_one_one`);
* at `(-1, 0)` and `(0, -1)`, a sign or zero, by a test for a colouring with two colours and a
  test for the parity of the degrees (`Graph.exists_fieldPolyTime_tutte_neg_one_zero`,
  `Graph.exists_fieldPolyTime_tutte_zero_neg_one`);
* at `(-1, -1)`, `(i, -i)` and `(-i, i)`, Gauss sums modulo `4`
  (`Graph.exists_fieldPolyTime_tutte_neg_one_neg_one_of_count`,
  `Graph.exists_fieldPolyTime_tutte_of_sq_eq_neg_one`);
* at `(j, j²)` and `(j², j)`, a Gauss sum modulo `3`
  (`Graph.exists_fieldPolyTime_tutte_of_cube_root`).
-/

namespace Graph

open Complexity Computability MvPolynomial

attribute [local instance] Complexity.instPCodeMachineLetter

variable {d : ℕ}

/-- **From the typed layer to the machine.** If the value at `(a, b)` of the Tutte polynomial
of the multigraph of every edge list is computed in polynomial time, as an element of a field
`K` with a finite basis over `ℚ`, from the number of vertices in unary and the pairs of the
numbers of the ends, then the word that writes it in the basis is computed by a machine from the
edge-list code in time polynomial in the length of the code.

The code writes the number of vertices in binary, so the machine first renames the ends of the
edges by their first occurrence: this leaves a multigraph on `2 m + 1` vertices, `m` the number
of edges, with the same Tutte polynomial. -/
theorem inFP_tutte_of_fieldPolyTime {K : Type} [Field K] [Algebra ℚ K]
    (β : Module.Basis (Fin d) ℚ K) (a b : K)
    (h : ∃ F : List Unit × List (ℕ × ℕ) → K, FieldPolyTime β F ∧
      ∀ {n : ℕ} (es : List (Fin n × Fin n)),
        F (rawEdgeList es) = aeval ![a, b] (Code.toGraph es).tuttePolynomialB) :
    InFP edgeListCode (coordinateCode β)
      fun G : Σ n : ℕ, List (Sym2 (Fin n)) =>
        aeval ![a, b] (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  obtain ⟨F, hF, hFspec⟩ := h
  obtain ⟨R, hR, hRspec⟩ := exists_polyTime_readEdgeList
  have hC : PolyTime fun w : List Bool =>
      ((compressPairs (R w).2).flatMap fun _ => [(), ()]) ++ [()] := by
    have h1 : PolyTime fun w : List Bool => compressPairs (R w).2 :=
      polyTime_compressPairs.comp hR.snd
    exact (PolyTime.flatMap (g := fun (_ : List Bool) (_ : ℕ × ℕ) => [(), ()])
      (polyTime_const _) h1).append (polyTime_const _)
  have hG : PolyTime fun w : List Bool =>
      (((compressPairs (R w).2).flatMap fun _ => [(), ()]) ++ [()], compressPairs (R w).2) :=
    hC.prodMk (polyTime_compressPairs.comp hR.snd)
  refine inFP_of_polyTime_bits injective_edgeListCode (injective_coordinateCode β)
    ((hF.comp hG).coordinateCode) fun G => ?_
  obtain ⟨es', hes', hT⟩ := exists_compressPairs_eq (G.2.map fun e => (e.inf, e.sup))
  have hraw : (G.2.map fun e => ((e.inf : ℕ), (e.sup : ℕ))) =
      (G.2.map fun e => (e.inf, e.sup)).map fun p => ((p.1 : ℕ), (p.2 : ℕ)) := by
    rw [List.map_map]
    rfl
  have hlen : (((es'.map fun p => ((p.1 : ℕ), (p.2 : ℕ))).flatMap fun _ => [(), ()]) ++ [()] :
      List Unit) = List.replicate (2 * (G.2.map fun e => (e.inf, e.sup)).length + 1) () :=
    List.eq_replicate_iff.2 ⟨by
      have h1 := congrArg List.length hes'
      simp only [compressPairs, List.length_map] at h1
      simp only [List.length_append, List.length_flatMap, List.map_const', List.sum_replicate,
        List.length_map, List.length_cons, List.length_nil, smul_eq_mul]
      omega, fun _ _ => rfl⟩
  change coordinateCode β (F (((compressPairs (R (edgeListCode G)).2).flatMap fun _ => [(), ()]) ++
    [()], compressPairs (R (edgeListCode G)).2)) = _
  rw [hRspec, hraw, hes', hlen, ← hT]
  exact congrArg (coordinateCode β) (hFspec es')

/-- **The polynomial-time side of the dichotomy of Jaeger, Vertigan and Welsh.** Let `K` be a
number field inside `ℂ` with a basis `β` over `ℚ`. On the hyperbola `(a - 1) * (b - 1) = 1` and
at the eight special points `(1, 1)`, `(-1, -1)`, `(0, -1)`, `(-1, 0)`, `(i, -i)`, `(-i, i)`,
`(j, j²)`, `(j², j)`, with `j = exp (2 π i / 3)`, the word that writes the value at `(a, b)` of
the Tutte polynomial of a multigraph in the basis `β` is computed by a machine from the
edge-list code of the multigraph in time polynomial in the length of the code. -/
theorem inFP_tutte {K : Subfield ℂ} [NumberField K] {m : ℕ} (β : Module.Basis (Fin m) ℚ K)
    (a b : K)
    (h : (a - 1) * (b - 1) = 1 ∨ ((a : ℂ), (b : ℂ)) ∈ ({(1, 1), (-1, -1), (0, -1), (-1, 0),
      (Complex.I, -Complex.I), (-Complex.I, Complex.I),
      (Complex.exp (2 * Real.pi * Complex.I / 3), Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2),
      (Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2, Complex.exp (2 * Real.pi * Complex.I / 3))} :
        Set (ℂ × ℂ))) :
    InFP edgeListCode (coordinateCode β)
      fun G : Σ n : ℕ, List (Sym2 (Fin n)) =>
        aeval ![a, b] (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  refine inFP_tutte_of_fieldPolyTime β a b ?_
  have hj : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 +
      Complex.exp (2 * Real.pi * Complex.I / 3) + 1 = 0 := by
    have hp := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have h3 : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 := by
      simpa using hp.pow_eq_one
    have h1 : Complex.exp (2 * Real.pi * Complex.I / 3) ≠ 1 := by
      simpa using hp.ne_one (by norm_num)
    have h0 : (Complex.exp (2 * Real.pi * Complex.I / 3) - 1) *
        (Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 +
          Complex.exp (2 * Real.pi * Complex.I / 3) + 1) = 0 := by
      linear_combination h3
    exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 h1)
  have hcoe : ∀ x y : K, ((x : ℂ) = (y : ℂ)) → x = y := fun x y hxy => Subtype.ext hxy
  obtain ⟨κ, hκ, hκ'⟩ := exists_polyTime_numComponents
  rcases h with h | h
  · exact exists_fieldPolyTime_tutte_of_hyperbola_of_count β h hκ hκ'
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩
    · obtain rfl : a = 1 := hcoe _ _ (by simpa using h1)
      obtain rfl : b = 1 := hcoe _ _ (by simpa using h2)
      exact exists_fieldPolyTime_tutte_one_one β
    · obtain rfl : a = -1 := hcoe _ _ (by simpa using h1)
      obtain rfl : b = -1 := hcoe _ _ (by simpa using h2)
      exact exists_fieldPolyTime_tutte_neg_one_neg_one_of_count β hκ hκ'
    · obtain rfl : a = 0 := hcoe _ _ (by simpa using h1)
      obtain rfl : b = -1 := hcoe _ _ (by simpa using h2)
      exact exists_fieldPolyTime_tutte_zero_neg_one β
    · obtain rfl : a = -1 := hcoe _ _ (by simpa using h1)
      obtain rfl : b = 0 := hcoe _ _ (by simpa using h2)
      exact exists_fieldPolyTime_tutte_neg_one_zero β
    · have ha : a ^ 2 = -1 := hcoe _ _ (by
        push_cast
        rw [h1, Complex.I_sq])
      obtain rfl : b = -a := hcoe _ _ (by
        push_cast
        rw [h2, h1])
      exact exists_fieldPolyTime_tutte_of_sq_eq_neg_one β ha
    · have ha : a ^ 2 = -1 := hcoe _ _ (by
        push_cast
        rw [h1, neg_sq, Complex.I_sq])
      obtain rfl : b = -a := hcoe _ _ (by
        push_cast
        rw [h2, h1, neg_neg])
      exact exists_fieldPolyTime_tutte_of_sq_eq_neg_one β ha
    · have ha : a ^ 2 + a + 1 = 0 := hcoe _ _ (by
        push_cast
        rw [h1]
        exact hj)
      obtain rfl : b = a ^ 2 := hcoe _ _ (by
        push_cast
        rw [h2, h1])
      exact exists_fieldPolyTime_tutte_of_cube_root β ha
    · have ha : a ^ 2 + a + 1 = 0 := hcoe _ _ (by
        push_cast
        rw [h1]
        linear_combination (Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 -
          Complex.exp (2 * Real.pi * Complex.I / 3) + 1) * hj)
      obtain rfl : b = a ^ 2 := hcoe _ _ (by
        push_cast
        rw [h2, h1]
        linear_combination (-Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 +
          Complex.exp (2 * Real.pi * Complex.I / 3)) * hj)
      exact exists_fieldPolyTime_tutte_of_cube_root β ha

end Graph
