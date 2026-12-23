import Canon.Lemmas.Graph.Cable.Write
import Canon.Lemmas.JonesCounting.TaitClassed

/-!
# The factors of the two cables of a diagram code, read from the word of the diagram

The value of the Jones polynomial of an oriented diagram at `t ^ (1 / 2) = x`, where
`x ^ 2 + 3 * x + 1 = 0`, is a factor times the cluster sum of either cable of its code
(`Graph.Cable.ofCode`, `Graph.Cable.ofCode₂`). The factor is the monomial `Graph.Cable.mono`
of the counts of the crossings, of their signs and of the components without crossings, times
a power of the number of colours whose exponent is the number of components of the cable. This
file shows that both factors are computed from the numbers and bits of the word of the diagram
in polynomial time in the arithmetic of a field with a finite basis over `ℚ`.

* `Graph.Cable.rawMono`, `Graph.Cable.fieldPolyTime_rawMono`,
  `JonesCounting.IsRecordOf.rawMono_eq`: the monomial, read from the word.
* `Graph.Cable.exists_fieldPolyTime_factor`, `Graph.Cable.exists_fieldPolyTime_factor₂`: the
  factors of the first and of the second cable.
-/

namespace Graph.Cable

open Complexity Computability Diagram Diagram.PD JonesCounting

attribute [local instance] Complexity.instPCodeMachineLetter

variable {M : Type} [Field M]

/-- The monomial in the factors of the cables, read from the numbers and bits of the word of a
diagram: with `n` crossings of which `P` are positive and `N` negative and `l` components
without crossings, it is `(-1) ^ n * x ^ P * x⁻¹ ^ (2 * N) * 3 ^ l / 3` times the `n`-th power
of the inverse of `16 * Graph.Cable.weight x 2`. -/
noncomputable def rawMono (x : M) (p : List ℕ × List Bool) : M :=
  (-1) ^ crossingsOf p * x ^ positiveCount p * x⁻¹ ^ (2 * negativeCount p) *
    3 ^ loopsOf p * 3⁻¹ * (16 * weight x 2)⁻¹ ^ crossingsOf p

/-- The monomial read from a word is computed in polynomial time in the arithmetic of a field
with a finite basis over `ℚ`. -/
theorem fieldPolyTime_rawMono [Algebra ℚ M] {n : ℕ} (bM : Module.Basis (Fin n) ℚ M) (x : M) :
    FieldPolyTime bM (rawMono x) := by
  have hid : PolyTime fun p : List ℕ × List Bool => p := polyTime_id
  have hn := polyTime_replicate_crossingsOf hid
  have hP : PolyTime fun p : List ℕ × List Bool => List.replicate (positiveCount p) () :=
    polyTime_replicate_trueCount (polyTime_signTable hid)
  have hN : PolyTime fun p : List ℕ × List Bool => List.replicate (2 * negativeCount p) () :=
    PolyTime.unaryMul (a := fun _ => 2) (polyTime_const _)
      (polyTime_replicate_falseCount (polyTime_signTable hid))
  have hl : PolyTime fun p : List ℕ × List Bool => List.replicate (loopsOf p) () :=
    PolyTime.unary_of_le (b := fun p : List ℕ × List Bool => p.1.length) (polyTime_loopsOf hid)
      (by fun_prop) fun p => by
        change p.1.length - 1 - 5 * crossingsOf p ≤ p.1.length
        omega
  have c : ∀ y : M, FieldPolyTime bM fun _ : List ℕ × List Bool => y :=
    fun y => FieldPolyTime.const bM y
  exact ((((((c (-1)).pow hn).mul ((c x).pow hP)).mul ((c x⁻¹).pow hN)).mul
    ((c 3).pow hl)).mul (c 3⁻¹)).mul ((c (16 * weight x 2)⁻¹).pow hn)

end Graph.Cable

/-- The number of components of a multigraph with classes, counted on the pairs of ends of its
edges in numbers, is the number of labels left after merging along all its edges. -/
theorem Graph.Classed.componentCount_map_edges {r : ℕ} (G : Graph.Classed r) :
    Graph.componentCount G.1 (G.edges.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) =
      Graph.edgeListComponents G.edges Finset.univ := by
  rw [← Graph.numComponentsB_toGraph]
  exact (Graph.numComponentsB_toGraph_eq_componentCount G.edges).symm

namespace JonesCounting

open Diagram Graph.Cable

variable {M : Type} [Field M] {D : PD} {o : D.Orientation} {p : List ℕ × List Bool}

/-- **The monomial read from the word of a diagram** is the monomial of the diagram. -/
theorem IsRecordOf.rawMono_eq (h : IsRecordOf D o p) (x : Mˣ) :
    rawMono (x : M) p = mono x D o := by
  rw [rawMono, mono, h.crossingsOf_eq, h.positiveCount_eq, h.negativeCount_eq, h.loopsOf_eq,
    Units.val_inv_eq_inv_val]

end JonesCounting

namespace Graph.Cable

open Complexity Computability Diagram Diagram.PD JonesCounting

attribute [local instance] Complexity.instPCodeMachineLetter

variable {M : Type} [Field M] [Algebra ℚ M] {n : ℕ}

/-- **The factor of the first cable is computed in polynomial time.** In a field with a finite
basis over `ℚ`, the monomial of an oriented diagram times `4` to the number of components of
the first cable of its code is computed in polynomial time from the numbers and bits of the
word of the diagram. -/
theorem exists_fieldPolyTime_factor (bM : Module.Basis (Fin n) ℚ M) (x : Mˣ) :
    ∃ c : List ℕ × List Bool → M, FieldPolyTime bM c ∧
      ∀ (D : PD) (o : D.Orientation) (p : List ℕ × List Bool), IsRecordOf D o p →
        c p = mono x D o * 4 ^ edgeListComponents (ofCode D).edges Finset.univ := by
  have hid : PolyTime fun p : List ℕ × List Bool => p := polyTime_id
  have hpairs : PolyTime fun p : List ℕ × List Bool =>
      (rawEdges₁ p).map fun e => (e.1, e.2.1) :=
    PolyTime.map (g := fun (_ : List ℕ × List Bool) (e : ℕ × ℕ × ℕ) => (e.1, e.2.1))
      (by fun_prop) polyTime_rawEdges₁
  have hk : PolyTime fun p : List ℕ × List Bool =>
      List.replicate (componentCount (4 * crossingsOf p)
        ((rawEdges₁ p).map fun e => (e.1, e.2.1))) () :=
    (polyTime_replicate_componentCount.comp
      ((polyTime_replicate_four_mul_crossingsOf hid).prodMk hpairs)).congr fun p => by
      rw [List.length_replicate]
  refine ⟨fun p => rawMono (x : M) p * 4 ^ componentCount (4 * crossingsOf p)
      ((rawEdges₁ p).map fun e => (e.1, e.2.1)),
    (fieldPolyTime_rawMono bM (x : M)).mul ((FieldPolyTime.const bM 4).pow hk),
    fun D o p h => ?_⟩
  change rawMono (x : M) p * 4 ^ componentCount (4 * crossingsOf p)
    ((rawEdges₁ p).map fun e => (e.1, e.2.1)) = _
  rw [h.rawMono_eq, h.crossingsOf_eq, h.map_rawEdges₁]
  exact congrArg (fun k => mono x D o * 4 ^ k) (ofCode D).componentCount_map_edges

/-- **The factor of the second cable is computed in polynomial time.** In a field with a finite
basis over `ℚ`, the monomial of an oriented diagram with `n` crossings, times the `n`-th power
of the inverse of `Graph.Cable.kappa x`, times `3` to the number of components of the second
cable of its code, is computed in polynomial time from the numbers and bits of the word of the
diagram. -/
theorem exists_fieldPolyTime_factor₂ (bM : Module.Basis (Fin n) ℚ M) (x : Mˣ) :
    ∃ c : List ℕ × List Bool → M, FieldPolyTime bM c ∧
      ∀ (D : PD) (o : D.Orientation) (p : List ℕ × List Bool), IsRecordOf D o p →
        c p = mono x D o * (kappa (x : M))⁻¹ ^ D.numCrossings *
          3 ^ edgeListComponents (ofCode₂ D).edges Finset.univ := by
  have hid : PolyTime fun p : List ℕ × List Bool => p := polyTime_id
  have hpairs : PolyTime fun p : List ℕ × List Bool =>
      (rawEdges₂ p).map fun e => (e.1, e.2.1) :=
    PolyTime.map (g := fun (_ : List ℕ × List Bool) (e : ℕ × ℕ × ℕ) => (e.1, e.2.1))
      (by fun_prop) polyTime_rawEdges₂
  have hk : PolyTime fun p : List ℕ × List Bool =>
      List.replicate (componentCount (4 * crossingsOf p * 3 * 2)
        ((rawEdges₂ p).map fun e => (e.1, e.2.1))) () :=
    (polyTime_replicate_componentCount.comp
      (polyTime_replicate_corners.prodMk hpairs)).congr fun p => by
      rw [List.length_replicate]
  refine ⟨fun p => rawMono (x : M) p * (kappa (x : M))⁻¹ ^ crossingsOf p *
      3 ^ componentCount (4 * crossingsOf p * 3 * 2) ((rawEdges₂ p).map fun e => (e.1, e.2.1)),
    ((fieldPolyTime_rawMono bM (x : M)).mul ((FieldPolyTime.const bM _).pow
      (polyTime_replicate_crossingsOf hid))).mul ((FieldPolyTime.const bM 3).pow hk),
    fun D o p h => ?_⟩
  change rawMono (x : M) p * (kappa (x : M))⁻¹ ^ crossingsOf p *
    3 ^ componentCount (4 * crossingsOf p * 3 * 2) ((rawEdges₂ p).map fun e => (e.1, e.2.1)) = _
  rw [h.rawMono_eq, h.crossingsOf_eq, h.map_rawEdges₂]
  exact congrArg (fun k => mono x D o * (kappa (x : M))⁻¹ ^ D.numCrossings * 3 ^ k)
    (ofCode₂ D).componentCount_map_edges

end Graph.Cable
