import Canon.Lemmas.KLR.Examples

/-!
# The braid relation with its correction term

The correction term of the braid relation of `KLRAlgebra Q ν` is a divided difference of
`Q i j`. This file computes it for the matrix of a graph, where it is `1_i` for neighbouring
strands coloured `i j i` with `i`, `j` joined by an edge and zero otherwise (relations (2.7),
(2.8) of Khovanov and Lauda), and shows on an example that the algebra does not collapse.

## Main results

* `KLRAlgebra.braid_graph_of_adj`, `KLRAlgebra.braid_graph_of_not_adj`: the braid relations for
  the matrix of a graph.
* `KLRAlgebra.edgeRep`: for two vertices `i = 0`, `j = 1` joined by an edge, the ring
  `R(2i + j)` acts on a free module of rank six: the sum over the three sequences `iij`, `iji`,
  `jii` of a copy of the coinvariants `k[x] / (x²)` of the two strands coloured `i`, on which
  the dots of these strands act as `x` and `-x` and the dot of the strand coloured `j` as zero.
* `KLRAlgebra.idem_edge_ne_zero`, `KLRAlgebra.cross_edge_ne_zero`: in this ring no idempotent
  `1_s` and no crossing vanishes.
* `KLRAlgebra.cross_mul_dot_edge_ne_zero`: on the sequence `jii`, the crossing of the first two
  strands times a dot on the third strand is not zero.
* `KLRAlgebra.dot_edge_ne`: on the sequence `iji`, the dots on the first and on the third strand
  are different if `2 ≠ 0` in the ring of coefficients.
-/

universe u v

open Finset

namespace KLRAlgebra

section Eval

variable {k : Type v} [CommRing k] {A : Type*} [Semiring A] [Algebra k A]

theorem divDiff_eq_sum {p : MvPolynomial (Fin 2) k} {s : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ s) (e x y z : A) :
    divDiff p e x y z =
      ∑ m ∈ s, p.coeff m • ∑ j ∈ range (m 0), e * x ^ j * z ^ (m 0 - 1 - j) * y ^ m 1 := by
  unfold divDiff
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

theorem divDiff_add (p q : MvPolynomial (Fin 2) k) (e x y z : A) :
    divDiff (p + q) e x y z = divDiff p e x y z + divDiff q e x y z := by
  classical
  rw [divDiff_eq_sum (p := p + q) (s := p.support ∪ q.support ∪ (p + q).support)
      Finset.subset_union_right,
    divDiff_eq_sum (p := p) (s := p.support ∪ q.support ∪ (p + q).support)
      (Finset.subset_union_left.trans Finset.subset_union_left),
    divDiff_eq_sum (p := q) (s := p.support ∪ q.support ∪ (p + q).support)
      (Finset.subset_union_right.trans Finset.subset_union_left),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_add, add_smul]

theorem divDiff_monomial (m : Fin 2 →₀ ℕ) (c : k) (e x y z : A) :
    divDiff (MvPolynomial.monomial m c) e x y z =
      c • ∑ j ∈ range (m 0), e * x ^ j * z ^ (m 0 - 1 - j) * y ^ m 1 := by
  classical
  rw [divDiff_eq_sum (s := {m}) MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

/-- The divided difference of a constant vanishes. -/
@[simp]
theorem divDiff_one (e x y z : A) : divDiff (1 : MvPolynomial (Fin 2) k) e x y z = 0 := by
  have := divDiff_monomial (k := k) 0 1 e x y z
  simpa using this

/-- The divided difference of `u` in the first variable is `1`. -/
@[simp]
theorem divDiff_X_zero (e x y z : A) :
    divDiff (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) e x y z = e := by
  have := divDiff_monomial (k := k) (Finsupp.single 0 1) 1 e x y z
  simpa [MvPolynomial.X] using this

/-- The divided difference of `v` in the first variable vanishes. -/
@[simp]
theorem divDiff_X_one (e x y z : A) :
    divDiff (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) e x y z = 0 := by
  have := divDiff_monomial (k := k) (Finsupp.single 1 1) 1 e x y z
  simpa [MvPolynomial.X] using this

end Eval

section Graph

variable {I : Type u} {k : Type v} [CommRing k] (G : SimpleGraph I) {ν : Multiset I}

/-- Relation (2.8) of Khovanov and Lauda: for neighbouring strands coloured `i j i` with `i`, `j`
joined by an edge, the two sides of the braid relation differ by `1_s`. -/
theorem braid_graph_of_adj {a b : Fin (Multiset.card ν - 1)} {s : Seq ν} (hab : b.1 = a.1 + 1)
    (h1 : s (lo a) = s (hi b)) (h2 : G.Adj (s (lo a)) (s (hi a))) :
    cross (graphDatum (k := k) G) a ((s.swap a).swap b) * cross (graphDatum G) b (s.swap a) *
        cross (graphDatum G) a s =
      cross (graphDatum G) b ((s.swap b).swap a) * cross (graphDatum G) a (s.swap b) *
        cross (graphDatum G) b s + idem (graphDatum G) s := by
  rw [braid_of_eq _ hab h1 h2.ne]
  simp [graphDatum, h2.ne, h2, divDiff_add]

/-- For neighbouring strands coloured `i j i` with `i ≠ j` not joined by an edge, the braid
relation holds without a correction term. -/
theorem braid_graph_of_not_adj {a b : Fin (Multiset.card ν - 1)} {s : Seq ν}
    (hab : b.1 = a.1 + 1) (h1 : s (lo a) = s (hi b)) (h2 : s (lo a) ≠ s (hi a))
    (h3 : ¬ G.Adj (s (lo a)) (s (hi a))) :
    cross (graphDatum (k := k) G) a ((s.swap a).swap b) * cross (graphDatum G) b (s.swap a) *
        cross (graphDatum G) a s =
      cross (graphDatum G) b ((s.swap b).swap a) * cross (graphDatum G) a (s.swap b) *
        cross (graphDatum G) b s := by
  rw [braid_of_eq _ hab h1 h2]
  simp [graphDatum, h2, h3]

end Graph

end KLRAlgebra

namespace KLRAlgebra

section EdgeRep

/-- The element `2i + j` of `ℕ[I]` for `I = {i, j}`, with `i = 0` and `j = 1`. -/
abbrev edgeNu : Multiset (Fin 2) := {0, 0, 1}

/-- The colours of the sequence of `Seq(2i + j)` with the colour `j = 1` at the position `p`. -/
def edgeCol (p : Fin (Multiset.card edgeNu)) : Fin (Multiset.card edgeNu) → Fin 2 :=
  fun a => if a = p then 1 else 0

/-- The position of the colour `j = 1` in a sequence of `Seq(2i + j)`. -/
def edgePos (s : Seq edgeNu) : Fin (Multiset.card edgeNu) :=
  if s.1 ⟨0, by decide⟩ = 1 then ⟨0, by decide⟩
  else if s.1 ⟨1, by decide⟩ = 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩

theorem edgeCol_of_map_eq : ∀ f : Fin (Multiset.card edgeNu) → Fin 2,
    (univ : Finset (Fin (Multiset.card edgeNu))).val.map f = edgeNu →
      f = edgeCol (if f ⟨0, by decide⟩ = 1 then ⟨0, by decide⟩
        else if f ⟨1, by decide⟩ = 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) := by
  decide

theorem edgeCol_edgePos (s : Seq edgeNu) (a : Fin (Multiset.card edgeNu)) :
    s a = edgeCol (edgePos s) a :=
  congrFun (edgeCol_of_map_eq s.1 s.2) a

theorem map_edgeCol : ∀ p : Fin (Multiset.card edgeNu),
    (univ : Finset (Fin (Multiset.card edgeNu))).val.map (edgeCol p) = edgeNu := by
  decide

/-- The sequence of `Seq(2i + j)` with the colour `j = 1` at the position `p`. -/
def edgeSeq (p : Fin (Multiset.card edgeNu)) : Seq edgeNu := ⟨edgeCol p, map_edgeCol p⟩

theorem edgePos_edgeSeq : ∀ p : Fin (Multiset.card edgeNu), edgePos (edgeSeq p) = p := by
  decide

theorem edgeSeq_edgePos (s : Seq edgeNu) : edgeSeq (edgePos s) = s :=
  Subtype.ext (edgeCol_of_map_eq s.1 s.2).symm

theorem edgePos_bijective : Function.Bijective edgePos :=
  ⟨fun s t h => by rw [← edgeSeq_edgePos s, ← edgeSeq_edgePos t, h],
    fun p => ⟨edgeSeq p, edgePos_edgeSeq p⟩⟩

theorem edgePos_swap_edgeSeq :
    ∀ (a : Fin (Multiset.card edgeNu - 1)) (p : Fin (Multiset.card edgeNu)),
      edgePos ((edgeSeq p).swap a) = Equiv.swap (lo a) (hi a) p := by
  decide

theorem edgePos_swap (a : Fin (Multiset.card edgeNu - 1)) (s : Seq edgeNu) :
    edgePos (s.swap a) = Equiv.swap (lo a) (hi a) (edgePos s) := by
  conv_lhs => rw [← edgeSeq_edgePos s]
  exact edgePos_swap_edgeSeq a (edgePos s)

/-- The projection to the block of the sequence with `j` at the position `p`; the rows and
columns are indexed by the position of `j` and by the basis `1`, `x` of `k[x] / (x²)`. -/
def edgeE (p : Fin (Multiset.card edgeNu)) :
    Matrix (Fin (Multiset.card edgeNu) × Fin 2) (Fin (Multiset.card edgeNu) × Fin 2) ℤ :=
  Matrix.of fun r c => if r = c ∧ c.1 = p then 1 else 0

/-- The dot on the strand `a`: on the block `p` it is zero if `a = p`, multiplication by `x` if
`a` is the first strand coloured `i`, and multiplication by `-x` if it is the second. -/
def edgeX (a : Fin (Multiset.card edgeNu)) :
    Matrix (Fin (Multiset.card edgeNu) × Fin 2) (Fin (Multiset.card edgeNu) × Fin 2) ℤ :=
  Matrix.of fun r c =>
    if r.1 = c.1 ∧ r.2 = 1 ∧ c.2 = 0 ∧ a ≠ c.1 then
      (if a.1 = 0 ∨ (a.1 = 1 ∧ c.1.1 = 0) then 1 else -1)
    else 0

/-- The crossing of the strands `a`, `a + 1`: the divided difference on a block where both are
coloured `i`, the identity of `k[x] / (x²)` from colours `j i` to `i j`, and multiplication by
the dot of the strand `a` from colours `i j` to `j i`. -/
def edgeT (a : Fin (Multiset.card edgeNu - 1)) :
    Matrix (Fin (Multiset.card edgeNu) × Fin 2) (Fin (Multiset.card edgeNu) × Fin 2) ℤ :=
  Matrix.of fun r c =>
    if c.1.1 = a.1 then
      (if r.1.1 = a.1 + 1 ∧ r.2 = c.2 then 1 else 0)
    else if c.1.1 = a.1 + 1 then
      (if r.1.1 = a.1 ∧ r.2 = 1 ∧ c.2 = 0 then (if a.1 = 0 then 1 else -1) else 0)
    else
      (if r.1 = c.1 ∧ r.2 = 0 ∧ c.2 = 1 then 1 else 0)

/-- The projections are diagonal. -/
theorem edgeE_eq_diagonal (p : Fin (Multiset.card edgeNu)) :
    edgeE p = Matrix.diagonal fun c => if c.1 = p then 1 else 0 := by
  ext i j
  by_cases hij : i = j <;> simp [edgeE, hij]

/-- Matrices with equal columns in a block agree on it. -/
theorem mul_edgeE_congr
    {A B : Matrix (Fin (Multiset.card edgeNu) × Fin 2) (Fin (Multiset.card edgeNu) × Fin 2) ℤ}
    {p : Fin (Multiset.card edgeNu)} (h : ∀ r t, A r (p, t) = B r (p, t)) :
    A * edgeE p = B * edgeE p := by
  ext r ⟨q, t⟩
  simp only [edgeE_eq_diagonal, Matrix.mul_diagonal, mul_ite, mul_one, mul_zero]
  split_ifs with hq
  · exact hq ▸ h r t
  · rfl

/-- A matrix that takes the block `p`, and no other, to the block `q`. -/
theorem mul_edgeE_eq
    {A : Matrix (Fin (Multiset.card edgeNu) × Fin 2) (Fin (Multiset.card edgeNu) × Fin 2) ℤ}
    {p q : Fin (Multiset.card edgeNu)}
    (h : ∀ r c, (if c.1 = p then A r c else 0) = if r.1 = q then A r c else 0) :
    A * edgeE p = edgeE q * A := by
  ext r c
  simpa only [edgeE_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul] using h r c

theorem edgeE_mul_self (p : Fin (Multiset.card edgeNu)) : edgeE p * edgeE p = edgeE p := by
  simp [edgeE_eq_diagonal]

theorem edgeE_mul_of_ne (p q : Fin (Multiset.card edgeNu)) (h : p ≠ q) :
    edgeE p * edgeE q = 0 := by
  rw [edgeE_eq_diagonal, edgeE_eq_diagonal, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_zero]
  congr 1
  ext c
  by_cases hc : c.1 = p <;> simp [hc, h]

theorem sum_edgeE : ∑ p, edgeE p = 1 := by decide +kernel

theorem edgeX_mul_edgeE (a p : Fin (Multiset.card edgeNu)) :
    edgeX a * edgeE p = edgeE p * edgeX a :=
  mul_edgeE_eq fun r c => by
    by_cases h : r.1 = c.1
    · rw [h]
    · simp [edgeX, h]

theorem edgeT_mul_edgeE (a : Fin (Multiset.card edgeNu - 1)) (p : Fin (Multiset.card edgeNu)) :
    edgeT a * edgeE p = edgeE (Equiv.swap (lo a) (hi a) p) * edgeT a :=
  mul_edgeE_eq <| (by decide +kernel : ∀ a p r c, (if c.1 = p then edgeT a r c else 0) =
    if r.1 = Equiv.swap (lo a) (hi a) p then edgeT a r c else 0) a p

/-- The product of two dots vanishes. -/
theorem edgeX_mul_edgeX (a b : Fin (Multiset.card edgeNu)) : edgeX a * edgeX b = 0 := by
  ext r c
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : m.2 = 0 <;> simp [edgeX, hm]

theorem edgeX_comm (a b p : Fin (Multiset.card edgeNu)) :
    edgeX a * edgeX b * edgeE p = edgeX b * edgeX a * edgeE p := by
  rw [edgeX_mul_edgeX, edgeX_mul_edgeX]

theorem edgeT_sq_of_eq : ∀ a p, edgeCol p (lo a) = edgeCol p (hi a) →
    edgeT a * edgeT a * edgeE p = 0 := fun a p h => by
  rw [← zero_mul (edgeE p)]
  exact mul_edgeE_congr ((by decide +kernel : ∀ a p, edgeCol p (lo a) = edgeCol p (hi a) →
    ∀ r t, (edgeT a * edgeT a) r (p, t) = (0 : Matrix _ _ ℤ) r (p, t)) a p h)

theorem edgeT_sq_of_ne : ∀ a p, edgeCol p (lo a) ≠ edgeCol p (hi a) →
    edgeT a * edgeT a * edgeE p = edgeE p * edgeX (lo a) + edgeE p * edgeX (hi a) := fun a p h => by
  rw [← edgeX_mul_edgeE, ← edgeX_mul_edgeE, ← add_mul]
  exact mul_edgeE_congr ((by decide +kernel : ∀ a p, edgeCol p (lo a) ≠ edgeCol p (hi a) →
    ∀ r t, (edgeT a * edgeT a) r (p, t) = (edgeX (lo a) + edgeX (hi a)) r (p, t)) a p h)

theorem edgeT_mul_edgeX_far : ∀ a b p, b ≠ lo a → b ≠ hi a →
    edgeT a * edgeX b * edgeE p = edgeX b * edgeT a * edgeE p := fun a b p h h' =>
  mul_edgeE_congr ((by decide +kernel : ∀ a b p, b ≠ lo a → b ≠ hi a →
    ∀ r t, (edgeT a * edgeX b) r (p, t) = (edgeX b * edgeT a) r (p, t)) a b p h h')

theorem edgeT_mul_edgeX_lo_of_ne : ∀ a p, edgeCol p (lo a) ≠ edgeCol p (hi a) →
    edgeT a * edgeX (lo a) * edgeE p = edgeX (hi a) * edgeT a * edgeE p := fun a p h =>
  mul_edgeE_congr ((by decide +kernel : ∀ a p, edgeCol p (lo a) ≠ edgeCol p (hi a) →
    ∀ r t, (edgeT a * edgeX (lo a)) r (p, t) = (edgeX (hi a) * edgeT a) r (p, t)) a p h)

theorem edgeT_mul_edgeX_hi_of_ne : ∀ a p, edgeCol p (lo a) ≠ edgeCol p (hi a) →
    edgeT a * edgeX (hi a) * edgeE p = edgeX (lo a) * edgeT a * edgeE p := fun a p h =>
  mul_edgeE_congr ((by decide +kernel : ∀ a p, edgeCol p (lo a) ≠ edgeCol p (hi a) →
    ∀ r t, (edgeT a * edgeX (hi a)) r (p, t) = (edgeX (lo a) * edgeT a) r (p, t)) a p h)

theorem edgeT_mul_edgeX_lo_of_eq : ∀ a p, edgeCol p (lo a) = edgeCol p (hi a) →
    edgeT a * edgeX (lo a) * edgeE p = edgeX (hi a) * edgeT a * edgeE p + edgeE p := fun a p h => by
  conv_rhs => rw [← one_mul (edgeE p), ← mul_assoc, mul_one, ← add_mul]
  exact mul_edgeE_congr ((by decide +kernel : ∀ a p, edgeCol p (lo a) = edgeCol p (hi a) →
    ∀ r t, (edgeT a * edgeX (lo a)) r (p, t) = (edgeX (hi a) * edgeT a + 1) r (p, t)) a p h)

theorem edgeT_mul_edgeX_hi_of_eq : ∀ a p, edgeCol p (lo a) = edgeCol p (hi a) →
    edgeT a * edgeX (hi a) * edgeE p + edgeE p = edgeX (lo a) * edgeT a * edgeE p := fun a p h => by
  conv_lhs => rw [← one_mul (edgeE p), ← mul_assoc, mul_one, ← add_mul]
  exact mul_edgeE_congr ((by decide +kernel : ∀ a p, edgeCol p (lo a) = edgeCol p (hi a) →
    ∀ r t, (edgeT a * edgeX (hi a) + 1) r (p, t) = (edgeX (lo a) * edgeT a) r (p, t)) a p h)

theorem edgeT_braid : ∀ a b p, b.1 = a.1 + 1 →
    ¬ (edgeCol p (lo a) = edgeCol p (hi b) ∧ edgeCol p (lo a) ≠ edgeCol p (hi a)) →
    edgeT a * edgeT b * edgeT a * edgeE p = edgeT b * edgeT a * edgeT b * edgeE p :=
  fun a b p h h' => mul_edgeE_congr ((by decide +kernel : ∀ a b p, b.1 = a.1 + 1 →
    ¬ (edgeCol p (lo a) = edgeCol p (hi b) ∧ edgeCol p (lo a) ≠ edgeCol p (hi a)) →
    ∀ r t, (edgeT a * edgeT b * edgeT a) r (p, t) = (edgeT b * edgeT a * edgeT b) r (p, t))
      a b p h h')

theorem edgeT_braid_of_eq : ∀ a b p, b.1 = a.1 + 1 →
    edgeCol p (lo a) = edgeCol p (hi b) → edgeCol p (lo a) ≠ edgeCol p (hi a) →
    edgeT a * edgeT b * edgeT a * edgeE p = edgeT b * edgeT a * edgeT b * edgeE p + edgeE p :=
  fun a b p h h₁ h₂ => by
  conv_rhs => rw [← one_mul (edgeE p), ← mul_assoc, mul_one, ← add_mul]
  exact mul_edgeE_congr ((by decide +kernel : ∀ a b p, b.1 = a.1 + 1 →
    edgeCol p (lo a) = edgeCol p (hi b) → edgeCol p (lo a) ≠ edgeCol p (hi a) →
    ∀ r t, (edgeT a * edgeT b * edgeT a) r (p, t) = (edgeT b * edgeT a * edgeT b + 1) r (p, t))
      a b p h h₁ h₂)

variable (k : Type v) [CommRing k]

/-- Integer matrices as matrices over `k`. -/
noncomputable def edgeCast :
    Matrix (Fin (Multiset.card edgeNu) × Fin 2) (Fin (Multiset.card edgeNu) × Fin 2) ℤ →+*
      Matrix (Fin (Multiset.card edgeNu) × Fin 2) (Fin (Multiset.card edgeNu) × Fin 2) k :=
  (Int.castRingHom k).mapMatrix

theorem edgeCast_apply
    (M : Matrix (Fin (Multiset.card edgeNu) × Fin 2) (Fin (Multiset.card edgeNu) × Fin 2) ℤ)
    (r c : Fin (Multiset.card edgeNu) × Fin 2) : edgeCast k M r c = (M r c : k) := rfl

theorem graphDatum_top_of_ne {x y : Fin 2} (h : x ≠ y) :
    graphDatum (k := k) (⊤ : SimpleGraph (Fin 2)) x y = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [graphDatum, h]

theorem edgeRep_rel ⦃p q : FreeAlgebra k (Gen edgeNu)⦄
    (h : Rel (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) edgeNu p q) :
    FreeAlgebra.lift k (genMap (fun s => edgeCast k (edgeE (edgePos s)))
      (fun a => edgeCast k (edgeX a)) (fun a => edgeCast k (edgeT a))) p =
    FreeAlgebra.lift k (genMap (fun s => edgeCast k (edgeE (edgePos s)))
      (fun a => edgeCast k (edgeX a)) (fun a => edgeCast k (edgeT a))) q := by
  have hc := edgeCol_edgePos
  have := genMap_rel (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2)))
    (fun s => edgeCast k (edgeE (edgePos s)))
    (fun a => edgeCast k (edgeX a)) (fun a => edgeCast k (edgeT a)) 1
    (fun s => by rw [← map_mul, edgeE_mul_self])
    (fun s t hst => by
      rw [← map_mul, edgeE_mul_of_ne _ _ fun h' => hst (edgePos_bijective.1 h'), map_zero])
    (by
      rw [Fintype.sum_bijective edgePos edgePos_bijective _
        (fun p => edgeCast k (edgeE p)) fun _ => rfl, ← map_sum, sum_edgeE, map_one])
    (fun a s => by rw [← map_mul, ← map_mul, edgeX_mul_edgeE])
    (fun a s => by rw [← map_mul, ← map_mul, edgeT_mul_edgeE, edgePos_swap])
    (fun a b s => by simp only [← map_mul]; rw [edgeX_comm])
    (fun a s h' => by
      simp only [← map_mul]
      rw [edgeT_sq_of_eq a _ (by rw [← hc, ← hc]; exact h'), map_zero])
    (fun a s h' => by
      rw [graphDatum_top_of_ne k h', evalTwo_add, evalTwo_X_zero, evalTwo_X_one]
      simp only [← map_mul, ← map_add]
      rw [edgeT_sq_of_ne a _ (by rw [← hc, ← hc]; exact h')])
    (fun a b s h' => by
      exfalso
      have ha := a.2; have hb := b.2
      have hcard : Multiset.card edgeNu = 3 := rfl
      omega)
    (fun a b s h1 h2 => by simp only [← map_mul]; rw [edgeT_mul_edgeX_far a b _ h1 h2])
    (fun a s h' => by
      simp only [← map_mul]
      rw [edgeT_mul_edgeX_lo_of_ne a _ (by rw [← hc, ← hc]; exact h')])
    (fun a s h' => by
      simp only [← map_mul]
      rw [edgeT_mul_edgeX_hi_of_ne a _ (by rw [← hc, ← hc]; exact h')])
    (fun a s h' => by
      simp only [← map_mul, ← map_add]
      rw [edgeT_mul_edgeX_lo_of_eq a _ (by rw [← hc, ← hc]; exact h')])
    (fun a s h' => by
      simp only [← map_mul, ← map_add]
      rw [edgeT_mul_edgeX_hi_of_eq a _ (by rw [← hc, ← hc]; exact h')])
    (fun a b s hab h' => by
      simp only [← map_mul]
      rw [edgeT_braid a b _ hab (by rw [← hc, ← hc, ← hc]; exact h')])
    (fun a b s hab h1 h2 => by
      rw [graphDatum_top_of_ne k h2, divDiff_add, divDiff_X_zero, divDiff_X_one, add_zero]
      simp only [← map_mul, ← map_add]
      rw [edgeT_braid_of_eq a b _ hab (by rw [← hc, ← hc]; exact h1)
        (by rw [← hc, ← hc]; exact h2)]) h
  simpa using this

/-- The representation of `R(2i + j)`, for two vertices `i`, `j` joined by an edge, on the sum
of three copies of `k[x] / (x²)`. -/
noncomputable def edgeRep :
    KLRAlgebra (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) edgeNu →ₐ[k]
      Matrix (Fin (Multiset.card edgeNu) × Fin 2) (Fin (Multiset.card edgeNu) × Fin 2) k :=
  lift _ _ (edgeRep_rel k)

@[simp]
theorem edgeRep_idem (s : Seq edgeNu) :
    edgeRep k (idem _ s) = edgeCast k (edgeE (edgePos s)) := by
  simp [edgeRep, genMap]

@[simp]
theorem edgeRep_cross (a : Fin (Multiset.card edgeNu - 1)) (s : Seq edgeNu) :
    edgeRep k (cross _ a s) = edgeCast k (edgeT a) * edgeCast k (edgeE (edgePos s)) := by
  simp [edgeRep, genMap]

@[simp]
theorem edgeRep_dot (a : Fin (Multiset.card edgeNu)) (s : Seq edgeNu) :
    edgeRep k (dot _ a s) = edgeCast k (edgeX a) * edgeCast k (edgeE (edgePos s)) := by
  simp [edgeRep, genMap]

theorem edgeCast_ne_zero [Nontrivial k]
    {M : Matrix (Fin (Multiset.card edgeNu) × Fin 2) (Fin (Multiset.card edgeNu) × Fin 2) ℤ}
    (h : ∃ r c, M r c * M r c = 1) : edgeCast k M ≠ 0 := by
  obtain ⟨r, c, hrc⟩ := h
  intro h0
  have h1 : (M r c : k) = 0 := by rw [← edgeCast_apply, h0]; rfl
  have h2 : ((M r c * M r c : ℤ) : k) = 1 := by rw [hrc, Int.cast_one]
  rw [Int.cast_mul, h1, mul_zero] at h2
  exact zero_ne_one h2

theorem edgeE_entry : ∀ p, ∃ r c, edgeE p r c * edgeE p r c = 1 := by decide +kernel

theorem edgeT_mul_edgeE_entry : ∀ a p, ∃ r c,
    (edgeT a * edgeE p) r c * (edgeT a * edgeE p) r c = 1 := by
  decide +kernel

/-- In `R(2i + j)`, for two vertices `i`, `j` joined by an edge, no idempotent `1_s` vanishes. -/
theorem idem_edge_ne_zero [Nontrivial k] (s : Seq edgeNu) :
    idem (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) s ≠ 0 := by
  intro h
  have h1 := congrArg (edgeRep k) h
  rw [edgeRep_idem, map_zero] at h1
  exact edgeCast_ne_zero k (edgeE_entry _) h1

/-- In `R(2i + j)`, for two vertices `i`, `j` joined by an edge, no crossing vanishes. -/
theorem cross_edge_ne_zero [Nontrivial k] (a : Fin (Multiset.card edgeNu - 1)) (s : Seq edgeNu) :
    cross (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) a s ≠ 0 := by
  intro h
  have h1 := congrArg (edgeRep k) h
  rw [edgeRep_cross, map_zero, ← map_mul] at h1
  exact edgeCast_ne_zero k (edgeT_mul_edgeE_entry _ _) h1

theorem edgeT_mul_edgeX_mul_edgeE_entry : ∀ (a : Fin (Multiset.card edgeNu - 1))
    (b p : Fin (Multiset.card edgeNu)), a.1 = 0 → b.1 = 2 → p.1 = 0 → ∃ r c,
      (edgeT a * edgeX b * edgeE p) r c * (edgeT a * edgeX b * edgeE p) r c = 1 := by
  decide +kernel

/-- In `R(2i + j)`, for two vertices `i`, `j` joined by an edge: on the sequence `j i i`, the
product of the crossing of the first two strands and a dot on the third strand is not zero. -/
theorem cross_mul_dot_edge_ne_zero [Nontrivial k] (a : Fin (Multiset.card edgeNu - 1))
    (b : Fin (Multiset.card edgeNu)) (s : Seq edgeNu) (ha : a.1 = 0) (hb : b.1 = 2)
    (hs : s (lo a) = 1) :
    cross (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) a s * dot (graphDatum ⊤) b s ≠
      0 := by
  intro h
  have h1 := congrArg (edgeRep k) h
  have hp : (edgePos s).1 = 0 := by
    have h0 : s.1 ⟨0, by decide⟩ = 1 := by
      rw [← hs]
      exact congrArg s.1 (Fin.ext ha.symm)
    simp [edgePos, h0]
  have key : edgeT a * edgeE (edgePos s) * (edgeX b * edgeE (edgePos s)) =
      edgeT a * edgeX b * edgeE (edgePos s) := by
    rw [mul_assoc, ← mul_assoc (edgeE _), ← edgeX_mul_edgeE, mul_assoc (edgeX b),
      edgeE_mul_self, ← mul_assoc]
  rw [map_mul, edgeRep_cross, edgeRep_dot, map_zero] at h1
  simp only [← map_mul] at h1
  rw [key] at h1
  exact edgeCast_ne_zero k (edgeT_mul_edgeX_mul_edgeE_entry a b _ ha hb hp) h1

theorem edgeX_sub_edgeX_entry : ∀ a b p : Fin (Multiset.card edgeNu), a.1 = 0 → b.1 = 2 →
    p.1 = 1 → ∃ r c, (edgeX a * edgeE p) r c - (edgeX b * edgeE p) r c = 2 := by
  decide +kernel

/-- In `R(2i + j)`, for two vertices `i`, `j` joined by an edge and a ring of coefficients in
which `2 ≠ 0`: on the sequence `i j i`, the dots on the first and on the third strand are
different. -/
theorem dot_edge_ne (h2 : (2 : k) ≠ 0) (a b : Fin (Multiset.card edgeNu)) (s : Seq edgeNu)
    (ha : a.1 = 0) (hb : b.1 = 2) (hs : s ⟨1, by decide⟩ = 1) :
    dot (graphDatum (k := k) (⊤ : SimpleGraph (Fin 2))) a s ≠ dot (graphDatum ⊤) b s := by
  intro h
  have h1 := congrArg (edgeRep k) h
  rw [edgeRep_dot, edgeRep_dot, ← map_mul, ← map_mul] at h1
  have hp : (edgePos s).1 = 1 := by
    have h0 := edgeCol_edgePos s ⟨1, by decide⟩
    rw [hs] at h0
    by_contra hne
    have : edgeCol (edgePos s) ⟨1, by decide⟩ = 0 :=
      if_neg fun h' => hne (by rw [← h'])
    rw [this] at h0
    exact absurd h0 (by decide)
  obtain ⟨r, c, hrc⟩ := edgeX_sub_edgeX_entry a b _ ha hb hp
  have h3 : edgeCast k (edgeX a * edgeE (edgePos s) - edgeX b * edgeE (edgePos s)) = 0 := by
    rw [map_sub, h1, sub_self]
  have h4 := congrFun (congrFun h3 r) c
  rw [edgeCast_apply, Matrix.sub_apply, hrc] at h4
  exact h2 (by exact_mod_cast h4)

end EdgeRep

end KLRAlgebra
