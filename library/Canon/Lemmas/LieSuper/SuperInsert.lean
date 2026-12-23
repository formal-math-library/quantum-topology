import Canon.Lemmas.LieSuper.GlueSign
import Canon.Lemmas.Jacobi.InsertAt

/-!
# The state sum of a diagram with a diagram inserted at a vertex

The state sum of a diagram `D` in which a diagram `E` with three legs is put in place of a
trivalent vertex is computed from the state sums of `E`: the pairing of the half-edges of the new
diagram is glued from the pairings of `D` and of `E`, so the weight of a labelling factors, and
the tensor of `E`, with its three indices lowered, takes the place of the vertex. For a metrized
Lie superalgebra this is the contraction of the tensor of `E` into the vertex, with the signs of
the super vector space.

## Main definitions

* `Jacobi.Diagram.cutSum`: the state sum of a diagram with a vertex cut out.
* `Jacobi.Diagram.insertFunctional`, `LieSuperalgebraB.tensorInsert`: the contraction of a tensor
  with three factors into the first vertex of a diagram, as a linear form.

## Main results

* `Jacobi.Diagram.sum_edgeWeight_replaceVertex`: the state sum of the diagram with `E` inserted.
* `Jacobi.Diagram.superStateSum_replaceVertex_eq_insertFunctional`,
  `LieSuperalgebraB.tensorCoeff_replaceVertex`: the state sum of the diagram with `E` inserted at the
  first vertex is a linear form of the state sums of `E`.
-/

namespace Jacobi

namespace Diagram

open Function

section SplitAt

variable {V W L : Type*} [DecidableEq V]

/-- The half-edges of a diagram with those at the vertex `v` split off. -/
def splitAt (L : Type*) (v : V) : HalfEdge V L ≃ Fin 3 ⊕ HalfEdge {u : V // u ≠ v} L where
  toFun
    | Sum.inl (u, k) => if h : u = v then Sum.inl k else Sum.inr (Sum.inl (⟨u, h⟩, k))
    | Sum.inr l => Sum.inr (Sum.inr l)
  invFun
    | Sum.inl k => Sum.inl (v, k)
    | Sum.inr (Sum.inl (u, k)) => Sum.inl (u.1, k)
    | Sum.inr (Sum.inr l) => Sum.inr l
  left_inv x := by
    rcases x with ⟨u, k⟩ | l
    · by_cases h : u = v
      · subst h
        simp
      · simp [h]
    · rfl
  right_inv x := by
    rcases x with k | ⟨u, k⟩ | l
    · simp
    · simp [u.2]
    · rfl

/-- The pairing of a diagram with the half-edges at the vertex `v` split off. -/
def pairAt (D : Diagram V L) (v : V) : Equiv.Perm (Fin 3 ⊕ HalfEdge {u : V // u ≠ v} L) :=
  (splitAt L v).symm.trans (D.pair.trans (splitAt L v))

theorem pairAt_apply (D : Diagram V L) (v : V) (z : Fin 3 ⊕ HalfEdge {u : V // u ≠ v} L) :
    D.pairAt v z = splitAt L v (D.pair ((splitAt L v).symm z)) := rfl

theorem pairAt_pairAt (D : Diagram V L) (v : V) (z : Fin 3 ⊕ HalfEdge {u : V // u ≠ v} L) :
    D.pairAt v (D.pairAt v z) = z := by
  simp [pairAt_apply]

theorem pairAt_ne (D : Diagram V L) (v : V) (z : Fin 3 ⊕ HalfEdge {u : V // u ≠ v} L) :
    D.pairAt v z ≠ z := by
  intro h
  rw [pairAt_apply, ← Equiv.eq_symm_apply] at h
  exact D.pair_ne _ h

/-- In the coordinates in which the half-edges of the inserted diagram and those at the vertex
`v` are split off, the end of a half-edge of `D` after the insertion: the half-edge `(v, i)` ends
where the leg `i` of the inserted diagram ends, and the other half-edges stay. -/
theorem splitEquiv_replaceVertexEnd (v : V) {E : Diagram W (Fin 3)} (y : Fin 3 → W × Fin 3)
    (hy : ∀ i, E.pair (Sum.inr i) = Sum.inl (y i)) (z : HalfEdge (W ⊕ {u : V // u ≠ v}) L)
    (t : HalfEdge V L) :
    splitEquiv W {u : V // u ≠ v} L (replaceVertexEnd v E z t) =
      Sum.elim (fun i => Sum.inl (y i)) Sum.inr (splitAt L v t) := by
  rcases t with ⟨u, k⟩ | l
  · by_cases h : u = v
    · subst h
      rw [replaceVertexEnd_self u E z (hy k)]
      simp [splitAt, splitEquiv]
    · rw [replaceVertexEnd_of_ne v E z h]
      simp [splitAt, splitEquiv, h]
  · rfl

/-- The pairing of the diagram with `E` inserted at the vertex `v`, in the coordinates in which
the half-edges of `E` are split off. -/
def insertPair (D : Diagram V L) (v : V) (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices) :
    Equiv.Perm ((W × Fin 3) ⊕ HalfEdge {u : V // u ≠ v} L) :=
  (splitEquiv W {u : V // u ≠ v} L).symm.trans
    ((D.replaceVertex v E hE).pair.trans (splitEquiv W {u : V // u ≠ v} L))

theorem insertPair_apply (D : Diagram V L) (v : V) (E : Diagram W (Fin 3))
    (hE : E.LegsOnVertices) (z : (W × Fin 3) ⊕ HalfEdge {u : V // u ≠ v} L) :
    D.insertPair v E hE z = splitEquiv W {u : V // u ≠ v} L
      ((D.replaceVertex v E hE).pair ((splitEquiv W {u : V // u ≠ v} L).symm z)) := rfl

theorem insertPair_insertPair (D : Diagram V L) (v : V) (E : Diagram W (Fin 3))
    (hE : E.LegsOnVertices) (z : (W × Fin 3) ⊕ HalfEdge {u : V // u ≠ v} L) :
    D.insertPair v E hE (D.insertPair v E hE z) = z := by
  rw [insertPair_apply, insertPair_apply, Equiv.symm_apply_apply,
    (D.replaceVertex v E hE).pair_pair, Equiv.apply_symm_apply]

theorem insertPair_ne (D : Diagram V L) (v : V) (E : Diagram W (Fin 3))
    (hE : E.LegsOnVertices) (z : (W × Fin 3) ⊕ HalfEdge {u : V // u ≠ v} L) :
    D.insertPair v E hE z ≠ z := by
  intro h
  rw [insertPair_apply, ← Equiv.eq_symm_apply] at h
  exact (D.replaceVertex v E hE).pair_ne _ h

/-- The pairing of the diagram with `E` inserted at the vertex `v` is glued from the pairings of
`D` and of `E`. -/
theorem insertPair_eq_glueFun (D : Diagram V L) (v : V) (E : Diagram W (Fin 3))
    (hE : E.LegsOnVertices) (y : Fin 3 → W × Fin 3)
    (hy : ∀ i, E.pair (Sum.inr i) = Sum.inl (y i)) (x : Fin 3 → HalfEdge {u : V // u ≠ v} L)
    (hx : ∀ i, D.pairAt v (Sum.inl i) = Sum.inr (x i))
    (z : (W × Fin 3) ⊕ HalfEdge {u : V // u ≠ v} L) :
    D.insertPair v E hE z = glueFun (D.pairAt v) E.pair x y z := by
  rw [insertPair_apply, replaceVertex_pair]
  rcases z with ⟨w, i⟩ | b
  · rcases hπ : E.pair (Sum.inl (w, i)) with ⟨w', i'⟩ | l
    · have h1 : D.replaceVertexFun v E ((splitEquiv W {u : V // u ≠ v} L).symm (Sum.inl (w, i))) =
          Sum.inl (Sum.inl w', i') := replaceVertexFun_of_vertex D v E hπ
      rw [h1]
      simp only [glueFun, hπ]
      rfl
    · have h1 : D.replaceVertexFun v E ((splitEquiv W {u : V // u ≠ v} L).symm (Sum.inl (w, i))) =
          replaceVertexEnd v E (Sum.inl (Sum.inl w, i)) (D.pair (Sum.inl (v, l))) := by
        change D.replaceVertexFun v E (Sum.inl (Sum.inl w, i)) = _
        simp only [replaceVertexFun, hπ]
      rw [h1, splitEquiv_replaceVertexEnd v y hy]
      have h2 := hx l
      rw [pairAt_apply] at h2
      change splitAt L v (D.pair (Sum.inl (v, l))) = _ at h2
      rw [h2]
      simp only [glueFun, hπ, Sum.elim_inr]
  · have h1 : D.replaceVertexFun v E ((splitEquiv W {u : V // u ≠ v} L).symm (Sum.inr b)) =
        replaceVertexEnd v E ((splitEquiv W {u : V // u ≠ v} L).symm (Sum.inr b))
          (D.pair ((splitAt L v).symm (Sum.inr b))) := by
      rcases b with ⟨u, k⟩ | m <;> rfl
    rw [h1, splitEquiv_replaceVertexEnd v y hy, ← pairAt_apply]
    rcases hπ : D.pairAt v (Sum.inr b) with i | b'
    · simp only [glueFun, hπ, Sum.elim_inl]
    · simp only [glueFun, hπ, Sum.elim_inr]

end SplitAt

section Insert

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
  {V W L : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W] [Fintype L]
  (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R)

/-- The state sum of a diagram with the vertex `v` cut out: the three half-edges of `v` carry the
labels `e`, and there is no factor for `v`. The half-edges of `v` come first in the row and the
others are placed by `rX`. -/
def cutSum (D : Diagram V L) (v : V) (rX : HalfEdge {u : V // u ≠ v} L → ℕ) (a : L → ι)
    (e : Fin 3 → ι) : R :=
  ∑ s : {u : V // u ≠ v} × Fin 3 → ι,
    edgeWeight p Ω (rowD rX) (D.pairAt v) (Sum.elim e (Sum.elim s a)) *
      ∏ u : {u : V // u ≠ v}, F (s (u, 0)) (s (u, 1)) (s (u, 2))

/-- **Gluing.** The state sum of the diagram with `E` inserted at the vertex `v` of `D`, in a row
in which the half-edges of `E` come first: the sum over the labellings of the half-edges of `E`
of the weight of the inner edges of `E`, the factors of the vertices of `E`, the state sum of `D`
with `v` cut out and its three half-edges labelled as the ends of the legs of `E`, and the
Koszul sign of reversing the order of these three labels. -/
theorem sum_edgeWeight_replaceVertex (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (D : Diagram V L) (v : V)
    (hloop : ∀ i j, D.pair (Sum.inl (v, i)) ≠ Sum.inl (v, j))
    (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices) (y : Fin 3 → W × Fin 3)
    (hy : ∀ i, E.pair (Sum.inr i) = Sum.inl (y i))
    (rX : HalfEdge {u : V // u ≠ v} L → ℕ) (rY : W × Fin 3 → ℕ) (N : ℕ) (hN : ∀ a, rY a < N)
    (hrX : Injective rX) (hrY : Injective rY) (a : L → ι) :
    ∑ s : (W ⊕ {u : V // u ≠ v}) × Fin 3 → ι,
        edgeWeight p Ω (rowG rY rX N ∘ splitEquiv W {u : V // u ≠ v} L)
            (D.replaceVertex v E hE).pair (Sum.elim s a) *
          ∏ t : W ⊕ {u : V // u ≠ v}, F (s (t, 0)) (s (t, 1)) (s (t, 2)) =
      ∑ lY : W × Fin 3 → ι,
        ksgn R (p (lY (y 0))) (p (lY (y 1))) * ksgn R (p (lY (y 0))) (p (lY (y 2))) *
            ksgn R (p (lY (y 1))) (p (lY (y 2))) *
          innerWeight p Ω rY N y E.pair lY * (∏ w : W, F (lY (w, 0)) (lY (w, 1)) (lY (w, 2))) *
          cutSum p Ω F D v rX a fun i => lY (y i) := by
  classical
  have hex : ∀ i, ∃ b, D.pairAt v (Sum.inl i) = Sum.inr b := by
    intro i
    rw [pairAt_apply]
    change ∃ b, splitAt L v (D.pair (Sum.inl (v, i))) = Sum.inr b
    rcases h : D.pair (Sum.inl (v, i)) with ⟨u, k⟩ | l
    · by_cases hu : u = v
      · subst hu
        exact absurd h (hloop i k)
      · exact ⟨Sum.inl (⟨u, hu⟩, k), by simp [splitAt, hu]⟩
    · exact ⟨Sum.inr l, rfl⟩
  choose x hx using hex
  let Θ : (W × Fin 3 → ι) × ({u : V // u ≠ v} × Fin 3 → ι) ≃
      ((W ⊕ {u : V // u ≠ v}) × Fin 3 → ι) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      (Equiv.arrowCongr (Equiv.sumProdDistrib W {u : V // u ≠ v} (Fin 3)).symm (Equiv.refl ι))
  have hΘ : ∀ (lY : W × Fin 3 → ι) (sX : {u : V // u ≠ v} × Fin 3 → ι)
      (t : W ⊕ {u : V // u ≠ v}) (k : Fin 3),
      Θ (lY, sX) (t, k) = Sum.elim (fun w => lY (w, k)) (fun u => sX (u, k)) t := by
    rintro lY sX (w | u) k <;> rfl
  rw [← Equiv.sum_comp Θ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun lY _ => ?_
  rw [cutSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sX _ => ?_
  have h1 : edgeWeight p Ω (rowG rY rX N ∘ splitEquiv W {u : V // u ≠ v} L)
      (D.replaceVertex v E hE).pair (Sum.elim (Θ (lY, sX)) a) =
      edgeWeight p Ω (rowG rY rX N) (D.insertPair v E hE) (Sum.elim lY (Sum.elim sX a)) := by
    rw [← edgeWeight_comp (splitEquiv W {u : V // u ≠ v} L) p Ω (rowG rY rX N)
      (D.insertPair v E hE) (Sum.elim lY (Sum.elim sX a))]
    congr 1
    · funext z
      simp [insertPair_apply]
    · funext z
      rcases z with ⟨w | u, k⟩ | l
      · exact hΘ lY sX (Sum.inl w) k
      · exact hΘ lY sX (Sum.inr u) k
      · rfl
  rw [h1, edgeWeight_glue p Ω rX rY N x y (D.pairAt v) E.pair (D.insertPair v E hE) hN hrX hrY
    hx hy (D.pairAt_pairAt v) (D.pairAt_ne v) E.pair_pair (insertPair_insertPair D v E hE)
    (insertPair_ne D v E hE) (insertPair_eq_glueFun D v E hE y hy x hx) hΩ0,
    Fintype.prod_sum_type]
  simp only [hΘ, Sum.elim_inl, Sum.elim_inr]
  ring

end Insert

section Fin

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
  (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R)

/-- The state sum of a diagram whose vertices are numbered along a bijection: the sum over the
labellings of the half-edges at the vertices before the numbering, in the row pulled back along
the numbering. -/
theorem superStateSum_relabel_eq_sum {V : Type*} [Fintype V] [DecidableEq V] {n m : ℕ}
    (D : Diagram V (Fin m)) (e : V ≃ Fin n) (a : Fin m → ι) :
    superStateSum p Ω F (D.relabel e) a =
      ∑ s : V × Fin 3 → ι,
        edgeWeight p Ω (rank ∘ vertexEquiv (Fin m) e) D.pair (Sum.elim s a) *
          ∏ t : V, F (s (t, 0)) (s (t, 1)) (s (t, 2)) := by
  unfold superStateSum
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) (Equiv.refl ι))]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  · rw [relabel, edgeWeight_map]
    congr 1
    funext z
    rcases z with ⟨t, k⟩ | l
    · simp [Equiv.arrowCongr]
    · rfl
  · rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [Equiv.arrowCongr]

/-- The place of a half-edge at a trivalent vertex in the row of half-edges. -/
def rankY (n : ℕ) (a : Fin n × Fin 3) : ℕ := 3 * (a.1 : ℕ) + (a.2 : ℕ)

theorem rankY_lt (n : ℕ) (a : Fin n × Fin 3) : rankY n a < 3 * n := by
  have h1 := a.1.is_lt
  have h2 := a.2.is_lt
  unfold rankY
  omega

theorem rankY_injective (n : ℕ) : Injective (rankY n) := by
  rintro ⟨v, i⟩ ⟨w, j⟩ h
  have h1 := i.is_lt
  have h2 := j.is_lt
  unfold rankY at h
  simp only at h
  have h3 : (v : ℕ) = w := by omega
  have h4 : (i : ℕ) = j := by omega
  rw [Fin.ext h3, Fin.ext h4]

theorem rank_eq_rowE (n : ℕ) :
    (rank : HalfEdge (Fin n) (Fin 3) → ℕ) = rowE (rankY n) (3 * n) := by
  funext z
  rcases z with ⟨v, i⟩ | l <;> rfl

/-- The state sum of a diagram with three legs: the labels of the legs enter only through the
coefficients of the edges at the legs. -/
theorem superStateSum_three (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) {n : ℕ}
    (E : Diagram (Fin n) (Fin 3)) (y : Fin 3 → Fin n × Fin 3)
    (hy : ∀ i, E.pair (Sum.inr i) = Sum.inl (y i)) (c : Fin 3 → ι) :
    superStateSum p Ω F E c =
      ∑ lY : Fin n × Fin 3 → ι,
        innerWeight p Ω (rankY n) (3 * n) y E.pair lY *
          (∏ w : Fin n, F (lY (w, 0)) (lY (w, 1)) (lY (w, 2))) *
          ∏ i : Fin 3, Ω (lY (y i)) (c i) := by
  unfold superStateSum
  refine Finset.sum_congr rfl fun lY _ => ?_
  rw [rank_eq_rowE, edgeWeight_rowE p Ω (rankY n) (3 * n) y E.pair (rankY_lt n)
    (rankY_injective n) hy E.pair_pair E.pair_ne hΩ0]
  ring

/-- The place of a half-edge that is not at the first vertex, among these half-edges: vertex by
vertex and then the legs. -/
def rankX (n m : ℕ) : HalfEdge {u : Fin (n + 1) // u ≠ 0} (Fin m) → ℕ
  | Sum.inl (u, k) => 3 * ((u.1 : ℕ) - 1) + (k : ℕ)
  | Sum.inr l => 3 * n + (l : ℕ)

theorem rankX_injective (n m : ℕ) : Injective (rankX n m) := by
  rintro (⟨u, k⟩ | l) (⟨u', k'⟩ | l') h <;> simp only [rankX] at h
  · have h1 := k.is_lt
    have h2 := k'.is_lt
    have h3 : (u.1 : ℕ) ≠ 0 := fun h0 => u.2 (Fin.ext h0)
    have h4 : (u'.1 : ℕ) ≠ 0 := fun h0 => u'.2 (Fin.ext h0)
    have h5 : (u.1 : ℕ) = u'.1 := by omega
    have h6 : (k : ℕ) = k' := by omega
    rw [Subtype.ext (Fin.ext h5), Fin.ext h6]
  · have h1 := k.is_lt
    have h2 := u.1.is_lt
    have h3 : (u.1 : ℕ) ≠ 0 := fun h0 => u.2 (Fin.ext h0)
    omega
  · have h1 := k'.is_lt
    have h2 := u'.1.is_lt
    have h3 : (u'.1 : ℕ) ≠ 0 := fun h0 => u'.2 (Fin.ext h0)
    omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

/-- The vertices other than the first one, numbered from zero. -/
def predEquiv (n : ℕ) : {u : Fin (n + 1) // u ≠ 0} ≃ Fin n where
  toFun u := ⟨(u.1 : ℕ) - 1, by
    have h1 := u.1.is_lt
    have h3 : (u.1 : ℕ) ≠ 0 := fun h0 => u.2 (Fin.ext h0)
    omega⟩
  invFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  left_inv u := by
    have h3 : (u.1 : ℕ) ≠ 0 := fun h0 => u.2 (Fin.ext h0)
    refine Subtype.ext (Fin.ext ?_)
    simp only [Fin.val_succ]
    omega
  right_inv i := Fin.ext (by simp)

/-- The numbering of the vertices of a diagram with a diagram with `k` vertices inserted at its
first vertex: the vertices of the inserted diagram come first. -/
def insertEquiv (k n : ℕ) : Fin k ⊕ {u : Fin (n + 1) // u ≠ 0} ≃ Fin (k + n) :=
  (Equiv.sumCongr (Equiv.refl (Fin k)) (predEquiv n)).trans finSumFinEquiv

theorem rank_comp_insertEquiv (k n m : ℕ) :
    (rank : HalfEdge (Fin (k + n)) (Fin m) → ℕ) ∘ vertexEquiv (Fin m) (insertEquiv k n) =
      rowG (rankY k) (rankX n m) (3 * k) ∘
        splitEquiv (Fin k) {u : Fin (n + 1) // u ≠ 0} (Fin m) := by
  funext z
  rcases z with ⟨w | u, i⟩ | l
  · simp [rank, rowG, rankY, insertEquiv, splitEquiv]
  · simp [rank, rowG, rankX, insertEquiv, splitEquiv, predEquiv]
    ring
  · simp [rank, rowG, rankX, splitEquiv]
    ring

/-- **Gluing.** The state sum of a diagram with a diagram `E` with three legs inserted at its
first vertex. -/
theorem superStateSum_replaceVertex (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) {k n m : ℕ}
    (D : Diagram (Fin (n + 1)) (Fin m))
    (hloop : ∀ i j, D.pair (Sum.inl (0, i)) ≠ Sum.inl (0, j))
    (E : Diagram (Fin k) (Fin 3)) (hE : E.LegsOnVertices) (y : Fin 3 → Fin k × Fin 3)
    (hy : ∀ i, E.pair (Sum.inr i) = Sum.inl (y i)) (a : Fin m → ι) :
    superStateSum p Ω F ((D.replaceVertex 0 E hE).relabel (insertEquiv k n)) a =
      ∑ lY : Fin k × Fin 3 → ι,
        ksgn R (p (lY (y 0))) (p (lY (y 1))) * ksgn R (p (lY (y 0))) (p (lY (y 2))) *
            ksgn R (p (lY (y 1))) (p (lY (y 2))) *
          innerWeight p Ω (rankY k) (3 * k) y E.pair lY *
          (∏ w : Fin k, F (lY (w, 0)) (lY (w, 1)) (lY (w, 2))) *
          cutSum p Ω F D 0 (rankX n m) a fun i => lY (y i) := by
  rw [superStateSum_relabel_eq_sum, rank_comp_insertEquiv]
  exact sum_edgeWeight_replaceVertex p Ω F hΩ0 D 0 hloop E hE y hy (rankX n m) (rankY k) (3 * k)
    (rankY_lt k) (rankX_injective n m) (rankY_injective k) a

end Fin

section Contract

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
  (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R) (Bm : ι → ι → R)

/-- Three coefficients `Ω` contracted with three coefficients of a right inverse of `Ω`. -/
theorem sum_prod_mul_prod [DecidableEq ι] (hinv : ∀ i j, ∑ c, Ω i c * Bm c j = if i = j then 1 else 0)
    (e' e : Fin 3 → ι) :
    ∑ c : Fin 3 → ι, (∏ i, Ω (e' i) (c i)) * ∏ i, Bm (c i) (e i) = if e' = e then 1 else 0 := by
  have h1 : ∀ c : Fin 3 → ι, (∏ i, Ω (e' i) (c i)) * ∏ i, Bm (c i) (e i) =
      ∏ i, Ω (e' i) (c i) * Bm (c i) (e i) := fun c => Finset.prod_mul_distrib.symm
  rw [Finset.sum_congr rfl fun c _ => h1 c,
    ← Fintype.prod_sum fun (i : Fin 3) (j : ι) => Ω (e' i) j * Bm j (e i)]
  simp only [hinv]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The linear form on the tensors with three factors that contracts a tensor into the first
vertex of a diagram `D`: the indices of the tensor are lowered by `Bm`, and the result is put in
the place of the vertex in the state sum of `D`, with the Koszul sign of reversing the order of
the three indices. -/
def insertFunctional {n m : ℕ} (D : Diagram (Fin (n + 1)) (Fin m)) (a : Fin m → ι) :
    ((Fin 3 → ι) → R) →ₗ[R] R :=
  ∑ e : Fin 3 → ι, ∑ c : Fin 3 → ι,
    (ksgn R (p (e 0)) (p (e 1)) * ksgn R (p (e 0)) (p (e 2)) * ksgn R (p (e 1)) (p (e 2)) *
      cutSum p Ω F D 0 (rankX n m) a e * ∏ i, Bm (c i) (e i)) •
      LinearMap.proj (R := R) (φ := fun _ : Fin 3 → ι => R) c

theorem insertFunctional_apply {n m : ℕ} (D : Diagram (Fin (n + 1)) (Fin m)) (a : Fin m → ι)
    (T : (Fin 3 → ι) → R) :
    insertFunctional p Ω F Bm D a T = ∑ e : Fin 3 → ι, ∑ c : Fin 3 → ι,
      (ksgn R (p (e 0)) (p (e 1)) * ksgn R (p (e 0)) (p (e 2)) * ksgn R (p (e 1)) (p (e 2)) *
        cutSum p Ω F D 0 (rankX n m) a e * ∏ i, Bm (c i) (e i)) * T c := by
  unfold insertFunctional
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

/-- **Gluing.** The state sum of a diagram `D` with a diagram `E` with three legs inserted at its
first vertex is a linear form, which depends on `D` only, of the state sums of `E`: the tensor of
`E` is contracted into the vertex. -/
theorem superStateSum_replaceVertex_eq_insertFunctional [DecidableEq ι] (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (hinv : ∀ i j, ∑ c, Ω i c * Bm c j = if i = j then 1 else 0) {k n m : ℕ}
    (D : Diagram (Fin (n + 1)) (Fin m))
    (hloop : ∀ i j, D.pair (Sum.inl (0, i)) ≠ Sum.inl (0, j))
    (E : Diagram (Fin k) (Fin 3)) (hE : E.LegsOnVertices) (a : Fin m → ι) :
    superStateSum p Ω F ((D.replaceVertex 0 E hE).relabel (insertEquiv k n)) a =
      insertFunctional p Ω F Bm D a fun c => superStateSum p Ω F E c := by
  have hE' := hE
  choose y hy using hE'
  rw [superStateSum_replaceVertex p Ω F hΩ0 D hloop E hE y hy, insertFunctional_apply]
  simp only [superStateSum_three p Ω F hΩ0 E y hy, Finset.mul_sum]
  have h2 : ∀ lY : Fin k × Fin 3 → ι,
      ksgn R (p (lY (y 0))) (p (lY (y 1))) * ksgn R (p (lY (y 0))) (p (lY (y 2))) *
            ksgn R (p (lY (y 1))) (p (lY (y 2))) *
          innerWeight p Ω (rankY k) (3 * k) y E.pair lY *
          (∏ w : Fin k, F (lY (w, 0)) (lY (w, 1)) (lY (w, 2))) *
          cutSum p Ω F D 0 (rankX n m) a (fun i => lY (y i)) =
      ∑ e : Fin 3 → ι, ∑ c : Fin 3 → ι,
        ksgn R (p (e 0)) (p (e 1)) * ksgn R (p (e 0)) (p (e 2)) * ksgn R (p (e 1)) (p (e 2)) *
          cutSum p Ω F D 0 (rankX n m) a e * (∏ i, Bm (c i) (e i)) *
          (innerWeight p Ω (rankY k) (3 * k) y E.pair lY *
            (∏ w : Fin k, F (lY (w, 0)) (lY (w, 1)) (lY (w, 2))) *
            ∏ i : Fin 3, Ω (lY (y i)) (c i)) := by
    intro lY
    have h3 : ∀ e : Fin 3 → ι, ∑ c : Fin 3 → ι,
        ksgn R (p (e 0)) (p (e 1)) * ksgn R (p (e 0)) (p (e 2)) * ksgn R (p (e 1)) (p (e 2)) *
          cutSum p Ω F D 0 (rankX n m) a e * (∏ i, Bm (c i) (e i)) *
          (innerWeight p Ω (rankY k) (3 * k) y E.pair lY *
            (∏ w : Fin k, F (lY (w, 0)) (lY (w, 1)) (lY (w, 2))) *
            ∏ i : Fin 3, Ω (lY (y i)) (c i)) =
        if (fun i => lY (y i)) = e then
          ksgn R (p (e 0)) (p (e 1)) * ksgn R (p (e 0)) (p (e 2)) * ksgn R (p (e 1)) (p (e 2)) *
            innerWeight p Ω (rankY k) (3 * k) y E.pair lY *
            (∏ w : Fin k, F (lY (w, 0)) (lY (w, 1)) (lY (w, 2))) *
            cutSum p Ω F D 0 (rankX n m) a e
        else 0 := by
      intro e
      have h4 := sum_prod_mul_prod Ω Bm hinv (fun i => lY (y i)) e
      have h5 : ∀ c : Fin 3 → ι,
          ksgn R (p (e 0)) (p (e 1)) * ksgn R (p (e 0)) (p (e 2)) * ksgn R (p (e 1)) (p (e 2)) *
            cutSum p Ω F D 0 (rankX n m) a e * (∏ i, Bm (c i) (e i)) *
            (innerWeight p Ω (rankY k) (3 * k) y E.pair lY *
              (∏ w : Fin k, F (lY (w, 0)) (lY (w, 1)) (lY (w, 2))) *
              ∏ i : Fin 3, Ω (lY (y i)) (c i)) =
          ksgn R (p (e 0)) (p (e 1)) * ksgn R (p (e 0)) (p (e 2)) * ksgn R (p (e 1)) (p (e 2)) *
            innerWeight p Ω (rankY k) (3 * k) y E.pair lY *
            (∏ w : Fin k, F (lY (w, 0)) (lY (w, 1)) (lY (w, 2))) *
            cutSum p Ω F D 0 (rankX n m) a e *
            ((∏ i : Fin 3, Ω (lY (y i)) (c i)) * ∏ i, Bm (c i) (e i)) := fun c => by ring
      rw [Finset.sum_congr rfl fun c _ => h5 c, ← Finset.mul_sum, h4, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl fun e _ => h3 e, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl fun lY _ => h2 lY]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_comm

/-- The contraction of the state sums of a diagram `E` with three legs with a right inverse of
the coefficients of the edges: only the labellings of the half-edges of `E` in which the ends of
the legs carry the given labels remain, without the coefficients of the edges at the legs. -/
theorem sum_superStateSum_mul_prod_inverse [DecidableEq ι] (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (hinv : ∀ i j, ∑ c, Ω i c * Bm c j = if i = j then 1 else 0) {k : ℕ}
    (E : Diagram (Fin k) (Fin 3)) (y : Fin 3 → Fin k × Fin 3)
    (hy : ∀ i, E.pair (Sum.inr i) = Sum.inl (y i)) (e : Fin 3 → ι) :
    ∑ c : Fin 3 → ι, superStateSum p Ω F E c * ∏ i, Bm (c i) (e i) =
      ∑ lY : Fin k × Fin 3 → ι, if (fun i => lY (y i)) = e then
        innerWeight p Ω (rankY k) (3 * k) y E.pair lY *
          ∏ w : Fin k, F (lY (w, 0)) (lY (w, 1)) (lY (w, 2)) else 0 := by
  simp only [superStateSum_three p Ω F hΩ0 E y hy, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lY _ => ?_
  have h1 : ∀ c : Fin 3 → ι,
      innerWeight p Ω (rankY k) (3 * k) y E.pair lY *
            (∏ w : Fin k, F (lY (w, 0)) (lY (w, 1)) (lY (w, 2))) *
          (∏ i : Fin 3, Ω (lY (y i)) (c i)) * ∏ i, Bm (c i) (e i) =
        innerWeight p Ω (rankY k) (3 * k) y E.pair lY *
            (∏ w : Fin k, F (lY (w, 0)) (lY (w, 1)) (lY (w, 2))) *
          ((∏ i : Fin 3, Ω (lY (y i)) (c i)) * ∏ i, Bm (c i) (e i)) := fun c => by ring
  rw [Finset.sum_congr rfl fun c _ => h1 c, ← Finset.mul_sum,
    sum_prod_mul_prod Ω Bm hinv (fun i => lY (y i)) e, mul_ite, mul_one, mul_zero]

end Contract

end Diagram

end Jacobi

namespace Jacobi.Diagram

/-- The sign of the crossings of odd edges squares to one. -/
theorem crossSign_mul_self {R : Type*} [CommRing R] {H : Type*} [Fintype H] (r : H → ℕ)
    (π : H → H) (q : H → ZMod 2) : crossSign R r π q * crossSign R r π q = 1 := by
  rw [crossSign_eq_prod_crossFactor, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun b _ => crossFactor_mul_self r π q a b

end Jacobi.Diagram

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The contraction of a tensor with three factors, in the coordinates of a homogeneous basis,
into the first vertex of a diagram `D`: the linear form that sends the tensor of a diagram `E`
with three legs to the coefficient at `a` of the tensor of `D` with `E` inserted at its first
vertex. -/
noncomputable def tensorInsert (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : g.HomogeneousBasis ι) {n m : ℕ} (D : Diagram (Fin (n + 1)) (Fin m)) (a : Fin m → ι) :
    ((Fin 3 → ι) → R) →ₗ[R] R :=
  insertFunctional b.degree (casimirMatrix B b.basis)
    (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k))
    (fun i j => B (b.basis i) (b.basis j)) D a

variable {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}

omit [Fintype ι] in
/-- The matrix of the form is a right inverse of the matrix of the Casimir coefficients. -/
theorem sum_casimirMatrix_mul_form_basis [Fintype ι] (b : Module.Basis ι R L)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b B).det) (i j : ι) :
    ∑ c, casimirMatrix B b i c * B (b c) (b j) = if i = j then 1 else 0 := by
  have h1 := Matrix.nonsing_inv_mul (LinearMap.BilinForm.toMatrix b B) hG
  have h2 := congrFun (congrFun h1 i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  simpa [casimirMatrix, LinearMap.BilinForm.toMatrix_apply] using h2

/-- **Gluing.** For a metrized Lie superalgebra and a homogeneous basis in which the matrix of
the form is invertible, the tensor of a diagram `D` with a diagram `E` with three legs inserted
at its first vertex is the contraction of the tensor of `E` into that vertex. -/
theorem tensorCoeff_replaceVertex (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) {k n m : ℕ}
    (D : Diagram (Fin (n + 1)) (Fin m))
    (hloop : ∀ i j, D.pair (Sum.inl (0, i)) ≠ Sum.inl (0, j))
    (E : Diagram (Fin k) (Fin 3)) (hE : E.LegsOnVertices) (a : Fin m → ι) :
    g.tensorCoeff B b ((D.replaceVertex 0 E hE).relabel (insertEquiv k n)) a =
      g.tensorInsert B b D a (g.tensorCoeff B b E) :=
  superStateSum_replaceVertex_eq_insertFunctional b.degree (casimirMatrix B b.basis)
    (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k))
    (fun i j => B (b.basis i) (b.basis j))
    (fun _ _ hij => casimirMatrix_eq_zero h b.mem_part hG hij)
    (sum_casimirMatrix_mul_form_basis b.basis hG) D hloop E hE a

/-- The tensor of the tripod with its indices lowered is the tensor of the bracket up to a sign:
so the tensor of the tripod is not zero when some structure constant is not zero. -/
theorem tensorCoeff_tripod_ne_zero [Nontrivial R] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det)
    {i j k : ι} (hijk : B (g.bracket (b.basis i) (b.basis j)) (b.basis k) ≠ 0) :
    g.tensorCoeff B b tripod ≠ 0 := by
  intro h0
  have hy : ∀ t : Fin 3, tripod.pair (Sum.inr t) = Sum.inl ((fun t => ((0 : Fin 1), t)) t) := by
    decide
  have hpair : ∀ a : Fin 1 × Fin 3, ∃ l, tripod.pair (Sum.inl a) = Sum.inr l := by decide
  have h1 := sum_superStateSum_mul_prod_inverse b.degree (casimirMatrix B b.basis)
    (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k))
    (fun i j => B (b.basis i) (b.basis j))
    (fun _ _ hij => casimirMatrix_eq_zero h b.mem_part hG hij)
    (sum_casimirMatrix_mul_form_basis b.basis hG) tripod (fun t => ((0 : Fin 1), t)) hy
    ![i, j, k]
  have h2 : ∀ c : Fin 3 → ι, superStateSum b.degree (casimirMatrix B b.basis)
      (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) tripod c = 0 :=
    fun c => congrFun h0 c
  simp only [h2, zero_mul, Finset.sum_const_zero] at h1
  rw [Finset.sum_eq_single (fun a : Fin 1 × Fin 3 => ![i, j, k] a.2)] at h1
  · rw [if_pos (by funext t; fin_cases t <;> rfl), Fin.prod_univ_one] at h1
    have h3 : innerWeight b.degree (casimirMatrix B b.basis) (rankY 1) (3 * 1)
        (fun t => ((0 : Fin 1), t)) tripod.pair (fun a : Fin 1 × Fin 3 => ![i, j, k] a.2) *
        innerWeight b.degree (casimirMatrix B b.basis) (rankY 1) (3 * 1)
        (fun t => ((0 : Fin 1), t)) tripod.pair (fun a : Fin 1 × Fin 3 => ![i, j, k] a.2) =
        1 := by
      have h4 : innerWeight b.degree (casimirMatrix B b.basis) (rankY 1) (3 * 1)
          (fun t => ((0 : Fin 1), t)) tripod.pair (fun a : Fin 1 × Fin 3 => ![i, j, k] a.2) =
          crossSign R (rowE (rankY 1) (3 * 1)) tripod.pair
            (Sum.elim (fun a : Fin 1 × Fin 3 => b.degree (![i, j, k] a.2))
              (fun t : Fin 3 => b.degree (![i, j, k] t))) := by
        unfold innerWeight
        rw [Finset.prod_eq_one, mul_one]
        intro a _
        obtain ⟨l, hl⟩ := hpair a
        simp only [hl]
      rw [h4, crossSign_mul_self]
    have h5 := congrArg (fun z => innerWeight b.degree (casimirMatrix B b.basis) (rankY 1)
      (3 * 1) (fun t => ((0 : Fin 1), t)) tripod.pair
      (fun a : Fin 1 × Fin 3 => ![i, j, k] a.2) * z) h1
    simp only [mul_zero, ← mul_assoc, h3, one_mul] at h5
    exact hijk (neg_eq_zero.mp h5.symm)
  · intro lY _ hne
    rw [if_neg]
    intro hl
    refine hne (funext fun a => ?_)
    obtain ⟨w, t⟩ := a
    have hw : w = 0 := Subsingleton.elim _ _
    subst hw
    exact congrFun hl t
  · intro hne
    exact absurd (Finset.mem_univ _) hne

end LieSuperalgebraB
