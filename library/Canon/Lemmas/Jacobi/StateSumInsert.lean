import Canon.Lemmas.Jacobi.TriangleSquare

/-!
# The state sum of a graph with a graph inserted at a vertex

A colouring of the edges of the graph obtained from `D` by inserting a graph `E` with three legs
at the trivalent vertex `v` is a colouring of `D` together with a colouring of `E` that agree on
the three half-edges of `v`. Hence the state sum of the new graph is the state sum of `D` in
which the value of the tensor at `v` is replaced by the state sum of `E`. If the state sums of
`E` are a multiple of the tensor, the state sum of the new graph is that multiple of the state
sum of `D`. This is the case for the triangle and minus the alternating tensor on three colours,
with the multiple `-1`.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {ι : Type*} {R : Type*} [CommRing R]
variable {V W L : Type*} [DecidableEq V]

/-- The half-edge at a trivalent vertex of `E` to which the leg `k` of `E` is joined. -/
def legEnd (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices) (k : Fin 3) : W × Fin 3 :=
  (hE k).choose

/-- The leg `k` of `E` is joined to the half-edge `legEnd E hE k`. -/
theorem pair_inr_legEnd (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices) (k : Fin 3) :
    E.pair (Sum.inr k) = Sum.inl (legEnd E hE k) :=
  (hE k).choose_spec

/-- The half-edge `k` at the vertex `v` goes, in the diagram with `E` inserted at `v`, to the
half-edge of `E` that the leg `k` of `E` is joined to. -/
theorem replaceVertexEnd_self_legEnd (v : V) (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices)
    (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L) (k : Fin 3) :
    replaceVertexEnd v E x (Sum.inl (v, k)) =
      Sum.inl (Sum.inl (legEnd E hE k).1, (legEnd E hE k).2) :=
  replaceVertexEnd_self v E x (pair_inr_legEnd E hE k)

/-- The colouring of `D` given by a colouring of `D` with `E` inserted at `v`: a half-edge of `v`
takes the colour of the half-edge of `E` joined to the corresponding leg. -/
def restrictAmbient (v : V) (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices)
    (col : HalfEdge (W ⊕ {u : V // u ≠ v}) L → ι) : HalfEdge V L → ι
  | Sum.inl (u, k) =>
    if h : u = v then col (Sum.inl (Sum.inl (legEnd E hE k).1, (legEnd E hE k).2))
    else col (Sum.inl (Sum.inr ⟨u, h⟩, k))
  | Sum.inr m => col (Sum.inr m)

/-- The colouring of `E` given by a colouring of `D` with `E` inserted at `v`: a leg takes the
colour of the half-edge of `E` it is joined to. -/
def restrictInserted (v : V) (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices)
    (col : HalfEdge (W ⊕ {u : V // u ≠ v}) L → ι) : HalfEdge W (Fin 3) → ι
  | Sum.inl (w, i) => col (Sum.inl (Sum.inl w, i))
  | Sum.inr k => col (Sum.inl (Sum.inl (legEnd E hE k).1, (legEnd E hE k).2))

/-- The colouring `restrictAmbient` of the ambient diagram is the given colouring read along the map
`replaceVertexEnd`. -/
theorem restrictAmbient_apply (v : V) (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices)
    (col : HalfEdge (W ⊕ {u : V // u ≠ v}) L → ι) (x : HalfEdge (W ⊕ {u : V // u ≠ v}) L)
    (y : HalfEdge V L) : restrictAmbient v E hE col y = col (replaceVertexEnd v E x y) := by
  rcases y with ⟨u, k⟩ | m
  · by_cases h : u = v
    · subst h
      rw [replaceVertexEnd_self_legEnd u E hE x k]
      simp [restrictAmbient]
    · rw [replaceVertexEnd_of_ne v E x h k]
      simp [restrictAmbient, h]
  · rfl

/-- At the half-edges of the vertex `v` the colouring `restrictAmbient` has the colours that
`restrictInserted` gives to the legs of `E`. -/
theorem restrictAmbient_self (v : V) (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices)
    (col : HalfEdge (W ⊕ {u : V // u ≠ v}) L → ι) (k : Fin 3) :
    restrictAmbient v E hE col (Sum.inl (v, k)) = restrictInserted v E hE col (Sum.inr k) := by
  simp [restrictAmbient, restrictInserted]

/-- At the half-edges of a vertex other than `v` the colouring `restrictAmbient` is the given
colouring. -/
theorem restrictAmbient_of_ne (v : V) (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices)
    (col : HalfEdge (W ⊕ {u : V // u ≠ v}) L → ι) (u : {u : V // u ≠ v}) (k : Fin 3) :
    restrictAmbient v E hE col (Sum.inl (u.1, k)) = col (Sum.inl (Sum.inr u, k)) := by
  simp [restrictAmbient, u.2]

/-- A colouring of `D` with `E` inserted at `v` is admissible exactly when it gives admissible
colourings of `D` and of `E`. -/
theorem isColoring_replaceVertex_iff (D : Diagram V L) (v : V) (E : Diagram W (Fin 3))
    (hE : E.LegsOnVertices) (col : HalfEdge (W ⊕ {u : V // u ≠ v}) L → ι) :
    (D.replaceVertex v E hE).IsColoring col ↔
      D.IsColoring (restrictAmbient v E hE col) ∧ E.IsColoring (restrictInserted v E hE col) := by
  constructor
  · intro h
    refine ⟨fun y => ?_, fun z => ?_⟩
    · have x : HalfEdge (W ⊕ {u : V // u ≠ v}) L :=
        Sum.inl (Sum.inl (legEnd E hE 0).1, 0)
      rw [restrictAmbient_apply v E hE col x, restrictAmbient_apply v E hE col x]
      have h1 := h (replaceVertexEnd v E x y)
      rwa [replaceVertex_pair, replaceVertexFun_replaceVertexEnd D v hE x x y] at h1
    · rcases z with ⟨w, i⟩ | k
      · rcases hz : E.pair (Sum.inl (w, i)) with ⟨w', i'⟩ | l
        · have h1 := h (Sum.inl (Sum.inl w, i))
          rwa [replaceVertex_pair, replaceVertexFun_of_vertex D v E hz] at h1
        · have h1 : legEnd E hE l = (w, i) := by
            have h2 := pair_inr_legEnd E hE l
            rw [((E.pair_eq_iff).mp hz).symm] at h2
            exact (Sum.inl_injective h2).symm
          change col (Sum.inl (Sum.inl (legEnd E hE l).1, (legEnd E hE l).2)) = _
          rw [h1]
          rfl
      · rw [pair_inr_legEnd E hE k]
        rfl
  · rintro ⟨hD, hEc⟩ x
    rcases exists_replaceVertexEnd_or v E x with ⟨y, hy⟩ | ⟨w, i, w', i', rfl, hp⟩
    · have e1 : D.replaceVertexFun v E x = replaceVertexEnd v E x (D.pair y) := by
        conv_lhs => rw [← hy]
        exact replaceVertexFun_replaceVertexEnd D v hE x x y
      rw [replaceVertex_pair, e1, ← restrictAmbient_apply v E hE col x, hD y,
        restrictAmbient_apply v E hE col x, hy]
    · rw [replaceVertex_pair, replaceVertexFun_of_vertex D v E hp]
      have h1 := hEc (Sum.inl (w, i))
      rw [hp] at h1
      exact h1

/-- The colouring of `D` with `E` inserted at `v` given by colourings of `D` and of `E`. -/
def glueColoring (v : V) (cD : HalfEdge V L → ι) (cE : HalfEdge W (Fin 3) → ι) :
    HalfEdge (W ⊕ {u : V // u ≠ v}) L → ι
  | Sum.inl (Sum.inl w, i) => cE (Sum.inl (w, i))
  | Sum.inl (Sum.inr u, k) => cD (Sum.inl (u.1, k))
  | Sum.inr m => cD (Sum.inr m)

/-- Gluing a colouring of the ambient diagram and a colouring of `E` that agree on the legs of `E`,
and restricting to the ambient diagram, gives back the first. -/
theorem restrictAmbient_glueColoring (v : V) (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices)
    (cD : HalfEdge V L → ι) (cE : HalfEdge W (Fin 3) → ι) (hc : E.IsColoring cE)
    (hl : ∀ k, cE (Sum.inr k) = cD (Sum.inl (v, k))) :
    restrictAmbient v E hE (glueColoring v cD cE) = cD := by
  funext y
  rcases y with ⟨u, k⟩ | m
  · by_cases h : u = v
    · subst h
      have h1 := hc (Sum.inr k)
      rw [pair_inr_legEnd E hE k] at h1
      simp only [restrictAmbient, dif_pos rfl, glueColoring]
      rw [← hl k, ← h1]
    · simp [restrictAmbient, h, glueColoring]
  · rfl

omit [DecidableEq V] in
/-- Gluing a colouring of the ambient diagram and a colouring of `E`, and restricting to `E`, gives
back the second. -/
theorem restrictInserted_glueColoring (v : V) (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices)
    (cD : HalfEdge V L → ι) (cE : HalfEdge W (Fin 3) → ι) (hc : E.IsColoring cE) :
    restrictInserted v E hE (glueColoring v cD cE) = cE := by
  funext z
  rcases z with ⟨w, i⟩ | k
  · rfl
  · have h1 := hc (Sum.inr k)
    rw [pair_inr_legEnd E hE k] at h1
    simp only [restrictInserted, glueColoring]
    rw [← h1]

variable [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype L] [DecidableEq W]
  [DecidableEq L]

/-- **Gluing.** The state sum of `D` with `E` inserted at the vertex `v` is the sum over the
colourings of `D` of the product of the values of the tensor at the other vertices and the state
sum of `E` for the colours of the three half-edges of `v`. -/
theorem stateSum_replaceVertex (f : ι → ι → ι → R) (D : Diagram V L) (v : V) (E : Diagram W (Fin 3))
    (hE : E.LegsOnVertices) (c : L → ι) :
    stateSum f (D.replaceVertex v E hE) c =
      ∑ col : HalfEdge V L → ι, if D.IsColoring col ∧ ∀ l, col (Sum.inr l) = c l then
        (∏ u : {u : V // u ≠ v},
            f (col (Sum.inl (u.1, 0))) (col (Sum.inl (u.1, 1))) (col (Sum.inl (u.1, 2)))) *
          stateSum f E (fun k => col (Sum.inl (v, k)))
        else 0 := by
  classical
  have hR : ∀ col : HalfEdge V L → ι,
      (if D.IsColoring col ∧ ∀ l, col (Sum.inr l) = c l then
        (∏ u : {u : V // u ≠ v},
            f (col (Sum.inl (u.1, 0))) (col (Sum.inl (u.1, 1))) (col (Sum.inl (u.1, 2)))) *
          stateSum f E (fun k => col (Sum.inl (v, k)))
        else 0) =
      ∑ cE : HalfEdge W (Fin 3) → ι,
        if (D.IsColoring col ∧ ∀ l, col (Sum.inr l) = c l) ∧
            (E.IsColoring cE ∧ ∀ k, cE (Sum.inr k) = col (Sum.inl (v, k))) then
          (∏ u : {u : V // u ≠ v},
            f (col (Sum.inl (u.1, 0))) (col (Sum.inl (u.1, 1))) (col (Sum.inl (u.1, 2)))) *
            vertexProd f cE
        else 0 := by
    intro col
    by_cases hcol : D.IsColoring col ∧ ∀ l, col (Sum.inr l) = c l
    · rw [if_pos hcol]
      unfold stateSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cE _ => ?_
      by_cases hcE : E.IsColoring cE ∧ ∀ k, cE (Sum.inr k) = col (Sum.inl (v, k))
      · rw [if_pos hcE, if_pos ⟨hcol, hcE⟩]
      · rw [if_neg hcE, if_neg (fun h => hcE h.2), mul_zero]
    · rw [if_neg hcol]
      exact (Finset.sum_eq_zero fun cE _ => if_neg fun h => hcol h.1).symm
  simp_rw [hR]
  rw [← Fintype.sum_prod_type']
  unfold stateSum
  refine Finset.sum_of_injOn
    (fun col => (restrictAmbient v E hE col, restrictInserted v E hE col)) ?_ ?_ ?_ ?_
  · intro col _ col' _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    funext x
    rcases x with ⟨w | u, i⟩ | m
    · exact congrFun h2 (Sum.inl (w, i))
    · have h3 := congrFun h1 (Sum.inl (u.1, i))
      simp only at h3
      rwa [restrictAmbient_of_ne, restrictAmbient_of_ne] at h3
    · exact congrFun h1 (Sum.inr m)
  · intro col _
    exact Finset.mem_coe.mpr (Finset.mem_univ _)
  · rintro ⟨cD, cE⟩ _ hnot
    rw [if_neg]
    rintro ⟨-, hcE, hl⟩
    refine hnot ⟨glueColoring v cD cE, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    simp only
    rw [restrictAmbient_glueColoring v E hE cD cE hcE hl,
      restrictInserted_glueColoring v E hE cD cE hcE]
  · intro col _
    have hiff : ((D.replaceVertex v E hE).IsColoring col ∧ ∀ l, col (Sum.inr l) = c l) ↔
        (D.IsColoring (restrictAmbient v E hE col) ∧
            ∀ l, restrictAmbient v E hE col (Sum.inr l) = c l) ∧
          (E.IsColoring (restrictInserted v E hE col) ∧ ∀ k,
            restrictInserted v E hE col (Sum.inr k) =
              restrictAmbient v E hE col (Sum.inl (v, k))) := by
      rw [isColoring_replaceVertex_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h3⟩, h2, fun k => (restrictAmbient_self v E hE col k).symm⟩
      · rintro ⟨⟨h1, h3⟩, h2, -⟩
        exact ⟨⟨h1, h2⟩, h3⟩
    refine (if_congr hiff ?_ rfl)
    unfold vertexProd
    rw [Fintype.prod_sum_type, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun u _ => ?_
    dsimp only
    rw [restrictAmbient_of_ne, restrictAmbient_of_ne, restrictAmbient_of_ne]

/-- If the state sums of `E` are the multiple `κ` of the tensor, the state sum of `D` with `E`
inserted at a vertex is the multiple `κ` of the state sum of `D`. -/
theorem stateSum_replaceVertex_of_forall (f : ι → ι → ι → R) (D : Diagram V L) (v : V)
    (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices) (κ : R)
    (hκ : ∀ d : Fin 3 → ι, stateSum f E d = κ * f (d 0) (d 1) (d 2)) (c : L → ι) :
    stateSum f (D.replaceVertex v E hE) c = κ * stateSum f D c := by
  rw [stateSum_replaceVertex]
  simp only [hκ]
  unfold stateSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  split_ifs with h
  · unfold vertexProd
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ v]
    ring
  · rw [mul_zero]

/-- The edges of the triangle, as a colouring of its half-edges: the three internal edges are
numbered by their first vertex and every leg is its own edge. -/
def triangleInner : HalfEdge (Fin 3) (Fin 3) → Fin 3 ⊕ Fin 3
  | Sum.inl (w, 0) => Sum.inr w
  | Sum.inl (w, 1) => Sum.inl w
  | Sum.inl (w, 2) => Sum.inl (w - 1)
  | Sum.inr l => Sum.inr l

/-- The state sums of minus the alternating tensor on the triangle are minus those of the
tripod: the triangle multiplies the tensor by `-1`. -/
theorem stateSum_neg_epsilonInt_triangle (d : Fin 3 → Fin 3) :
    triangle.stateSum (fun i j k => -epsilonInt i j k) d =
      -1 * -epsilonInt (d 0) (d 1) (d 2) := by
  rw [stateSum_eq_sum_internal _ triangle _ triangleInner (by decide) (by decide) (by decide)]
  have h (k : Fin 3 → Fin 3) : vertexProd (fun i j k => -epsilonInt i j k)
      (Sum.elim k d ∘ triangleInner) = -epsilonInt (d 0) (k 0) (k 2) *
        -epsilonInt (d 1) (k 1) (k 0) * -epsilonInt (d 2) (k 2) (k 1) := Fin.prod_univ_three _
  simp only [h, sum_fin_succ_fun, sum_fin_zero_fun]
  generalize d 0 = a, d 1 = b, d 2 = c
  revert a b c
  change ∀ a b c, ∑ x, ∑ y, ∑ z, -epsilonInt a x z * -epsilonInt b y x * -epsilonInt c z y =
    -1 * -epsilonInt a b c
  decide

end Diagram

end Jacobi
