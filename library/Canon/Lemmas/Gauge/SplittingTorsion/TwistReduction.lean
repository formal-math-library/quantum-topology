/-
The complex of a representation on a triangulation, reduced along a tree and a cotree.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Representation
import Canon.Lemmas.Gauge.SplittingTorsion.BlockMatrix
import Canon.Lemmas.Gauge.SplittingTorsion.Fox

/-!
# The reduced complex of a representation in loops

For the local system of an orthogonal representation of the fundamental group, loop classes `P`
at the vertices and `K` at the tetrahedra that are transported along the edges of a spanning tree
and across the triangles of a cotree give loops of the kept edges and of the kept triangles.  The
torsion of the triangulation is that of the complex that starts with the column of the loops of
the triangles, has as middle map the signed incidences of kept edges and triangles transported
by loops through a tetrahedron and an end of the edge, and ends with the row of the loops of
the edges.

* `Gauge.SplittingTorsion.faceLoop`: the loop class from a vertex to the root through a
  tetrahedron.
* `Gauge.SplittingTorsion.transportBlock`: the transported incidence.
* `Gauge.SplittingTorsion.value_eq_fourTermTorsion_loops`: the reduced complex.
-/

open Matrix

noncomputable section

namespace Gauge.SplittingTorsion

open IsReidemeisterTorsion

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {r : ℕ} (T : TriangulationB X)
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ)
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- A representation as a multiplicative map to matrices. -/
def repMatrix : FundamentalGroup X x₀ →* Matrix (Fin r) (Fin r) ℝ :=
  (Units.coeHom _).comp ρ

/-- A face is not empty. -/
theorem nonempty_face {N q : ℕ} {F : Finset (Finset (Fin N))} (s : Face F q) : s.1.Nonempty :=
  Finset.card_pos.1 (by rw [s.2.2]; exact Nat.succ_pos q)

/-- A vertex as a face. -/
def vertexFace (a : Fin T.numVertices) : Face (faces T) 0 :=
  ⟨{a}, mem_faces.2 (T.complex.singleton_mem a), Finset.card_singleton a⟩

variable (K : Face (faces T) 3 → FundamentalGroup X x₀)
  (P : Fin T.numVertices → FundamentalGroup X x₀) (o : Face (faces T) 3 → ℝ)

/-- The class that runs from the vertex `c` to the least vertex of the tetrahedron `w` and then
by `K w` to the root. -/
def faceLoop (w : Face (faces T) 3) (c : Fin T.numVertices) : FundamentalGroup X x₀ :=
  K w * T.edgeLoop γ c (w.1.min' (nonempty_face w))

/-- The incidence of an edge and a triangle, signed by the tetrahedron `w` on the triangle and by
the end `a` of the edge, and transported by the inverse of the loop from the root through `a` and
`w`. -/
def transportBlock (e : Face (faces T) 1) (t : Face (faces T) 2) (w : Face (faces T) 3)
    (a : Fin T.numVertices) : Matrix (Fin r) (Fin r) ℝ :=
  (incidenceSign e.1 {a} * incidenceSign t.1 e.1 * incidenceSign w.1 t.1 * o w) •
    repMatrix ρ ((faceLoop T γ K w a * P a)⁻¹)

variable {T ρ γ K P o}

theorem faceLoop_mul {w : Face (faces T) 3} {c c' : Fin T.numVertices} (hc : c ∈ w.1)
    (hc' : c' ∈ w.1) : faceLoop T γ K w c' * T.edgeLoop γ c c' = faceLoop T γ K w c := by
  rw [faceLoop, faceLoop, mul_assoc,
    T.edgeLoop_mul γ (mem_faces.1 w.2.1) hc hc' (Finset.min'_mem _ _)]

/-- The quotient of two loops through a common vertex does not depend on the vertex. -/
theorem faceLoop_mul_inv {w w' : Face (faces T) 3} {t : Finset (Fin T.numVertices)}
    (hw : t ⊆ w.1) (hw' : t ⊆ w'.1) {c c' : Fin T.numVertices} (hc : c ∈ t) (hc' : c' ∈ t) :
    faceLoop T γ K w c * (faceLoop T γ K w' c)⁻¹ =
      faceLoop T γ K w c' * (faceLoop T γ K w' c')⁻¹ := by
  rw [← faceLoop_mul (hw hc) (hw hc'), ← faceLoop_mul (hw' hc) (hw' hc'), _root_.mul_inv_rev]
  group

section Orthogonal

variable (horth : ∀ x, (ρ x : Matrix (Fin r) (Fin r) ℝ)ᵀ * (ρ x : Matrix (Fin r) (Fin r) ℝ) = 1)

include horth

theorem repMatrix_inv (x : FundamentalGroup X x₀) : repMatrix ρ x⁻¹ = (repMatrix ρ x)ᵀ := by
  have h : (repMatrix ρ x)ᵀ * repMatrix ρ x = 1 := horth x
  calc repMatrix ρ x⁻¹ = (repMatrix ρ x)ᵀ * repMatrix ρ x * repMatrix ρ x⁻¹ := by
        rw [h, Matrix.one_mul]
    _ = (repMatrix ρ x)ᵀ := by
        rw [Matrix.mul_assoc, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, Matrix.mul_one]

theorem transpose_twistRepresentation_mul (s s' : Finset (Fin T.numVertices)) :
    (twistRepresentation T ρ γ s s')ᵀ * twistRepresentation T ρ γ s s' = 1 := by
  unfold twistRepresentation
  split_ifs
  · rw [transpose_transpose]
    exact mul_eq_one_comm.1 (horth _)
  · simp

/-- The transition matrix from a face to a larger one, forwards along the edge. -/
theorem twistRepresentation_eq {s s' : Finset (Fin T.numVertices)} (hs : s.Nonempty)
    (hs' : s'.Nonempty) (hmem : s' ∈ T.complex.faces) (hsub : s ⊆ s') :
    twistRepresentation T ρ γ s s' = repMatrix ρ (T.edgeLoop γ (s.min' hs) (s'.min' hs')) := by
  rw [← T.edgeLoop_inv γ (T.pair_mem_faces hmem (Finset.min'_mem s' hs')
    (hsub (Finset.min'_mem s hs))), repMatrix_inv horth]
  exact dif_pos ⟨hs, hs'⟩

/-- The coboundary of the vertices on cochains transported by `P`. -/
theorem coboundary_mul_vertexTransport (Z : Matrix (Fin r) (Fin r) ℝ) (e : Face (faces T) 1)
    {a b : Fin T.numVertices} (he : e.1 = {a, b}) (i k : Fin r) :
    (coboundary (faces T) (twistRepresentation T ρ γ) 1 0 * Matrix.of fun
        (x : Face (faces T) 0 × Fin r) l =>
          (repMatrix ρ (P (x.1.1.min' (nonempty_face x.1))) * Z) x.2 l) (e, i) k =
      (incidenceSign e.1 {a} • (repMatrix ρ (T.edgeLoop γ a (e.1.min' (nonempty_face e))) *
        (repMatrix ρ (P a) - repMatrix ρ (T.edgeLoop γ b a * P b)) * Z)) i k := by
  have hab : a ≠ b := fun h => by
    have := e.2.2
    simp [he, h] at this
  have hne : vertexFace T a ≠ vertexFace T b := fun h =>
    hab (Finset.singleton_injective (congrArg Subtype.val h))
  have hs : incidenceSign e.1 {b} = -incidenceSign e.1 {a} := by
    rw [he]
    linarith [incidenceSign_pair hab]
  have ha : a ∈ e.1 := by simp [he]
  have hb : b ∈ e.1 := by simp [he]
  have hg : ∀ c ∈ e.1, twistRepresentation T ρ γ {c} e.1 =
      repMatrix ρ (T.edgeLoop γ c (e.1.min' (nonempty_face e))) := fun c hc => by
    rw [twistRepresentation_eq horth (Finset.singleton_nonempty c) (nonempty_face e)
      (mem_faces.1 e.2.1) (Finset.singleton_subset_iff.2 hc), Finset.min'_singleton]
  have hterm : ∀ c ∈ e.1, ∑ l, coboundary (faces T) (twistRepresentation T ρ γ) 1 0 (e, i)
      (vertexFace T c, l) * (repMatrix ρ (P ((vertexFace T c).1.min'
        (nonempty_face (vertexFace T c)))) * Z) l k =
      incidenceSign e.1 {c} *
        (repMatrix ρ (T.edgeLoop γ c (e.1.min' (nonempty_face e)) * P c) * Z) i k := by
    intro c hc
    have e2 : P ((vertexFace T c).1.min' (nonempty_face (vertexFace T c))) = P c :=
      congrArg P (Finset.min'_singleton c)
    have e1 : twistRepresentation T ρ γ (vertexFace T c).1 e.1 =
        repMatrix ρ (T.edgeLoop γ c (e.1.min' (nonempty_face e))) := hg c hc
    simp only [coboundary_apply, e2, e1]
    rw [_root_.map_mul, Matrix.mul_assoc, Matrix.mul_apply (M := repMatrix ρ (T.edgeLoop γ c _)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_add _ _ hne]
  · simp only [Matrix.of_apply]
    rw [hterm a ha, hterm b hb, hs, ← T.edgeLoop_mul γ (mem_faces.1 e.2.1) hb ha
      (Finset.min'_mem e.1 (nonempty_face e))]
    simp only [_root_.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
    ring
  · intro x _ hx
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [coboundary_apply, incidenceSign_of_not_subset, zero_mul, zero_mul]
    intro h
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 x.2.2
    rw [hy, he, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact hx.1 (Subtype.ext (hy.trans (congrArg _ h)))
    · exact hx.2 (Subtype.ext (hy.trans (congrArg _ h)))
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The coboundary of the triangles on chains transported by `K`. -/
theorem tetTransport_mul_coboundary (Z : Matrix (Fin r) (Fin r) ℝ) (t : Face (faces T) 2)
    {w w' : Face (faces T) 3} (hw : t.1 ⊆ w.1) (hw' : t.1 ⊆ w'.1) (hne : w ≠ w')
    (honly : ∀ u : Face (faces T) 3, t.1 ⊆ u.1 → u = w ∨ u = w')
    (ho : o w * incidenceSign w.1 t.1 + o w' * incidenceSign w'.1 t.1 = 0) (k j : Fin r) :
    ((Matrix.of fun l (x : Face (faces T) 3 × Fin r) =>
        (Z * (o x.1 • repMatrix ρ (K x.1))) l x.2) *
      coboundary (faces T) (twistRepresentation T ρ γ) 3 2) k (t, j) =
      (Z * ((o w * incidenceSign w.1 t.1) •
        (repMatrix ρ (faceLoop T γ K w (t.1.min' (nonempty_face t))) -
          repMatrix ρ (faceLoop T γ K w' (t.1.min' (nonempty_face t)))))) k j := by
  have hblock : ∀ u : Face (faces T) 3, t.1 ⊆ u.1 →
      ∑ l, (Z * (o u • repMatrix ρ (K u))) k l *
        coboundary (faces T) (twistRepresentation T ρ γ) 3 2 (u, l) (t, j) =
      (o u * incidenceSign u.1 t.1) *
        (Z * repMatrix ρ (faceLoop T γ K u (t.1.min' (nonempty_face t)))) k j := by
    intro u hu
    simp only [coboundary_apply, twistRepresentation_eq horth (nonempty_face t) (nonempty_face u)
      (mem_faces.1 u.2.1) hu, faceLoop, _root_.map_mul, ← Matrix.mul_assoc, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.mul_apply (M := Z * _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_add _ _ hne]
  · simp only [Matrix.of_apply]
    rw [hblock w hw, hblock w' hw', show o w' * incidenceSign w'.1 t.1 =
      -(o w * incidenceSign w.1 t.1) by linarith]
    simp only [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_sub, Matrix.sub_apply, smul_eq_mul]
    ring
  · intro u _ hu
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [coboundary_apply,
      incidenceSign_of_not_subset fun h => (honly u h).elim hu.1 hu.2, zero_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

end Orthogonal

/-- An entry of a matrix changed by blocks on both sides. -/
theorem blockRows_mul_mul_apply {ι κ n : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype n] [DecidableEq n] (B : ι → Matrix n n ℝ) (C : κ → Matrix n n ℝ)
    (M : Matrix (ι × n) (κ × n) ℝ) (p : ι) (q : κ) (i j : n) :
    (blockRows B * M * (blockRows C)ᵀ) (p, i) (q, j) =
      (B p * (Matrix.of fun a b => M (p, a) (q, b)) * (C q)ᵀ) i j := by
  rw [blockRows_transpose, mul_blockRows_column, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.submatrix_apply, blockRows_mul_row]
  rfl

/-- **The complex of a representation reduced along a tree and a cotree.**  Take an orientation
`o` of the tetrahedra, classes `P` at the vertices that are transported along the tree and `K` at
the tetrahedra that are transported across the cotree.  Let `u` give each kept edge, from `a e`
to `b e`, its loop, and `v` each kept triangle the loop from `src t` to `tgt t` across it.  The
torsion of the triangulation is that of the complex of the column of `v`, the transported
incidences and the row of `u`, which is a complex. -/
theorem value_eq_fourTermTorsion_loops
    (horth : ∀ x, (ρ x : Matrix (Fin r) (Fin r) ℝ)ᵀ * (ρ x : Matrix (Fin r) (Fin r) ℝ) = 1)
    (hdim : ∀ s ∈ faces T, s.card ≤ 4)
    (hdet : ∀ q, (laplacian (faces T) (twistRepresentation T ρ γ) q).det ≠ 0)
    (ho₁ : ∀ w, o w * o w = 1)
    (ho : ∀ (t : Face (faces T) 2) (w w' : Face (faces T) 3), w ≠ w' → t.1 ⊆ w.1 → t.1 ⊆ w'.1 →
      o w * incidenceSign w.1 t.1 + o w' * incidenceSign w'.1 t.1 = 0)
    {ε τ : Type} [Fintype ε] [DecidableEq ε] [Fintype τ] [DecidableEq τ]
    (v₀ : Face (faces T) 0) (par : Face (faces T) 0 → Face (faces T) 0)
    (rank : Face (faces T) 0 → ℕ) (hrank : ∀ v, v ≠ v₀ → rank (par v) < rank v)
    (eE : ε ⊕ {v // v ≠ v₀} ≃ Face (faces T) 1)
    (hedge : ∀ v : {v // v ≠ v₀}, (eE (Sum.inr v)).1 = v.1.1 ∪ (par v.1).1)
    (w₀ : Face (faces T) 3) (par' : Face (faces T) 3 → Face (faces T) 3)
    (rank' : Face (faces T) 3 → ℕ) (hrank' : ∀ w, w ≠ w₀ → rank' (par' w) < rank' w)
    (eT : τ ⊕ {w // w ≠ w₀} ≃ Face (faces T) 2)
    (htri : ∀ w : {w // w ≠ w₀}, (eT (Sum.inr w)).1 ⊆ w.1.1 ∧
      (eT (Sum.inr w)).1 ⊆ (par' w.1).1 ∧
      ∀ u : Face (faces T) 3, (eT (Sum.inr w)).1 ⊆ u.1 → u = w.1 ∨ u = par' w.1)
    (hP : ∀ (v : {v // v ≠ v₀}) (a b : Fin T.numVertices), v.1.1 = {a} → (par v.1).1 = {b} →
      P a = T.edgeLoop γ b a * P b)
    (hK : ∀ w : {w // w ≠ w₀}, ∃ c ∈ (eT (Sum.inr w)).1,
      faceLoop T γ K w.1 c = faceLoop T γ K (par' w.1) c)
    (a b : ε → Fin T.numVertices) (hab : ∀ e, (eE (Sum.inl e)).1 = {a e, b e})
    (u : FreeGroup ε →* Matrix (Fin r) (Fin r) ℝ)
    (hu : ∀ e, u (FreeGroup.of e) = repMatrix ρ ((P (b e))⁻¹ * T.edgeLoop γ (a e) (b e) * P (a e)))
    (src tgt : τ → Face (faces T) 3)
    (hst : ∀ t, (eT (Sum.inl t)).1 ⊆ (src t).1 ∧ (eT (Sum.inl t)).1 ⊆ (tgt t).1 ∧
      src t ≠ tgt t ∧
      ∀ w : Face (faces T) 3, (eT (Sum.inl t)).1 ⊆ w.1 → w = src t ∨ w = tgt t)
    (v : FreeGroup τ →* Matrix (Fin r) (Fin r) ℝ)
    (hv : ∀ t, ∃ c ∈ (eT (Sum.inl t)).1, v (FreeGroup.of t) =
      repMatrix ρ (faceLoop T γ K (tgt t) c * (faceLoop T γ K (src t) c)⁻¹)) :
    value (k := 0) (faces T) (twistRepresentation T ρ γ) 0 = fourTermTorsion (foxColumn v)
        (Matrix.of fun (p : ε × Fin r) (q : τ × Fin r) => transportBlock T ρ γ K P o
          (eE (Sum.inl p.1)) (eT (Sum.inl q.1)) (tgt q.1) (a p.1) p.2 q.2)
        (Matrix.of fun i (p : ε × Fin r) => (u (FreeGroup.of p.1) - 1) i p.2) ∧
      (Matrix.of fun (p : ε × Fin r) (q : τ × Fin r) => transportBlock T ρ γ K P o
          (eE (Sum.inl p.1)) (eT (Sum.inl q.1)) (tgt q.1) (a p.1) p.2 q.2) * foxColumn v = 0 ∧
      (Matrix.of fun i (p : ε × Fin r) => (u (FreeGroup.of p.1) - 1) i p.2) *
        (Matrix.of fun (p : ε × Fin r) (q : τ × Fin r) => transportBlock T ρ γ K P o
          (eE (Sum.inl p.1)) (eT (Sum.inl q.1)) (tgt q.1) (a p.1) p.2 q.2) = 0 := by
  have hR : ∀ x, (repMatrix ρ x)ᵀ * repMatrix ρ x = 1 := horth
  have hRt := repMatrix_inv horth
  set Z₀ := (repMatrix ρ (P (v₀.1.min' (nonempty_face v₀))))ᵀ with hZ₀
  set Z₃ := o w₀ • (repMatrix ρ (K w₀))ᵀ with hZ₃
  set Xt : Matrix (Face (faces T) 0 × Fin r) (Fin r) ℝ := Matrix.of fun x l =>
    (repMatrix ρ (P (x.1.1.min' (nonempty_face x.1))) * Z₀) x.2 l with hXt
  set Yt : Matrix (Fin r) (Face (faces T) 3 × Fin r) ℝ := Matrix.of fun l x =>
    (Z₃ * (o x.1 • repMatrix ρ (K x.1))) l x.2 with hYt
  have hX₀ : ∀ i j, Xt (v₀, i) j = (1 : Matrix (Fin r) (Fin r) ℝ) i j := fun i j => by
    show (repMatrix ρ (P (v₀.1.min' (nonempty_face v₀))) * Z₀) i j = _
    rw [hZ₀, mul_eq_one_comm.1 (hR _)]
  have hY₀ : ∀ i j, Yt i (w₀, j) = (1 : Matrix (Fin r) (Fin r) ℝ) i j := fun i j => by
    show (Z₃ * (o w₀ • repMatrix ρ (K w₀))) i j = _
    rw [hZ₃, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ho₁, one_smul, hR]
  have hX : ∀ x i j, (coboundary (faces T) (twistRepresentation T ρ γ) 1 0 * Xt)
      (eE (Sum.inr x), i) j = 0 := fun x i j => by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 x.1.2.2
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (par x.1).2.2
    rw [hXt, coboundary_mul_vertexTransport horth Z₀ _ (a := y) (b := z)
      (by rw [hedge, hy, hz, ← Finset.insert_eq]), ← hP x y z hy hz]
    simp
  have hY : ∀ w i j, (Yt * coboundary (faces T) (twistRepresentation T ρ γ) 3 2) i
      (eT (Sum.inr w), j) = 0 := fun w i j => by
    have hne : w.1 ≠ par' w.1 := fun e => (hrank' w.1 w.2).ne (congrArg rank' e.symm)
    obtain ⟨c, hc, hKc⟩ := hK w
    have hm := Finset.min'_mem _ (nonempty_face (eT (Sum.inr w)))
    rw [hYt, tetTransport_mul_coboundary horth Z₃ _ (htri w).1 (htri w).2.1 hne (htri w).2.2
      (ho _ _ _ hne (htri w).1 (htri w).2.1),
      ← faceLoop_mul ((htri w).1 hm) ((htri w).1 hc),
      ← faceLoop_mul ((htri w).2.1 hm) ((htri w).2.1 hc), hKc]
    simp
  have hd := coboundary_mul_coboundary_twistRepresentation T ρ γ
  rw [value_eq_fourTermTorsion_trees (faces T) (twistRepresentation T ρ γ) hdim hd hdet
    (fun s _ s' _ _ => transpose_twistRepresentation_mul horth s s') v₀ par rank hrank eE hedge
    w₀ par' rank' hrank' eT (fun w => ⟨(htri w).1, (htri w).2.2⟩) Xt Yt hX₀ hX hY₀ hY,
    ← fourTermTorsion_transpose]
  let CE : ε → Matrix (Fin r) (Fin r) ℝ := fun e => -incidenceSign (eE (Sum.inl e)).1 {a e} •
    (repMatrix ρ (T.edgeLoop γ (a e) ((eE (Sum.inl e)).1.min' (nonempty_face _))) *
      repMatrix ρ (P (a e)))
  let CT : τ → Matrix (Fin r) (Fin r) ℝ := fun t =>
    (o (src t) * incidenceSign (src t).1 (eT (Sum.inl t)).1) • (repMatrix ρ
      (faceLoop T γ K (tgt t) ((eT (Sum.inl t)).1.min' (nonempty_face _))))ᵀ
  have hscal : ∀ (s : ℝ) (M : Matrix (Fin r) (Fin r) ℝ), s * s = 1 → Mᵀ * M = 1 →
      (s • M)ᵀ * (s • M) = 1 := fun s M hs hM => by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, hM, one_smul]
  have hsa : ∀ e, incidenceSign (eE (Sum.inl e)).1 {a e} *
      incidenceSign (eE (Sum.inl e)).1 {a e} = 1 := fun e =>
    incidenceSign_sq (by simp [hab e]) (by rw [(eE (Sum.inl e)).2.2, Finset.card_singleton])
  have hCE : ∀ e, (CE e)ᵀ * CE e = 1 := fun e => hscal _ _ (by rw [neg_mul_neg, hsa]) (by
    rw [← _root_.map_mul, hR])
  have hst' : ∀ t, incidenceSign (src t).1 (eT (Sum.inl t)).1 *
      incidenceSign (src t).1 (eT (Sum.inl t)).1 = 1 := fun t =>
    incidenceSign_sq (hst t).1 (by rw [(src t).2.2, (eT (Sum.inl t)).2.2])
  have hCT : ∀ t, (CT t)ᵀ * CT t = 1 := fun t => hscal _ _
    (by rw [mul_mul_mul_comm, ho₁, hst', one_mul]) (by
      rw [transpose_transpose]
      exact mul_eq_one_comm.1 (hR _))
  refine fourTermTorsion_blockRows (A := Z₃) (D := Z₀ᵀ) (B := CT) (C := CE)
    (hscal _ _ (ho₁ _) (by rw [transpose_transpose]; exact mul_eq_one_comm.1 (hR _)))
    (by rw [transpose_transpose, hZ₀, transpose_transpose]; exact hR _) hCT hCE ?_ ?_ ?_ ?_ ?_
  · rw [transpose_submatrix, transpose_submatrix,
      submatrix_mul_kept eT _ _ _ (fun x i j => hY x j i), ← transpose_mul, Matrix.mul_assoc,
      hd 1, Matrix.mul_zero, transpose_zero, submatrix_zero]
    rfl
  · rw [← transpose_mul, submatrix_mul_kept eE _ _ _ hX, ← Matrix.mul_assoc, hd 0,
      Matrix.zero_mul, submatrix_zero]
    exact transpose_zero
  · ext ⟨t, i⟩ j
    obtain ⟨c, hc, hvc⟩ := hv t
    have hm := Finset.min'_mem _ (nonempty_face (eT (Sum.inl t)))
    rw [Matrix.mul_assoc, blockRows_mul_row]
    have e : (foxColumn v * Z₃ᵀ).submatrix (Prod.mk t) id = (v (FreeGroup.of t) - 1) * Z₃ᵀ := rfl
    rw [e, hvc, faceLoop_mul_inv (hst t).2.1 (hst t).1 hc hm, Matrix.transpose_apply,
      Matrix.submatrix_apply, hYt]
    set m := (eT (Sum.inl t)).1.min' (nonempty_face _) with hm'
    have key : Z₃ * ((o (src t) * incidenceSign (src t).1 (eT (Sum.inl t)).1) •
          (repMatrix ρ (faceLoop T γ K (src t) m) - repMatrix ρ (faceLoop T γ K (tgt t) m))) =
        (CT t * ((repMatrix ρ (faceLoop T γ K (tgt t) m * (faceLoop T γ K (src t) m)⁻¹) - 1) *
          Z₃ᵀ))ᵀ := by
      simp only [CT, ← hm', _root_.map_mul, hRt, transpose_mul, transpose_sub, transpose_smul,
        transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_sub, Matrix.mul_assoc, hR]
    exact (tetTransport_mul_coboundary horth Z₃ _ (hst t).1 (hst t).2.1 (hst t).2.2.1
      (hst t).2.2.2 (ho _ _ _ (hst t).2.2.1 (hst t).1 (hst t).2.1) j i).trans
        ((congrFun (congrFun key j) i).trans rfl)
  · ext ⟨e, i⟩ ⟨t, j⟩
    rw [blockRows_mul_mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, coboundary_apply]
    set m := (eT (Sum.inl t)).1.min' (nonempty_face _) with hm
    set me := (eE (Sum.inl e)).1.min' (nonempty_face _) with hme
    by_cases hsub : (eE (Sum.inl e)).1 ⊆ (eT (Sum.inl t)).1
    swap
    · have e0 : (Matrix.of fun x y => transportBlock T ρ γ K P o (eE (Sum.inl e))
          (eT (Sum.inl t)) (tgt t) (a e) x y) = 0 := by
        ext x y
        simp [transportBlock, incidenceSign_of_not_subset hsub]
      simp [e0, incidenceSign_of_not_subset hsub]
    have hae : a e ∈ (eE (Sum.inl e)).1 := by simp [hab e]
    have hmw := (hst t).2.1 (Finset.min'_mem _ (nonempty_face (eT (Sum.inl t))))
    have hgroup : T.edgeLoop γ (a e) me * P (a e) * (faceLoop T γ K (tgt t) (a e) * P (a e))⁻¹ *
        faceLoop T γ K (tgt t) m = T.edgeLoop γ m me := by
      rw [← T.edgeLoop_mul γ (mem_faces.1 (eT (Sum.inl t)).2.1)
          (Finset.min'_mem _ (nonempty_face _)) (hsub hae)
          (hsub (Finset.min'_mem _ (nonempty_face _))),
        ← faceLoop_mul hmw ((hst t).2.1 (hsub hae)), _root_.mul_inv_rev]
      group
      rfl
    have hsign := ho _ _ _ (hst t).2.2.1 (hst t).1 (hst t).2.1
    have hg : twistRepresentation T ρ γ (eE (Sum.inl e)).1 (eT (Sum.inl t)).1 =
        (repMatrix ρ (T.edgeLoop γ m me))ᵀ :=
      dif_pos ⟨nonempty_face _, nonempty_face _⟩
    refine (show _ = ((incidenceSign (eT (Sum.inl t)).1 (eE (Sum.inl e)).1) •
      repMatrix ρ (T.edgeLoop γ m me)) i j from ?_).trans (congrFun (congrFun ?_ i) j)
    · simp [hg]
    have hW : (Matrix.of fun x y => transportBlock T ρ γ K P o (eE (Sum.inl e))
        (eT (Sum.inl t)) (tgt t) (a e) x y) = transportBlock T ρ γ K P o (eE (Sum.inl e))
        (eT (Sum.inl t)) (tgt t) (a e) := rfl
    simp only [Matrix.of_apply]
    rw [hW]
    simp only [CE, CT, transportBlock, ← hm, ← hme, transpose_smul, transpose_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← _root_.map_mul, hgroup]
    congr 1
    linear_combination (incidenceSign (eT (Sum.inl t)).1 (eE (Sum.inl e)).1 *
        incidenceSign (eE (Sum.inl e)).1 {a e} * incidenceSign (eE (Sum.inl e)).1 {a e} *
        (o (src t) * incidenceSign (src t).1 (eT (Sum.inl t)).1)) * hsign -
      (incidenceSign (eT (Sum.inl t)).1 (eE (Sum.inl e)).1 * o (src t) * o (src t) *
        incidenceSign (src t).1 (eT (Sum.inl t)).1 * incidenceSign (src t).1 (eT (Sum.inl t)).1) *
        hsa e - (incidenceSign (eT (Sum.inl t)).1 (eE (Sum.inl e)).1 * o (src t) * o (src t)) *
        hst' t - incidenceSign (eT (Sum.inl t)).1 (eE (Sum.inl e)).1 * ho₁ (src t)
  · ext i ⟨e, j⟩
    rw [blockRows_transpose, mul_blockRows_column]
    have e' : (Z₀ᵀ * Matrix.of fun k (p : ε × Fin r) =>
          (u (FreeGroup.of p.1) - 1) k p.2).submatrix id (Prod.mk e) =
        Z₀ᵀ * (u (FreeGroup.of e) - 1) := rfl
    rw [e', Matrix.transpose_apply, Matrix.submatrix_apply, hXt, hu]
    have hinv : ((P (b e))⁻¹ * T.edgeLoop γ (a e) (b e) * P (a e))⁻¹ =
        (P (a e))⁻¹ * (T.edgeLoop γ (b e) (a e) * P (b e)) := by
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, T.edgeLoop_inv γ (hab e ▸ mem_faces.1
        (eE (Sum.inl e)).2.1)]
    set me := (eE (Sum.inl e)).1.min' (nonempty_face _) with hme
    have key : incidenceSign (eE (Sum.inl e)).1 {a e} •
          (repMatrix ρ (T.edgeLoop γ (a e) me) *
            (repMatrix ρ (P (a e)) - repMatrix ρ (T.edgeLoop γ (b e) (a e) * P (b e))) * Z₀) =
        (Z₀ᵀ * (repMatrix ρ ((P (b e))⁻¹ * T.edgeLoop γ (a e) (b e) * P (a e)) - 1) *
          (CE e)ᵀ)ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, transpose_sub,
        transpose_one, ← hRt, hinv, _root_.map_mul _ (P (a e))⁻¹, hRt]
      have hcancel : ∀ M : Matrix (Fin r) (Fin r) ℝ,
          repMatrix ρ (P (a e)) * ((repMatrix ρ (P (a e)))ᵀ * M) = M := fun M => by
        rw [← Matrix.mul_assoc, mul_eq_one_comm.1 (hR _), Matrix.one_mul]
      simp only [CE, ← hme, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul,
        Matrix.smul_mul, smul_sub, neg_smul, sub_neg_eq_add, Matrix.mul_assoc, hcancel]
      abel
    exact (coboundary_mul_vertexTransport horth Z₀ _ (hab e) j i).trans
      ((congrFun (congrFun key j) i).trans rfl)

end Gauge.SplittingTorsion
