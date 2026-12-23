import Canon.Lemmas.Subfactor.Connection.Flat

/-!
# Parallel transport on a graph

A unitary matrix `u a b` for every edge of a string graph, inverse to the matrix `u b a` of the
edge read backwards, is a biunitary connection of the graph to itself: every vertex carries a copy
of `ℂ²`, and the vertical edges are the basis vectors of these copies. The flat fields into a
connection that is framed in this way by a finite set are the parallel sections.

## Main definitions

* `FurtherTheorems.IndexFour.Transport`: unitary matrices on the edges of a graph.
* `FurtherTheorems.IndexFour.Transport.conn`: the connection.
* `FurtherTheorems.IndexFour.Frame`: a connection with one vertical edge for every vertex and every
  label.

## Main results

* `FurtherTheorems.IndexFour.Frame.flatEquiv`: flat fields are parallel sections.
-/

open Matrix Subfactor
open scoped ComplexConjugate

namespace FurtherTheorems.IndexFour

variable {K : StringGraph}

/-- A unitary matrix of size two on every edge of a graph, with the inverse matrix on the edge read
backwards. -/
structure Transport (K : StringGraph) where
  /-- The matrix of an edge. -/
  u : K.V → K.V → Matrix (Fin 2) (Fin 2) ℂ
  /-- The matrix of an edge read backwards is the adjoint. -/
  symm : ∀ a b, K.adj a b → u b a = (u a b)ᴴ
  /-- The matrices are unitary. -/
  unitary : ∀ a b, K.adj a b → u a b * (u a b)ᴴ = 1

namespace Transport

variable (T : Transport K)

/-- The matrix of an edge is unitary on the other side as well. -/
theorem unitary' {a b : K.V} (h : K.adj a b) : (T.u a b)ᴴ * T.u a b = 1 := by
  have := T.unitary b a (K.adj_symm h)
  rwa [T.symm a b h, conjTranspose_conjTranspose] at this

/-- The connection of a parallel transport: the vertical edges are the vectors of the standard bases
at the vertices, the cells the entries of the matrices. -/
@[reducible] def conn : Connection K K where
  E := K.V × Fin 2
  s := Prod.fst
  t := Prod.fst
  start_iff _ := Iff.rfl
  W e e' := if K.adj e.1 e'.1 then T.u e.1 e'.1 e.2 e'.2 else 0
  W_eq_zero e e' h := if_neg fun h' => h ⟨h', h'⟩
  unitary_left := by
    rintro ⟨a, i⟩ ⟨a', i'⟩ d rfl h -
    replace h : K.adj a d := h
    have key := congrFun (congrFun (T.unitary a d h) i) i'
    rw [mul_apply] at key
    rw [Fintype.sum_prod_type, Finset.sum_eq_single d (fun b _ hb => by simp [hb])
      (fun hd => absurd (Finset.mem_univ _) hd)]
    simp only [if_true, if_pos h]
    refine key.trans ?_
    rw [one_apply]
    exact if_congr (by simp) rfl rfl
  unitary_right := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ a rfl h -
    replace h : K.adj a b := h
    have key := congrFun (congrFun (T.unitary' h) i) i'
    rw [mul_apply] at key
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a (fun b _ hb => by simp [hb])
      (fun hd => absurd (Finset.mem_univ _) hd)]
    simp only [if_true, if_pos h]
    refine key.trans ?_
    rw [one_apply]
    exact if_congr (by simp) rfl rfl
  flip e e' := by
    rw [mul_comm (K.μ e'.1), div_self (mul_pos (K.μ_pos _) (K.μ_pos _)).ne', Real.sqrt_one,
      Complex.ofReal_one, one_mul]
    by_cases h : K.adj e.1 e'.1
    · rw [if_pos h, if_pos (K.adj_symm h), T.symm _ _ h, conjTranspose_apply]
      rfl
    · rw [if_neg h, if_neg fun h' => h (K.adj_symm h'), map_zero]
  dim := 2
  dim_pos := two_pos
  sum_μ_t a := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a (fun b _ hb => by simp [hb])
      (fun hd => absurd (Finset.mem_univ _) hd)]
    simp
  sum_μ_s a := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a (fun b _ hb => by simp [hb])
      (fun hd => absurd (Finset.mem_univ _) hd)]
    simp
  β_eq := rfl

end Transport

/-! ### Framed connections -/

/-- A framing of a connection of a graph to itself by a set `I` of labels: for every vertex and
every label there is one vertical edge, from this vertex to itself, and there are no others. -/
structure Frame (δ : Connection K K) (I : Type*) where
  /-- The vertical edge of a vertex and a label. -/
  edge : K.V × I ≃ δ.E
  /-- The edge starts at its vertex. -/
  s_edge : ∀ p, δ.s (edge p) = p.1
  /-- The edge ends at its vertex. -/
  t_edge : ∀ p, δ.t (edge p) = p.1

namespace Frame

variable {γ δ : Connection K K} {I J : Type*}

/-- The cells between two vertices as a matrix. -/
def mat (F : Frame δ I) (a b : K.V) : Matrix I I ℂ :=
  of fun i j => δ.W (F.edge (a, i)) (F.edge (b, j))

/-- The framing of the identity connection. -/
def one (K : StringGraph) : Frame (Connection.one K) Unit where
  edge := Equiv.prodPUnit K.V
  s_edge _ := rfl
  t_edge _ := rfl

/-- The framing of a conjugate. -/
def dual (F : Frame δ I) : Frame δ.dual I where
  edge := F.edge
  s_edge := F.t_edge
  t_edge := F.s_edge

/-- The framing of a product. -/
def comp (F : Frame γ I) (G : Frame δ J) : Frame (γ.comp δ) (I × J) where
  edge :=
    { toFun := fun p => ⟨(F.edge (p.1, p.2.1), G.edge (p.1, p.2.2)),
        (F.t_edge (p.1, p.2.1)).trans (G.s_edge (p.1, p.2.2)).symm⟩
      invFun := fun q => ((F.edge.symm q.1.1).1, (F.edge.symm q.1.1).2, (G.edge.symm q.1.2).2)
      left_inv := fun p => by simp
      right_inv := fun q => by
        have h : (G.edge.symm q.1.2).1 = (F.edge.symm q.1.1).1 := by
          rw [← G.s_edge, ← F.t_edge, G.edge.apply_symm_apply, F.edge.apply_symm_apply]
          exact q.2.symm
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact F.edge.apply_symm_apply _
        · dsimp only
          rw [← h]
          exact G.edge.apply_symm_apply _ }
  s_edge _ := F.s_edge _
  t_edge _ := G.t_edge _

variable [Fintype I]

/-- The parallel sections of a framed connection: vectors at the vertices that the cells carry to
each other. -/
def parallel (F : Frame δ I) : Submodule ℂ (K.V → I → ℂ) where
  carrier := {x | ∀ a b, K.adj a b → x a = F.mat a b *ᵥ x b}
  add_mem' hx hy a b h := by
    rw [Pi.add_apply, Pi.add_apply, mulVec_add, ← hx a b h, ← hy a b h]
  zero_mem' _ _ _ := by simp
  smul_mem' c x hx a b h := by rw [Pi.smul_apply, Pi.smul_apply, mulVec_smul, ← hx a b h]

/-- A flat field into a framed connection, entry by entry. -/
theorem mem_flat_iff (F : Frame δ I) (c : Matrix δ.E K.V ℂ) :
    c ∈ Connection.Flat (Connection.one K) δ ↔
      (∀ a i v, a ≠ v → c (F.edge (a, i)) v = 0) ∧
        (fun a i => c (F.edge (a, i)) a) ∈ F.parallel := by
  have hsupp : (∀ f v, ¬ (δ.s f = v ∧ δ.t f = v) → c f v = 0) ↔
      ∀ a i v, a ≠ v → c (F.edge (a, i)) v = 0 := by
    refine ⟨fun h a i v hav => h _ _ fun h' => hav ((F.s_edge (a, i)).symm.trans h'.1),
      fun h f v hf => ?_⟩
    obtain ⟨⟨a, i⟩, rfl⟩ := F.edge.surjective f
    exact h a i v fun hav => hf ⟨(F.s_edge (a, i)).trans hav, (F.t_edge (a, i)).trans hav⟩
  refine (and_congr_left' hsupp).trans (and_congr_right fun h0 => ?_)
  have hleft : ∀ a i b, (c * of (Connection.one K).W) (F.edge (a, i)) b =
      if K.adj a b then c (F.edge (a, i)) a else 0 := fun a i b => by
    rw [mul_apply, Finset.sum_eq_single a (fun v _ hv => by rw [h0 a i v hv.symm, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), of_apply, mul_ite, mul_one, mul_zero]
  have hright : ∀ a i b, (of δ.W * c) (F.edge (a, i)) b =
      (F.mat a b *ᵥ fun j => c (F.edge (b, j)) b) i := fun a i b => by
    rw [mul_apply, ← F.edge.sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single b (fun v _ hv => Finset.sum_eq_zero fun j _ => by
        rw [h0 v j b hv, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    rfl
  have hzero : ∀ a b, ¬ K.adj a b → F.mat a b = 0 := fun a b h => by
    ext i j
    refine δ.W_eq_zero _ _ fun h' => h ?_
    have := h'.1
    rwa [F.s_edge, F.s_edge] at this
  constructor
  · intro h a b hab
    funext i
    have := congrFun (congrFun h (F.edge (a, i))) b
    rwa [hleft, hright, if_pos hab] at this
  · intro h
    ext f b
    obtain ⟨⟨a, i⟩, rfl⟩ := F.edge.surjective f
    rw [hleft, hright]
    split_ifs with hab
    · exact congrFun (h a b hab) i
    · rw [hzero a b hab, zero_mulVec]
      rfl

/-- **The flat fields from the identity connection into a framed connection are its parallel
sections.** -/
noncomputable def flatEquiv (F : Frame δ I) :
    Connection.Flat (Connection.one K) δ ≃ₗ[ℂ] F.parallel where
  toFun c := ⟨fun a i => c.1 (F.edge (a, i)) a, ((F.mem_flat_iff c.1).1 c.2).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨of fun f v => if (F.edge.symm f).1 = v then x.1 v (F.edge.symm f).2 else 0, by
    refine (F.mem_flat_iff _).2 ⟨fun a i v hav => ?_, ?_⟩
    · rw [of_apply, F.edge.symm_apply_apply, if_neg hav]
    · convert x.2 using 3 with a i
      rw [of_apply, F.edge.symm_apply_apply, if_pos rfl]⟩
  left_inv c := by
    refine Subtype.ext (Matrix.ext fun f v => ?_)
    obtain ⟨⟨a, i⟩, rfl⟩ := F.edge.surjective f
    change (if (F.edge.symm (F.edge (a, i))).1 = v then
      c.1 (F.edge (v, (F.edge.symm (F.edge (a, i))).2)) v else 0) = _
    rw [F.edge.symm_apply_apply]
    split_ifs with h
    · rw [← h]
    · exact (((F.mem_flat_iff c.1).1 c.2).1 a i v h).symm
  right_inv x := by
    refine Subtype.ext (funext fun a => funext fun i => ?_)
    change (if (F.edge.symm (F.edge (a, i))).1 = a then x.1 a (F.edge.symm (F.edge (a, i))).2
      else 0) = _
    rw [F.edge.symm_apply_apply, if_pos rfl]

end Frame

end FurtherTheorems.IndexFour
