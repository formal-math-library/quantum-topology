import Canon.Lemmas.Links2.Proofs.Subfactor.BiunitarySquare
import Canon.Lemmas.Links2.Proofs.Subfactor.SquareNames
import Canon.Published2.PrincipalGraphPair.Perron

/-!
# Squares of graphs with depths and pairs of principal graphs

The proofs that a pair of principal graphs determines its subfactor start from the four graphs of
the pair, given by tables: `SmallIndexSubfactors.GradedSquare`. This file says when such a square is
the official 4-partite graph of a pair, and gives a test of it by tables.

## Main definitions and results

* `Published2.Links.SmallIndexSubfactors.IsFourPartiteGraph`: a square is the 4-partite graph of a
  pair.
* `Published2.Links.SmallIndexSubfactors.isFourPartiteGraph_perron`: the test.
* `Published2.Links.SmallIndexSubfactors.IsFourPartiteGraph.swap`: the dual pair.
-/

open SmallIndexSubfactors Published2.Paragroup Published2.PointedGraph

namespace Published2.Links.SmallIndexSubfactors

open BiunitarySquare

variable {X Y Z U V W : Type}

/-- The square `S` with depths is the 4-partite graph `Γ` of the pair `P` of principal graphs, for
some weights: the bijections `e` and `f` of the vertices keep edges, weights, depths and base
vertices. -/
structure IsFourPartiteGraph (S : GradedSquare X Y Z U) (P : PrincipalGraphPair V W)
    (Γ : FourGraphs V W) (e : X ⊕ Y ≃ V) (f : Z ⊕ U ≃ W) : Prop
    extends SquareNames.AreGraphsOf Γ S.toSquare e f where
  /-- The four graphs are those of the pair. -/
  exists_eq_fourGraphs : ∃ d hd, Γ = P.fourGraphs d hd
  /-- The depths of the principal graph. -/
  depth_principal : ∀ v, depth P.principal (e v) = (Sum.elim S.dX S.dY v : ℕ)
  /-- The depths of the dual principal graph. -/
  depth_dualPrincipal : ∀ w, depth P.dualPrincipal (f w) = (Sum.elim S.dZ S.dU w : ℕ)
  /-- The base vertex of the principal graph. -/
  base_principal : P.principal.base = e (.inl S.x₀)
  /-- The base vertex of the dual principal graph. -/
  base_dualPrincipal : P.dualPrincipal.base = f (.inr S.u₀)

section Test

variable {G : PointedGraph V} {e : X ⊕ Y ≃ V} {r : X → Y → Bool}

/-- A table of depths is the depth when it vanishes at the base vertex, changes by one along every
edge and drops by one along some edge from every other vertex. -/
private theorem depth_apply (adj : ∀ v v', G.adj (e v) (e v') = edges r v v') {dX : X → ℕ}
    {dY : Y → ℕ} (dist : ∀ x y, r x y → dX x = dY y + 1 ∨ dY y = dX x + 1) {b : X ⊕ Y}
    (base : G.base = e b) (h0 : Sum.elim dX dY b = 0)
    (down : ∀ v, v ≠ b → ∃ v', edges r v v' ≠ 0 ∧ Sum.elim dX dY v = Sum.elim dX dY v' + 1)
    (v : X ⊕ Y) : depth G (e v) = (Sum.elim dX dY v : ℕ) := by
  have h : IsLevel G fun v => Sum.elim dX dY (e.symm v) := by
    refine ⟨by rw [base, e.symm_apply_apply, h0], fun v v' h => ?_, fun v hv => ?_⟩
    · obtain ⟨v, rfl⟩ := e.surjective v
      obtain ⟨v', rfl⟩ := e.surjective v'
      rw [adj] at h
      simp only [e.symm_apply_apply]
      rcases v with x | y <;> rcases v' with x' | y' <;> simp only [edges, ne_eq] at h
      · exact (h trivial).elim
      · exact dist x y' (by by_contra hc; simp_all)
      · exact (dist x' y (by by_contra hc; simp_all)).symm
      · exact (h trivial).elim
    · obtain ⟨v, rfl⟩ := e.surjective v
      obtain ⟨v', h, h'⟩ := down v fun hb => hv (by rw [hb, base])
      exact ⟨e v', by rwa [adj], by simpa using h'⟩
  simpa using h.depth_eq (e v)

/-- A table of weights is the Perron–Frobenius vector when it is a positive eigenvector with the
value `1` at the base vertex. -/
private theorem perronVector_apply [Fintype X] [Fintype Y] [Fintype V] (hG : G.IsConnected)
    (adj : ∀ v v', G.adj (e v) (e v') = edges r v v') {wX : X → ℝ} {wY : Y → ℝ}
    (hX : ∀ x, 0 < wX x) (hY : ∀ y, 0 < wY y) {δ : ℝ}
    (eX : ∀ x, ∑ y, (if r x y then wY y else 0) = δ * wX x)
    (eY : ∀ y, ∑ x, (if r x y then wX x else 0) = δ * wY y) {b : X ⊕ Y} (base : G.base = e b)
    (h1 : Sum.elim wX wY b = 1) (v : X ⊕ Y) : perronVector G hG (e v) = Sum.elim wX wY v := by
  refine (congrFun (perronVector_eq (δ := δ) hG (d := fun v => Sum.elim wX wY (e.symm v))
    (fun v => ?_) (by rw [base, e.symm_apply_apply, h1]) fun v => ?_) _).trans
      (by rw [e.symm_apply_apply])
  · rcases e.symm v with x | y
    exacts [hX x, hY y]
  · obtain ⟨v, rfl⟩ := e.surjective v
    rw [← e.sum_comp]
    simp only [adj, e.symm_apply_apply, Fintype.sum_sum_type]
    rcases v with x | y
    · simp only [edges, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr,
        Sum.elim_inl, ← eX]
      exact Finset.sum_congr rfl fun y _ => by cases r x y <;> simp
    · simp only [edges, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Sum.elim_inr,
        Sum.elim_inl, ← eY]
      exact Finset.sum_congr rfl fun x _ => by cases r x y <;> simp

variable {S : GradedSquare X Y Z U} {P : PrincipalGraphPair V W} {f : Z ⊕ U ≃ W}

/-- **A test by tables.** The square `S` is the 4-partite graph of the pair `P` with the dimensions
as weights when its tables of edges are those of the pair, some edge leads one step back from every
vertex other than the base, and its weights are eigenvectors with the value `1` at the bases. -/
theorem isFourPartiteGraph_perron [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    [Fintype W] (upper : ∀ v v', P.principal.adj (e v) (e v') = edges S.top v v')
    (lower : ∀ w w', P.dualPrincipal.adj (f w) (f w') = edges S.bottom w w')
    (left : ∀ x z, P.adj (P.dual (.inl (e (.inl x)))) (P.dual (.inr (f (.inl z)))) =
      (S.left x z).toNat)
    (right : ∀ y u, P.adj (P.dual (.inl (e (.inr y)))) (P.dual (.inr (f (.inr u)))) =
      (S.right y u).toNat)
    (base : P.principal.base = e (.inl S.x₀)) (base' : P.dualPrincipal.base = f (.inr S.u₀))
    (down : ∀ v, v ≠ .inl S.x₀ → ∃ v', edges S.top v v' ≠ 0 ∧
      Sum.elim S.dX S.dY v = Sum.elim S.dX S.dY v' + 1)
    (down' : ∀ w, w ≠ .inr S.u₀ → ∃ w', edges S.bottom w w' ≠ 0 ∧
      Sum.elim S.dZ S.dU w = Sum.elim S.dZ S.dU w' + 1)
    {δ δ' : ℝ} (eX : ∀ x, ∑ y, (if S.top x y then S.wY y else 0) = δ * S.wX x)
    (eY : ∀ y, ∑ x, (if S.top x y then S.wX x else 0) = δ * S.wY y)
    (eZ : ∀ z, ∑ u, (if S.bottom z u then S.wU u else 0) = δ' * S.wZ z)
    (eU : ∀ u, ∑ z, (if S.bottom z u then S.wZ z else 0) = δ' * S.wU u)
    (hx : S.wX S.x₀ = 1) (hu : S.wU S.u₀ = 1) :
    IsFourPartiteGraph S P P.perronFourGraphs e f := by
  have depth_principal :=
    depth_apply upper (fun x y h => (S.dist_top x y h).symm) base S.dX_base down
  have depth_dualPrincipal := depth_apply lower S.dist_bottom base' S.dU_base down'
  refine ⟨⟨fun v => Bool.eq_iff_iff.2 ((SquareNames.upper_side_iff P _ _).trans ?_),
    fun w => Bool.eq_iff_iff.2 ((SquareNames.lower_side_iff P _ _).trans ?_),
    fun x y => upper (.inl x) (.inr y), fun z u => lower (.inl z) (.inr u),
    fun x z => (P.card_edge_fourGraphs _ _ _).trans (left x z),
    fun y u => (P.card_edge_fourGraphs _ _ _).trans (right y u),
    perronVector_apply P.isConnected_principal upper S.wX_pos S.wY_pos eX eY base hx,
    perronVector_apply P.isConnected_dualPrincipal lower S.wZ_pos S.wU_pos eZ eU base' hu⟩,
    ⟨_, _, rfl⟩, depth_principal, depth_dualPrincipal, base, base'⟩
  · simp only [oddVertices, Set.mem_ofPred_eq, depth_principal, Nat.cast_inj, exists_eq_right',
      Nat.odd_iff]
    rcases v with x | y
    · simp [S.even_dX]
    · simp [S.odd_dY]
  · simp only [evenVertices, Set.mem_ofPred_eq, depth_dualPrincipal, Nat.cast_inj, exists_eq_right',
      Nat.even_iff]
    rcases w with z | u
    · simp [S.odd_dZ]
    · simp [S.even_dU]

end Test

/-- **The dual pair.** Exchanging the two rows of the square gives the 4-partite graph of the dual
pair, with the same weights. -/
theorem IsFourPartiteGraph.swap {S : GradedSquare X Y Z U} {P : PrincipalGraphPair V W}
    {d : V ⊕ W → ℝ} {hd : ∀ x, 0 < d x} {e : X ⊕ Y ≃ V} {f : Z ⊕ U ≃ W}
    (h : IsFourPartiteGraph S P (P.fourGraphs d hd) e f)
    (hl : ∀ x z, S.left x z → S.dZ z ≤ S.dX x + 1) (hr : ∀ y u, S.right y u → S.dU u ≤ S.dY y + 1) :
    IsFourPartiteGraph (S.swap hl hr) P.swap
      (P.swap.fourGraphs (fun x => d x.swap) fun x => hd x.swap) ((Equiv.sumComm _ _).trans f)
      ((Equiv.sumComm _ _).trans e) where
  toAreGraphsOf := h.toAreGraphsOf.swap hl hr
  exists_eq_fourGraphs := ⟨_, _, rfl⟩
  depth_principal v := (h.depth_dualPrincipal v.swap).trans (by rcases v with _ | _ <;> rfl)
  depth_dualPrincipal w := (h.depth_principal w.swap).trans (by rcases w with _ | _ <;> rfl)
  base_principal := h.base_dualPrincipal
  base_dualPrincipal := h.base_principal

end Published2.Links.SmallIndexSubfactors
