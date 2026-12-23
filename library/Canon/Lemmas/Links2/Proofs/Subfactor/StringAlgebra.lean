import Canon.Lemmas.Links2.Paragroup.StringAlgebra
import Canon.Lemmas.Subfactor.StringAlgebra.Basic

/-!
# String algebras of finite graphs without multiple edges

`Subfactor.StringGraph` is a finite bipartite graph without multiple edges whose strings start at
the vertices of one side. It is the graph of `Published2.Paragroup.StringGraph` in which the vertex
`⋆` is joined to each vertex of that side by one edge. The algebras of the strings of one length,
with their matrix units and inclusions, and the string algebras are isomorphic.

## Main definitions and results

* `Published2.Links.StringAlgebra.official`: the official graph of a graph.
* `Published2.Links.StringAlgebra.exists_official_iff`: the official graphs that occur.
* `Published2.Links.StringAlgebra.pathEquiv`: the paths from `⋆`.
* `Published2.Links.StringAlgebra.levelEquiv`: the algebras of the strings of one length.
* `Published2.Links.StringAlgebra.levelEquiv_levelUnit`, `levelEquiv_inclSucc`: matrix units and
  inclusions.
* `Published2.Links.StringAlgebra.existsUnique_algEquiv`: the string algebras.
-/

open Matrix
open Published2.Paragroup (EdgeTo)

namespace Published2.Links.StringAlgebra

variable (K : Subfactor.StringGraph)

/-- The graph, with the number of edges between any two vertices. The side of the initial vertices
is `false`. -/
def graph : BipartiteMultigraph K.V where
  adj v w := if K.adj v w then 1 else 0
  adj_comm v w := if_congr ⟨K.adj_symm, K.adj_symm⟩ rfl rfl
  side v := !decide (K.start v)
  side_ne v w h := by
    have h' : K.adj v w := by
      by_contra h'
      exact h (if_neg h')
    have := K.start_iff_not h'
    by_cases hv : K.start v <;> by_cases hw : K.start w <;> simp_all

variable {K}

/-- The vertices of an edge are adjacent. -/
theorem adj_of_edgeTo {w : K.V} (e : EdgeTo (graph K) w) : K.adj e.source w := by
  by_contra h
  exact e.index.pos.ne' (if_neg h)

/-- The edge between two adjacent vertices. -/
def edgeTo {v w : K.V} (h : K.adj v w) : EdgeTo (graph K) w :=
  ⟨v, ⟨0, by simp [graph, h]⟩⟩

/-- There is at most one edge between two vertices. -/
theorem edgeTo_ext {w : K.V} {e f : EdgeTo (graph K) w} (h : e.source = f.source) : e = f := by
  obtain ⟨v, i⟩ := e
  obtain ⟨v', j⟩ := f
  subst h
  have : i.1 = j.1 := by
    have hi := i.2
    have hj := j.2
    simp only [graph] at hi hj
    split_ifs at hi hj <;> omega
  rw [Fin.ext this]

variable (K)

/-- The edges at a vertex are its neighbours. -/
def edgeEquiv (w : K.V) : EdgeTo (graph K) w ≃ {v // K.adj v w} where
  toFun e := ⟨e.source, adj_of_edgeTo e⟩
  invFun v := edgeTo v.2
  left_inv _ := edgeTo_ext rfl
  right_inv _ := rfl

/-- The official graph of a graph: the vertex `⋆` has one edge to every initial vertex. -/
def official [Nonempty K.V] : Paragroup.StringGraph K.V where
  graph := graph K
  Start v := PLift (K.start v)
  finite_start := inferInstance
  nonempty_start := by
    obtain ⟨v⟩ := ‹Nonempty K.V›
    obtain ⟨w, hw⟩ := K.exists_adj v
    by_cases hv : K.start v
    · exact ⟨v, ⟨hv⟩⟩
    · exact ⟨w, ⟨not_not.1 fun h => hv ((K.start_iff_not hw).2 h)⟩⟩
  finite_edge w := .of_equiv _ (edgeEquiv K w).symm
  weight := K.μ
  weight_pos := K.μ_pos
  eigenvalue := K.β
  eigenvalue_pos := K.β_pos
  sum_weight w := by
    rw [← K.sum_μ w, ← finsum_comp_equiv (edgeEquiv K w).symm, finsum_eq_sum_of_fintype,
      ← Finset.sum_filter, Finset.sum_subtype (p := fun v => K.adj v w) _ fun v => by
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ v)]
        exact ⟨K.adj_symm, K.adj_symm⟩]
    rfl

/-- **Which graphs occur.** An official graph is that of a finite graph without multiple edges whose
strings start at one side exactly when it has finitely many vertices, no multiple edges and at most
one edge from `⋆` to each vertex, and of two neighbours exactly one is joined to `⋆`. -/
theorem exists_official_iff {V : Type} (Γ : Paragroup.StringGraph V) :
    (∃ (K : Subfactor.StringGraph) (_ : Nonempty K.V) (e : K.V ≃ V),
      (∀ v w, Γ.graph.adj (e v) (e w) = (official K).graph.adj v w) ∧
      (∀ v, Nonempty (Γ.Start (e v) ≃ (official K).Start v)) ∧
      (∀ v, Γ.weight (e v) = (official K).weight v) ∧ Γ.eigenvalue = (official K).eigenvalue) ↔
    Finite V ∧ (∀ v w, Γ.graph.adj v w ≤ 1) ∧ (∀ v, Subsingleton (Γ.Start v)) ∧
      ∀ v w, Γ.graph.adj v w ≠ 0 → (Nonempty (Γ.Start v) ↔ ¬Nonempty (Γ.Start w)) := by
  constructor
  · rintro ⟨K, _, e, hadj, hstart, -, -⟩
    have hadj' : ∀ v w, Γ.graph.adj v w = if K.adj (e.symm v) (e.symm w) then 1 else 0 :=
      fun v w => by
        have := hadj (e.symm v) (e.symm w)
        rwa [e.apply_symm_apply, e.apply_symm_apply] at this
    have hstart' : ∀ v, Nonempty (Γ.Start v) ↔ K.start (e.symm v) := fun v => by
      obtain ⟨f⟩ := hstart (e.symm v)
      rw [e.apply_symm_apply] at f
      exact f.nonempty_congr.trans ⟨fun ⟨h⟩ => h.down, fun h => ⟨⟨h⟩⟩⟩
    refine ⟨.of_equiv _ e, fun v w => ?_, fun v => ?_, fun v w h => ?_⟩
    · rw [hadj']
      split_ifs <;> simp
    · obtain ⟨f⟩ := hstart (e.symm v)
      rw [e.apply_symm_apply] at f
      have : Subsingleton ((official K).Start (e.symm v)) :=
        inferInstanceAs (Subsingleton (PLift (K.start (e.symm v))))
      exact f.injective.subsingleton
    · rw [hstart', hstart']
      refine K.start_iff_not ?_
      by_contra h'
      exact h ((hadj' v w).trans (if_neg h'))
  · rintro ⟨_, hadj, hsub, hstart⟩
    classical
    let _ : Fintype V := Fintype.ofFinite V
    have h1 : ∀ v w, Γ.graph.adj v w = if Γ.graph.adj v w ≠ 0 then 1 else 0 := fun v w => by
      have := hadj v w
      split_ifs <;> omega
    let K : Subfactor.StringGraph :=
      { V := V
        adj := fun v w => Γ.graph.adj v w ≠ 0
        adj_symm := fun {v w} h => by rwa [Γ.graph.adj_comm w v]
        start := fun v => Nonempty (Γ.Start v)
        start_iff_not := fun {v w} => hstart v w
        μ := Γ.weight
        μ_pos := Γ.weight_pos
        β := Γ.eigenvalue
        β_pos := Γ.eigenvalue_pos
        sum_μ := fun v => by
          rw [← Γ.sum_weight v, Paragroup.finsum_edgeTo Γ.graph Γ.weight v Finset.univ
            fun w _ => Finset.mem_univ w]
          refine Finset.sum_congr rfl fun w _ => ?_
          obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.1 (hadj v w) <;> simp [h] }
    obtain ⟨v, s⟩ := Γ.nonempty_start
    refine ⟨K, ⟨v⟩, Equiv.refl V, h1, fun w => ?_, fun w => rfl, rfl⟩
    have := hsub w
    exact ⟨⟨fun s => ⟨⟨s⟩⟩, fun h => h.down.some, fun s => Subsingleton.elim _ _, fun _ => rfl⟩⟩

variable {K} [Nonempty K.V] {n : ℕ}

/-- The path of the graph `K` that a path from `⋆` runs through. -/
def ofPath : ∀ {n : ℕ} {v : K.V}, (official K).Path n v → {p : K.Path n // p.last = v}
  | _, v, .start s => ⟨⟨fun _ => v, s.down, fun i => i.elim0⟩, rfl⟩
  | _, w, .snoc e p => ⟨(ofPath p).1.snoc w ((ofPath p).2.symm ▸ adj_of_edgeTo e),
      Subfactor.StringGraph.Path.last_snoc _ _ _⟩

/-- The end of a path is adjacent to the vertex at which a further edge ends. -/
theorem adj_ofPath {w : K.V} (e : EdgeTo (official K).graph w) (p : (official K).Path n e.source) :
    K.adj (ofPath p).1.last w :=
  (ofPath p).2.symm ▸ adj_of_edgeTo e

/-- The path from `⋆` that runs through a path of the graph `K`. -/
def toPath : ∀ {n : ℕ} (p : K.Path n), (official K).Path n p.last
  | 0, p => .start ⟨p.2.1⟩
  | _ + 1, p => .snoc (edgeTo p.adj_init_last) (toPath p.init)

theorem ofPath_toPath : ∀ {n : ℕ} (p : K.Path n), (ofPath (toPath p)).1 = p
  | 0, p => Subfactor.StringGraph.Path.ext fun i => congrArg p.1 (Fin.fin_one_eq_zero i).symm
  | n + 1, p => by
    refine Subfactor.StringGraph.Path.eq_iff_init_last.2 ⟨?_, (ofPath (toPath p)).2⟩
    exact (Subfactor.StringGraph.Path.init_snoc _ _ (adj_ofPath (edgeTo p.adj_init_last) _)).trans
      (ofPath_toPath p.init)

/-- Prolonged paths from `⋆` agree when the paths do. -/
theorem snoc_eq_snoc {w : K.V} {e f : EdgeTo (official K).graph w}
    {p : (official K).Path n e.source} {q : (official K).Path n f.source}
    (h : (⟨e.source, p⟩ : Σ v, (official K).Path n v) = ⟨f.source, q⟩) :
    Paragroup.StringGraph.Path.snoc e p = .snoc f q := by
  obtain rfl : e = f := edgeTo_ext (congrArg Sigma.fst h)
  rw [sigma_mk_injective h]

theorem toPath_ofPath : ∀ {n : ℕ} {v : K.V} (p : (official K).Path n v),
    (⟨_, toPath (ofPath p).1⟩ : Σ w, (official K).Path n w) = ⟨v, p⟩
  | _, _, .start _ => rfl
  | _, w, .snoc e p => by
    have key : ∀ (p' : K.Path _) (w' : K.V) (h' : K.adj p'.last w'), p' = (ofPath p).1 → w' = w →
        (⟨w', .snoc (edgeTo h') (toPath p')⟩ : Σ w, (official K).Path _ w) = ⟨w, .snoc e p⟩ := by
      rintro _ _ _ rfl rfl
      exact congrArg (Sigma.mk _) (snoc_eq_snoc (toPath_ofPath p))
    exact key _ _ _ (Subfactor.StringGraph.Path.init_snoc _ _ (adj_ofPath e p))
      (Subfactor.StringGraph.Path.last_snoc _ _ (adj_ofPath e p))

variable (K n)

/-- **The paths agree.** The paths of length `n` of the graph from an initial vertex are the paths
from `⋆` of the official graph, with the same end. -/
def pathEquiv : K.Path n ≃ Σ v, (official K).Path n v where
  toFun p := ⟨p.last, toPath p⟩
  invFun p := (ofPath p.2).1
  left_inv p := ofPath_toPath p
  right_inv p := toPath_ofPath p.2

/-- **The algebras of the strings of one length agree.** The matrices on the paths of length `n`
that vanish between paths with different ends are the families of matrices on the paths from `⋆` to
each vertex. -/
noncomputable def levelEquiv : K.Level n ≃⋆ₐ[ℂ] (official K).Level n :=
  StarAlgEquiv.symm
    { toFun := fun y => ⟨(blockDiagonal' y).submatrix (pathEquiv K n) (pathEquiv K n),
        fun p q h => blockDiagonal'_apply_ne y _ _
          (show (pathEquiv K n p).1 ≠ (pathEquiv K n q).1 from h)⟩
      invFun := fun x v => Matrix.of fun p q => x.1 (ofPath p).1 (ofPath q).1
      left_inv := fun y => by
        ext v p q
        change blockDiagonal' y (pathEquiv K n (ofPath p).1) (pathEquiv K n (ofPath q).1) = _
        rw [show pathEquiv K n (ofPath p).1 = ⟨v, p⟩ from toPath_ofPath p,
          show pathEquiv K n (ofPath q).1 = ⟨v, q⟩ from toPath_ofPath q, blockDiagonal'_apply_eq]
      right_inv := fun x => Subtype.ext <| Matrix.ext fun p q => by
        obtain ⟨⟨v, p⟩, rfl⟩ := (pathEquiv K n).symm.surjective p
        obtain ⟨⟨w, q⟩, rfl⟩ := (pathEquiv K n).symm.surjective q
        change blockDiagonal' (fun v => Matrix.of fun p q => x.1 (ofPath p).1 (ofPath q).1)
          (pathEquiv K n ((pathEquiv K n).symm ⟨v, p⟩))
          (pathEquiv K n ((pathEquiv K n).symm ⟨w, q⟩)) = x.1 (ofPath p).1 (ofPath q).1
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        obtain rfl | h := eq_or_ne v w
        · exact blockDiagonal'_apply_eq _ _ _ _
        · rw [blockDiagonal'_apply_ne _ _ _ h]
          exact (x.2 _ _ fun h' => h ((ofPath p).2.symm.trans (h'.trans (ofPath q).2))).symm
      map_mul' := fun x y => Subtype.ext <| by
        change (blockDiagonal' fun v => x v * y v).submatrix _ _ =
          (blockDiagonal' x).submatrix _ _ * (blockDiagonal' y).submatrix _ _
        rw [blockDiagonal'_mul, submatrix_mul_equiv]
      map_add' := fun x y => Subtype.ext <| by
        change (blockDiagonal' (x + y)).submatrix _ _ =
          (blockDiagonal' x).submatrix _ _ + (blockDiagonal' y).submatrix _ _
        rw [blockDiagonal'_add]
        rfl
      map_star' := fun x => Subtype.ext <| by
        change (blockDiagonal' fun v => (x v)ᴴ).submatrix _ _ =
          ((blockDiagonal' x).submatrix _ _)ᴴ
        rw [← blockDiagonal'_conjTranspose, conjTranspose_submatrix]
      map_smul' := fun r x => Subtype.ext <| by
        change (blockDiagonal' (r • x)).submatrix _ _ = r • (blockDiagonal' x).submatrix _ _
        rw [blockDiagonal'_smul]
        rfl }

variable {K n}

/-- The entries of the matrices of the strings of one length. -/
theorem levelEquiv_apply (x : K.Level n) {v : K.V} (p q : (official K).Path n v) :
    levelEquiv K n x v p q = x.1 (ofPath p).1 (ofPath q).1 :=
  rfl

/-- **The matrix units agree.** The matrix unit of two paths with the same end is the string made of
the two paths from `⋆`. -/
theorem levelEquiv_levelUnit {v : K.V} (p q : (official K).Path n v) :
    levelEquiv K n (Subfactor.StringGraph.levelUnit (ofPath p).1 (ofPath q).1
      ((ofPath p).2.trans (ofPath q).2.symm)) = Paragroup.StringGraph.string p q := by
  ext w x y
  have hx : (ofPath p).1 = (ofPath x).1 ↔ _ :=
    (pathEquiv K n).symm.injective.eq_iff (a := ⟨v, p⟩) (b := ⟨w, x⟩)
  have hy : (ofPath q).1 = (ofPath y).1 ↔ _ :=
    (pathEquiv K n).symm.injective.eq_iff (a := ⟨v, q⟩) (b := ⟨w, y⟩)
  rw [Paragroup.StringGraph.string_apply]
  refine (Matrix.single_apply ..).trans ?_
  split_ifs with h h' h'
  · rfl
  · exact absurd ⟨hx.1 h.1, hy.1 h.2⟩ h'
  · exact absurd ⟨hx.2 h'.1, hy.2 h'.2⟩ h
  · rfl

/-- **The inclusions agree.** The inclusion of the algebra of the strings of one length in that of
the next length is the same in both versions. -/
theorem levelEquiv_inclSucc (x : K.Level n) :
    levelEquiv K (n + 1) (K.inclSucc n x) = (official K).incl n (levelEquiv K n x) := by
  ext w p q
  cases p with | snoc e p
  cases q with | snoc f q
  rw [levelEquiv_apply, Subfactor.StringGraph.inclSucc_apply,
    if_pos ((ofPath (.snoc e p)).2.trans (ofPath (.snoc f q)).2.symm)]
  have hp : (ofPath (.snoc e p)).1.init = (ofPath p).1 :=
    Subfactor.StringGraph.Path.init_snoc _ _ (adj_ofPath e p)
  have hq : (ofPath (.snoc f q)).1.init = (ofPath q).1 :=
    Subfactor.StringGraph.Path.init_snoc _ _ (adj_ofPath f q)
  rw [hp, hq]
  obtain rfl | h := eq_or_ne e f
  · exact ((official K).incl_apply n (levelEquiv K n x) e p q).symm
  · rw [Paragroup.StringGraph.incl_apply_of_ne _ h]
    exact x.2 _ _ fun h' => h (edgeTo_ext ((ofPath p).2.symm.trans (h'.trans (ofPath q).2)))

variable (K)

/-- **The string algebras agree.** For every graph with a vertex there is exactly one isomorphism of
star-algebras from its string algebra to that of the official graph that agrees with the
isomorphisms of the algebras of the strings of each length. -/
theorem existsUnique_algEquiv : ∃! e : K.Alg ≃⋆ₐ[ℂ] (official K).Alg,
    ∀ n x, e (K.ofLevel n x) = (official K).ofLevel n (levelEquiv K n x) := by
  let τ : ∀ n, K.Level n →ₗ[ℂ] (official K).Alg := fun n =>
    ((official K).ofLevel n).toAlgHom.toLinearMap ∘ₗ (levelEquiv K n).toAlgEquiv.toLinearMap
  have hτ : ∀ n a, τ (n + 1) (K.inclSucc n a) = τ n a := fun n a =>
    (congrArg ((official K).ofLevel (n + 1)) (levelEquiv_inclSucc a)).trans
      ((official K).ofLevel_incl n _)
  let F : K.Alg →ₗ[ℂ] (official K).Alg := StarTower.liftLinear τ hτ
  have hF : ∀ n x, F (K.ofLevel n x) = (official K).ofLevel n (levelEquiv K n x) := fun n x => rfl
  let G : K.Alg →⋆ₐ[ℂ] (official K).Alg :=
    { toFun := F
      map_one' := by
        rw [← map_one (K.ofLevel 0), hF, map_one, map_one]
      map_mul' := fun x y => by
        obtain ⟨n, a, b, rfl, rfl⟩ := K.exists_ofLevel₂ x y
        rw [← map_mul, hF, hF, hF, map_mul, map_mul]
      map_zero' := map_zero F
      map_add' := map_add F
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
          ← map_one (K.ofLevel 0), hF, map_one, map_one]
      map_star' := fun x => by
        obtain ⟨n, a, rfl⟩ := K.exists_ofLevel x
        rw [← map_star, hF, hF, map_star, map_star] }
  have hG : ∀ n x, G (K.ofLevel n x) = (official K).ofLevel n (levelEquiv K n x) := hF
  have hbij : Function.Bijective G := by
    refine ⟨(injective_iff_map_eq_zero G).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨n, a, rfl⟩ := K.exists_ofLevel x
      rw [hG, ← map_zero ((official K).ofLevel n)] at hx
      have := (official K).injective_ofLevel n hx
      rw [← map_zero (levelEquiv K n)] at this
      rw [(levelEquiv K n).injective this, map_zero]
    · obtain ⟨n, b, rfl⟩ := (official K).exists_ofLevel y
      exact ⟨K.ofLevel n ((levelEquiv K n).symm b), by rw [hG, StarAlgEquiv.apply_symm_apply]⟩
  refine ⟨StarAlgEquiv.ofBijective G hbij, hG, fun e he => StarAlgEquiv.ext fun x => ?_⟩
  obtain ⟨n, a, rfl⟩ := K.exists_ofLevel x
  exact (he n a).trans (hG n a).symm

end Published2.Links.StringAlgebra
