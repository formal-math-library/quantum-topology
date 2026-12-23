/-
Codes of graphs of groups and the fundamental group of a graph of groups.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.OfGlued
import Canon.Lemmas.Links3.BassSerre.FundamentalGroup
import Canon.Lemmas.Links3.BassSerre.MaximalTree

/-!
# The presentation of a coded graph of groups

A code of a graph of groups lists the presentations of the vertex groups and, for every edge, pairs
of words in two of these groups.  If the code is well formed and glued, so that the pairs of an edge
identify two subgroups, it describes a graph of groups.  The group presented by the code is the
fundamental group of this graph of groups relative to the tree of the first edges.

* `Published3.Links.GraphCode.isMaximalTree_tree`: the first edges form a maximal tree.
* `Published3.Links.GraphCode.graphOfGroups`: the graph of groups of a code.
* `Published3.Links.GraphCode.exists_mulEquiv_presentation`: the group presented by the code is its
  fundamental group, with the same homomorphisms from the vertex groups and the same letters.
-/

open LowDimensionalTopology

noncomputable section

namespace Published3.Links.GraphCode

/-- The edges of the tree of a code. -/
def tree (c : GraphCode) : Set (Fin c.numEdges) := {k | (k : ℕ) + 1 < c.numVertices}

variable {c : GraphCode}

/-- The vertex at which an edge begins. -/
def tail (hwf : c.isWellFormed = true) (k : Fin c.numEdges) : Fin c.numVertices :=
  ⟨(c.edge k).1.1, ((GraphCode.isWellFormed_iff.1 hwf).2.2 k k.2).1⟩

/-- The vertex at which an edge ends. -/
def head (hwf : c.isWellFormed = true) (k : Fin c.numEdges) : Fin c.numVertices :=
  ⟨(c.edge k).1.2, ((GraphCode.isWellFormed_iff.1 hwf).2.2 k k.2).2.1⟩

/-- Numbers with given differences along a tree. -/
private theorem exists_potential (t : ℕ → ℕ) (d : ℕ → ℕ) (n : ℕ) (ht : ∀ j < n, t j ≤ j) :
    ∃ p : ℕ → ℕ, ∀ j < n, p (j + 1) = p (t j) + d j := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih fun j hj => ht j (by omega)
    refine ⟨Function.update p (n + 1) (p (t n) + d n), fun j hj => ?_⟩
    have htj := ht j hj
    rw [Function.update_of_ne (show t j ≠ n + 1 by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · rw [Function.update_of_ne (by omega), hp j h]
    · rw [Function.update_self]

/-- **The first edges of a well formed code form a maximal tree.** -/
theorem isMaximalTree_tree (hwf : c.isWellFormed = true) :
    BassSerre.IsMaximalTree (tail hwf) (head hwf) (tree c) := by
  obtain ⟨hpos, hle, hends⟩ := GraphCode.isWellFormed_iff.1 hwf
  have hstep : ∀ k ∈ tree c, (tail hwf k : ℕ) ≤ k ∧ (head hwf k : ℕ) = k + 1 := fun k hk =>
    (hends k k.2).2.2 hk
  have hroot : ∀ (n : ℕ) (hn : n < c.numVertices),
      BassSerre.Joined (tail hwf) (head hwf) (tree c) ⟨0, hpos⟩ ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      cases n with
      | zero => exact .refl
      | succ n =>
        let k : Fin c.numEdges := ⟨n, by omega⟩
        have hk : k ∈ tree c := hn
        obtain ⟨h1, h2⟩ := hstep k hk
        refine (ih _ (Nat.lt_succ_of_le h1) (tail hwf k).2).tail ⟨k, hk, .inl ⟨rfl, Fin.ext h2⟩⟩
  refine BassSerre.isMaximalTree_iff.2 ⟨⟨⟨0, hpos⟩⟩, fun x y =>
    (hroot x x.2).symm.trans (hroot y y.2), fun e he h => ?_⟩
  obtain ⟨p, hp⟩ := exists_potential (fun j => (c.edge j).1.1) (fun j => if j = e then 1 else 0)
    (c.numVertices - 1) fun j hj => ((hends j (by omega)).2.2 (by omega)).1
  have hedge : ∀ k ∈ tree c, p (head hwf k) = p (tail hwf k) + if (k : ℕ) = e then 1 else 0 :=
    fun k hk => by
      rw [(hstep k hk).2]
      exact hp k (Nat.lt_sub_of_add_lt hk)
  have hconst : ∀ y, BassSerre.Joined (tail hwf) (head hwf) (tree c \ {e}) (tail hwf e) y →
      p y = p (tail hwf e) := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail _ hs ih =>
      obtain ⟨k, ⟨hk, hne⟩, h⟩ := hs
      have := hedge k hk
      rw [if_neg fun h => hne (Fin.ext h), add_zero] at this
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact this.trans ih
      · exact this.symm.trans ih
  have h1 := hedge e he
  rw [hconst _ h, if_pos rfl] at h1
  omega

/-- **The graph of groups of a well formed glued code**: an edge has the group of the words in its
pairs, modulo those that are trivial in the vertex groups. -/
abbrev graphOfGroups (hwf : c.isWellFormed = true) (hg : c.IsGlued) :
    BassSerre.GraphOfGroups.{0} where
  V := Fin c.numVertices
  E := Fin c.numEdges
  tail := tail hwf
  head := head hwf
  nonempty := (BassSerre.isMaximalTree_iff.1 (isMaximalTree_tree hwf)).1
  connected x y := Relation.ReflTransGen.mono (fun _ _ ⟨e, _, h⟩ => ⟨e, h⟩) x y
    ((BassSerre.isMaximalTree_iff.1 (isMaximalTree_tree hwf)).2.1 x y)
  vertexGroup v := listedGroup (c.vertex v)
  edgeGroup k := FreeGroup ℕ ⧸ (c.fstHom k).ker
  α k := QuotientGroup.kerLift (c.fstHom k)
  ω k := QuotientGroup.lift _ (c.sndHom k) (hg k k.2).le
  α_injective k := QuotientGroup.kerLift_injective _
  ω_injective k := by
    refine (injective_iff_map_eq_one _).2 fun x hx => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq_one_iff x).2 ((hg k k.2).ge hx)

/-- The relation of an edge, for all words in its pairs. -/
private theorem edgeVal_mul (hwf : c.isWellFormed = true) (k : Fin c.numEdges) (x : FreeGroup ℕ) :
    c.edgeVal k * c.incl (head hwf k) (c.sndHom k x) * (c.edgeVal k)⁻¹ =
      c.incl (tail hwf k) (c.fstHom k x) := by
  refine DFunLike.congr_fun (show (MulAut.conj (c.edgeVal k)).toMonoidHom.comp
    ((c.incl (head hwf k)).comp (c.sndHom k)) = (c.incl (tail hwf k)).comp (c.fstHom k) from
      FreeGroup.ext_hom _ _ fun i => ?_) x
  change c.edgeVal k * c.incl (head hwf k) (c.sndHom k (.of i)) * (c.edgeVal k)⁻¹ =
    c.incl (tail hwf k) (c.fstHom k (.of i))
  rw [mul_inv_eq_iff_eq_mul]
  by_cases hi : i < (c.edge k).2.length
  · have h1 : c.fstHom k (.of i) = listedVal _ (c.edge k).2[i].1 := by simp [GraphCode.fstHom, hi]
    have h2 : c.sndHom k (.of i) = listedVal _ (c.edge k).2[i].2 := by simp [GraphCode.sndHom, hi]
    exact (congrArg (c.edgeVal k * c.incl (head hwf k) ·) h2).trans
      ((GraphCode.incl_mul_edgeVal k.2 (u := tail hwf k) (v := head hwf k) rfl rfl
        (List.getElem_mem hi)).symm.trans (congrArg (c.incl (tail hwf k) · * c.edgeVal k) h1.symm))
  · have h1 : c.fstHom k (.of i) = 1 := by simp [GraphCode.fstHom, not_lt.1 hi]
    have h2 : c.sndHom k (.of i) = 1 := by simp [GraphCode.sndHom, not_lt.1 hi]
    refine (congrArg (c.edgeVal k * c.incl (head hwf k) ·) h2).trans
      (Eq.trans ?_ (congrArg (c.incl (tail hwf k) · * c.edgeVal k) h1.symm))
    change c.edgeVal k * c.incl (head hwf k) 1 = c.incl (tail hwf k) 1 * c.edgeVal k
    rw [map_one, map_one, mul_one, one_mul]

/-- **The group presented by a code is the fundamental group** of the graph of groups that it
describes, relative to the tree of the first edges: the groups of the vertices map to it in the same
way, and the edges have the same letters. -/
theorem exists_mulEquiv_presentation (hwf : c.isWellFormed = true) (hg : c.IsGlued) :
    ∃ F : BassSerre.FundamentalGroup (graphOfGroups hwf hg) (tree c) ≃*
        listedGroup (GraphCode.presentation c),
      (∀ (v : Fin c.numVertices) (x : listedGroup (c.vertex v)),
        F (BassSerre.ofVertex (Γ := graphOfGroups hwf hg) (tree c) v x) = GraphCode.incl c v x) ∧
      ∀ k : Fin c.numEdges,
        F (BassSerre.stableLetter (Γ := graphOfGroups hwf hg) (tree c) (k, true)) =
          c.edgeVal k := by
  let Γ := graphOfGroups hwf hg
  let A : BassSerre.FundamentalGroup Γ (tree c) →* listedGroup c.presentation :=
    BassSerre.lift (Γ := Γ) (fun v => c.incl v) (fun k => c.edgeVal k)
      (fun k x => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        exact edgeVal_mul hwf k x)
      fun k hk => GraphCode.edgeVal_eq_one k.2 hk
  have hA : ∀ v x, A (BassSerre.ofVertex (Γ := Γ) (tree c) v x) = c.incl v x := fun v x =>
    BassSerre.lift_ofVertex (Γ := Γ) _ _ _ _ v x
  have hA' : ∀ k, A (BassSerre.stableLetter (Γ := Γ) (tree c) (k, true)) = c.edgeVal k := fun k =>
    BassSerre.lift_stableLetter (Γ := Γ) _ _ _ _ k
  obtain ⟨B, hB, hB'⟩ := GraphCode.exists_hom (c := c)
    (G := BassSerre.FundamentalGroup Γ (tree c))
    (fun v => BassSerre.ofVertex (Γ := Γ) (tree c) v)
    (fun k => if hk : k < c.numEdges then
      BassSerre.stableLetter (Γ := Γ) (tree c) (⟨k, hk⟩, true) else 1)
    (fun k hk ht => by
      rw [dif_pos hk]
      exact BassSerre.stableLetter_of_mem (Γ := Γ) (tree c) (e := ⟨k, hk⟩) ht true)
    hwf
    (fun k hk u v hu hv q hq => by
      obtain ⟨x, hx, hx'⟩ := GraphCode.exists_fstHom_eq hq
      obtain rfl : u = tail hwf ⟨k, hk⟩ := Fin.ext hu.symm
      obtain rfl : v = head hwf ⟨k, hk⟩ := Fin.ext hv.symm
      rw [dif_pos hk]
      have h := BassSerre.stableLetter_mul (Γ := Γ) (tree c) ⟨k, hk⟩ (QuotientGroup.mk x)
      rw [mul_inv_eq_iff_eq_mul] at h
      exact ((congrArg (_ * BassSerre.ofVertex (Γ := Γ) (tree c) (head hwf ⟨k, hk⟩) ·)
        hx').symm.trans (h.trans (congrArg
          (BassSerre.ofVertex (Γ := Γ) (tree c) (tail hwf ⟨k, hk⟩) · * _) hx))).symm)
  refine ⟨MonoidHom.toMulEquiv A B (BassSerre.hom_ext (fun v x => ?_) fun k => ?_)
    (GraphCode.hom_ext (fun v => MonoidHom.ext fun x => ?_) fun k hk => ?_), hA, hA'⟩
  · exact (congrArg B (hA v x)).trans (DFunLike.congr_fun (hB v) x)
  · exact (congrArg B (hA' k)).trans ((hB' k k.2).trans (dif_pos k.2))
  · exact (congrArg A (DFunLike.congr_fun (hB v) x)).trans (hA v x)
  · exact (congrArg A ((hB' k hk).trans (dif_pos hk))).trans (hA' ⟨k, hk⟩)

end Published3.Links.GraphCode
