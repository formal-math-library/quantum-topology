/-
The types of blocks and the gluing maps, in the library and in the proofs.
-/
import Canon.Lemmas.Links3.Proofs.Cluster.BlockDecomposable

/-!
# Blocks and gluings of blocks

The types of blocks correspond to each other, with the names `IIIa` and `IIIb` exchanged; the
numbers of vertices and the edges agree.  The gluing maps correspond to the families of blocks that
are glued along a partial matching of their outlets and have all elements of the set as vertices.
-/

namespace Published3.Links.BlockDecomposable

open Published3.Cluster

/-- Corresponding blocks have the same number of vertices. -/
theorem card_blockType (t : ClusterAlgebra.BlockType) :
    BlockType.card (blockType t) = ClusterAlgebra.BlockType.card t := by
  cases t <;> rfl

/-- The list of the edges of a block has each edge of the corresponding block once. -/
theorem arrows_eq_count_edges (t : ClusterAlgebra.BlockType) (a b : Fin (blockType t).card) :
    BlockType.arrows (blockType t) a b = (ClusterAlgebra.BlockType.edges t).count
      ((vertexEquiv t a : ℕ), (vertexEquiv t b : ℕ)) := by
  revert a b
  cases t <;> decide

/-- For every type of blocks there is exactly one type whose blocks are isomorphic as graphs. -/
theorem existsUnique_blockType (t : ClusterAlgebra.BlockType) :
    ∃! t' : BlockType, ∃ e : Fin t'.card ≃ Fin t.card, ∀ a b,
      t'.arrows a b = t.arrows (e a) (e b) := by
  refine ⟨blockType t, ⟨vertexEquiv t, arrows_blockType t⟩, ?_⟩
  rintro t' ⟨e, he⟩
  let s : BlockType → ℕ := fun t => ∑ a, (∑ b, t.arrows a b) ^ 2
  have h (t' : BlockType) (e : Fin t'.card ≃ Fin t.card)
      (he : ∀ a b, t'.arrows a b = t.arrows (e a) (e b)) :
      s t' = ∑ a : Fin t.card, (∑ b : Fin t.card, t.arrows a b) ^ 2 :=
    Fintype.sum_equiv e _ _ fun a => congrArg (· ^ 2) (Fintype.sum_equiv e _ _ fun b => he a b)
  have hs : ∀ t₁ t₂, s t₁ = s t₂ → t₁ = t₂ := by
    intro t₁ t₂
    cases t₁ <;> cases t₂ <;> decide
  exact hs _ _ ((h t' e he).trans (h _ _ (arrows_blockType t)).symm)

/-- The correspondence of the types is a bijection. -/
theorem bijective_blockType : Function.Bijective blockType := by
  constructor
  · intro t t' h
    revert h
    cases t <;> cases t' <;> decide
  · rintro (_ | _ | _ | _ | _ | _)
    exacts [⟨.one, rfl⟩, ⟨.two, rfl⟩, ⟨.threeB, rfl⟩, ⟨.threeA, rfl⟩, ⟨.four, rfl⟩, ⟨.five, rfl⟩]

/-- A graph is a block if and only if it is a block of one of the six types. -/
theorem isBlock_iff_exists_isBlock {V : Type*} (Q : Matrix V V ℕ) :
    ClusterAlgebra.IsBlock Q ↔ ∃ t, IsBlock t Q := by
  constructor
  · rintro ⟨t, e, h⟩
    exact ⟨blockType t, e.trans (vertexEquiv t).symm, fun u v => by simp [h, arrows_blockType]⟩
  · rintro ⟨t', e, h⟩
    obtain ⟨t, rfl⟩ := bijective_blockType.2 t'
    exact ⟨t, e.trans (vertexEquiv t), fun u v => by simp [h, arrows_blockType]⟩

/-- The families of blocks in `V` that are glued along a partial matching of their outlets and have
all elements of `V` as vertices come from exactly one gluing map. -/
theorem isGluing_iff_existsUnique {V : Type*} [DecidableEq V] {n : ℕ} (B : Fin n → Block V) :
    (IsGluing B ∧ ∀ v, ∃ i, v ∈ (B i).vertices) ↔
      ∃! g : ClusterAlgebra.BlockGluing V, (⟨g.n, blocks g⟩ : Σ n, Fin n → Block V) = ⟨n, B⟩ := by
  constructor
  · rintro ⟨hB, hV⟩
    refine existsUnique_of_exists_of_unique (exists_blocks_eq B hB hV) fun g g' hg hg' => ?_
    have h := hg.trans hg'.symm
    clear hg hg'
    obtain ⟨n, t, f, h₁, h₂, h₃⟩ := g
    obtain ⟨n', t', f', h₁', h₂', h₃'⟩ := g'
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    have h := congrFun (eq_of_heq h)
    obtain rfl : t = t' := funext fun i => bijective_blockType.1 (congrArg Block.type (h i))
    obtain rfl : f = f' := funext fun ⟨i, a⟩ => by
      have hi := (Block.mk.injEq _ _ _ _).mp (h i)
      have ha : f ⟨i, vertexEquiv (t i) ((vertexEquiv (t i)).symm a)⟩ =
          f' ⟨i, vertexEquiv (t i) ((vertexEquiv (t i)).symm a)⟩ :=
        DFunLike.congr_fun (eq_of_heq hi.2) ((vertexEquiv (t i)).symm a)
      rwa [Equiv.apply_symm_apply] at ha
    rfl
  · rintro ⟨g, hg, -⟩
    obtain ⟨rfl, hg⟩ := Sigma.mk.inj hg
    obtain rfl := eq_of_heq hg
    exact ⟨isGluing_blocks g, exists_mem_blocks g⟩

end Published3.Links.BlockDecomposable
