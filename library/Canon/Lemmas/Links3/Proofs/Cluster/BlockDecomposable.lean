import Canon.Published3.Cluster.BlockDecomposable
import Canon.RingTheory.ClusterAlgebra.BlockDecomposable

/-!
# Block-decomposable quivers

A gluing of blocks is given either by a map from the disjoint union of the blocks onto the set of
vertices, or by the blocks as subsets of it. The blocks of the two forms are the same up to their
names and the numbering of their vertices, and so are the glued graphs and the block-decomposable
quivers.

## Main definitions

* `Published3.Links.BlockDecomposable.blocks`: the blocks of a gluing in the set of vertices.

## Main results

* `Published3.Links.BlockDecomposable.gluedGraph_blocks`: the glued graphs are equal.
* `Published3.Links.BlockDecomposable.exists_blocks_eq`: all gluings have this form.
* `Published3.Links.BlockDecomposable.isBlockDecomposable_iff`: the two notions of a
  block-decomposable quiver agree.
-/

open ClusterAlgebra Published3.Cluster

namespace Published3.Links.BlockDecomposable

/-- The type of a block, with the names of the types IIIa and IIIb exchanged. -/
def blockType : ClusterAlgebra.BlockType → Cluster.BlockType
  | .one => .I
  | .two => .II
  | .threeA => .IIIb
  | .threeB => .IIIa
  | .four => .IV
  | .five => .V

/-- The numbering of the vertices of a block: in the type IV the two outlets are exchanged. -/
def vertexEquiv : ∀ t, Fin (blockType t).card ≃ Fin t.card
  | .one => Equiv.refl (Fin 2)
  | .two => Equiv.refl (Fin 3)
  | .threeA => Equiv.refl (Fin 3)
  | .threeB => Equiv.refl (Fin 3)
  | .four => show Fin 4 ≃ Fin 4 from Equiv.swap 0 1
  | .five => Equiv.refl (Fin 5)

/-- The edges of corresponding blocks correspond. -/
theorem arrows_blockType (t : ClusterAlgebra.BlockType) (a b : Fin (blockType t).card) :
    (blockType t).arrows a b = t.arrows (vertexEquiv t a) (vertexEquiv t b) := by
  cases t <;> revert a b <;> decide

/-- The outlets of corresponding blocks correspond. -/
theorem mem_outlets_blockType (t : ClusterAlgebra.BlockType) (a : Fin (blockType t).card) :
    a ∈ (blockType t).outlets ↔ (vertexEquiv t a : ℕ) < t.numOutlets := by
  cases t <;> revert a <;> decide

variable {V : Type*}

/-- The blocks of a gluing, as blocks in the set of vertices. -/
def blocks (g : BlockGluing V) (i : Fin g.n) : Block V where
  type := blockType (g.type i)
  vertex := ⟨fun a => g.glue ⟨i, vertexEquiv _ a⟩, fun a b h => by
    by_contra hne
    exact (g.outlet_of_glue _ _ h fun e => hne ((vertexEquiv _).injective
      (eq_of_heq (Sigma.mk.inj e).2))).1 rfl⟩

/-- The vertices of a block of a gluing, in their numbering. -/
theorem vertex_blocks (g : BlockGluing V) (i : Fin g.n) (a : Fin (blockType (g.type i)).card) :
    (blocks g i).vertex a = g.glue ⟨i, vertexEquiv _ a⟩ :=
  rfl

/-- The vertices of a block of a gluing. -/
theorem mem_vertices_blocks (g : BlockGluing V) (i : Fin g.n) (v : V) :
    v ∈ (blocks g i).vertices ↔ ∃ a, g.glue ⟨i, a⟩ = v := by
  rw [Block.vertices, Finset.mem_map]
  exact ⟨fun ⟨a, _, h⟩ => ⟨_, h⟩, fun ⟨a, h⟩ => ⟨(vertexEquiv _).symm a, Finset.mem_univ _, by
    rwa [vertex_blocks, Equiv.apply_symm_apply]⟩⟩

/-- Every vertex belongs to a block of the gluing. -/
theorem exists_mem_blocks (g : BlockGluing V) (v : V) : ∃ i, v ∈ (blocks g i).vertices :=
  (g.surjective v).elim fun w h => ⟨w.1, (mem_vertices_blocks g _ v).2 ⟨w.2, h⟩⟩

variable [DecidableEq V]

/-- The blocks of a gluing are glued along a partial matching of their outlets. -/
theorem isGluing_blocks (g : BlockGluing V) : IsGluing (blocks g) := by
  refine ⟨fun i j hij v hv => ?_, fun i j k hij hjk hki => Finset.eq_empty_of_forall_notMem
    fun v hv => ?_⟩
  · simp only [Finset.mem_inter, mem_vertices_blocks] at hv
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hv
    refine Finset.mem_map.2 ⟨(vertexEquiv _).symm a, (mem_outlets_blockType _ _).2 ?_, by
      rwa [vertex_blocks, Equiv.apply_symm_apply]⟩
    rw [Equiv.apply_symm_apply]
    exact (g.outlet_of_glue _ _ (ha.trans hb.symm) fun e => hij (congrArg Sigma.fst e)).2.1
  · simp only [Finset.mem_inter, mem_vertices_blocks] at hv
    obtain ⟨⟨⟨a, ha⟩, b, hb⟩, c, hc⟩ := hv
    rcases g.fiber_le_two _ _ _ (ha.trans hb.symm) (ha.trans hc.symm) with e | e | e
    exacts [hij (congrArg Sigma.fst e), hki (congrArg Sigma.fst e).symm,
      hjk (congrArg Sigma.fst e)]

/-- The glued graphs of the two forms are equal. -/
theorem gluedGraph_blocks (g : BlockGluing V) : gluedGraph (blocks g) = g.glued := by
  ext u v
  simp only [gluedGraph, Block.arrows, BlockGluing.glued, Matrix.of_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Fintype.sum_equiv (vertexEquiv _) _ _ fun a => ?_
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h.symm]) (by simp)]
  exact Fintype.sum_equiv (vertexEquiv _) _ _ fun b => by
    simp only [vertex_blocks, and_true]
    exact if_congr Iff.rfl (arrows_blockType _ _ _) rfl

/-- Every gluing of blocks onto the set of vertices consists of the blocks of a gluing map. -/
theorem exists_blocks_eq {n : ℕ} (B : Fin n → Block V) (hB : IsGluing B)
    (hV : ∀ v, ∃ i, v ∈ (B i).vertices) :
    ∃ g : BlockGluing V, (⟨g.n, blocks g⟩ : Σ n, Fin n → Block V) = ⟨n, B⟩ := by
  have key (b : Block V) : ∃ t f, b = ⟨blockType t, f⟩ := by
    obtain ⟨_ | _ | _ | _ | _ | _, f⟩ := b
    exacts [⟨.one, f, rfl⟩, ⟨.two, f, rfl⟩, ⟨.threeB, f, rfl⟩, ⟨.threeA, f, rfl⟩, ⟨.four, f, rfl⟩,
      ⟨.five, f, rfl⟩]
  choose t f hf using fun i => key (B i)
  obtain rfl : B = fun i => ⟨blockType (t i), f i⟩ := funext hf
  have hmem (w : Σ i, Fin (t i).card) :
      f w.1 ((vertexEquiv _).symm w.2) ∈ (⟨blockType (t w.1), f w.1⟩ : Block V).vertices :=
    Finset.mem_map_of_mem _ (Finset.mem_univ _)
  have hout (w : Σ i, Fin (t i).card)
      (h : f w.1 ((vertexEquiv _).symm w.2) ∈ (⟨blockType (t w.1), f w.1⟩ : Block V).outlets) :
      (w.2 : ℕ) < (t w.1).numOutlets := by
    simpa [mem_outlets_blockType] using (Finset.mem_map' (f w.1)).1 h
  have hinj (w w' : Σ i, Fin (t i).card) (h : w.1 = w'.1)
      (h' : f w.1 ((vertexEquiv _).symm w.2) = f w'.1 ((vertexEquiv _).symm w'.2)) : w = w' := by
    obtain ⟨i, a⟩ := w
    obtain ⟨_, b⟩ := w'
    obtain rfl := h
    exact congrArg (Sigma.mk i) ((vertexEquiv _).symm.injective ((f i).injective h'))
  refine ⟨⟨n, t, fun w => f w.1 ((vertexEquiv _).symm w.2), fun v => ?_, fun w w' h hne => ?_,
    fun w₁ w₂ w₃ h h' => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := hV v
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 hi
    exact ⟨⟨i, vertexEquiv _ a⟩, by simpa using ha⟩
  · have hij : w.1 ≠ w'.1 := fun e => hne (hinj w w' e h)
    exact ⟨hij, hout w (hB.1 _ _ hij (Finset.mem_inter.2 ⟨hmem w, h ▸ hmem w'⟩)),
      hout w' (hB.1 _ _ hij.symm (Finset.mem_inter.2 ⟨hmem w', h ▸ hmem w⟩))⟩
  · by_contra! hne
    have h₁₂ : w₁.1 ≠ w₂.1 := fun e => hne.1 (hinj _ _ e h)
    have h₂₃ : w₂.1 ≠ w₃.1 := fun e => hne.2.2 (hinj _ _ e (h.symm.trans h'))
    have h₃₁ : w₃.1 ≠ w₁.1 := fun e => hne.2.1 (hinj _ _ e.symm h')
    exact Finset.notMem_empty _ ((hB.2 _ _ _ h₁₂ h₂₃ h₃₁).le (Finset.mem_inter.2
      ⟨Finset.mem_inter.2 ⟨hmem w₁, h ▸ hmem w₂⟩, h' ▸ hmem w₃⟩))
  · refine congrArg (Sigma.mk n) (funext fun i => congrArg (Block.mk _) (DFunLike.ext _ _
      fun a => ?_))
    exact congrArg (f i) ((vertexEquiv _).symm_apply_apply a)

/-- The two notions of a block-decomposable quiver agree. -/
theorem isBlockDecomposable_iff (Γ : Matrix V V ℕ) :
    ClusterAlgebra.IsBlockDecomposable Γ ↔ Cluster.IsBlockDecomposable Γ := by
  simp only [ClusterAlgebra.IsBlockDecomposable, ← gluedGraph_blocks, Nat.pos_iff_ne_zero]
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨g.n, blocks g, isGluing_blocks g, exists_mem_blocks g, hg, h⟩
  · rintro ⟨n, B, hB, hV, hc, h⟩
    obtain ⟨g, hg⟩ := exists_blocks_eq B hB hV
    obtain ⟨rfl, hg⟩ := Sigma.mk.inj hg
    obtain rfl := eq_of_heq hg
    exact ⟨g, hc, h⟩

end Published3.Links.BlockDecomposable
