import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.SystemImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MatrixStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImage.Charts
import Canon.StatementNotions.WebsterWilliamson.Charts.ClosedSubstack
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant

/-!
# The pieces of the weight filtration of a coloured diagram

A square block of the matrix of a vertex of a web is a map between vector bundles. Over the quotient
stack of the web lies the one where the source of the map is the sum of two vector bundles. The
locally constant functions on the closed substack where the map vanishes on the first summand have a
direct image. For the ranks of the first summands at all crossings of a coloured diagram, these are
the pieces of its weight filtration.

## Main definitions

* `WebsterWilliamson.Web.refined W D`: the web in which the strands are cut into two parts.
* `WebsterWilliamson.Web.nonzeroPart W E`: the open substack where some entries have no common zero.
* `WebsterWilliamson.Web.kernelWeb κ I`: the web in which the first columns of square blocks are
  split off.
* `WebsterWilliamson.Web.kernelPiece F κ I M θ`: the direct image.
-/

open CategoryTheory DerivedCategory Matrix

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ}

section Blocks

variable (b : Fin N → Fin N) (D : Set (Fin N))

/-- The parts of the blocks of a partition inside and outside a set. -/
def refinedSetoid : Setoid (Fin N) where
  r i j := b i = b j ∧ (i ∈ D ↔ j ∈ D)
  iseqv :=
    { refl _ := ⟨rfl, .rfl⟩
      symm h := ⟨h.1.symm, h.2.symm⟩
      trans h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩ }

/-- The partition into the parts of the blocks inside and outside a set. -/
def refinedBlocks (i : Fin N) : Fin N :=
  (Quotient.mk (refinedSetoid b D) i).out

theorem refinedBlocks_eq_iff {i j : Fin N} :
    refinedBlocks b D i = refinedBlocks b D j ↔ b i = b j ∧ (i ∈ D ↔ j ∈ D) :=
  Quotient.out_inj.trans Quotient.eq

end Blocks

namespace Web

variable (W : Web N)

section Refined

variable (D : W.Edge → Set (Fin N))

/-- The web in which the strands of every edge are cut into the parts inside and outside a set. -/
def refined : Web N where
  Vertex := W.Vertex
  Edge := W.Edge
  left := W.left
  right := W.right
  vertex := W.vertex
  edge x := refinedBlocks (W.edge x) (D x)
  vertex_eq_of_left a p q h := W.vertex_eq_of_left a p q ((refinedBlocks_eq_iff _ _).1 h).1
  vertex_eq_of_right a p q h := W.vertex_eq_of_right a p q ((refinedBlocks_eq_iff _ _).1 h).1

/-- The map from the web in which the strands are cut. -/
def fromRefined : (W.refined D).Hom W where
  vertex := id
  edge := id
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ := id
  edge_eq _ _ _ h := ((refinedBlocks_eq_iff _ _).1 h).1

theorem isSmooth_fromRefined (k : Type) [CommRing k] : ((W.fromRefined D).map k).IsSmooth :=
  (W.fromRefined D).isSmooth_map k Function.injective_id fun _ _ _ ↦ id

end Refined

section Entries

/-- A set of entries of the matrices of the vertices is a union of blocks, if it contains the blocks
of its entries. The rows of a block are a strand on the left of a vertex, and its columns are a
strand on the right. -/
def IsBlockUnion (E : W.Vertex → Set (Fin N × Fin N)) : Prop :=
  ∀ a i j i' j', (i, j) ∈ E a → W.edge (W.left a) i = W.edge (W.left a) i' →
    W.edge (W.right a) j = W.edge (W.right a) j' → (i', j') ∈ E a

variable {W} {E : W.Vertex → Set (Fin N × Fin N)} (hE : W.IsBlockUnion E) {k : Type} [CommRing k]
  {A : Type} [CommRing A] [Algebra k A]

variable (E) in
/-- The ideal that some entries of the matrices generate. -/
def entryIdeal (x : (W.stack k).Points A) : Ideal A :=
  .span {c | ∃ a, ∃ p ∈ E a, (W.points A x a).1.1 p.1 p.2 = c}

include hE in
theorem entryIdeal_smul_le (t : (W.stack k).Group A) (x : (W.stack k).Points A) :
    entryIdeal E (t • x) ≤ entryIdeal E x := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨a, ⟨i, j⟩, hij, rfl⟩
  let g := W.group A t (W.left a)
  let g' := (W.group A t (W.right a))⁻¹
  change (g.1.1 * (W.points A x a).1.1 * g'.1.1) i j ∈ entryIdeal E x
  simp only [mul_apply, Finset.sum_mul]
  refine Ideal.sum_mem _ fun j' _ ↦ Ideal.sum_mem _ fun i' _ ↦ ?_
  by_cases hi : W.edge (W.left a) i = W.edge (W.left a) i'
  · by_cases hj : W.edge (W.right a) j = W.edge (W.right a) j'
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨a, _, hE a i j i' j' hij hi hj, rfl⟩))
    · rw [g'.2 j' j (Ne.symm hj), mul_zero]
      exact zero_mem _
  · rw [g.2 i i' hi, zero_mul, zero_mul]
    exact zero_mem _

theorem map_entryIdeal {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (x : (W.stack k).Points A) : (entryIdeal E x).map f = entryIdeal E (mapPoint f x) := by
  rw [entryIdeal, Ideal.map_span]
  congr 1
  ext c
  constructor
  · rintro ⟨_, ⟨a, p, hp, rfl⟩, rfl⟩
    exact ⟨a, p, hp, rfl⟩
  · rintro ⟨a, p, hp, rfl⟩
    exact ⟨_, ⟨a, p, hp, rfl⟩, rfl⟩

variable (k) in
/-- The open substack where the entries in a union of blocks have no common zero. -/
def nonzeroPart : OpenPart (W.stack k) :=
  ⟨fun A _ _ ↦ ⟨{x | entryIdeal E x = ⊤}, fun t x (h : entryIdeal E x = ⊤) ↦
    top_le_iff.1 <| h.symm.trans_le <| by
      simpa using entryIdeal_smul_le hE t⁻¹ (t • x)⟩,
    fun A _ _ x ↦ ⟨entryIdeal E x, fun B _ _ f ↦ by rw [map_entryIdeal]; rfl⟩⟩

end Entries

section Kernel

variable {W} {ι : Type} {m : ι → ℕ} (κ : ∀ t, W.Corner (m t)) (I : ι → ℕ)

/-- The first columns of square blocks. -/
def kernelColumns (x : W.Edge) : Set (Fin N) :=
  {q | ∃ t, W.right (κ t).vertex = x ∧ ∃ j : Fin (m t), (j : ℕ) < I t ∧ (κ t).col j = q}

/-- The web in which the first columns of square blocks are split off. -/
abbrev kernelWeb : Web N :=
  W.refined (kernelColumns κ I)

/-- The entries in the first columns of square blocks. -/
def kernelEntries (a : (kernelWeb κ I).Vertex) : Set (Fin N × Fin N) :=
  {p | ∃ t, (κ t).vertex = a ∧ (∃ i, (κ t).row i = p.1) ∧
    ∃ j : Fin (m t), (j : ℕ) < I t ∧ (κ t).col j = p.2}

variable {κ} (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)

include hκ in
/-- The entries in the first columns of some of the square blocks are a union of blocks. -/
theorem isBlockUnion_kernelEntries_of_eq_or {J : ι → ℕ} (h : ∀ t, J t = 0 ∨ J t = I t) :
    IsBlockUnion (kernelWeb κ I) (kernelEntries κ J) := by
  rintro _ _ _ i' j' ⟨t, rfl, ⟨i, rfl⟩, j, hj, rfl⟩ hi hj'
  have e {s : ι} {j : ℕ} (hj : j < J s) : J s = I s := (h s).resolve_left (by lia)
  obtain ⟨-, h₂⟩ := refinedBlocks_eq_iff _ _ |>.1 hj'
  obtain ⟨s, hs, j'', h', rfl⟩ := h₂.1 ⟨t, rfl, j, e hj ▸ hj, rfl⟩
  obtain rfl := hκ hs
  exact ⟨s, rfl, (κ s).exists_row i i' (refinedBlocks_eq_iff _ _ |>.1 hi).1, j'',
    (e hj).symm ▸ h', rfl⟩

include hκ in
/-- The entries in the first columns of the square blocks are a union of blocks. -/
theorem isBlockUnion_kernelEntries :
    IsBlockUnion (kernelWeb κ I) (kernelEntries κ I) :=
  isBlockUnion_kernelEntries_of_eq_or I hκ fun _ ↦ .inr rfl

variable {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)

/-- The direct image of the locally constant functions on the closed substack where the first
columns of square blocks vanish. -/
def kernelPiece : Plus (Charts.WeilSheaf (W.stack k) F R) :=
  (QuotientStack.inverseImage (W.isSmooth_fromRefined (kernelColumns κ I) k)
    R).rightAdjoint.rightDerivedFunctorPlus.obj ((Charts.closedPart F R
      (nonzeroPart (isBlockUnion_kernelEntries I hκ) k) false).obj
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ ∅)))

end Kernel

end Web

end WebsterWilliamson
