import Canon.MatrixFactorization.Equivariant.Morphism
import Canon.MatrixFactorization.Equivariant.Group
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The block of some consecutive strands

The matrices that are upper triangular but for the block of some consecutive indices are closed
under products, and taking the block is compatible with these.  So the Borel subgroup projects to
that of the block.

## Main definitions

* `FurtherTheory.blockIndex`: the indices of the block.
* `FurtherTheory.blockLabel`: the labels that describe the matrices.
* `FurtherTheory.blockHom`: the projection of groups.
-/

noncomputable section

open Matrix MatrixFactorization

namespace FurtherTheory

variable {a r n ℓ : ℕ}

/-- The indices `a, …, a + r - 1`. -/
def blockIndex (h : a + r ≤ n) : Fin r ↪o Fin n :=
  (Fin.natAddOrderEmb a).trans (Fin.castLEOrderEmb h)

@[simp]
theorem coe_blockIndex (h : a + r ≤ n) (i : Fin r) : (blockIndex h i : ℕ) = a + i :=
  rfl

theorem mem_range_blockIndex (h : a + r ≤ n) {k : Fin n} :
    k ∈ Set.range (blockIndex h) ↔ a ≤ k ∧ (k : ℕ) < a + r := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ => ⟨⟨k - a, by omega⟩, Fin.ext (by simp; omega)⟩⟩
  rintro ⟨i, rfl⟩
  simp

/-- The label of an index: that of the block is the same for all its indices. -/
def blockLabel (a r : ℕ) (k : Fin n) : ℕ :=
  if a ≤ k ∧ (k : ℕ) < a + r then a else k

theorem monotone_blockLabel (a r : ℕ) : Monotone (blockLabel (n := n) a r) := fun k l h => by
  have : (k : ℕ) ≤ l := h
  unfold blockLabel
  split_ifs <;> omega

theorem blockTriangular_of_upper {A : Matrix (Fin n) (Fin n) ℂ} (h : A.BlockTriangular id) :
    A.BlockTriangular (blockLabel a r) := fun _ _ hij =>
  h ((monotone_blockLabel a r).reflect_lt hij)

theorem submatrix_mul_of_blockTriangular (h : a + r ≤ n) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.BlockTriangular (blockLabel a r)) (hB : B.BlockTriangular (blockLabel a r)) :
    (A * B).submatrix (blockIndex h) (blockIndex h) =
      A.submatrix (blockIndex h) (blockIndex h) * B.submatrix (blockIndex h) (blockIndex h) := by
  ext i j
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective _ (blockIndex h).injective _ _ (fun k hk => ?_)
    fun _ => rfl).symm
  rw [mem_range_blockIndex] at hk
  have hl : ∀ i : Fin r, blockLabel a r (blockIndex h i) = a := fun i => if_pos (by simp)
  have hk' : blockLabel a r k = k := if_neg hk
  rcases lt_or_ge (k : ℕ) a with h' | h'
  · rw [hA (by rwa [hl, hk']), zero_mul]
  · have := j.2
    rw [hB (by rw [hl, hk']; omega), mul_zero]

theorem submatrix_one (h : a + r ≤ n) :
    (1 : Matrix (Fin n) (Fin n) ℂ).submatrix (blockIndex h) (blockIndex h) = 1 :=
  Matrix.submatrix_one _ (blockIndex h).injective

theorem blockTriangular_inv {g : GL (Fin n) ℂ} (hg : g.val.BlockTriangular (blockLabel a r)) :
    (g⁻¹).val.BlockTriangular (blockLabel a r) := by
  rw [Matrix.coe_units_inv]
  have := g.isUnit.invertible
  exact blockTriangular_inv_of_blockTriangular hg

/-- The block of an invertible matrix. -/
def blockUnit (h : a + r ≤ n) (g : GL (Fin n) ℂ) (hg : g.val.BlockTriangular (blockLabel a r)) :
    GL (Fin r) ℂ where
  val := g.val.submatrix (blockIndex h) (blockIndex h)
  inv := (g⁻¹).val.submatrix (blockIndex h) (blockIndex h)
  val_inv := by
    rw [← submatrix_mul_of_blockTriangular h hg (blockTriangular_inv hg), Units.mul_inv,
      submatrix_one]
  inv_val := by
    rw [← submatrix_mul_of_blockTriangular h (blockTriangular_inv hg) hg, Units.inv_mul,
      submatrix_one]

@[simp]
theorem coe_blockUnit (h : a + r ≤ n) (g : GL (Fin n) ℂ)
    (hg : g.val.BlockTriangular (blockLabel a r)) :
    (blockUnit h g hg).val = g.val.submatrix (blockIndex h) (blockIndex h) :=
  rfl

@[simp]
theorem coe_inv_blockUnit (h : a + r ≤ n) (g : GL (Fin n) ℂ)
    (hg : g.val.BlockTriangular (blockLabel a r)) :
    ((blockUnit h g hg)⁻¹).val = (g⁻¹).val.submatrix (blockIndex h) (blockIndex h) :=
  rfl

theorem blockTriangular_borel (b : borelSubgroup n) :
    (b : GL (Fin n) ℂ).val.BlockTriangular (blockLabel a r) :=
  blockTriangular_of_upper b.2

/-- The projection of the Borel subgroup to that of the block. -/
def blockBorel (h : a + r ≤ n) : borelSubgroup n →* borelSubgroup r where
  toFun b := ⟨blockUnit h b (blockTriangular_borel b), fun _ _ hij =>
    b.2 ((blockIndex h).strictMono hij)⟩
  map_one' := Subtype.ext (Units.ext (submatrix_one h))
  map_mul' b c := Subtype.ext (Units.ext (submatrix_mul_of_blockTriangular h
    (blockTriangular_borel b) (blockTriangular_borel c)))

@[simp]
theorem coe_blockBorel (h : a + r ≤ n) (b : borelSubgroup n) :
    (blockBorel h b : GL (Fin r) ℂ).val =
      (b : GL (Fin n) ℂ).val.submatrix (blockIndex h) (blockIndex h) :=
  rfl

/-- The roots of the block. -/
def blockRoot (h : a + r ≤ n) : Root r ℓ ↪ Root n ℓ where
  toFun b := ⟨b.copy, blockIndex h b.row, blockIndex h b.col,
    (blockIndex h).strictMono b.row_lt_col⟩
  inj' b c e := by
    rw [Root.mk.injEq, (blockIndex h).injective.eq_iff, (blockIndex h).injective.eq_iff] at e
    exact Root.ext e.1 e.2.1 e.2.2

theorem blockRoot_strictMono (h : a + r ≤ n) : StrictMono (blockRoot (ℓ := ℓ) h) := fun b c e => by
  rw [Root.lt_iff] at e ⊢
  show b.copy < c.copy ∨ b.copy = c.copy ∧ (blockIndex h b.row < blockIndex h c.row ∨
    blockIndex h b.row = blockIndex h c.row ∧ blockIndex h b.col < blockIndex h c.col)
  simpa using e

theorem mem_range_blockRoot (h : a + r ≤ n) {b : Root n ℓ} :
    b ∈ Set.range (blockRoot h) ↔ a ≤ b.row ∧ (b.col : ℕ) < a + r := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨Nat.le_add_right a _, Nat.add_lt_add_left b.col.2 a⟩
  · rintro ⟨h₁, h₂⟩
    have hlt : (b.row : ℕ) < b.col := b.row_lt_col
    obtain ⟨i, hi⟩ := (mem_range_blockIndex h).2 ⟨h₁, hlt.trans h₂⟩
    obtain ⟨j, hj⟩ := (mem_range_blockIndex h).2 ⟨h₁.trans hlt.le, h₂⟩
    exact ⟨⟨b.copy, i, j, (blockIndex h).lt_iff_lt.1 (hi ▸ hj ▸ b.row_lt_col)⟩, Root.ext rfl hi hj⟩

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The projection of groups to the block. -/
def blockHom (G : Type) [Group G] (ℓ : ℕ) (h : a + r ≤ n) : EquivGroup G n ℓ →* EquivGroup G r ℓ where
  toFun g := (g.1, fun k => blockBorel h (g.2.1 k), g.2.2)
  map_one' := Prod.ext rfl (Prod.ext (funext fun _ => map_one (blockBorel h)) rfl)
  map_mul' _ _ := Prod.ext rfl (Prod.ext (funext fun _ => map_mul (blockBorel h) _ _) rfl)

/-- The projection of strong groups to the block. -/
def blockStrong (G : Type) [Group G] (ℓ : ℕ) (h : a + r ≤ n) :
    StrongGroup G n ℓ →* StrongGroup G r ℓ where
  toFun s := (s.1, fun k i => s.2.1 k (blockIndex h i), s.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem blockHom_strongIncl (h : a + r ≤ n) (s : StrongGroup G n ℓ) :
    blockHom G ℓ h (strongIncl G n ℓ s) = strongIncl G r ℓ (blockStrong G ℓ h s) :=
  Prod.ext rfl (Prod.ext (funext fun _ => Subtype.ext (Units.ext
    (Matrix.submatrix_diagonal _ _ (blockIndex h).injective))) rfl)

theorem monomialWeight_blockRoot (h : a + r ≤ n) (U : Finset (Root r ℓ)) (s : StrongGroup G n ℓ) :
    monomialWeight G (U.map (blockRoot h)) s = monomialWeight G U (blockStrong G ℓ h s) := by
  simp [monomialWeight, Finset.prod_map]
  rfl

theorem blockBorel_borelTransvection (h : a + r ≤ n) {i j : Fin r} (hij : i < j) (t : ℂ) :
    blockBorel h (borelTransvection (blockIndex h i) (blockIndex h j)
      ((blockIndex h).strictMono hij) t) = borelTransvection i j hij t := by
  refine Subtype.ext (Units.ext (Matrix.ext fun p q => ?_))
  simp [transvection, Matrix.single_apply, Matrix.one_apply]

theorem blockBorel_borelTransvection_of_notMem (h : a + r ≤ n) {i j : Fin n} (hij : i < j)
    (hb : ¬(a ≤ i ∧ (j : ℕ) < a + r)) (t : ℂ) : blockBorel h (borelTransvection i j hij t) = 1 := by
  refine Subtype.ext (Units.ext (Matrix.ext fun p q => ?_))
  have hne : ¬(i = blockIndex h p ∧ j = blockIndex h q) := by
    rintro ⟨rfl, rfl⟩
    exact hb (by simp)
  simp [transvection, Matrix.one_apply, hne]

theorem blockHom_rootSubgroup (h : a + r ≤ n) (b : Root r ℓ) (t : ℂ) :
    blockHom G ℓ h (rootSubgroup (blockRoot h b) t) = rootSubgroup b t := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  show blockBorel h (Function.update (1 : Fin ℓ → borelSubgroup n) b.copy
    (borelTransvection _ _ _ t) k) = Function.update (1 : Fin ℓ → borelSubgroup r) b.copy _ k
  by_cases hk : k = b.copy
  · subst hk
    simp only [Function.update_self]
    exact blockBorel_borelTransvection h b.row_lt_col t
  · simp only [Function.update_of_ne hk]
    exact map_one _

theorem blockHom_rootSubgroup_of_notMem (h : a + r ≤ n) {b : Root n ℓ}
    (hb : b ∉ Set.range (blockRoot h)) (t : ℂ) : blockHom G ℓ h (rootSubgroup b t) = 1 := by
  rw [mem_range_blockRoot] at hb
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  show blockBorel h (Function.update (1 : Fin ℓ → borelSubgroup n) b.copy
    (borelTransvection _ _ _ t) k) = 1
  by_cases hk : k = b.copy
  · subst hk
    rw [Function.update_self]
    exact blockBorel_borelTransvection_of_notMem h b.row_lt_col hb t
  · rw [Function.update_of_ne hk]
    exact map_one _

theorem comp_blockHom_mem (h : a + r ≤ n) {f : EquivGroup G r ℓ → ℂ}
    (hf : f ∈ equivGroupRing R₀ r ℓ) :
    (fun g => f (blockHom G ℓ h g)) ∈ equivGroupRing R₀ n ℓ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, ha, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr
        ⟨(p.1, blockIndex h p.2.1, blockIndex h p.2.2), rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(p.1, blockIndex h p.2), rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hx with rfl | rfl | rfl | rfl <;> simp [blockHom]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

end FurtherTheory
