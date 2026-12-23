import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ColumnWebs
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ProjectorStack
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedStack

/-!
# Projectors whose images lie in the kernels of square matrices

Let square matrices act on some of the blocks of the matrices of projectors. The equations that the
products are zero define the variety of the projectors whose images lie in the kernels of the square
matrices. For the square blocks of a coloured diagram these are the equations of a closed substack
of the stack of projectors.

## Main definitions

* `WebsterWilliamson.BlockProjector.kernelIdeal x col M p`: the ideal of the equations.
* `WebsterWilliamson.BlockProjector.KernelRing x col b D M`: the functions on the variety.
* `WebsterWilliamson.Web.kernelEquations κ I k`: the equations on the stack of projectors.

## Main results

* `WebsterWilliamson.Web.ideal_kernelEquations`: the equations on the web in which the images are
  split off.
-/

open Matrix

noncomputable section

namespace WebsterWilliamson

open QuotientStack

namespace BlockProjector

variable {N : ℕ}

theorem submatrix_smul {b : Fin N → Fin N} {D : Set (Fin N)} {A : Type*} [CommRing A] {m : ℕ}
    {col : Fin m ↪ Fin N} (hcol : ∀ i q, b (col i) = b q → q ∈ Set.range col)
    (g : blockSubgroup b A) (p : BlockProjector b D A) : (g • p).matrix.submatrix col col =
      (blockSubgroup.corner A col hcol g).1 * p.matrix.submatrix col col *
        ((blockSubgroup.corner A col hcol g)⁻¹).1 := by
  rw [← map_inv, matrix_smul, submatrix_mul_of_eq_zero _ _ _ col,
    submatrix_mul_of_eq_zero _ _ _ col]
  · rfl
  · intro i j q hq
    rw [g.2 _ q fun h ↦ hq (hcol i q h), zero_mul]
  · intro i j q hq
    rw [g⁻¹.2 q _ fun h ↦ hq (hcol j q h.symm), mul_zero]

variable {E ι : Type} {m : ι → ℕ} (x : ι → E) (col : ∀ t, Fin (m t) ↪ Fin N)

section

variable {b : E → Fin N → Fin N} {D : E → Set (Fin N)} {A : Type*} [CommRing A]

/-- The ideal that the entries of the products of square matrices with blocks of projectors
generate. -/
def kernelIdeal (M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) A)
    (p : ∀ e, BlockProjector (b e) (D e) A) : Ideal A :=
  .span {c | ∃ t i j, (M t * (p (x t)).matrix.submatrix (col t) (col t)) i j = c}

variable {x col} {M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) A} {p : ∀ e, BlockProjector (b e) (D e) A}

theorem mul_mem_kernelIdeal (t : ι) (i j : Fin (m t)) :
    (M t * (p (x t)).matrix.submatrix (col t) (col t)) i j ∈ kernelIdeal x col M p :=
  Ideal.subset_span ⟨t, i, j, rfl⟩

theorem map_kernelIdeal {B : Type*} [CommRing B] (f : A →+* B) : (kernelIdeal x col M p).map f =
    kernelIdeal x col (fun t ↦ (M t).map f) fun e ↦ (p e).map f := by
  have h (t) (i j) : f ((M t * (p (x t)).matrix.submatrix (col t) (col t)) i j) =
      ((M t).map f * ((p (x t)).map f).matrix.submatrix (col t) (col t)) i j := by
    rw [map_matrix, submatrix_map, ← Matrix.map_mul, map_apply]
  rw [kernelIdeal, Ideal.map_span]
  congr 1
  ext c
  constructor
  · rintro ⟨_, ⟨t, i, j, rfl⟩, rfl⟩
    exact ⟨t, i, j, (h t i j).symm⟩
  · rintro ⟨t, i, j, rfl⟩
    exact ⟨_, ⟨t, i, j, rfl⟩, h t i j⟩

/-- The ideal of the equations does not grow under changes of the bases. -/
theorem kernelIdeal_smul_le (hcol : ∀ t i q, b (x t) (col t i) = b (x t) q → q ∈ Set.range (col t))
    (U : ∀ t, Matrix (Fin (m t)) (Fin (m t)) A) (g : ∀ e, blockSubgroup (b e) A) :
    kernelIdeal x col (fun t ↦ U t * M t *
      ((blockSubgroup.corner A (col t) (hcol t) (g (x t)))⁻¹).1) (fun e ↦ g e • p e) ≤
        kernelIdeal x col M p := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨t, i, j, rfl⟩
  rw [submatrix_smul (hcol t), ← mul_assoc, ← mul_assoc, Units.inv_mul_cancel_right,
    mul_assoc (U t)]
  simp only [mul_apply, Finset.sum_mul]
  refine Ideal.sum_mem _ fun i' _ ↦ Ideal.sum_mem _ fun j' _ ↦ ?_
  rw [← mul_apply]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (mul_mem_kernelIdeal t j' i'))

end

variable (b : E → Fin N → Fin N) (D : E → Set (Fin N)) {A : Type} [CommRing A]
  (M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) A)

/-- The functions on the variety of the projectors whose images lie in the kernels of square
matrices. -/
abbrev KernelRing : Type :=
  UniversalRing b D A ⧸ kernelIdeal x col (fun t ↦ (M t).map (algebraMap A (UniversalRing b D A)))
    (universal b D A)

/-- The universal projectors whose images lie in the kernels of square matrices. -/
def kernelUniversal (e : E) : BlockProjector (b e) (D e) (KernelRing x col b D M) :=
  (universal b D A e).map (Ideal.Quotient.mk _)

end BlockProjector

namespace Web

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} (κ : ∀ t, W.Corner (m t)) (I : ι → ℕ) (k : Type)
  [CommRing k]

/-- The equations of the projectors whose images lie in the kernels of square blocks. -/
def kernelEquations : Equations (W.projectors (kernelColumns κ I) k) where
  ideal {A} _ _ x := BlockProjector.kernelIdeal (fun t ↦ W.right (κ t).vertex) (fun t ↦ (κ t).col)
    (fun t ↦ matrixStack.points A (((κ t).map k).onPoints x.1)) x.2
  map_ideal f x := BlockProjector.map_kernelIdeal f.toRingHom
  ideal_smul_le {A} _ _ g x := by
    let g' : (W.stack k).Group A := g
    refine le_of_eq_of_le ?_ (BlockProjector.kernelIdeal_smul_le (fun t ↦ (κ t).exists_col)
      (fun t ↦ (matrixStack.group A (((κ t).map k).onGroup A g')).1.1) (W.group A g'))
    congr 1
    exact funext fun t ↦ congrArg (matrixStack.points A) (((κ t).map k).onPoints_smul g' x.1)

section Refined

variable {κ I k} (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {A : Type} [CommRing A]
  [Algebra k A]

include hκ in
/-- On the web in which the first columns of the square blocks are split off, the equations are
their entries. -/
theorem ideal_kernelEquations (x : ((kernelWeb κ I).stack k).Points A) :
    (kernelEquations κ I k).ideal ((W.toProjectors (kernelColumns κ I) k).onPoints x) =
      entryIdeal (kernelEntries κ I) x := by
  classical
  have key (t) (i j : Fin (m t)) :
      (((kernelWeb κ I).points A x (κ t).vertex).1.1.submatrix (κ t).row (κ t).col *
        (coordinateProjector (kernelColumns κ I (W.right (κ t).vertex)) A).submatrix (κ t).col
          (κ t).col) i j = ((kernelWeb κ I).points A x (κ t).vertex).1.1 ((κ t).row i)
            ((κ t).col j) * (kernelColumns κ I (W.right (κ t).vertex)).indicator 1 ((κ t).col j) := by
    rw [coordinateProjector, submatrix_diagonal_embedding, mul_diagonal]
    rfl
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨t, i, j, rfl⟩
    refine (congrArg (· ∈ _) (key t i j)).mpr ?_
    by_cases hj : (κ t).col j ∈ kernelColumns κ I (W.right (κ t).vertex)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(κ t).vertex, ((κ t).row i, (κ t).col j),
        ⟨t, rfl, ⟨i, rfl⟩, (mem_kernelColumns_iff hκ).1 hj⟩, rfl⟩)
    · rw [Set.indicator_of_notMem hj, mul_zero]
      exact zero_mem _
  · rintro _ ⟨_, ⟨_, _⟩, ⟨t, rfl, ⟨i, rfl⟩, j, hj, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨t, i, j, (key t i j).trans ?_⟩
    rw [Set.indicator_of_mem ((mem_kernelColumns_iff hκ).2 ⟨j, hj, rfl⟩), Pi.one_apply, mul_one]

/-- The closed substacks of the refined web and of the stack of projectors. -/
theorem mem_nonzeroPart_iff (x : ((kernelWeb κ I).stack k).Points A) :
    x ∈ (nonzeroPart (isBlockUnion_kernelEntries I hκ) k).1 A ↔
      (W.toProjectors (kernelColumns κ I) k).onPoints x ∈ (kernelEquations κ I k).openPart.1 A :=
  Eq.congr_left (ideal_kernelEquations hκ x).symm

end Refined

end Web

end WebsterWilliamson
