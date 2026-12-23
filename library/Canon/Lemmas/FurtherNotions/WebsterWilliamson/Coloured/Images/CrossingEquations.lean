import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ColumnWebs
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ProjectorImages
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ProjectorStack
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.EntryEquations

/-!
# Projectors whose images contain the first columns of square blocks

Let the first columns of the square blocks of a coloured diagram be split off from the edges on the
right. Where these columns are zero, their image is a summand of a vector bundle of the edge on the
left. The web in which this summand is split off, too, is locally the stack of the projectors to it.

## Main definitions

* `WebsterWilliamson.Web.crossingWeb κ I`: the web in which the indices of the first columns are
  split off on both sides.
* `WebsterWilliamson.Web.crossingEntries κ I`: the entries that vanish if the columns span the
  summand on the left.
* `WebsterWilliamson.Web.crossingEquations κ I k`: the equations of the projectors whose images
  contain the columns.

## Main results

* `WebsterWilliamson.Web.ideal_crossingEquations`: the equations on the web.
* `WebsterWilliamson.Web.exists_forall_ideal_eq_bot_iff`: the equations determine the images of the
  projectors.
-/

open Matrix

noncomputable section

namespace WebsterWilliamson.Web

open QuotientStack

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} (κ : ∀ t, W.Corner (m t)) (I : ι → ℕ)

/-- The first columns of square blocks, as indices of the edges on the left. -/
def kernelRows (x : (kernelWeb κ I).Edge) : Set (Fin N) :=
  {q | ∃ t, W.left (κ t).vertex = x ∧ ∃ j : Fin (m t), (j : ℕ) < I t ∧ (κ t).col j = q}

/-- The web in which the indices of the first columns are split off both edges. -/
abbrev crossingWeb : Web N :=
  (kernelWeb κ I).refined (kernelRows κ I)

/-- The map from the web in which the indices of the first columns are split off both edges. -/
abbrev fromCrossing : (crossingWeb κ I).Hom (kernelWeb κ I) :=
  (kernelWeb κ I).fromRefined (kernelRows κ I)

/-- The entries in the first columns of square blocks, without those in the rows with the same
indices. -/
def crossingEntries (a : (crossingWeb κ I).Vertex) : Set (Fin N × Fin N) :=
  {p | ∃ t, (κ t).vertex = a ∧ (∃ j : Fin (m t), (j : ℕ) < I t ∧ (κ t).col j = p.2) ∧
    ¬ ∃ j : Fin (m t), (j : ℕ) < I t ∧ (κ t).col j = p.1}

variable {κ I}

theorem mem_kernelRows_iff (hκ' : Function.Injective fun t ↦ W.left (κ t).vertex) {t : ι}
    {q : Fin N} : q ∈ kernelRows κ I (W.left (κ t).vertex) ↔
      ∃ j : Fin (m t), (j : ℕ) < I t ∧ (κ t).col j = q := by
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun h ↦ ⟨t, rfl, h⟩⟩
  obtain rfl := hκ' hs
  exact h

variable (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
  (hκ' : Function.Injective fun t ↦ W.left (κ t).vertex)

include hκ hκ' in
theorem isBlockUnion_crossingEntries : IsBlockUnion (crossingWeb κ I) (crossingEntries κ I) := by
  rintro _ i _ i' j' ⟨t, rfl, ⟨j, hj, rfl⟩, hi⟩ hi' hj'
  refine ⟨t, rfl, ?_, ?_⟩
  · have h₁ := refinedBlocks_eq_iff _ _ |>.1 hj'
    have h₂ := refinedBlocks_eq_iff _ _ |>.1 h₁.1
    exact (mem_kernelColumns_iff hκ).1 (h₂.2.1 ⟨t, rfl, j, hj, rfl⟩)
  · rw [← mem_kernelRows_iff hκ'] at hi ⊢
    exact fun h ↦ hi ((refinedBlocks_eq_iff _ _ |>.1 hi').2.2 h)

include hκ hκ' in
theorem kernelRows_eq (t : ι) :
    kernelRows κ I (W.left (κ t).vertex) = kernelColumns κ I (W.right (κ t).vertex) :=
  Set.ext fun _ ↦ (mem_kernelRows_iff hκ').trans (mem_kernelColumns_iff hκ).symm

section Ideal

variable {A : Type*} [CommRing A]

/-- The ideal that the entries of some matrices generate. -/
def matrixIdeal (M : ι → Matrix (Fin N) (Fin N) A) : Ideal A :=
  .span {c | ∃ t i j, M t i j = c}

variable {M : ι → Matrix (Fin N) (Fin N) A}

theorem map_matrixIdeal {B : Type*} [CommRing B] (f : A →+* B) :
    (matrixIdeal M).map f = matrixIdeal fun t ↦ (M t).map f := by
  rw [matrixIdeal, Ideal.map_span]
  congr 1
  ext c
  constructor
  · rintro ⟨_, ⟨t, i, j, rfl⟩, rfl⟩
    exact ⟨t, i, j, rfl⟩
  · rintro ⟨t, i, j, rfl⟩
    exact ⟨_, ⟨t, i, j, rfl⟩, rfl⟩

theorem matrixIdeal_mul_mul_le (U V : ι → Matrix (Fin N) (Fin N) A) :
    matrixIdeal (fun t ↦ U t * M t * V t) ≤ matrixIdeal M := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨t, i, j, rfl⟩
  simp only [mul_apply, Finset.sum_mul]
  exact Ideal.sum_mem _ fun j' _ ↦ Ideal.sum_mem _ fun i' _ ↦ Ideal.mul_mem_right _ _
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, i', j', rfl⟩))

theorem matrixIdeal_eq_bot_iff : matrixIdeal M = ⊥ ↔ ∀ t, M t = 0 := by
  rw [matrixIdeal, Ideal.span_eq_bot]
  refine ⟨fun h t ↦ Matrix.ext fun i j ↦ h _ ⟨t, i, j, rfl⟩, ?_⟩
  rintro h _ ⟨t, i, j, rfl⟩
  rw [h, Matrix.zero_apply]

end Ideal

section Equations

variable {k : Type} [CommRing k] {A : Type} [CommRing A] [Algebra k A]

/-- The first columns of a square block, with zeros in the other columns. -/
def columnMatrix (x : ((kernelWeb κ I).stack k).Points A) (t : ι) : Matrix (Fin N) (Fin N) A :=
  ((kernelWeb κ I).points A x (κ t).vertex).1.1 *
    coordinateProjector (kernelColumns κ I (W.right (κ t).vertex)) A

theorem map_columnMatrix {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (x : ((kernelWeb κ I).stack k).Points A) (t : ι) :
    (columnMatrix x t).map f = columnMatrix (mapPoint f x) t := by
  refine (Matrix.map_mul (f := f.toRingHom)).trans ?_
  rw [map_coordinateProjector]
  rfl

theorem coordinateProjector_mul_of_refined {b : Fin N → Fin N} {D : Set (Fin N)}
    (g : blockSubgroup (refinedBlocks b D) A) :
    coordinateProjector D A * g.1.1 = g.1.1 * coordinateProjector D A := by
  classical
  ext i j
  rw [coordinateProjector, diagonal_mul, mul_diagonal]
  by_cases h : refinedBlocks b D i = refinedBlocks b D j
  · have := ((refinedBlocks_eq_iff _ _).1 h).2
    simp [Set.indicator_apply, this]
  · rw [g.2 i j h, mul_zero, zero_mul]

theorem columnMatrix_smul (g : ((kernelWeb κ I).stack k).Group A)
    (x : ((kernelWeb κ I).stack k).Points A) (t : ι) : columnMatrix (g • x) t =
      ((kernelWeb κ I).group A g (W.left (κ t).vertex)).1.1 * columnMatrix x t *
        ((kernelWeb κ I).group A g (W.right (κ t).vertex))⁻¹.1.1 := by
  let r := ((kernelWeb κ I).group A g (W.right (κ t).vertex))⁻¹
  let l := (kernelWeb κ I).group A g (W.left (κ t).vertex)
  let y := ((kernelWeb κ I).points A x (κ t).vertex).1.1
  let π := coordinateProjector (kernelColumns κ I (W.right (κ t).vertex)) A
  have hr : π * r.1.1 = r.1.1 * π := coordinateProjector_mul_of_refined r
  change l.1.1 * y * r.1.1 * π = l.1.1 * (y * π) * r.1.1
  rw [mul_assoc, ← hr, ← mul_assoc, ← mul_assoc]

variable (κ I k) in
/-- The equations of the projectors on the left whose images contain the first columns of the square
blocks. -/
def crossingEquations : Equations ((kernelWeb κ I).projectors (kernelRows κ I) k) where
  ideal {A} _ _ x := matrixIdeal fun t ↦
    (1 - (x.2 (W.left (κ t).vertex)).matrix) * columnMatrix x.1 t
  map_ideal {A B} _ _ _ _ f x := by
    refine (map_matrixIdeal f.toRingHom).trans (congrArg matrixIdeal (funext fun t ↦ ?_))
    refine (f.toRingHom.mapMatrix.map_mul _ _).trans ?_
    rw [map_sub, map_one]
    exact congrArg (_ * ·) (map_columnMatrix f x.1 t)
  ideal_smul_le {A} _ _ g x := by
    refine le_of_eq_of_le (congrArg matrixIdeal (funext fun t ↦ ?_)) (matrixIdeal_mul_mul_le
      (fun t ↦ ((kernelWeb κ I).group A g (W.left (κ t).vertex)).1.1)
        fun t ↦ ((kernelWeb κ I).group A g (W.right (κ t).vertex))⁻¹.1.1)
    let x₁ : ((kernelWeb κ I).stack k).Points A := x.1
    let g' : ((kernelWeb κ I).stack k).Group A := g
    let l := (kernelWeb κ I).group A g' (W.left (κ t).vertex)
    have hl : l⁻¹.1.1 * l.1.1 = 1 := l.1.inv_mul
    let p := (x.2 (W.left (κ t).vertex)).matrix
    change (1 - l.1.1 * p * l⁻¹.1.1) * columnMatrix (g' • x₁) t =
      l.1.1 * ((1 - p) * columnMatrix x₁ t) * _
    rw [columnMatrix_smul, sub_mul, one_mul, sub_mul, one_mul, mul_sub, sub_mul]
    simp only [mul_assoc]
    rw [← mul_assoc l⁻¹.1.1, hl, one_mul]

theorem one_sub_mul_coordinateProjector_apply (D C : Set (Fin N)) (M : Matrix (Fin N) (Fin N) A)
    (i j : Fin N) :
    ((1 - coordinateProjector D A) * (M * coordinateProjector C A)) i j =
      Dᶜ.indicator (fun i ↦ C.indicator (M i) j) i := by
  classical
  by_cases hi : i ∈ D <;> by_cases hj : j ∈ C <;>
    simp [sub_mul, coordinateProjector, diagonal_mul, mul_diagonal, hi, hj]

include hκ hκ' in
/-- On the web in which the indices are split off on both sides, the equations are entries. -/
theorem ideal_crossingEquations (x : ((crossingWeb κ I).stack k).Points A) :
    (crossingEquations κ I k).ideal (((kernelWeb κ I).toProjectors (kernelRows κ I) k).onPoints x) =
      entryIdeal (crossingEntries κ I) x := by
  have key (t i j) := one_sub_mul_coordinateProjector_apply (kernelRows κ I (W.left (κ t).vertex))
    (kernelColumns κ I (W.right (κ t).vertex)) ((crossingWeb κ I).points A x (κ t).vertex).1.1 i j
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨t, i, j, rfl⟩
    refine (congrArg (· ∈ _) (key t i j)).mpr ?_
    by_cases hi : i ∈ kernelRows κ I (W.left (κ t).vertex)
    · rw [Set.indicator_of_notMem (not_not.2 hi)]
      exact zero_mem _
    · rw [Set.indicator_of_mem hi]
      by_cases hj : j ∈ kernelColumns κ I (W.right (κ t).vertex)
      · rw [Set.indicator_of_mem hj]
        exact Ideal.subset_span ⟨(κ t).vertex, (i, j), ⟨t, rfl, (mem_kernelColumns_iff hκ).1 hj,
          (mem_kernelRows_iff hκ').not.1 hi⟩, rfl⟩
      · rw [Set.indicator_of_notMem hj]
        exact zero_mem _
  · rintro _ ⟨_, ⟨i, j⟩, ⟨t, rfl, hj, hi⟩, rfl⟩
    refine Ideal.subset_span ⟨t, i, j, (key t i j).trans ?_⟩
    rw [Set.indicator_of_mem ((mem_kernelRows_iff hκ').not.2 hi),
      Set.indicator_of_mem ((mem_kernelColumns_iff hκ).2 hj)]

include hκ hκ' in
/-- If the images of projectors contain the first columns, then these are zero in the square
blocks. -/
theorem entryIdeal_kernelEntries_le
    (h₁ : ∀ t (j : Fin (m t)), (j : ℕ) < I t → (κ t).col j ∉ Set.range (κ t).row)
    (x : ((kernelWeb κ I).projectors (kernelRows κ I) k).Points A) :
    entryIdeal (kernelEntries κ I) (((kernelWeb κ I).ofProjectors (kernelRows κ I) k).onPoints x) ≤
      (crossingEquations κ I k).ideal x := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨_, ⟨i, j⟩, ⟨t, rfl, ⟨i, rfl⟩, hj⟩, rfl⟩
  let x₁ : ((kernelWeb κ I).stack k).Points A := x.1
  let p := x.2 (W.left (κ t).vertex)
  have hp (q : Fin N) : p.matrix ((κ t).row i) q = 0 := by
    by_cases hq : (kernelWeb κ I).edge (W.left (κ t).vertex) ((κ t).row i) =
      (kernelWeb κ I).edge (W.left (κ t).vertex) q
    · refine p.matrix_apply_eq_zero fun q' hq' h ↦ ?_
      obtain ⟨j, hj, rfl⟩ := (mem_kernelRows_iff hκ').1 hq'
      exact h₁ t j hj ((κ t).exists_row i _ ((refinedBlocks_eq_iff _ _).1 (hq.trans h.symm)).1)
    · exact p.apply_eq_zero _ _ hq
  refine Ideal.subset_span ⟨t, (κ t).row i, j, ?_⟩
  change ((1 - p.matrix) * columnMatrix x₁ t) ((κ t).row i) j = _
  rw [sub_mul, one_mul, Matrix.sub_apply, mul_apply,
    Finset.sum_eq_zero fun q _ ↦ by rw [hp, zero_mul], sub_zero, columnMatrix, coordinateProjector,
    mul_diagonal, Set.indicator_of_mem ((mem_kernelColumns_iff hκ).2 hj), Pi.one_apply, mul_one]
  rfl

variable (hlr : ∀ s t, W.left (κ s).vertex ≠ W.right (κ t).vertex)
  (h₂ : ∀ t (j : Fin (m t)), (j : ℕ) < I t → ∀ q,
    W.vertex (κ t).vertex q = W.vertex (κ t).vertex ((κ t).col j) ↔ q ∈ Set.range (κ t).row ∨
      W.edge (W.left (κ t).vertex) q = W.edge (W.left (κ t).vertex) ((κ t).col j))

include hκ hκ' hlr h₂ in
/-- Where the first columns of the square blocks are zero, the equations determine the images of the
projectors. -/
theorem exists_forall_ideal_eq_bot_iff {y : ((kernelWeb κ I).stack k).Points A}
    (hy : entryIdeal (kernelEntries κ I) y = ⊥) :
    ∃ e : ∀ x, BlockProjector ((kernelWeb κ I).edge x) (kernelRows κ I x) A,
      ∀ {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C)
        (p : ∀ x, BlockProjector ((kernelWeb κ I).edge x) (kernelRows κ I x) C),
          (crossingEquations κ I k).ideal
            ((mapPoint f y, p) : ((kernelWeb κ I).stack k).Points C × _) = ⊥ ↔
              ∀ x, (p x).matrix * ((e x).map f.toRingHom).matrix =
                ((e x).map f.toRingHom).matrix := by
  have key (x : (kernelWeb κ I).Edge) :
      ∃ e : BlockProjector ((kernelWeb κ I).edge x) (kernelRows κ I x) A,
      ∀ {C : Type} [CommRing C] (f : A →+* C) (p : Matrix (Fin N) (Fin N) C),
        p * (e.map f).matrix = (e.map f).matrix ↔ ∀ t, W.left (κ t).vertex = x →
          p * (columnMatrix y t).map f = (columnMatrix y t).map f := by
    by_cases hx : ∃ t, W.left (κ t).vertex = x
    · obtain ⟨t, rfl⟩ := hx
      let g := (kernelWeb κ I).points A y (κ t).vertex
      have hg : g⁻¹.1.1 * g.1.1 = 1 := g.1.inv_mul
      have hu (i j) (hij : (kernelWeb κ I).edge (W.left (κ t).vertex) i ≠
          (kernelWeb κ I).edge (W.left (κ t).vertex) j) : columnMatrix y t i j = 0 := by
        rw [columnMatrix, coordinateProjector, mul_diagonal]
        by_cases hj' : j ∈ kernelColumns κ I (W.right (κ t).vertex)
        · obtain ⟨j, hj, rfl⟩ := (mem_kernelColumns_iff hκ).1 hj'
          refine mul_eq_zero_of_left ?_ _
          by_cases hi : W.vertex (κ t).vertex i = W.vertex (κ t).vertex ((κ t).col j)
          · refine ((h₂ t j hj i).1 hi).elim (fun hi ↦ ?_) fun hi ↦ (hij ?_).elim
            · exact (Ideal.span_eq_bot.1 hy) _ ⟨_, (i, (κ t).col j), ⟨t, rfl, hi, j, hj, rfl⟩, rfl⟩
            · exact (refinedBlocks_eq_iff _ _).2 ⟨hi, ⟨fun ⟨s, hs, _⟩ ↦ (hlr t s hs.symm).elim,
                fun ⟨s, hs, _⟩ ↦ (hlr t s hs.symm).elim⟩⟩
          · exact g.2 i _ hi
        · rw [Set.indicator_of_notMem hj', mul_zero]
      obtain ⟨e, he⟩ := BlockProjector.exists_forall_mul_eq_iff (r := g⁻¹.1.1)
        (D := kernelRows κ I (W.left (κ t).vertex)) hu
          (by rw [columnMatrix, ← mul_assoc, hg, one_mul, kernelRows_eq hκ hκ']) (by
            rw [columnMatrix, kernelRows_eq hκ hκ', mul_assoc, coordinateProjector_mul,
              Set.inter_self])
      refine ⟨e, fun f p ↦ (he f p).trans ⟨fun h s hs ↦ ?_, fun h ↦ h t rfl⟩⟩
      obtain rfl := hκ' hs
      exact h
    · refine ⟨.coordinate _ _ _, fun f p ↦ ⟨fun _ t ht ↦ (hx ⟨t, ht⟩).elim, fun _ ↦ ?_⟩⟩
      have hx' : kernelRows κ I x = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨t, ht, _⟩ ↦ hx ⟨t, ht⟩
      rw [BlockProjector.map_matrix, BlockProjector.coordinate_matrix, map_coordinateProjector, hx',
        coordinateProjector_empty, mul_zero]
  choose e he using key
  refine ⟨e, fun {C} _ _ f p ↦ ?_⟩
  simp only [he]
  refine matrixIdeal_eq_bot_iff.trans ⟨?_, fun h t ↦ ?_⟩
  · rintro h _ t rfl
    have h : (1 - (p (W.left (κ t).vertex)).matrix) * columnMatrix (mapPoint f y) t = 0 := h t
    rw [sub_mul, one_mul, ← map_columnMatrix, sub_eq_zero] at h
    exact h.symm
  · have h : (p (W.left (κ t).vertex)).matrix * (columnMatrix y t).map f =
      (columnMatrix y t).map f := h _ t rfl
    change (1 - (p (W.left (κ t).vertex)).matrix) * columnMatrix (mapPoint f y) t = 0
    rw [sub_mul, one_mul, ← map_columnMatrix, h, sub_self]

end Equations

end WebsterWilliamson.Web
