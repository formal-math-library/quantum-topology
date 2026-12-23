/-
The elements of Aiston and Morton, put together from the rows and the columns of the diagram.
-/
import Canon.Homfly.AistonMorton
import Canon.Lemmas.Homfly.ColumnColoured.BlockPerm
import Canon.Lemmas.Young.AlcoveResidues

/-!
# The elements of Aiston and Morton from rows and columns

Aiston and Morton put on the strings of each row of a Young diagram `λ` the sum
`a_m = ∑ (x⁻¹s)^ℓ(π) ω_π` over the permutations of its `m` strings, which gives `E_λ(a)`, and
likewise `b_m = ∑ (-x⁻¹s⁻¹)^ℓ(π) ω_π` on the strings of each column. The permutations that preserve
the rows are the families of permutations of the single rows, so this is the sum over them by which
the library defines the element `e_λ`.

## Main results

* `Homfly.rowSum_eq_prod`: the sum over the permutations that preserve the rows is the product over
  the rows.
* `Homfly.aistonMortonElement_eq_placedRows`: the element `e_λ` from `E_λ(a)` and `E_λ∨(b)`.
-/

noncomputable section

open Equiv Braid Garside.Perm Homfly.ColumnColoured

/-- A product of sums is the sum over all choices of the products, in the given order. -/
theorem List.prod_ofFn_sum {A : Type*} [Semiring A] : ∀ {k : ℕ} {ι : Fin k → Type*}
    [∀ i, Fintype (ι i)] (f : ∀ i, ι i → A),
    (List.ofFn fun i => ∑ x, f i x).prod = ∑ p : ∀ i, ι i, (List.ofFn fun i => f i (p i)).prod
  | 0, ι, _, f => by simp
  | k + 1, ι, _, f => by
    rw [List.ofFn_succ, List.prod_cons, List.prod_ofFn_sum fun i => f i.succ,
      Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Fin.consEquiv ι).sum_comp]
    simp [List.ofFn_succ]

namespace YoungDiagram

variable {μ : YoungDiagram} {n : ℕ}

/-- The lengths of the rows add up to the number of cells. -/
theorem sum_fin_rowLen (h : μ.cells.card = n) : ∑ i : Fin (μ.colLen 0), μ.rowLen i = n := by
  rw [Fin.sum_univ_eq_sum_range fun i => μ.rowLen i]
  exact (sum_rowLen le_rfl).trans h

/-- In the row reading order the strings of the rows follow one another: the row of a string is the
one whose place it has. -/
theorem readingEquiv_row (h : μ.cells.card = n) (y : Fin n) :
    (ofLex (μ.readingEquiv h y : ℕ ×ₗ ℕ)).1 = ((Braid.cableSlot (fun i : Fin (μ.colLen 0) =>
      μ.rowLen i) (sum_fin_rowLen h) (Equiv.refl _)).symm y).1 := by
  set e := Braid.cableSlot (fun i : Fin (μ.colLen 0) => μ.rowLen i) (sum_fin_rowLen h)
    (Equiv.refl _) with he
  let g : Fin n → {x // x ∈ μ.cells.map toLex.toEmbedding} := fun y =>
    ⟨toLex (((e.symm y).1 : ℕ), ((e.symm y).2 : ℕ)), by
      simpa using mem_iff_lt_rowLen.2 (e.symm y).2.isLt⟩
  have hg : StrictMono g := by
    intro y y' hy
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective y
    obtain ⟨⟨i', j'⟩, rfl⟩ := e.surjective y'
    show toLex ((((e.symm (e ⟨i, j⟩)).1 : ℕ), ((e.symm (e ⟨i, j⟩)).2 : ℕ))) <
      toLex ((((e.symm (e ⟨i', j'⟩)).1 : ℕ), ((e.symm (e ⟨i', j'⟩)).2 : ℕ)))
    rw [e.symm_apply_apply, e.symm_apply_apply, Prod.Lex.toLex_lt_toLex]
    rcases lt_trichotomy i i' with hi | rfl | hi
    · exact Or.inl hi
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra hj
      rw [Fin.lt_def, he, Braid.cableSlot_val, Braid.cableSlot_val] at hy
      exact hj (Nat.add_lt_add_iff_left.1 hy)
    · exact absurd hy (Braid.cableSlot_lt (x := ⟨i', j'⟩) (y := ⟨i, j⟩) (sum_fin_rowLen h)
        (Equiv.refl _) (Or.inl hi)).asymm
  have hs : Function.Surjective g := by
    rintro ⟨c, hc⟩
    have hc' : ofLex c ∈ μ := by simpa using hc
    have h₁ : (ofLex c).1 < μ.colLen 0 :=
      mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le _) hc')
    refine ⟨e ⟨⟨(ofLex c).1, h₁⟩, ⟨(ofLex c).2, mem_iff_lt_rowLen.1 hc'⟩⟩, Subtype.ext ?_⟩
    show toLex _ = c
    rw [e.symm_apply_apply]
    rfl
  have : μ.readingEquiv h = hg.orderIsoOfSurjective g hs := Subsingleton.elim _ _
  rw [this]
  rfl

end YoungDiagram

namespace Homfly

variable {R : Type*} [CommRing R]

/-- A product of multiples of elements in a monoid algebra. -/
theorem prod_ofFn_single {G : Type*} [Monoid G] (c : R) : ∀ {k : ℕ} (g : Fin k → G) (m : Fin k → ℕ),
    (List.ofFn fun i => MonoidAlgebra.single (g i) (c ^ m i)).prod =
      MonoidAlgebra.single (List.ofFn g).prod (c ^ ∑ i, m i)
  | 0, _, _ => by simp [MonoidAlgebra.one_def]
  | k + 1, g, m => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_single c (fun i => g i.succ) fun i => m i.succ,
      MonoidAlgebra.single_mul_single, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, pow_add]

open scoped Classical in
/-- **The sum over the permutations that preserve the rows is the product over the rows** of the
sums over the permutations of their strings. -/
theorem rowSum_eq_prod (c : R) (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    rowSum c μ h = (List.ofFn fun i : Fin (μ.colLen 0) => ∑ π : Perm (Fin (μ.rowLen i)),
      MonoidAlgebra.single (BraidGroup.shiftHom (∑ k : Fin (i : ℕ), μ.rowLen k)
        (cableOffset_add_le (s := fun i : Fin (μ.colLen 0) => μ.rowLen i)
          (YoungDiagram.sum_fin_rowLen h) (Equiv.refl _) i)
        (Hecke.positivePermBraid π)) (c ^ invCount π)).prod := by
  have hM := YoungDiagram.sum_fin_rowLen h
  rw [List.prod_ofFn_sum, rowSum]
  have hf : Finset.univ.filter (fun π => π ∈ μ.rowStabilizer h) = Finset.univ.filter
      (fun x : Perm (Fin n) => ∀ y, ((cableSlot _ hM (Equiv.refl _)).symm (x y)).1 =
        ((cableSlot _ hM (Equiv.refl _)).symm y).1) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun y => ?_
    rw [YoungDiagram.readingEquiv_row, YoungDiagram.readingEquiv_row, Fin.ext_iff]
  rw [hf, sum_blockPerm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [positivePermBraid_blockPerm, invCount_blockPerm]
  exact (prod_ofFn_single c _ _).symm

/-- **The element of Aiston and Morton from the rows and the columns of the diagram**: `E c ν` is
the product, row after row of `ν`, of the sums `∑ c^ℓ(π) ω_π` over the permutations `π` of the
strings of the row, and `e_μ` is `β⁻¹ E_μ∨(b) β E_μ(a)` in the order of braid words, `β` being the
positive permutation braid between the two orders of the cells. -/
theorem aistonMortonElement_eq_placedRows (x s : Rˣ) (μ : YoungDiagram) :
    let o : BraidGroup μ.cells.card →* SkeinAlgebra R (↑x⁻¹) (s - ↑s⁻¹) μ.cells.card :=
      SkeinAlgebra.ofBraid _ _
    let E := fun (c : R) (ν : YoungDiagram) (h : ν.cells.card = μ.cells.card) =>
      (List.ofFn fun i : Fin (ν.colLen 0) => ∑ π : Perm (Fin (ν.rowLen i)), c ^ invCount π •
        o (BraidGroup.shiftHom (∑ k : Fin (i : ℕ), ν.rowLen k)
          (cableOffset_add_le (s := fun i : Fin (ν.colLen 0) => ν.rowLen i)
            (YoungDiagram.sum_fin_rowLen h) (Equiv.refl _) i) (Hecke.positivePermBraid π))).prod
    let β := Hecke.positivePermBraid (μ.transposeReading rfl)
    aistonMortonElement x s μ = o β⁻¹ * E (-(↑(x * s)⁻¹)) μ.transpose μ.card_cells_transpose *
      o β * E ↑(x⁻¹ * s) μ rfl := by
  intro o E β
  have hs : ∀ (b : BraidGroup μ.cells.card) (c : R),
      RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card)
        (MonoidAlgebra.single b c) = c • o b := fun b c => by
    rw [← mul_one c, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, smul_eq_mul, mul_one]
    rfl
  have hE : ∀ (c : R) (ν : YoungDiagram) (h : ν.cells.card = μ.cells.card),
      RingQuot.mkAlgHom R (skeinRel R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card)
        (rowSum c ν h) = E c ν h := fun c ν h => by
    rw [rowSum_eq_prod, map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, map_sum, hs]
    rfl
  rw [aistonMortonElement, aistonMortonSum, map_mul, map_mul, map_mul, hE, hE, hs, hs, one_smul,
    one_smul]
  rfl

end Homfly
