/-
Bridge between the two descriptions of the differential of the grid complex over the field with
two elements: `Grid.gridBoundary` of `Canon/Topology/Knot/Grid/Complex.lean` and
`Grid.Diagram.gridDifferential` of `Canon/Grid/Complex.lean`.
-/
import Canon.Topology.Knot.Grid.Complex
import Canon.Lemmas.Grid.LegacyRect
import Canon.Lemmas.Grid.LegacyGrading
import Canon.Lemmas.Grid.Complex
import Canon.Lemmas.Grid.DifferentialSq

/-!
# The differential of the grid complex over `𝔽₂`: the two descriptions agree

`Grid.gridBoundary G` sums, for a state `x`, over the states `y` and the empty rectangles from
`x` to `y`; `Grid.Diagram.differential` sums over the empty rectangles that start at `x`.  This
file proves that they are the same map, and deduces that `Grid.gridBoundary G` squares to zero.

## Main results

* `Grid.Legacy.weightedRectSum_single`: the weighted count of empty rectangles on a multiple of
  a state, as a finite sum.
* `Grid.Legacy.gridBoundary_eq_differential`, `Grid.Legacy.gridBoundary_eq_gridDifferential`:
  the two differentials agree.
* `Grid.Legacy.gridBoundary_comp_gridBoundary`: `∂⁻ ∘ ∂⁻ = 0`.
* `Grid.Legacy.gridMaslovPiece_eq`, `Grid.Legacy.gridFiltration_eq`: the Maslov summands and the
  levels of the Alexander filtration of the two descriptions agree.
* `Grid.Legacy.gridBoundary_mem_gridMaslovPiece`, `Grid.Legacy.gridBoundary_mem_gridFiltration`:
  `∂⁻` lowers the Maslov grading by one and preserves the Alexander filtration.
-/

namespace Grid

namespace Legacy

open MvPolynomial

variable {n : ℕ} (G : GridDiagram n)

/-- The number of times the `O` of column `i` appears in a rectangle is the value of the 2-chain
of the rectangle at the square of that `O`. -/
theorem oCount_eq (i : Fin n) (r : Rectangle n) :
    oCount G i r = ((toRectB r).chain (i, (toDiagram G).O i)).toNat := by
  rw [chain_toRectB]
  change (if (i, G.O i) ∈ r.squares then 1 else 0) =
    (if (i, G.O i) ∈ r.squares then (1 : ℤ) else 0).toNat
  split_ifs <;> rfl

/-- The weighted count of empty rectangles on a multiple `p · x` of a grid state, as a finite
sum over the empty rectangles of `Canon/Grid/Rect.lean` that start at `x`. -/
theorem weightedRectSum_single (k : Type*) [CommRing k]
    (w : ∀ x y : Equiv.Perm (Fin n), EmptyRect x y → k) (x : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) k) :
    weightedRectSum G k w (Finsupp.single x p) =
      ∑ y : Equiv.Perm (Fin n), ∑ r : EmptyRect x y,
        Finsupp.single y (p * (C (w x y r) * ∏ i : Fin n, X i ^ oCount G i r.1)) := by
  simp only [weightedRectSum, Finsupp.linearCombination_single, Finset.smul_sum,
    finsum_eq_sum_of_fintype, Finsupp.smul_single, smul_eq_mul]

/-- The differential `Grid.gridBoundary` of the grid complex over the field with two elements is
the count of empty rectangles `Grid.Diagram.differential` of the grid diagram with the same
decorations, whatever signs are given to the rectangles. -/
theorem gridBoundary_eq_differential (S : EmptyRectB n → ℤˣ) :
    gridBoundary G = (toDiagram G).differential (ZMod 2) S := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [gridBoundary, weightedRectSum_single, Diagram.differential_single,
    ← sum_emptyRect x]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => ?_
  have hS : (((S (toEmptyRectB r) : ℤˣ) : ℤ) : MvPolynomial (Fin n) (ZMod 2)) = 1 := by
    rcases Int.units_eq_one_or (S (toEmptyRectB r)) with h | h <;> rw [h]
    · simp
    · have h2 : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
        rw [← map_ofNat (C (σ := Fin n) (R := ZMod 2)) 2, show (2 : ZMod 2) = 0 from rfl,
          map_zero]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linear_combination -h2
  rw [toEmptyRectB_tgt, hS, map_one, Diagram.chainMonomial]
  simp only [oCount_eq, toEmptyRectB_rect]

/-- The differential `Grid.gridBoundary` of the grid complex over the field with two elements is
the differential `Grid.Diagram.gridDifferential` of the grid diagram with the same decorations,
whatever signs are given to the rectangles. -/
theorem gridBoundary_eq_gridDifferential (S : EmptyRectB n → ℤˣ) :
    gridBoundary G = (toDiagram G).gridDifferential (ZMod 2) S := by
  rw [Diagram.gridDifferential_of_two_eq_zero _ _ _ (show (2 : ZMod 2) = 0 from rfl)]
  exact gridBoundary_eq_differential G S

/-- **The differential of the grid complex over the field with two elements squares to zero.** -/
theorem gridBoundary_comp_gridBoundary : gridBoundary G ∘ₗ gridBoundary G = 0 := by
  rw [gridBoundary_eq_differential G fun _ => 1]
  exact (toDiagram G).differential_comp_differential_of_two_eq_zero (ZMod 2)
    (show (2 : ZMod 2) = 0 from rfl) _

/-! ### The Maslov grading -/

/-- The Maslov degree of the monomial multiple `U^m · x` of a state, through the Maslov function
of `Canon/Grid/Grading.lean`. -/
theorem monomialMaslov_eq (m : Fin n →₀ ℕ) (x : Equiv.Perm (Fin n)) :
    monomialMaslov G m x = (toDiagram G).maslov x - 2 * ∑ i : Fin n, (m i : ℤ) := by
  rw [← maslov_eq]
  rfl

/-- The summands of Maslov grading `d` of the two descriptions of the grid complex over the field
with two elements agree. -/
theorem gridMaslovPiece_eq (d : ℤ) :
    gridMaslovPiece G d = (toDiagram G).maslovPiece (ZMod 2) d := by
  unfold gridMaslovPiece Diagram.maslovPiece
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, monomialMaslov_eq]
  exact ⟨fun ⟨m, x, h⟩ => ⟨x, m, h⟩, fun ⟨x, m, h⟩ => ⟨m, x, h⟩⟩

/-- **The differential of the grid complex over the field with two elements lowers the Maslov
grading by one.** -/
theorem gridBoundary_mem_gridMaslovPiece {d : ℤ} {c : GridModule G}
    (hc : c ∈ gridMaslovPiece G d) : gridBoundary G c ∈ gridMaslovPiece G (d - 1) := by
  rw [gridMaslovPiece_eq] at hc ⊢
  rw [gridBoundary_eq_differential G fun _ => 1]
  exact (toDiagram G).differential_mem_maslovPiece (ZMod 2) _ hc

/-! ### The Alexander filtration -/

/-- The coordinate at a component of the filtration level of the monomial multiple `U^m · x` of
a state: the Alexander function of `Canon/Grid/Grading.lean` at that component, minus the sum
of the exponents of the variables of the columns of that component. -/
theorem monomialLevel_apply (m : Fin n →₀ ℕ) (x : Equiv.Perm (Fin n))
    (k : {k : G.Component // ∃ c : Fin n, G.componentOf c = k}) :
    monomialLevel G m x k =
      (toDiagram G).alexander x (componentEquiv G k) -
        ∑ i ∈ (toDiagram G).columns (componentEquiv G k), (m i : ℚ) := by
  simp only [monomialLevel, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    alexanderGrading_eq]
  congr 1
  rw [← columns_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.single_apply]
  by_cases h : G.componentOf i = k.1
  · rw [if_pos h, if_pos (Subtype.ext h.symm), mul_one]
  · rw [if_neg h, if_neg fun h' => h (congrArg Subtype.val h').symm, mul_zero]

/-- The levels of the Alexander filtration of the two descriptions of the grid complex over the
field with two elements agree. -/
theorem gridFiltration_eq (s : {k : G.Component // ∃ c : Fin n, G.componentOf c = k} → ℚ) :
    gridFiltration G s =
      (toDiagram G).alexanderFiltration (ZMod 2) fun c => s ((componentEquiv G).symm c) := by
  unfold gridFiltration Diagram.alexanderFiltration
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  have key : ∀ (m : Fin n →₀ ℕ) (x : Equiv.Perm (Fin n)),
      monomialLevel G m x ≤ s ↔
        ∀ comp : (toDiagram G).Component,
          (toDiagram G).alexander x comp - ∑ i ∈ (toDiagram G).columns comp, (m i : ℚ) ≤
            s ((componentEquiv G).symm comp) := by
    intro m x
    constructor
    · intro h comp
      have := h ((componentEquiv G).symm comp)
      rwa [monomialLevel_apply, Equiv.apply_symm_apply] at this
    · intro h k
      have := h (componentEquiv G k)
      rwa [Equiv.symm_apply_apply, ← monomialLevel_apply] at this
  exact ⟨fun ⟨m, x, h, hc⟩ => ⟨x, m, (key m x).1 h, hc⟩,
    fun ⟨x, m, h, hc⟩ => ⟨m, x, (key m x).2 h, hc⟩⟩

/-- **The differential of the grid complex over the field with two elements preserves the
Alexander filtration.** -/
theorem gridBoundary_mem_gridFiltration
    {s : {k : G.Component // ∃ c : Fin n, G.componentOf c = k} → ℚ} {c : GridModule G}
    (hc : c ∈ gridFiltration G s) : gridBoundary G c ∈ gridFiltration G s := by
  rw [gridFiltration_eq] at hc ⊢
  rw [gridBoundary_eq_differential G fun _ => 1]
  exact (toDiagram G).differential_mem_alexanderFiltration (ZMod 2) _ hc

end Legacy

end Grid
