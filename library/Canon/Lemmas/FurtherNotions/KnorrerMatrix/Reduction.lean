import Canon.Lemmas.FurtherNotions.KnorrerMatrix.Basis
import Canon.Lemmas.FurtherNotions.KnorrerMatrix.Slice
import Canon.Lemmas.StatementNotions.OblomkovRozansky.GeneratorColumns
import Canon.Lemmas.StatementNotions.OblomkovRozansky.KoszulPresentation

/-!
# Koszul matrices on the reduced space

A Koszul matrix on `𝒳_2` whose first rows are the entries of `Ad_{g₁}⁻¹ X` below the diagonal
restricts to the reduced space, where these rows vanish.  The others give a factorization there.

## Main results

* `FurtherNotions.KnorrerMatrix.exists_reduced_basis`: the factorization on the reduced space.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky FurtherTheory
open LinearAlgebraicGroup (regularFunctions)
open RingTheory.Sequence

namespace FurtherNotions.KnorrerMatrix

variable {n : ℕ}

/-- The rows of the first copy vanish at the points `(X, 1, g, 0, Y)` of `𝒳_2`. -/
theorem unitRow_sliceZero (a : Root n 1) (r : (reducedSpace n).Point) :
    unitRow (a.moveTo 0) (sliceZero r) = 0 := by
  show (if (0 : Fin 2) = 0 then
    ((1 : GL (Fin n) ℂ)⁻¹.val * r.X * (1 : GL (Fin n) ℂ).val) a.col a.row else _) = 0
  rw [if_pos rfl]
  simpa using r.upper a.row_lt_col

/-- A character that is trivial on `G` depends only on the other factors. -/
theorem char_eq {G : Type} [Group G] {ℓ : ℕ} {χ : StrongGroup G n ℓ →* ℂˣ}
    (hχ : ∀ g, χ (g, 1, 1) = 1) {s t : StrongGroup G n ℓ} (h : s.2 = t.2) : χ s = χ t := by
  have e : ∀ s : StrongGroup G n ℓ, χ s = χ (1, s.2) := fun s =>
    (congrArg χ (Prod.ext (mul_one s.1).symm (one_mul s.2).symm : s = (s.1, 1, 1) * (1, s.2))).trans
      ((map_mul χ _ _).trans (by rw [hχ, one_mul]))
  rw [e s, e t, h]

/-- The restriction of a Koszul matrix to the reduced space. -/
theorem exists_reduced_basis (K : KoszulData (configurationSpace n 2) (potential n) (Root n 2))
    {col : Root n 2 → (configurationSpace n 2).Point → ℂ}
    (hcol : ∀ a, col a ∈ (configurationSpace n 2).leftInvariants)
    (hcolw : ∀ a, (configurationSpace n 2).HasWeight (muCharacter _ n 2 * K.char a) (col a))
    (hsum : ∀ z, ∑ a, K.row a z * col a z = potential n z)
    (hrow : ∀ a : Root n 1, K.row (a.moveTo 0) = unitRow (a.moveTo 0))
    (hext : ∀ (a : Root n 1) z, K.row (a.moveTo 1) (sliceZero (reducedPart z)) =
      K.row (a.moveTo 1) z) {l : List (Root n 1)} (hl : l.Nodup) (hl' : ∀ a, a ∈ l)
    (hreg : IsWeaklyRegular (configurationSpace n 2).leftInvariants (l.map fun a =>
      (⟨K.row (a.moveTo 1), K.row_mem _⟩ : (configurationSpace n 2).leftInvariants)))
    {χ₀ : StrongGroup Unit n 2 →* ℂˣ} (hχ₀ : χ₀ ∈ regularCharacters unitFunctions n 2) :
    ∃ (E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
      (e : Module.Basis (Finset (Root n 1)) ℂ E.carrier),
      (∀ h A, E.rep h (e A) = ((χ₀ (strongProj Unit n 2 h) * ∏ a ∈ A,
        K.char (a.moveTo 1) (sliceStrong n (strongProj Unit n 2 h)) : ℂˣ) : ℂ) • e A) ∧
      (∀ A, E.sign (e A) = (-1 : ℂ) ^ (K.p₀ + A.card) • e A) ∧
      (∀ z A A', e.repr (E.diff ∅ z (e A)) A' =
        koszulCoeff (S := reducedSpace n) (fun a => onSlice (K.row (a.moveTo 1))) z A A' +
          koszulCoeff (S := reducedSpace n) (fun a => onSlice (col (a.moveTo 1))) z A' A) ∧
      ∀ T ≠ ∅, ∀ z A A', A'.card < A.card ∨ A' = ∅ → e.repr (E.diff T z (e A)) A' = 0 := by
  have hzero : ∀ a : Root n 1, onSlice (K.row (a.moveTo 0)) = 0 := fun a =>
    (congrArg _ (hrow a)).trans (funext (unitRow_sliceZero a))
  have hpot : onSlice (potential n) = fun z => -reducedPotential n z := funext fun r =>
    potential_slicePoint r _
  have hsum' : ∀ z, ∑ a : Root n 1, onSlice (K.row (a.moveTo 1)) z * onSlice (col (a.moveTo 1)) z =
      -reducedPotential n z := fun z => by
    have h := (hsum (sliceZero z)).trans (congrFun hpot z)
    rw [sum_roots, Finset.sum_eq_zero fun a _ => ?_, zero_add] at h
    · exact h
    · exact (congrArg (· * _) (congrFun (hzero a) z)).trans (zero_mul _)
  let K' : KoszulData (reducedSpace n) (fun z => -reducedPotential n z) (Root n 1) :=
    { row := fun a => onSlice (K.row (a.moveTo 1))
      char := fun a => (K.char (a.moveTo 1)).comp (sliceStrong n)
      bottom := χ₀
      p₀ := K.p₀
      row_mem := fun a => onSlice_mem (K.row_mem _)
      row_weight := fun a => hasWeight_onSlice (K.row_weight _)
      char_left := fun a g => map_one _
      bottom_left := hχ₀.1
      char_regular := fun a => by
        convert comp_sliceHom_mem (K.char_regular (a.moveTo 1)) using 1
        exact funext fun h => congrArg Units.val (char_eq (K.char_left _) rfl)
      bottom_regular := hχ₀.2.1
      order := l
      order_nodup := hl
      mem_order := hl'
      regular := isWeaklyRegular_onSlice (fun a => K.row_mem _) hext hreg
      potential_mem := hpot ▸ onSlice_mem K.potential_mem
      potential_mem_ideal := by
        rw [show (⟨fun z => -reducedPotential n z, hpot ▸ onSlice_mem K.potential_mem⟩ :
            (reducedSpace n).leftInvariants) = ∑ a : Root n 1,
          (⟨onSlice (K.row (a.moveTo 1)), onSlice_mem (K.row_mem _)⟩ :
            (reducedSpace n).leftInvariants) *
              ⟨onSlice (col (a.moveTo 1)), onSlice_mem (hcol _)⟩ from
          Subtype.ext (funext fun z => by simp [← hsum' z])]
        exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, rfl⟩)
      potential_weight := hpot ▸ hasWeight_onSlice K.potential_weight
      lie_potential := fun a => by
        rw [← hpot, lie_onSlice K.potential_mem, K.lie_potential, map_zero]
      level := fun a => K.level (a.moveTo 1)
      lie_row := fun r b => by
        obtain ⟨C, hC, hC₀, h⟩ := K.lie_row r (b.moveTo 1)
        refine ⟨fun c => onSlice (C (c.moveTo 1)), fun c => onSlice_mem (hC _),
          fun c hc => (congrArg onSlice (hC₀ _ hc)).trans (map_zero _), ?_⟩
        rw [lie_onSlice (K.row_mem _), h, map_sum, sum_roots]
        simp [hzero] }
  obtain ⟨E, e, he, hs, hd, c, hone, hmore⟩ := K'.exists_isKoszulStabilisation_wedge
    (fun a => onSlice (col (a.moveTo 1))) (fun a => onSlice_mem (hcol _))
    (fun a => hasWeight_onSlice (hcolw _)) hsum'
  exact ⟨E, e, he, hs, hd, correction_eq_zero_of_changes hone hmore⟩

end FurtherNotions.KnorrerMatrix
