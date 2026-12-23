/-
The symmetriser and the antisymmetriser of two strands.
-/
import Canon.Homfly.YoungIdempotent
import Canon.Lemmas.Homfly.YoungMorphismSum
import Canon.Lemmas.Garside.PermBraid
import Canon.Lemmas.Homfly.Annulus.UnitForm
import Canon.Lemmas.Homfly.SymmetricColoured.Transpose
import Canon.Lemmas.Homfly.SUNSkein.YoungLink

/-!
# The two idempotents of two strands

* `Homfly.hookProduct_row_two`: the hook lengths of the row of two cells.
* `Homfly.youngMorphism_row_two_add_antisymmetriser`: the Young morphism of the row and the
  antisymmetriser add up to the identity.
-/

open CategoryTheory MonoidalCategory BraidRep QuantumGroup YoungDiagram

noncomputable section

universe w v u

namespace Homfly

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The product of the quantum hook lengths of the row of two cells is `[2]`. -/
theorem hookProduct_row_two (s : kˣ) :
    hookProduct s (ofRowLens [2] (by decide)) = (s : k) + (↑s⁻¹ : k) := by
  have hr : (ofRowLens [2] (by decide) : YoungDiagram).rowLen 0 = 2 := by
    have h1 : (0, 1) ∈ (ofRowLens [2] (by decide) : YoungDiagram) := by decide
    have h2 : (0, 2) ∉ (ofRowLens [2] (by decide) : YoungDiagram) := by decide
    rw [mem_iff_lt_rowLen] at h1 h2
    omega
  have hc : ∀ j < 2, (ofRowLens [2] (by decide) : YoungDiagram).colLen j = 1 := fun j hj => by
    have h1 : (0, j) ∈ (ofRowLens [2] (by decide) : YoungDiagram) := by
      rw [mem_iff_lt_rowLen, hr]; exact hj
    have h2 : (1, j) ∉ (ofRowLens [2] (by decide) : YoungDiagram) := fun h => by
      have := (ofRowLens [2] (by decide) : YoungDiagram).up_left_mem le_rfl (Nat.zero_le j) h
      revert this
      decide
    rw [mem_iff_lt_colLen] at h1 h2
    omega
  rw [hookProduct, show (ofRowLens [2] (by decide) : YoungDiagram).cells = {(0, 0), (0, 1)} from
    by decide, Finset.prod_pair (by decide)]
  simp [hookLength, hr, hc 0 (by norm_num), hc 1 (by norm_num), qInt, Finset.sum_range_succ,
    add_comm, show Int.sign 2 = 1 from rfl]

/-- The symmetriser and the antisymmetriser of two strands add up to the identity. -/
theorem youngMorphism_row_two_add_antisymmetriser (x s : kˣ) (Y : C)
    (h2 : (s : k) + (↑s⁻¹ : k) ≠ 0) :
    (show End (tensorPow Y 2) from youngMorphism x s Y (ofRowLens [2] (by decide))) +
      antisymmetriser x s Y 2 = 1 := by
  have hμ : ∀ c ∈ (ofRowLens [2] (by decide) : YoungDiagram), c.1 = 0 := by
    intro c hc
    rw [← mem_cells] at hc
    revert c
    decide
  have hsum : aistonMortonSum x s (ofRowLens [2] (by decide)) =
      ∑ π : Equiv.Perm (Fin (ofRowLens [2] (by decide) : YoungDiagram).cells.card),
        MonoidAlgebra.single (Hecke.positivePermBraid π)
          ((↑(x⁻¹ * s) : k) ^ Garside.Perm.invCount π) := by
    classical
    have h1 : ∀ c ∈ (ofRowLens [2] (by decide) : YoungDiagram).transpose, c.2 = 0 :=
      fun c hc => hμ c.swap (by simpa [mem_transpose] using hc)
    rw [aistonMortonSum, SymColour.transposeReading_row hμ, rowSum, rowSum,
      filter_rowStabilizer_of_column _ h1, Finset.sum_singleton,
      filter_rowStabilizer_of_row _ hμ, Garside.Perm.invCount_one, pow_zero,
      SymColour.positivePermBraid_one']
    simp [← MonoidAlgebra.one_def]
  change youngMorphism x s Y (ofRowLens [2] (by decide)) + _ = (1 : End (tensorPow Y 2))
  rw [youngMorphism_eq_braidSum]
  unfold antisymmetriser
  rw [hookProduct_row_two, hsum,
    show (∑ c ∈ (ofRowLens [2] (by decide) : YoungDiagram).cells, ((c.2 : ℤ) - c.1)) = 1 by
      decide]
  change ((_ : k) • braidSumEnd k Y 2 (∑ π : Equiv.Perm (Fin 2), _) : End (tensorPow Y 2)) + _ = 1
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} from by decide,
    Finset.sum_pair (by decide)]
  erw [Finset.sum_pair (show (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 by decide)]
  rw [← map_smul, ← map_smul, ← map_add, ← map_one (braidSumEnd k Y 2)]
  refine congrArg _ ?_
  have hs := s.ne_zero
  have hx := x.ne_zero
  have h3 : (s : k) ^ 2 + 1 ≠ 0 := fun e => h2 (by
    rw [Units.val_inv_eq_inv_val]; field_simp; linear_combination e)
  have key : ∀ (g : Braid.BraidGroup 2),
      (((s : k) + (↑s⁻¹ : k))⁻¹ * ((s ^ (-1 : ℤ) : kˣ) : k)) •
          (MonoidAlgebra.single (1 : Braid.BraidGroup 2) (1 : k) +
            MonoidAlgebra.single g (↑(x⁻¹ * s) : k)) +
        ((qFactorial s 2)⁻¹ * (s : k) ^ Nat.choose 2 2) •
          (MonoidAlgebra.single (1 : Braid.BraidGroup 2) (1 : k) +
            MonoidAlgebra.single g (-(↑(x * s)⁻¹ : k))) = 1 := by
    intro g
    have h1 : ((s : k) + (↑s⁻¹ : k))⁻¹ * ((s ^ (-1 : ℤ) : kˣ) : k) +
        (qFactorial s 2)⁻¹ * (s : k) ^ Nat.choose 2 2 = 1 := by
      simp [qFactorial, qInt, Finset.prod_range_succ, Finset.sum_range_succ]
      field_simp
      ring
    have h4 : ((s : k) + (↑s⁻¹ : k))⁻¹ * ((s ^ (-1 : ℤ) : kˣ) : k) * (↑(x⁻¹ * s) : k) +
        (qFactorial s 2)⁻¹ * (s : k) ^ Nat.choose 2 2 * (-(↑(x * s)⁻¹ : k)) = 0 := by
      simp [qFactorial, qInt, Finset.prod_range_succ, Finset.sum_range_succ]
      field_simp
      ring
    rw [smul_add, smul_add, MonoidAlgebra.smul_single', MonoidAlgebra.smul_single',
      MonoidAlgebra.smul_single', MonoidAlgebra.smul_single', mul_one, mul_one, add_add_add_comm,
      ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add, h1, h4, MonoidAlgebra.single_zero,
      add_zero, MonoidAlgebra.one_def]
  have hsingle : ∀ c : k,
      MonoidAlgebra.single (Hecke.positivePermBraid (1 : Equiv.Perm (Fin 2)))
            (c ^ Garside.Perm.invCount (1 : Equiv.Perm (Fin 2))) +
          MonoidAlgebra.single (Hecke.positivePermBraid (Equiv.swap (0 : Fin 2) 1))
            (c ^ Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1)) =
        MonoidAlgebra.single (1 : Braid.BraidGroup 2) (1 : k) +
          MonoidAlgebra.single (Hecke.positivePermBraid (Equiv.swap (0 : Fin 2) 1)) c := by
    intro c
    rw [Garside.Perm.invCount_one, show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by
      decide, SymColour.positivePermBraid_one', pow_zero, pow_one]
  erw [hsingle, hsingle]
  exact key _

end Homfly
