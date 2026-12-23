/-
From columns over an integral group ring to rows over the rational one.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp

/-!
# Columns over `ℤ[G]` as rows over `ℚ[G]`

The map `single g n ↦ single g⁻¹ n` reverses products, so it turns matrices over `ℤ[G]` that act on
columns into transposed matrices over `ℚ[G]` that act on rows.  Every row over `ℚ[G]` has a
multiple by a positive integer that comes from a column, so exactness and control of supports pass
from columns to rows.

## Main results

* `VirtualFibring.rows_mul`: transposing reverses products.
* `VirtualFibring.exists_vecMul_rows_eq`: exactness passes to rows.
* `VirtualFibring.exists_vecMul_rows_eq_of_support`: exactness with supports passes to rows.
-/

open MonoidAlgebra
open scoped Matrix

namespace VirtualFibring

variable {G : Type*} [Group G]

/-- The additive map `single g n ↦ single g⁻¹ n` from `ℤ[G]` to `ℚ[G]`. -/
noncomputable def rowMap : MonoidAlgebra ℤ G →+ MonoidAlgebra ℚ G where
  toFun a := map (Int.castAddHom ℚ) (mapDomain (fun g => g⁻¹) a)
  map_zero' := by simp
  map_add' a b := by simp [mapDomain_add, MonoidAlgebra.map_add]

@[simp] theorem rowMap_single (g : G) (n : ℤ) :
    rowMap (single g n) = single g⁻¹ (n : ℚ) := by
  simp [rowMap]

theorem rowMap_one : rowMap (1 : MonoidAlgebra ℤ G) = 1 := by
  rw [one_def, one_def, rowMap_single]
  simp

theorem coeff_rowMap (a : MonoidAlgebra ℤ G) (g : G) :
    (rowMap a).coeff g = (a.coeff g⁻¹ : ℚ) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single h n =>
    classical
    simp [Finsupp.single_apply, inv_eq_iff_eq_inv, apply_ite (Int.cast : ℤ → ℚ)]

theorem rowMap_injective : Function.Injective (rowMap : MonoidAlgebra ℤ G →+ _) := fun a b h => by
  refine MonoidAlgebra.ext (Finsupp.ext fun g => Int.cast_injective (α := ℚ) ?_)
  simpa only [coeff_rowMap, inv_inv] using congrArg (fun x => x.coeff g⁻¹) h

/-- The map reverses products. -/
theorem rowMap_mul (a b : MonoidAlgebra ℤ G) : rowMap (a * b) = rowMap b * rowMap a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [add_mul, mul_add, ha, ha']
  | single g m =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' => simp [add_mul, mul_add, hb, hb']
    | single h n => simp [single_mul_single, mul_comm (m : ℚ)]

/-- The map keeps the augmentation. -/
theorem lift_rowMap (a : MonoidAlgebra ℤ G) :
    MonoidAlgebra.lift ℚ ℚ G 1 (rowMap a) = ((MonoidAlgebra.lift ℤ ℤ G 1 a : ℤ) : ℚ) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single g n => simp [lift_single]

variable {κ μ ν : Type*}

/-- The transposed matrix acting on rows over `ℚ[G]`. -/
noncomputable def rows (M : Matrix κ μ (MonoidAlgebra ℤ G)) : Matrix μ κ (MonoidAlgebra ℚ G) :=
  (M.map rowMap)ᵀ

@[simp] theorem rows_apply (M : Matrix κ μ (MonoidAlgebra ℤ G)) (q : μ) (p : κ) :
    rows M q p = rowMap (M p q) := rfl

/-- Transposing reverses products. -/
theorem rows_mul [Fintype μ] (M : Matrix κ μ (MonoidAlgebra ℤ G))
    (N : Matrix μ ν (MonoidAlgebra ℤ G)) : rows (M * N) = rows N * rows M := by
  refine Matrix.ext fun s p => ?_
  simp [Matrix.mul_apply, map_sum, rowMap_mul]

/-- The action on rows is that on columns. -/
theorem comp_vecMul_rows [Fintype μ] (M : Matrix κ μ (MonoidAlgebra ℤ G))
    (z : μ → MonoidAlgebra ℤ G) : (rowMap ∘ z) ᵥ* rows M = rowMap ∘ (M *ᵥ z) := by
  funext p
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, map_sum, rowMap_mul]

/-- Every row has a positive integral multiple that comes from a column, with the inverse
supports. -/
theorem exists_nsmul_eq_comp [Fintype κ] (z : κ → MonoidAlgebra ℚ G) :
    ∃ (k : ℕ) (z₀ : κ → MonoidAlgebra ℤ G), k ≠ 0 ∧ (k : ℚ) • z = rowMap ∘ z₀ ∧
      ∀ p, ∀ g ∈ (z₀ p).coeff.support, g⁻¹ ∈ (z p).coeff.support := by
  classical
  let k := ∏ p, ∏ g ∈ (z p).coeff.support, ((z p).coeff g).den
  have hk : k ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ =>
    Finset.prod_ne_zero_iff.2 fun g _ => ((z p).coeff g).den_ne_zero
  have hint : ∀ p g, ∃ n : ℤ, (n : ℚ) = (k : ℚ) * (z p).coeff g := fun p g => by
    by_cases hg : g ∈ (z p).coeff.support
    · obtain ⟨m, hm⟩ : ((z p).coeff g).den ∣ k :=
        (Finset.dvd_prod_of_mem _ hg).trans
          (Finset.dvd_prod_of_mem (fun p => ∏ g ∈ (z p).coeff.support, ((z p).coeff g).den)
            (Finset.mem_univ p))
      refine ⟨(m : ℤ) * ((z p).coeff g).num, ?_⟩
      rw [hm]
      push_cast
      rw [← Rat.mul_den_eq_num ((z p).coeff g)]
      ring
    · exact ⟨0, by simp [Finsupp.notMem_support_iff.1 hg]⟩
  choose n hn using hint
  refine ⟨k, fun p => ∑ g ∈ (z p).coeff.support, single g⁻¹ (n p g), hk, ?_, fun p g hg => ?_⟩
  · funext p
    simp only [Pi.smul_apply, Function.comp_apply, map_sum, rowMap_single, inv_inv, hn]
    refine MonoidAlgebra.ext (Finsupp.ext fun h => ?_)
    simp [Finsupp.single_apply, Finset.sum_ite_eq']
    intro h0
    simp [h0]
  · rw [coeff_sum] at hg
    obtain ⟨g', hg', hgg⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hg)
    rw [coeff_single] at hgg
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hgg), inv_inv]
    exact hg'

variable {M : Matrix κ μ (MonoidAlgebra ℤ G)} {N : Matrix μ ν (MonoidAlgebra ℤ G)} [Fintype μ]
  [Fintype ν]

/-- **Exactness with supports passes to rows.** -/
theorem exists_vecMul_rows_eq_of_support {P : μ → G → Prop} {Q : ν → G → Prop}
    (h : ∀ z, M *ᵥ z = 0 → (∀ p, ∀ g ∈ (z p).coeff.support, P p g⁻¹) →
      ∃ w, N *ᵥ w = z ∧ ∀ q, ∀ g ∈ (w q).coeff.support, Q q g⁻¹)
    {z : μ → MonoidAlgebra ℚ G} (hz : z ᵥ* rows M = 0)
    (hP : ∀ p, ∀ g ∈ (z p).coeff.support, P p g) :
    ∃ w, w ᵥ* rows N = z ∧ ∀ q, ∀ g ∈ (w q).coeff.support, Q q g := by
  obtain ⟨k, z₀, hk, hkz, hsupp⟩ := exists_nsmul_eq_comp z
  have hz₀ : M *ᵥ z₀ = 0 := funext fun p => rowMap_injective (by
    have := congrFun (comp_vecMul_rows M z₀) p
    rw [← hkz, Matrix.smul_vecMul, hz, smul_zero, Pi.zero_apply] at this
    rw [Pi.zero_apply, map_zero, ← Function.comp_apply (f := rowMap)]
    exact this.symm)
  obtain ⟨w, hw, hwQ⟩ := h z₀ hz₀ fun p g hg => hP p _ (hsupp p g hg)
  refine ⟨(k : ℚ)⁻¹ • (rowMap ∘ w), ?_, fun q g hg => ?_⟩
  · rw [Matrix.smul_vecMul, comp_vecMul_rows, hw, ← hkz, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk), one_smul]
  · rw [Pi.smul_apply, coeff_smul, Function.comp_apply] at hg
    have h' := Finsupp.mem_support_iff.1 (Finsupp.support_smul hg)
    rw [coeff_rowMap, Int.cast_ne_zero] at h'
    simpa using hwQ q _ (Finsupp.mem_support_iff.2 h')

/-- **Exactness passes to rows.** -/
theorem exists_vecMul_rows_eq (h : ∀ z, M *ᵥ z = 0 → ∃ w, N *ᵥ w = z)
    {z : μ → MonoidAlgebra ℚ G} (hz : z ᵥ* rows M = 0) : ∃ w, w ᵥ* rows N = z :=
  (exists_vecMul_rows_eq_of_support (P := fun _ _ => True) (Q := fun _ _ => True)
    (fun z hz _ => (h z hz).imp fun _ hw => ⟨hw, fun _ _ _ => trivial⟩) hz
      fun _ _ _ => trivial).imp fun _ => And.left

end VirtualFibring
