/-
A simple Lie algebra with its highest root, and the generators of its affine algebra.
-/
import Canon.Lemmas.ConformalBlock.Integrable.Affine
import Mathlib.Algebra.Lie.Basis.Basic

/-!
# The generators of an affine Lie algebra

Let `g` be a simple complex Lie algebra with Chevalley generators `e i`, `f i`, `h i`, let `E` and
`F` be vectors of the highest root and of its negative, and let the invariant form take the value
`1` at `E`, `F`.  Then `t ⊗ F`, `t⁻¹ ⊗ E` and the central element minus `[E, F]` complete the
constant loops of the Chevalley generators to a system of the same kind for the affine algebra.

## Main definitions

* `LieAlgebra.AffineDatum`: the Lie algebra `g` with these data.
* `LieAlgebra.AffineDatum.e`, `f`, `h`: the generators of the affine algebra.
* `LieAlgebra.AffineDatum.matrix`: its Cartan matrix.
-/

noncomputable section

open scoped TensorProduct

namespace LieAlgebra

/-- Chevalley generators of a Lie algebra `g`, root vectors `E` and `F` of the highest root and of
its negative and the invariant form with the value `1` at them.  The coroot `[E, F]` is the
combination of the `h i` with the comarks as coefficients, `mark i` is the value of the highest
root at `h i`, and `ratio i` is the square length of the highest root divided by that of the simple
root `i`. -/
structure AffineDatum (ι : Type*) [Fintype ι] (g : Type*) [LieRing g] [LieAlgebra ℂ g] where
  /-- The Cartan subalgebra. -/
  cartan : LieSubalgebra ℂ g
  /-- The Chevalley generators. -/
  gen : LieAlgebra.Basis ι cartan
  /-- The invariant form. -/
  form : LinearMap.BilinForm ℂ g
  form_inv : form.lieInvariant g
  form_symm : form.IsSymm
  /-- A vector of the highest root. -/
  E : g
  /-- A vector of the lowest root. -/
  F : g
  form_E_F : form E F = 1
  e_lie_E (i : ι) : ⁅gen.e i, E⁆ = 0
  f_lie_F (i : ι) : ⁅gen.f i, F⁆ = 0
  /-- The coefficients of the coroot of the highest root. -/
  comark : ι → ℕ
  E_lie_F : ⁅E, F⁆ = ∑ i, comark i • gen.h i
  /-- The values of the highest root at the simple coroots. -/
  mark : ι → ℤ
  h_lie_E (i : ι) : ⁅gen.h i, E⁆ = mark i • E
  h_lie_F (i : ι) : ⁅gen.h i, F⁆ = -(mark i • F)
  sum_comark_mul_mark : ∑ i, comark i * mark i = 2
  /-- The quotients of the square lengths of the highest root and of the simple roots. -/
  ratio : ι → ℕ
  ratio_pos (i : ι) : 0 < ratio i
  form_e_f (i : ι) : form (gen.e i) (gen.f i) = ratio i

namespace AffineDatum

open AffineLaurent LaurentSeries

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] (D : AffineDatum ι g)

/-- The affine Lie algebra on Laurent series. -/
abbrev Affine : Type _ := AffineLaurent D.form D.form_inv D.form_symm

/-- The loop `t ^ m ⊗ x`. -/
def mono (m : ℤ) (x : g) : D.Affine :=
  loop D.form_inv D.form_symm (HahnSeries.single m (1 : ℂ) ⊗ₜ x)

/-- The raising generators of the affine algebra. -/
def e : Option ι → D.Affine
  | none => D.mono 1 D.F
  | some i => D.mono 0 (D.gen.e i)

/-- The lowering generators of the affine algebra. -/
def f : Option ι → D.Affine
  | none => D.mono (-1) D.E
  | some i => D.mono 0 (D.gen.f i)

/-- The coroots of the affine algebra. -/
def h : Option ι → D.Affine
  | none => AffineLaurent.center D.form_inv D.form_symm - D.mono 0 ⁅D.E, D.F⁆
  | some i => D.mono 0 (D.gen.h i)

/-- The Cartan matrix of the affine algebra: the simple root `o` at the coroot `p`. -/
def matrix : Matrix (Option ι) (Option ι) ℤ
  | none, none => 2
  | none, some j => -D.mark j
  | some i, none => -∑ j, D.comark j * D.gen.A i j
  | some i, some j => D.gen.A i j

variable {D}

/-- The bracket of two monomial loops. -/
theorem mono_lie_mono (a b : ℤ) (x y : g) :
    ⁅D.mono a x, D.mono b y⁆ = D.mono (a + b) ⁅x, y⁆ +
      ((if a + b = 0 then (a : ℂ) else 0) * D.form x y) • AffineLaurent.center D.form_inv D.form_symm := by
  have h : eulerOperator ℂ (HahnSeries.single a (1 : ℂ)) = HahnSeries.single a (a : ℂ) := by
    refine HahnSeries.ext (funext fun n => ?_)
    show (n : ℂ) * _ = _
    rcases eq_or_ne n a with rfl | hn
    · simp
    · simp [HahnSeries.coeff_single_of_ne hn]
  rw [mono, mono, loop_lie_loop, HahnSeries.single_mul_single, one_mul, mono]
  congr 3
  show (eulerOperator ℂ (HahnSeries.single a (1 : ℂ)) * HahnSeries.single b 1).coeff 0 = _
  rw [h, HahnSeries.single_mul_single, mul_one, HahnSeries.coeff_single]
  simp [eq_comm]

/-- The loops of a fixed exponent are linear in the Lie algebra. -/
theorem mono_smul (m : ℤ) (a : ℂ) (x : g) : D.mono m (a • x) = a • D.mono m x := by
  rw [mono, TensorProduct.tmul_smul, map_smul, mono]

theorem mono_add (m : ℤ) (x y : g) : D.mono m (x + y) = D.mono m x + D.mono m y := by
  rw [mono, TensorProduct.tmul_add, map_add, mono, mono]

theorem mono_zsmul (m a : ℤ) (x : g) : D.mono m (a • x) = a • D.mono m x := by
  rw [← Int.cast_smul_eq_zsmul ℂ, mono_smul, Int.cast_smul_eq_zsmul]

theorem mono_neg (m : ℤ) (x : g) : D.mono m (-x) = -D.mono m x := by
  rw [← neg_one_smul ℂ, mono_smul, neg_one_smul]

@[simp]
theorem mono_zero (m : ℤ) : D.mono m (0 : g) = 0 := by
  rw [mono, TensorProduct.tmul_zero, map_zero]

/-- The bracket of a constant loop with a monomial one. -/
theorem mono_zero_lie_mono (b : ℤ) (x y : g) :
    ⁅D.mono 0 x, D.mono b y⁆ = D.mono b ⁅x, y⁆ := by
  rw [mono_lie_mono, zero_add]
  simp

/-- The bracket of a monomial loop with a constant one. -/
theorem mono_lie_mono_zero (b : ℤ) (x y : g) :
    ⁅D.mono b x, D.mono 0 y⁆ = D.mono b ⁅x, y⁆ := by
  rw [← lie_skew, mono_zero_lie_mono, ← mono_neg, lie_skew]

/-- The coroot of the highest root on the raising generators. -/
theorem theta_lie_e (i : ι) :
    ⁅⁅D.E, D.F⁆, D.gen.e i⁆ = (∑ j, D.comark j * D.gen.A i j) • D.gen.e i := by
  simp [D.E_lie_F, sum_lie, D.gen.lie_h_e, Finset.sum_smul, mul_smul]

/-- The coroot of the highest root on the lowering generators. -/
theorem theta_lie_f (i : ι) :
    ⁅⁅D.E, D.F⁆, D.gen.f i⁆ = -((∑ j, D.comark j * D.gen.A i j) • D.gen.f i) := by
  simp [D.E_lie_F, sum_lie, D.gen.lie_h_f, Finset.sum_smul, mul_smul]

/-- The coroot of the highest root on its root vector. -/
theorem theta_lie_E : ⁅⁅D.E, D.F⁆, D.E⁆ = (2 : ℤ) • D.E := by
  rw [← D.sum_comark_mul_mark]
  simp only [D.E_lie_F, sum_lie, nsmul_lie, D.h_lie_E, Finset.sum_smul, mul_smul,
    Nat.cast_smul_eq_nsmul]

/-- The coroot of the highest root on the lowest root vector. -/
theorem theta_lie_F : ⁅⁅D.E, D.F⁆, D.F⁆ = -((2 : ℤ) • D.F) := by
  rw [← D.sum_comark_mul_mark]
  simp only [D.E_lie_F, sum_lie, nsmul_lie, D.h_lie_F, Finset.sum_smul, mul_smul,
    Nat.cast_smul_eq_nsmul, smul_neg, Finset.sum_neg_distrib]

/-- The coroots on the raising generators. -/
theorem h_lie_e (p o : Option ι) : ⁅D.h p, D.e o⁆ = D.matrix o p • D.e o := by
  cases p <;> cases o <;>
    simp only [h, e, matrix, sub_lie, center_lie, zero_sub, mono_zero_lie_mono, theta_lie_F,
      theta_lie_e, D.h_lie_F, D.gen.lie_h_e, mono_neg, mono_zsmul, neg_neg, neg_smul]

/-- The coroots on the lowering generators. -/
theorem h_lie_f (p o : Option ι) : ⁅D.h p, D.f o⁆ = -(D.matrix o p • D.f o) := by
  cases p <;> cases o <;>
    simp only [h, f, matrix, sub_lie, center_lie, zero_sub, mono_zero_lie_mono, theta_lie_E,
      theta_lie_f, D.h_lie_E, D.gen.lie_h_f, mono_neg, mono_zsmul, neg_neg, neg_smul]

/-- The coroots commute. -/
theorem h_lie_h (p o : Option ι) : ⁅D.h p, D.h o⁆ = 0 := by
  cases p <;> cases o <;>
    simp [h, sub_lie, lie_sub, center_lie, lie_center_eq_zero, mono_zero_lie_mono, D.E_lie_F,
      sum_lie, lie_sum, D.gen.lie_h_h]

/-- The bracket of a raising and a lowering generator. -/
theorem e_lie_f (o : Option ι) : ⁅D.e o, D.f o⁆ = D.h o := by
  cases o with
  | none =>
    rw [e, f, mono_lie_mono, ← lie_skew, mono_neg, ← D.form_symm.eq]
    simp only [h, D.form_E_F, Int.cast_one, mul_one, one_smul, if_pos,
      show (1 : ℤ) + -1 = 0 by norm_num]
    rw [neg_add_eq_sub]
  | some i => rw [e, f, mono_zero_lie_mono, (D.gen.sl2 i).lie_e_f, h]

/-- The raising and lowering generators of different simple roots commute. -/
theorem e_lie_f_of_ne {o p : Option ι} (hop : o ≠ p) : ⁅D.e o, D.f p⁆ = 0 := by
  cases o <;> cases p
  · exact absurd rfl hop
  · rw [e, f, mono_lie_mono_zero, ← lie_skew, D.f_lie_F, neg_zero, mono_zero]
  · rw [e, f, mono_zero_lie_mono, D.e_lie_E, mono_zero]
  · rw [e, f, mono_zero_lie_mono, D.gen.lie_e_f_ne _ _ fun h => hop (congrArg some h), mono_zero]

end AffineDatum

end LieAlgebra
