import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.SymplecticKhovanov.Slice

/-!
# Exact Lagrangians in the smaller slice

The embedding of the slice `S_n` in `S_{n+1}` as the matrices with two-dimensional kernel is a
linear isometry.  So it carries paths of exact Lagrangian submanifolds to such.

## Main result

* `FurtherTheory.SymplecticKhovanov.exists_isExactPath_extendByZero`
-/

open Set Function EmbeddedKahler SymplecticKhovanov
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ}

/-- The entries of an extension. -/
theorem extendByZero_castSucc (y : Slice n) (i : Fin n) (a b : Fin 2) :
    (extendByZero n y).1 (i.castSucc, a, b) = y.1 (i, a, b) :=
  dif_pos i.isLt

/-- The last block of an extension vanishes. -/
theorem extendByZero_last (y : Slice n) (a b : Fin 2) :
    (extendByZero n y).1 (Fin.last n, a, b) = 0 :=
  dif_neg (lt_irrefl n)

/-- The extension by zero as a linear map. -/
def extension (n : ℕ) : Slice n →ₗ[ℂ] Slice (n + 1) where
  toFun := extendByZero n
  map_add' y z := Subtype.ext (PiLp.ext fun ⟨i, a, b⟩ => by
    change _ = (extendByZero n y).1 _ + (extendByZero n z).1 _
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [extendByZero_last, add_zero]
    · simp only [extendByZero_castSucc]
      rfl)
  map_smul' c y := Subtype.ext (PiLp.ext fun ⟨i, a, b⟩ => by
    change _ = c * (extendByZero n y).1 _
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [extendByZero_last, mul_zero]
    · simp only [extendByZero_castSucc]
      rfl)

/-- The extension by zero is isometric. -/
theorem inner_extendByZero (y z : Slice n) :
    ⟪extendByZero n y, extendByZero n z⟫_ℂ = ⟪y, z⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, PiLp.inner_apply, PiLp.inner_apply,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp only [Fintype.sum_prod_type, extendByZero_castSucc, extendByZero_last, inner_zero_left,
    Finset.sum_const_zero, add_zero]

/-- The extension by zero keeps the norm. -/
theorem norm_extendByZero (y : Slice n) : ‖extendByZero n y‖ = ‖y‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inner_extendByZero]

/-- The first blocks of a point of the larger slice. -/
def truncation (n : ℕ) : Slice (n + 1) →ₗ[ℂ] Slice n where
  toFun y := ⟨WithLp.toLp 2 fun p => y.1 (p.1.castSucc, p.2), fun i hi => y.2 i.castSucc hi⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem truncation_extendByZero (y : Slice n) : truncation n (extendByZero n y) = y :=
  Subtype.ext (PiLp.ext fun ⟨i, a, b⟩ => extendByZero_castSucc y i a b)

theorem contDiff_extendByZero (n : ℕ) : ContDiff ℝ ∞ (extendByZero n) :=
  (LinearMap.toContinuousLinearMap (extension n)).contDiff.restrict_scalars ℝ

theorem contDiff_truncation (n : ℕ) : ContDiff ℝ ∞ (truncation n) :=
  (LinearMap.toContinuousLinearMap (truncation n)).contDiff.restrict_scalars ℝ

/-- **Paths of exact Lagrangians in the smaller slice are such in the larger one.** -/
theorem exists_isExactPath_extendByZero {d : ℕ} {F : ℝ → Set (Slice n)} {L : Set (Slice n)}
    {f : ℝ → Slice n → Slice n} (hf : IsExactPath d F L f) :
    ∃ g, IsExactPath d (fun r => extendByZero n '' F r) (extendByZero n '' L) g ∧
      ∀ r, g r '' (extendByZero n '' L) = extendByZero n '' (f r '' L) := by
  have hd : ∀ y v, fderiv ℝ (extendByZero n) y v = extendByZero n v := fun y v => by
    have h := (LinearMap.toContinuousLinearMap (extension n)).hasFDerivAt (x := y)
      |>.restrictScalars ℝ
    exact congrArg (fun D : Slice n →L[ℝ] Slice (n + 1) => D v) h.fderiv
  have hinj : Injective (extendByZero n) := LeftInverse.injective truncation_extendByZero
  refine ⟨_, hf.comp (F' := fun r => extendByZero n '' F r) (Φ := fun _ => extendByZero n)
    (Ψ := truncation n) ((contDiff_extendByZero n).comp contDiff_snd) (contDiff_truncation n)
    (fun y _ => truncation_extendByZero y)
    (fun r _ => mapsTo_image _ _) (fun r _ => hinj.injOn)
    (fun r _ y _ v _ hv => hinj ?_) (c := fun _ => 1) contDiff_const
    (κ := fun _ _ => 0) contDiff_const fun r _ y _ v _ => ?_, fun r => ?_⟩
  · rw [← hd y v, hv]
    exact (map_zero (extension n)).symm
  · rw [hd, fderiv_const_apply, zero_apply, add_zero, one_mul, liouvilleForm, liouvilleForm,
      symplecticForm, symplecticForm, inner_extendByZero]
  · rw [image_image, image_image]
    simp only [truncation_extendByZero]

end FurtherTheory.SymplecticKhovanov
