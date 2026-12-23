import Canon.Lemmas.FSymbol.RibbonRealization
import Canon.Lemmas.FusionMat.BraidedRealization
import Canon.Lemmas.FusionMat.Twist

/-!
# The modular structure of the Fibonacci categories

Let `d` be parameters of a Fibonacci category over a field and `z` a root of
`z⁴ - z³ + z² - z + 1` with `a = z - z⁴ - 1`; the category is braided at `z`, with
`R^{ττ}_1 = z⁶` and `R^{ττ}_τ = z³`.

* `FSymbol.Fibonacci.Fib.twist`: the automorphism of the identity with `θ_τ = z⁴`.
* `FSymbol.Fibonacci.Fib.isRibbon_twist`, `ribbonScalarDim_obj`, `twistScalar_obj`: it is a
  ribbon structure, the dimensions are `1`, `a⁻¹` and the twists `1`, `z⁴`.
* `FSymbol.Fibonacci.Fib.endScalar_sPairing_obj`: the S-matrix is `[[1, a⁻¹], [a⁻¹, -1]]`.
* `FSymbol.Fibonacci.Fib.premodularDim_eq_one_add_sq`: the dimension is `1 + a⁻²`.
* `FSymbol.Fibonacci.Fib.isModularTensorCategory`: when `5` is invertible, the category is a
  modular tensor category.
-/

universe v

open CategoryTheory MonoidalCategory

namespace FSymbol.Fibonacci

variable {k : Type v} [Field k]

/-- A root of the tenth cyclotomic polynomial has fifth power `-1`. -/
theorem pow_five_eq_neg_one {z : k} (hz : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0) : z ^ 5 = -1 := by
  linear_combination (z + 1) * hz

/-- A root of the tenth cyclotomic polynomial is not zero. -/
theorem ne_zero_of_cyclotomic {z : k} (hz : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0) : z ≠ 0 := by
  rintro rfl
  simp at hz

namespace Datum

/-- The inverse of the parameter `a` is `a + 1`. -/
theorem inv_a (d : Datum k) : d.a⁻¹ = d.a + 1 :=
  inv_eq_of_mul_eq_one_right (by linear_combination d.a_mul_self_add)

end Datum

namespace Fib

/-- The units `1` and `z⁴` by which the twist of a Fibonacci category acts on its two labels. -/
noncomputable def twistUnit (z : k) (hz : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0) (s : Fin 2) : kˣ :=
  if s = 1 then Units.mk0 (z ^ 4) (pow_ne_zero 4 (ne_zero_of_cyclotomic hz)) else 1

/-- The twist of the Fibonacci category braided at `z`: it multiplies the summands `τ` by
`z⁴` and fixes the summands `1`. -/
noncomputable def twist (d : Datum k) (z : k) (hz : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0) :
    𝟭 (Fib d) ≅ 𝟭 (Fib d) :=
  FusionMat.scalarAut (twistUnit z hz)

variable (d : Datum k) {z : k} (hz : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0)
  (ha : d.a = z - z ^ 4 - 1)

/-- The twist on the simple object of a label. -/
theorem twist_app_obj (s : Fin 2) :
    (twist d z hz).hom.app ((realization d).X s) =
      (twistUnit z hz s : k) • 𝟙 ((realization d).X s) :=
  FusionMat.scalarAut_app_unitObj _ s

/-- The automorphism with `θ_τ = z⁴` is a twist. -/
theorem isTwist_twist :
    letI := braidedCategory d z hz ha
    TensorCat.IsTwist (twist d z hz) := by
  refine FusionMat.isTwist_scalarAut d.coherent symmFusion (isInverseBraiding z hz) _ _ _ ?_
  intro s t u h
  have h5 := pow_five_eq_neg_one hz
  revert h
  fin_cases s <;> fin_cases t <;> fin_cases u <;> simp [twistUnit, rSymbol, fusion]
  · linear_combination (-z ^ 15 + z ^ 10 - z ^ 5 + 1) * h5
  · linear_combination (z ^ 4 - z ^ 9) * h5

/-- The inverse F-symbol at the unit channel of a label, in the realisation. -/
theorem realization_fSymbolInv_unit (s : Fin 2) :
    (realization d).fSymbolInv s s s s 0 0 = fSymbolInv d.a d.b s s s s 0 0 := by
  have hinv : IsInverse fusion (realization d).fSymbol (fSymbolInv d.a d.b) :=
    (realization_fSymbol d) ▸ isInverse _ _ d.b_mul_self d.a_mul_self_add
  apply (realization d).fSymbol_isInverse.eq_of_isInverse hinv <;> fin_cases s <;> simp [fusion]

/-- The inverse of the zigzag coefficients of a label: `1` for the unit and `a⁻¹` for `τ`. -/
theorem zigzag (s : Fin 2) :
    (if s = 1 then d.a⁻¹ else 1) * (realization d).fSymbol s s s s 0 0 = 1 ∧
      (if s = 1 then d.a⁻¹ else 1) * (realization d).fSymbolInv s s s s 0 0 = 1 := by
  rw [realization_fSymbol, realization_fSymbolInv_unit]
  fin_cases s <;> simp [fSymbol, fSymbolInv, fusion, d.a_ne_zero]

variable [RightRigidCategory (Fib d)]

/-- The twist with `θ_τ = z⁴` is a ribbon structure on the Fibonacci category braided at
`z`. -/
theorem isRibbon_twist :
    letI := braidedCategory d z hz ha
    TensorCat.IsRibbon (twist d z hz) := by
  let _ := braidedCategory d z hz ha
  exact (realization d).isRibbon_of_twist (realization_generates d) (isTwist_twist d hz ha)
    (twist_app_obj d hz) id
    (fun s => (realization d).exactPairing (realization_isUnital d) s s _ (zigzag d s).1
      (zigzag d s).2)
    fun _ => rfl

/-- The dimension of the simple object of a label, as an endomorphism of the unit object:
`1` for the unit and `a⁻¹` for `τ`. -/
theorem ribbonDim_obj (s : Fin 2) :
    letI := braidedCategory d z hz ha
    TensorCat.ribbonDim (twist d z hz) ((realization d).X s) =
      (if s = 1 then d.a⁻¹ else 1) • 𝟙 (𝟙_ (Fib d)) := by
  let _ := braidedCategory d z hz ha
  have hN : fusion s s 0 := by revert s; decide
  rw [(realization d).ribbonDim_X (realization_isUnital d) (twist_app_obj d hz) s s _ hN
    (zigzag d s).1 (zigzag d s).2]
  congr 1
  have hR : (realization d).rSymbol s s 0 = rSymbol (z ^ 6) (z ^ 3) s s 0 :=
    (FusionMat.realization_rSymbol d.coherent symmFusion (isInverseBraiding z hz) _ _ s s 0).trans
      (if_pos hN)
  rw [hR]
  have h5 := pow_five_eq_neg_one hz
  fin_cases s <;> simp [twistUnit, rSymbol, fusion]
  field_simp [d.a_ne_zero]
  linear_combination (z ^ 5 - 1) * h5

/-- The dimensions of the simple objects: `1` and `a⁻¹`. -/
theorem ribbonScalarDim_obj (s : Fin 2) :
    letI := braidedCategory d z hz ha
    TensorCat.ribbonScalarDim k (twist d z hz) ((realization d).X s) =
      if s = 1 then d.a⁻¹ else 1 := by
  let _ := braidedCategory d z hz ha
  have := isFusion d
  rw [TensorCat.ribbonScalarDim, ribbonDim_obj d hz ha]
  exact TensorCat.endScalar_smul_id k
    (TensorCat.id_ne_zero_of_bijective_algebraMap (k := k) TensorCat.IsTensor.unit_end) _

omit [RightRigidCategory (Fib d)] in
/-- The twists of the simple objects: `1` and `z⁴`. -/
theorem twistScalar_obj (s : Fin 2) :
    TensorCat.twistScalar k (twist d z hz) ((realization d).X s) = twistUnit z hz s := by
  rw [TensorCat.twistScalar, twist_app_obj]
  have := (realization d).simple (realization_generates d) s
  exact TensorCat.endScalar_smul_id k (@id_nonzero _ _ _ ((realization d).X s) this) _

/-- The traces of the double braidings of the simple objects: the matrix
`[[1, a⁻¹], [a⁻¹, -1]]`. -/
theorem endScalar_sPairing_obj (s t : Fin 2) :
    letI := braidedCategory d z hz ha
    TensorCat.endScalar k
        (TensorCat.sPairing (twist d z hz) ((realization d).X s) ((realization d).X t)) =
      !![1, d.a⁻¹; d.a⁻¹, -1] s t := by
  let _ := braidedCategory d z hz ha
  have := isFusion d
  have hu : 𝟙 (𝟙_ (Fib d)) ≠ 0 :=
    TensorCat.id_ne_zero_of_bijective_algebraMap (k := k) TensorCat.IsTensor.unit_end
  have h := (realization d).smul_sPairing_X (isTwist_twist d hz ha) (twist_app_obj d hz) s t
  have hne : (twistUnit z hz s : k) * twistUnit z hz t ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  simp only [ribbonDim_obj d hz ha, smul_smul, Fin.sum_univ_two] at h
  rw [← inv_smul_smul₀ hne (TensorCat.sPairing (twist d z hz) ((realization d).X s)
    ((realization d).X t)), h]
  have h5 := pow_five_eq_neg_one hz
  have hz0 := ne_zero_of_cyclotomic hz
  fin_cases s <;> fin_cases t <;>
    simp [fusion, twistUnit, ← add_smul, smul_smul, TensorCat.endScalar_smul_id k hu,
      TensorCat.endScalar_id k hu] <;>
    field_simp [d.a_ne_zero]
  rw [ha]
  linear_combination (-z ^ 7 + z ^ 4 - z ^ 3 + z ^ 2) * h5 - hz

/-- **Modularity of the Fibonacci categories.** When `5` is not zero in the field, the
Fibonacci category braided at `z` with the twist `θ_τ = z⁴` is a modular tensor category. -/
theorem isModularTensorCategory (h5 : (5 : k) ≠ 0) :
    letI := braidedCategory d z hz ha
    TensorCat.IsModularTensorCategory k (twist d z hz) := by
  let _ := braidedCategory d z hz ha
  refine (realization d).isModularTensorCategory_of_isUnit (realization_generates d)
    ⟨isFusion d, isRibbon_twist d hz ha⟩ ?_
  have hM : (Matrix.of fun s t : Fin 2 => TensorCat.endScalar k
      (TensorCat.sPairing (twist d z hz) ((realization d).X s) ((realization d).X t))) =
      !![1, d.a⁻¹; d.a⁻¹, -1] := by
    ext s t
    exact endScalar_sPairing_obj d hz ha s t
  rw [hM, Matrix.det_fin_two_of, isUnit_iff_ne_zero, d.inv_a]
  intro h
  refine h5 ?_
  linear_combination (d.a + 1 - 3) * h + (d.a - 1) * d.a_mul_self_add

/-- The dimension of the Fibonacci category braided at `z` is `1 + a⁻²`. -/
theorem premodularDim_eq_one_add_sq :
    letI := braidedCategory d z hz ha
    TensorCat.premodularDim k (twist d z hz) = 1 + d.a⁻¹ ^ 2 := by
  let _ := braidedCategory d z hz ha
  have hP : TensorCat.IsPremodular k (twist d z hz) := ⟨isFusion d, isRibbon_twist d hz ha⟩
  have := (realization d).simple (realization_generates d)
  rw [hP.premodularDim_eq, TensorCat.premodularDimAux_eq_sum_of_complete k (realization d).X
    (fun s t h => (realization d).eq_of_iso s t h)
    (fun Y hY => by
      obtain ⟨s, ⟨i⟩⟩ := (realization d).exists_iso_of_simple (realization_generates d) Y
      exact ⟨s, ⟨i.symm⟩⟩)]
  simp [Fin.sum_univ_two, ribbonScalarDim_obj d hz ha]

end Fib

end FSymbol.Fibonacci
