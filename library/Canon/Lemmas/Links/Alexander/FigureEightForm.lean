/-
The Blanchfield form of a Seifert matrix, and that of the figure-eight knot.
-/
import Canon.Lemmas.SEquivalence.BlanchfieldForm

/-!
# The Blanchfield form of the figure-eight knot

The value of the Blanchfield form of a Seifert matrix only depends on the classes of the vectors,
and it is linear in the first and conjugate-linear in the second one.  The Alexander module of the
figure-eight knot is annihilated by `T² - 3 T + 1`, so `T - 1` acts on it as an automorphism whose
square is the action of `T`.

## Main results

* `Published.Alexander.blanchfieldValue_congr`, `Published.Alexander.blanchfieldValue_smul_smul`:
  the form is well defined and sesquilinear.
* `Published.Alexander.figureEight`: a Seifert matrix of the figure-eight knot.
* `Published.Alexander.figureEight_subOne`: the action of `T - 1`, which changes the sign of the
  form (`Published.Alexander.figureEight_value_subOne`).
* `Published.Alexander.figureEight_value_ne_neg`: a value of the form that is not its own negative.
-/

namespace Published.Alexander

open LaurentPolynomial

variable {n : ℕ} {V : Matrix (Fin n) (Fin n) ℤ}

/-- The value of the form does not depend on the representatives. -/
theorem blanchfieldValue_congr (hV : IsUnit (V - V.transpose).det) {x x' y y' : Fin n → ℤ[T;T⁻¹]}
    (hx : (Submodule.Quotient.mk x : V.seifertModule) = Submodule.Quotient.mk x')
    (hy : (Submodule.Quotient.mk y : V.seifertModule) = Submodule.Quotient.mk y') :
    V.blanchfieldValue x y = V.blanchfieldValue x' y' :=
  (Matrix.blanchfieldValue_eq_iff_sub_mem V V x y x' y').2
    (by
      convert Matrix.seifertFormValue_sub_mem (K := FractionRing ℤ[T;T⁻¹]) (by convert hV)
        ((Submodule.Quotient.eq _).1 hx) ((Submodule.Quotient.eq _).1 hy))

/-- The form is linear in the first and conjugate-linear in the second vector. -/
theorem blanchfieldValue_smul_smul (r s : ℤ[T;T⁻¹]) (x y : Fin n → ℤ[T;T⁻¹]) :
    V.blanchfieldValue (r • x) (s • y) = (r * invert s) • V.blanchfieldValue x y := by
  have h (t : ℤ[T;T⁻¹]) (z : Fin n → ℤ[T;T⁻¹]) :
      (fun i => algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) ((t • z) i)) =
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) t •
          fun i => algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (z i) :=
    funext fun i => by simp
  have h' : (fun i => algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert ((s • y) i))) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert s) •
        fun i => algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert (y i)) :=
    funext fun i => by simp
  rw [Matrix.blanchfieldValue, Matrix.blanchfieldValue, ← Submodule.Quotient.mk_smul, h, h',
    smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Algebra.smul_def (r * invert s), map_mul]
  congr 1
  ring

/-- A Seifert matrix of the figure-eight knot. -/
def figureEight : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, -1]

/-- The Alexander polynomial `T² - 3 T + 1` of the figure-eight knot annihilates its Alexander
module. -/
theorem figureEight_smul_eq_zero (x : figureEight.seifertModule) :
    (T 1 * T 1 - 3 * T 1 + 1 : ℤ[T;T⁻¹]) • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨![(T 1 - 1) * x 0 + T 1 * x 1, -x 0 - (T 1 - 1) * x 1], funext fun i => ?_⟩
    fin_cases i <;> simp [figureEight, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The square of `T - 1` acts on the Alexander module of the figure-eight knot like `T`. -/
theorem figureEight_smul_smul_eq_self (x : figureEight.seifertModule) :
    (T (-1) * (T 1 - 1) * (T 1 - 1) : ℤ[T;T⁻¹]) • x = x := by
  have hT : (T (-1) * T 1 : ℤ[T;T⁻¹]) = 1 := by
    rw [← T_add]
    exact T_zero
  have h : (T (-1) * (T 1 - 1) * (T 1 - 1) : ℤ[T;T⁻¹]) =
      1 + T (-1) * (T 1 * T 1 - 3 * T 1 + 1) := by linear_combination hT
  rw [h, add_smul, one_smul, mul_smul, figureEight_smul_eq_zero, smul_zero, add_zero]

/-- The action of `T - 1` on the Alexander module of the figure-eight knot, an automorphism. -/
noncomputable def figureEight_subOne :
    figureEight.seifertModule ≃ₗ[ℤ[T;T⁻¹]] figureEight.seifertModule :=
  LinearEquiv.ofLinearMap (LinearMap.lsmul _ _ (T 1 - 1 : ℤ[T;T⁻¹]))
    (LinearMap.lsmul _ _ (T (-1) * (T 1 - 1) : ℤ[T;T⁻¹]))
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.lsmul_apply, smul_smul, LinearMap.id_apply]
      rw [mul_comm, figureEight_smul_smul_eq_self])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.lsmul_apply, smul_smul, LinearMap.id_apply]
      rw [figureEight_smul_smul_eq_self])

/-- The Alexander polynomial of the figure-eight knot is not zero. -/
theorem algebraMap_figureEight_ne_zero :
    algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1 * T 1 - 3 * T 1 + 1) ≠ 0 := by
  refine (map_ne_zero_iff _
    (IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))).2 fun h => ?_
  have h' := congrArg (eval₂ (RingHom.id ℤ) 1) h
  simp [map_ofNat] at h'

/-- The value of the form of the figure-eight knot on the first generator. -/
theorem figureEight_value :
    figureEight.blanchfieldValue (Pi.single 0 1) (Pi.single 0 1) =
      -Submodule.Quotient.mk (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) /
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1 * T 1 - 3 * T 1 + 1)) := by
  have hne := algebraMap_figureEight_ne_zero
  rw [Matrix.blanchfieldValue, ← Submodule.Quotient.mk_neg, Submodule.Quotient.eq]
  refine ⟨-1, ?_⟩
  simp only [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  simp [figureEight] at hne ⊢
  generalize algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) = t at hne ⊢
  rw [map_ofNat] at hne ⊢
  rw [show (1 - t) * (-1 + t) + t = -(t * t - 3 * t + 1) by ring]
  generalize hD : t * t - 3 * t + 1 = D at hne ⊢
  field_simp
  linear_combination hD

/-- The value of the form of the figure-eight knot on the first generator is not its own
negative. -/
theorem figureEight_value_ne_neg :
    figureEight.blanchfieldValue (Pi.single 0 1) (Pi.single 0 1) ≠
      -figureEight.blanchfieldValue (Pi.single 0 1) (Pi.single 0 1) := by
  intro h
  rw [eq_neg_iff_add_eq_zero, figureEight_value, ← neg_add, neg_eq_zero,
    ← Submodule.Quotient.mk_add, ← add_div, ← map_add, ← two_mul,
    Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨s, hs⟩ := h
  rw [Algebra.linearMap_apply, eq_div_iff algebraMap_figureEight_ne_zero, ← map_mul] at hs
  have h' := congrArg (eval₂ (Int.castRingHom (ZMod 5)) (-1))
    (IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) hs)
  simp [map_ofNat] at h'
  rw [show (1 + 3 + 1 : ZMod 5) = 0 by decide, mul_zero] at h'
  exact absurd h' (by decide)

/-- The action of `T - 1` on the Alexander module of the figure-eight knot changes the sign of the
form. -/
theorem figureEight_value_subOne (x y : Fin 2 → ℤ[T;T⁻¹]) :
    figureEight.blanchfieldValue ((T 1 - 1 : ℤ[T;T⁻¹]) • x) ((T 1 - 1 : ℤ[T;T⁻¹]) • y) =
      -figureEight.blanchfieldValue x y := by
  have hV : IsUnit (figureEight - figureEight.transpose).det := by
    simp [figureEight, Matrix.det_fin_two]
  have h0 : (Submodule.Quotient.mk ((T 1 * T 1 - 3 * T 1 + 1 : ℤ[T;T⁻¹]) • x) :
      figureEight.seifertModule) = Submodule.Quotient.mk ((0 : ℤ[T;T⁻¹]) • x) := by
    rw [Submodule.Quotient.mk_smul, figureEight_smul_eq_zero, zero_smul, Submodule.Quotient.mk_zero]
  have h2 := blanchfieldValue_congr hV h0 (y := (1 : ℤ[T;T⁻¹]) • y) rfl
  rw [blanchfieldValue_smul_smul, blanchfieldValue_smul_smul, zero_mul, zero_smul, map_one,
    mul_one] at h2
  have hT : (T (-1) * T 1 : ℤ[T;T⁻¹]) = 1 := by
    rw [← T_add]
    exact T_zero
  have h3 : (T 1 - 1) * invert (T 1 - 1) =
      -(1 + T (-1) * (T 1 * T 1 - 3 * T 1 + 1) : ℤ[T;T⁻¹]) := by
    rw [map_sub, map_one, invert_T]
    linear_combination (T 1 - 2) * hT
  rw [blanchfieldValue_smul_smul, h3, neg_smul, add_smul, one_smul, mul_smul, h2, smul_zero,
    add_zero]

end Published.Alexander
