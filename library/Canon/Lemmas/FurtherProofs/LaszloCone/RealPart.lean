/-
The harmonic velocities with values in su(n) as parts of the complex ones.
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.ComplexHarmonic

/-!
# The real part of a complex velocity

## Main definitions

* `LaszloCone.skewPart`: twice the part of a matrix in `su(n)`.
* `LaszloCone.realPart`: the same for harmonic velocities.

## Main result

* `LaszloCone.realPart_velocity`: every harmonic velocity with values in `su(n)` is such a part.
-/

open Matrix FlatConnection FurtherTheory.Faithful
open scoped ComplexOrder InnerProductSpace ComplexConjugate

noncomputable section

namespace LaszloCone

variable (n : ℕ) in
/-- Twice the part of a matrix in `su(n)`. -/
def skewPart : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] suAlgebra n where
  toFun X := ⟨X - star X - (Matrix.trace (X - star X) / n) • 1, by
    have h : Matrix.trace (star (X - star X)) = -Matrix.trace (X - star X) := by
      rw [star_sub, star_star, ← trace_neg, neg_sub]
    refine mem_suAlgebra.2 ⟨?_, ?_⟩
    · rw [star_sub, star_smul, star_one, star_div₀, star_natCast, ← trace_conjTranspose,
        ← star_eq_conjTranspose, h, neg_div, neg_smul, star_sub, star_star]
      abel
    · rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, sub_eq_zero]
      rcases eq_or_ne (n : ℂ) 0 with hn | hn
      · obtain rfl : n = 0 := by exact_mod_cast hn
        simp
      · rw [div_mul_cancel₀ _ hn]⟩
  map_add' X Y := Subtype.ext (by
    simp only [star_add, trace_sub, trace_add, Submodule.coe_add, add_div, sub_div, sub_smul,
      add_smul]
    abel)
  map_smul' c X := Subtype.ext (by
    simp only [star_smul, star_trivial, ← smul_sub, trace_smul, Submodule.coe_smul, smul_div_assoc,
      smul_assoc, RingHom.id_apply])

variable {g n : ℕ} {a : Tuple g n}

/-- Twice the part of a matrix in `su(n)`. -/
theorem coe_skewPart (X : Matrix (Fin n) (Fin n) ℂ) :
    (skewPart n X).1 = X - star X - (Matrix.trace (X - star X) / n) • 1 := rfl

/-- A matrix in `su(n)` is its own part. -/
theorem skewPart_coe (X : suAlgebra n) : skewPart n X.1 = (2 : ℝ) • X := Subtype.ext (by
  rw [coe_skewPart, X.2.1, sub_neg_eq_add, trace_add, X.2.2, add_zero, zero_div, zero_smul,
    sub_zero, Submodule.coe_smul, two_smul])

/-- The part in `su(n)` of a conjugated matrix. -/
theorem skewPart_matAd (k : specialUnitaryGroup (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    skewPart n (matAd n k X) = suAd n k (skewPart n X) := Subtype.ext (by
  have h : star (matAd n k X) = matAd n k (star X) := by
    rw [matAd_apply, matAd_apply, star_mul, star_mul, star_star, mul_assoc]
  have h1 : Matrix.trace (matAd n k (X - star X)) = Matrix.trace (X - star X) := by
    rw [matAd_apply, trace_mul_comm, ← mul_assoc, su_star_mul, one_mul]
  rw [coe_skewPart, coe_suAd, coe_skewPart, h, ← map_sub, h1, matAd_apply]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, su_mul_star])

/-- The part in `su(n)` of the bracket with an element of `su(n)`. -/
theorem skewPart_bracket (X : suAlgebra n) (Y : Matrix (Fin n) (Fin n) ℂ) :
    skewPart n (X.1 * Y - Y * X.1) = suBracket X (skewPart n Y) := Subtype.ext (by
  have h : star (X.1 * Y - Y * X.1) = X.1 * star Y - star Y * X.1 := by
    rw [star_sub, star_mul, star_mul, X.2.1, mul_neg, neg_mul]
    abel
  have h1 : Matrix.trace (X.1 * Y - Y * X.1 - (X.1 * star Y - star Y * X.1)) = 0 := by
    rw [trace_sub, trace_sub, trace_sub, trace_mul_comm, sub_self, trace_mul_comm, sub_self,
      sub_zero]
  rw [coe_skewPart, coe_suBracket, coe_skewPart, h, h1, zero_div, zero_smul]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  abel)

/-- The form of `su(n)` with the part of a matrix. -/
theorem suForm_skewPart (Y : suAlgebra n) (X : Matrix (Fin n) (Fin n) ℂ) :
    suForm n Y (skewPart n X) = 2 * (Matrix.trace (star Y.1 * X)).re := by
  have h : (Matrix.trace (Y.1 * star X)).re = -(Matrix.trace (Y.1 * X)).re := by
    have h1 := trace_conjTranspose (Y.1 * star X)
    rw [← star_eq_conjTranspose, star_mul, star_star, Y.2.1, mul_neg, trace_neg, trace_mul_comm]
      at h1
    rw [← Complex.neg_re, h1]
    rfl
  rw [suForm_apply, coe_skewPart, Y.2.1, mul_sub, mul_sub, mul_smul_comm, mul_one, trace_sub,
    trace_smul, Y.2.2, smul_zero, sub_zero, trace_sub, Complex.sub_re, h, neg_mul, trace_neg,
    Complex.neg_re]
  ring

/-- The differential of the relator on the parts of complex velocities. -/
theorem relatorMap_skewPart (u : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) :
    relatorMap a (fun x => skewPart n (u x)) =
      skewPart n (freeCocycle a u (FreeGroup.mk (surfaceWord g))) := by
  rw [← relatorMap_apply (u := fun w => skewPart n (freeCocycle a u w)) fun w w' => by
    rw [freeCocycle_mul, map_add, wordAd, MonoidHom.comp_apply, skewPart_matAd]]
  simp only [freeCocycle_of]

/-- The infinitesimal conjugation by an element of `su(n)`. -/
theorem coe_orbitMap (X : suAlgebra n) (x : Fin g × Fin 2) :
    (orbitMap a X x).1 = conjugationVelocity a X.1 x := by
  rw [orbitMap_apply, Submodule.coe_sub, coe_suAd]
  show _ = X.1 - wordAd a (FreeGroup.of x) X.1
  rw [wordAd_apply, FreeGroup.lift_apply_of]

/-- The pairing of an infinitesimal conjugation with the part of a velocity. -/
theorem sum_suForm_skewPart (X : suAlgebra n) (u : Velocity g n) :
    ∑ x, suForm n (orbitMap a X x) (skewPart n (u x)) =
      2 * (⟪conjugationVelocity a X.1, u⟫_ℂ).re := by
  rw [inner_velocity, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [suForm_skewPart, coe_orbitMap]

variable (a) in
/-- Twice the part in `su(n)` of a harmonic velocity. -/
def realPart : complexHarmonic a →ₗ[ℝ] Harmonic a where
  toFun u := ⟨fun x => skewPart n (u.1 x),
    (relatorMap_skewPart u.1).trans ((congrArg _ (mem_complexHarmonic.1 u.2).1).trans (map_zero _)),
    fun X => by
      refine (sum_suForm_skewPart X u.1).trans ?_
      rw [(mem_complexHarmonic.1 u.2).2, Complex.zero_re, mul_zero]⟩
  map_add' u v := Subtype.ext (funext fun x => map_add (skewPart n) (u.1 x) (v.1 x))
  map_smul' c u := Subtype.ext (funext fun x => map_smul (skewPart n) c (u.1 x))

/-- The differential of the relator on the velocities in `su(n)`, as a complex cocycle. -/
theorem freeCocycle_coe (u : Fin g × Fin 2 → suAlgebra n) :
    freeCocycle a (fun x => (u x).1) (FreeGroup.mk (surfaceWord g)) = (relatorMap a u).1 := by
  obtain ⟨z, hz, hzu⟩ := exists_freeCocycle ((suAd n).comp (FreeGroup.lift a)) u
  have h := eq_freeCocycle (a := a) (u := fun w => (z w).1) fun x y => by
    rw [hz, Submodule.coe_add]
    rfl
  have h1 := relatorMap_apply (a := a) hz
  simp only [hzu] at h h1
  rw [← h, h1]

/-- The part in `su(n)` of an infinitesimal conjugation. -/
theorem skewPart_conjugationVelocity (Z : Matrix (Fin n) (Fin n) ℂ) (x : Fin g × Fin 2) :
    skewPart n (conjugationVelocity a Z x) = orbitMap a (skewPart n Z) x := by
  rw [orbitMap_apply, ← skewPart_matAd, ← map_sub]
  show skewPart n (Z - wordAd a (FreeGroup.of x) Z) = _
  rw [wordAd, MonoidHom.comp_apply, FreeGroup.lift_apply_of]

/-- The complex velocity of a harmonic velocity with values in `su(n)`. -/
def Harmonic.velocity (w : Harmonic a) : Velocity g n := fun x => (w.1 x).1

/-- The harmonic velocities with values in `su(n)` are harmonic complex velocities. -/
theorem Harmonic.velocity_mem (w : Harmonic a) : w.velocity ∈ complexHarmonic a := by
  have h1 : ∀ Z, (⟪w.velocity, conjugationVelocity a Z⟫_ℂ).re = 0 := fun Z => by
    have h2 := w.2.2 (skewPart n Z)
    simp only [← skewPart_conjugationVelocity, suForm_comm _ (w.1 _), suForm_skewPart,
      ← Finset.mul_sum, ← Complex.re_sum] at h2
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  refine mem_complexHarmonic.2
    ⟨(freeCocycle_coe w.1).trans (congrArg Subtype.val w.2.1), fun Z => ?_⟩
  rw [← inner_conj_symm, Complex.ext (h1 Z) (w := 0) ?_, map_zero]
  have h2 := h1 (Complex.I • Z)
  rw [map_smul, inner_smul_right] at h2
  simpa using h2

/-- The part in `su(n)` of a complex velocity with values in `su(n)`. -/
theorem realPart_velocity (w : Harmonic a) :
    realPart a ⟨w.velocity, w.velocity_mem⟩ = (2 : ℝ) • w :=
  Subtype.ext (funext fun x => skewPart_coe (w.1 x))

end LaszloCone

end
