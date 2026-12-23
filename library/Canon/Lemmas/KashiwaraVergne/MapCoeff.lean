import Canon.Lemmas.KashiwaraVergne.Cosimplicial

/-!
# Change of coefficients for noncommutative formal series

The vocabulary of the descent of solutions of the Kashiwara–Vergne problem from one field of
coefficients to another.

* `KV.Ass.mapCoeff φ`: an additive map `φ` between two fields, applied to every coefficient of a
  series in finitely many variables; `KV.mapTuple φ`, the same for tuples of series.
* `KV.divRep a`, `KV.jacRep a`: the series whose classes in `tr` are the divergence `KV.div a`
  and the value `KV.jac a` of the cocycle `j`.
* `KV.deltaTwo`, `KV.chDeltaTwo`: the differential
  `f ↦ f(y, z) - f(x + y, z) + f(x, y + z) - f(x, y)` from series in two variables to series in
  three variables, and its variant with the Campbell–Hausdorff series in place of the sums.
-/

namespace KV

open Ass

variable {K L : Type*} [Field K] [Field L]

/-- The series obtained by applying the additive map `φ` to every coefficient of a series in
finitely many variables. -/
noncomputable def Ass.mapCoeff {X : Type*} [Finite X] (φ : K →+ L) : Ass K X →+ Ass L X where
  toFun f := Classical.choose (Ass.exists_coeff_eq fun w => φ (coeff w f))
  map_zero' := Ass.ext fun w => by
    rw [Classical.choose_spec (Ass.exists_coeff_eq fun w => φ (coeff w (0 : Ass K X))) w]
    simp
  map_add' f g := Ass.ext fun w => by
    rw [map_add, Classical.choose_spec (Ass.exists_coeff_eq fun w => φ (coeff w (f + g))) w,
      Classical.choose_spec (Ass.exists_coeff_eq fun w => φ (coeff w f)) w,
      Classical.choose_spec (Ass.exists_coeff_eq fun w => φ (coeff w g)) w, map_add, map_add]

/-- The coefficients of `mapCoeff φ f` are the images under `φ` of the coefficients of `f`. -/
theorem Ass.coeff_mapCoeff {X : Type*} [Finite X] (φ : K →+ L) (f : Ass K X) (w : List X) :
    coeff w (mapCoeff φ f) = φ (coeff w f) :=
  Classical.choose_spec (Ass.exists_coeff_eq fun w => φ (coeff w f)) w

/-- The tuple obtained by applying the additive map `φ` to every coefficient of every member
of a tuple of series. -/
noncomputable def mapTuple {n : ℕ} (φ : K →+ L) (a : Fin n → Ass K (Fin n)) :
    Fin n → Ass L (Fin n) :=
  fun k => mapCoeff φ (a k)

/-- The members of `mapTuple φ a`. -/
theorem mapTuple_apply {n : ℕ} (φ : K →+ L) (a : Fin n → Ass K (Fin n)) (k : Fin n) :
    mapTuple φ a k = mapCoeff φ (a k) :=
  rfl

/-- The series `∑ k, x_k (∂_k a_k)` of a tuple `a`, whose class in `tr` is the divergence of
`a`. -/
noncomputable def divRep {n : ℕ} : (Fin n → Ass K (Fin n)) →ₗ[K] Ass K (Fin n) :=
  ∑ k, LinearMap.mul K (Ass K (Fin n)) (gen k) ∘ₗ partialDeriv k ∘ₗ LinearMap.proj k

/-- The series `divRep a` is `∑ k, x_k (∂_k a_k)`. -/
theorem divRep_apply {n : ℕ} (a : Fin n → Ass K (Fin n)) :
    divRep a = ∑ k, gen k * partialDeriv k (a k) := by
  simp [divRep]

/-- The divergence of a tuple is the class of the series `divRep a`. -/
theorem div_eq_mk_divRep {n : ℕ} (a : Fin n → Ass K (Fin n)) : div a = tr.mk (divRep a) := by
  rw [div_apply, divRep_apply]

/-- The series `∑ m, u ^ m (∑ k, x_k (∂_k a_k)) / (m + 1)!` of a tuple `a` with tangential
derivation `u`, whose class in `tr` is the value `j(exp u)` of the cocycle `j`. -/
noncomputable def jacRep [CharZero K] {n : ℕ} (a : Fin n → Ass K (Fin n)) : Ass K (Fin n) :=
  Ass.sum fun m => ((m + 1).factorial : K)⁻¹ • (tupleDer a ^ m) (divRep a)

/-- The value of the cocycle `j` is the class of the series `jacRep a`. -/
theorem jac_eq_mk_jacRep [CharZero K] {n : ℕ} (a : Fin n → Ass K (Fin n)) :
    jac a = tr.mk (jacRep a) := by
  rw [jac, jacRep, divRep_apply]

/-- The differential `f ↦ f(y, z) - f(x + y, z) + f(x, y + z) - f(x, y)` from series in two
variables to series in three variables. -/
noncomputable def deltaTwo : Ass K (Fin 2) →ₗ[K] Ass K (Fin 3) :=
  subst ![gen 1, gen 2] - subst ![gen 0 + gen 1, gen 2] + subst ![gen 0, gen 1 + gen 2] -
    subst ![gen 0, gen 1]

/-- The value of the differential `deltaTwo`. -/
theorem deltaTwo_apply (f : Ass K (Fin 2)) :
    deltaTwo f = subst ![gen 1, gen 2] f - subst ![gen 0 + gen 1, gen 2] f +
      subst ![gen 0, gen 1 + gen 2] f - subst ![gen 0, gen 1] f :=
  rfl

/-- The map `f ↦ f(y, z) - f(ch(x, y), z) + f(x, ch(y, z)) - f(x, y)` from series in two
variables to series in three variables, where `ch` is the Campbell–Hausdorff series. -/
noncomputable def chDeltaTwo [CharZero K] : Ass K (Fin 2) →ₗ[K] Ass K (Fin 3) :=
  subst ![gen 1, gen 2] - subst ![ch (gen 0) (gen 1), gen 2] +
    subst ![gen 0, ch (gen 1) (gen 2)] - subst ![gen 0, gen 1]

/-- The value of the map `chDeltaTwo`. -/
theorem chDeltaTwo_apply [CharZero K] (f : Ass K (Fin 2)) :
    chDeltaTwo f = subst ![gen 1, gen 2] f - subst ![ch (gen 0) (gen 1), gen 2] f +
      subst ![gen 0, ch (gen 1) (gen 2)] f - subst ![gen 0, gen 1] f :=
  rfl

end KV
