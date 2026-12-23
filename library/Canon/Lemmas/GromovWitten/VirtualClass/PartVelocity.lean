/-
The velocity of the coefficients of polar parts.
-/
import Canon.Lemmas.GromovWitten.LocalDegree.PrincipalParts
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The velocity of polar parts

A number `u` and a monic polynomial `Q` describe the polar part `Q (u / z)`.  Its coefficients are
coordinates for `u` and `Q` where `u` is not zero.  Where `u` is zero they are zero, and they do not
move with `Q`.

## Main definitions

* `GromovWitten.partVelocity`: the derivative of the coefficients.

## Main results

* `GromovWitten.hasDerivAt_polarCoordinates`
* `GromovWitten.partVelocity_of_eq_zero`
* `GromovWitten.exists_partVelocity_eq`
-/

open Function Module

noncomputable section

namespace GromovWitten

variable {d n : ℕ} {μ : Fin n → ℕ}

/-- The **velocity of the coefficients** of the polar part that the vector `x` describes, when the
vector moves. -/
def partVelocity (x : ℂ × (Fin (d - 1) → ℂ)) : ℂ × (Fin (d - 1) → ℂ) →ₗ[ℂ] Fin d → ℂ where
  toFun v j := (if h : j.1 < d - 1 then v.2 ⟨j, h⟩ else 0) * x.1 ^ (j.1 + 1) +
    (if h : j.1 < d - 1 then x.2 ⟨j, h⟩ else 1) * ((j.1 + 1) * x.1 ^ j.1 * v.1)
  map_add' v w := funext fun j => by
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a v := funext fun j => by
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem partVelocity_apply (x v : ℂ × (Fin (d - 1) → ℂ)) (j : Fin d) : partVelocity x v j =
    (if h : j.1 < d - 1 then v.2 ⟨j, h⟩ else 0) * x.1 ^ (j.1 + 1) +
      (if h : j.1 < d - 1 then x.2 ⟨j, h⟩ else 1) * ((j.1 + 1) * x.1 ^ j.1 * v.1) :=
  rfl

/-- **It is the derivative of the coefficients.** -/
theorem hasDerivAt_polarCoordinates (x v : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (i : Fin n)
    (j : Fin (μ i)) : HasDerivAt (fun s : ℂ => polarCoordinates (x + s • v) i j)
      (partVelocity (x i) (v i) j) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => (x i).1 + s * (v i).1) (v i).1 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (v i).1).const_add (x i).1
  have h2 : HasDerivAt (fun s : ℂ => if h : j.1 < μ i - 1 then (x i).2 ⟨j, h⟩ + s * (v i).2 ⟨j, h⟩
      else 1) (if h : j.1 < μ i - 1 then (v i).2 ⟨j, h⟩ else 0) 0 := by
    split_ifs with h
    · simpa using ((hasDerivAt_id (0 : ℂ)).mul_const ((v i).2 ⟨j, h⟩)).const_add ((x i).2 ⟨j, h⟩)
    · exact hasDerivAt_const _ _
  have h3 := h2.mul (h1.pow (j.1 + 1))
  simp only [zero_mul, add_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply] at h3
  exact h3

/-- Where the number is zero the first coefficient alone moves, with the number. -/
theorem partVelocity_of_eq_zero {x : ℂ × (Fin (d - 1) → ℂ)} (hx : x.1 = 0)
    (v : ℂ × (Fin (d - 1) → ℂ)) (j : Fin d) :
    partVelocity x v j = if j.1 = 0 then (polarPolynomial d x.2).coeff 1 * v.1 else 0 := by
  rw [partVelocity_apply, hx, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_add]
  by_cases hj : j.1 = 0
  · rw [if_pos hj, coeff_polarPolynomial]
    have := j.2
    by_cases hd : d = 1
    · simp [hj, hd]
    · rw [if_neg (Ne.symm hd), dif_pos (by omega), dif_pos (by omega)]
      simp [hj]
  · rw [if_neg hj, zero_pow hj]
    simp

/-- Where the number is not zero the coefficients are coordinates. -/
theorem bijective_partVelocity (hd : 0 < d) {x : ℂ × (Fin (d - 1) → ℂ)} (hx : x.1 ≠ 0) :
    Bijective (partVelocity x) := by
  have hinj : Injective (partVelocity x) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : v.1 = 0 := by
      have h := congrFun hv ⟨d - 1, by omega⟩
      have h3 : ((d - 1 : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
      simpa [partVelocity_apply, hx, h3] using h
    refine Prod.ext h1 (funext fun j => ?_)
    have h := congrFun hv ⟨j, by omega⟩
    simpa [partVelocity_apply, hx, h1] using h
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_prod, finrank_self, finrank_fin_fun, finrank_fin_fun]; omega)).1 hinj⟩

/-- **Every velocity occurs** where the number is not zero.  The vectors are linear in it, and where
the number is zero they are all those that keep it. -/
theorem exists_partVelocity_eq (hd : 0 < d) (x : ℂ × (Fin (d - 1) → ℂ)) :
    ∃ Φ : (Fin d → ℂ) →ₗ[ℂ] ℂ × (Fin (d - 1) → ℂ),
      (∀ a, (x.1 = 0 → (Φ a).1 = 0) ∧ (x.1 ≠ 0 → partVelocity x (Φ a) = a)) ∧
        ∀ v, (x.1 = 0 → v.1 = 0) → ∃ a, Φ a = v := by
  by_cases hx : x.1 = 0
  · refine ⟨LinearMap.prod 0 (LinearMap.funLeft ℂ ℂ (Fin.castLE (Nat.sub_le d 1))),
      fun a => ⟨fun _ => rfl, fun h => absurd hx h⟩, fun v hv => ?_⟩
    refine ⟨fun j => if h : j.1 < d - 1 then v.2 ⟨j, h⟩ else 0, Prod.ext (hv hx).symm
      (funext fun j => ?_)⟩
    exact dif_pos j.2
  · let Φ := LinearEquiv.ofBijective _ (bijective_partVelocity hd hx)
    exact ⟨Φ.symm.toLinearMap, fun a => ⟨fun h => absurd h hx, fun _ => Φ.apply_symm_apply a⟩,
      fun v _ => ⟨Φ v, Φ.symm_apply_apply v⟩⟩

end GromovWitten
