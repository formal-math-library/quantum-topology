/-
The specialised values of the closed idempotents.
-/
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.PlaneValue.Span
import Canon.Lemmas.Homfly.TorusPlethysm.PlaneEval

/-!
# The specialised values of the closed idempotents

Let `φ` send `w` to `u ^ N` and `v` to `u ^ (-m N²)`, for `u` the variable of `ℚ(u)`.  Then the
value in the plane of the closed idempotent of `μ` goes to the quantum dimension of the module of
`sl_N` of `μ` at `u ^ (m N)`.

## Main results

* `Homfly.TorusPlethysm.transcendental_pow_of_ringHom`: the powers of `u` are transcendental.
* `Homfly.TorusPlethysm.map_value_eq_slQuantumDimension`: the value.
-/

noncomputable section

namespace Homfly.TorusPlethysm

open Set

/-- In a field into which `ℤ[X]` embeds the positive powers of the image of `X` are
transcendental. -/
theorem transcendental_pow_of_ringHom {K : Type*} [Field K] {g : Polynomial ℤ →+* K}
    (hg : Function.Injective g) {j : ℕ} (hj : 0 < j) : Transcendental ℤ (g Polynomial.X ^ j) :=
  Transcendental.pow (fun h => Polynomial.transcendental_X ℤ
    ((isAlgebraic_algHom_iff g.toIntAlgHom hg).1 h)) hj

/-- **The specialised value of a closed idempotent.** -/
theorem map_value_eq_slQuantumDimension {R : Type*} [CommRing R] {m N : ℕ} (hm : 0 < m)
    (hN : 0 < N) {v w : Rˣ}
    (hz : IsUnit (((w ^ m : Rˣ) : R) - (((w ^ m)⁻¹ : Rˣ) : R)))
    {φ : R →+* RatFunc ℚ} {u : (RatFunc ℚ)ˣ} (hu : u = Units.mk0 RatFunc.X RatFunc.X_ne_zero)
    (hφw : φ w = ((u ^ N : (RatFunc ℚ)ˣ) : RatFunc ℚ))
    (hφv : φ v = ((u ^ (-((m : ℤ) * N ^ 2)) : (RatFunc ℚ)ˣ) : RatFunc ℚ))
    {X₀ : ClosedSkein univ 1 v (((w ^ m : Rˣ) : R) - (((w ^ m)⁻¹ : Rˣ) : R)) →ₗ[R] R}
    (hX₀ : X₀ (ClosedSkein.mk 1 v _ (ClosedLink.empty univ)) = 1)
    (hI : IsEmbeddingFamily (fun _ => Annulus.region) univ fun _ : Fin 1 => id) {μ : YoungDiagram}
    {Q} (hQ : Annulus.IsIdempotentClosure 1 v (w ^ m) μ Q) :
    φ (X₀ (ClosedSkein.pushMap hI 1 v _ fun _ => Q)) =
      RatFunc.eval (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X ^ (m * N))
        (QuantumGroup.slQuantumDimension N μ) := by
  subst hu
  set u : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  set v' := u ^ (-((m : ℤ) * N ^ 2))
  set s' := (u ^ N) ^ m
  have hs' : φ ((w ^ m : Rˣ) : R) = (s' : RatFunc ℚ) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hφw, Units.val_pow_eq_pow_val _ m]
  have hsi : φ (((w ^ m)⁻¹ : Rˣ) : R) = ((s'⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [← (Units.ext hs' : Units.map (φ : R →* RatFunc ℚ) (w ^ m) = s'), ← map_inv]
    rfl
  have h : ParamMap φ 1 v (((w ^ m : Rˣ) : R) - (((w ^ m)⁻¹ : Rˣ) : R)) 1 v'
      ((s' : RatFunc ℚ) - ((s'⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) :=
    ⟨by simp, hφv, by rw [map_sub, hs', hsi]⟩
  have hz' : IsUnit ((s' : RatFunc ℚ) - ((s'⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) :=
    h.map_z ▸ hz.map φ
  have hV' : ∀ L, planeValue 1 v' hz' (ClosedSkein.mk 1 v' _ L) = planeInvariant 1 v' hz' L :=
    fun L => planeValue_mk (F := univ) 1 v' hz' L
  obtain ⟨zi, hzi⟩ := hz.exists_left_inv
  have hst : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (s' : RatFunc ℚ) := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul]
    let g : Polynomial ℤ →+* RatFunc ℚ := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
      (Polynomial.mapRingHom (Int.castRingHom ℚ))
    have hg : g Polynomial.X = (u : RatFunc ℚ) := by simp [g, u]
    exact hg ▸ transcendental_pow_of_ringHom (g := g) ((RatFunc.algebraMap_injective ℚ).comp
      (Polynomial.map_injective _ Int.cast_injective)) (Nat.mul_pos hN hm)
  rw [map_apply_eq_apply_map h (exists_mk_eq_smul_empty _ _ _ hzi) hX₀ (X := planeValue 1 v' hz')
      ((hV' _).trans (planeInvariant_empty 1 v' hz')),
    ClosedSkein.map_pushMap, apply_pushMap_idempotentClosure 1 v' s' hz' hst hN ?_ hV' hI
      (hQ.map h hs'), ← jtDet_eq_slQuantumDimension hm hN μ]
  · simp only [s', u, ← pow_mul, mul_comm N m]
  · simp only [v', s', ← zpow_natCast, ← zpow_mul]
    congr 1
    ring

end Homfly.TorusPlethysm
