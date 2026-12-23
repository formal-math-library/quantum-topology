/-
Iterated cables along reflected slopes as deformations in inverted parameters.
-/
import Canon.Lemmas.FurtherTheory.IteratedCable.Reflection
import Canon.Lemmas.SkeinStructure.Deformation.Assembly

/-!
# Cables of the slopes `(m, -n)` at the inverse parameters

The iterated cabling by the representation `ρ` in parameters `(q, t, u)` which specialise to
`(s⁻², s⁻², v⁻²)` has as value a monomial times the evaluation of the iterated cable of the
reflected slopes `(m, -n)`: the meridian of linking number `+1` with the core is `(0, -1)` in the
parametrisation of `Homfly.FramedAnnulus.boundaryAction`.

## Main results

* `FurtherTheory.IteratedCable.exists_monomial_eval_reflected`: the comparison.
-/

noncomputable section

namespace FurtherTheory.IteratedCable

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra Homfly
  Homfly.FramedAnnulus SkeinStructure SkeinStructure.Deformation

variable {A R L : Type*} [CommRing A] [Field R] [CharZero R] [Field L] [CharZero L] [Algebra A L]
  [IsFractionRing A L] {g : A →+* R}

/-- **The reflected cables**: where `q` and `t` take the value `s⁻²` and `u` the value `v⁻²`, the
principal specialisation of a cabling of `f` by `ρ` along `xs` takes as value, up to a monomial
which depends on `xs` and the degree alone, the evaluation of the iterated cable of the slopes
`(m, -n)`, `(m, n) ∈ xs`, coloured by the value of `f`. -/
theorem exists_monomial_eval_reflected {s v : Rˣ} {q t u : L}
    (hq : SpecializesTo g q (((s⁻¹ : Rˣ) : R) ^ 2)) (ht : SpecializesTo g t (((s⁻¹ : Rˣ) : R) ^ 2))
    (hu : SpecializesTo g u (((v⁻¹ : Rˣ) : R) ^ 2)) (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    (hα : ∀ i, 0 < i → alpha q t i ≠ 0)
    {ρ : nonnegative q t →ₐ[L] Module.End L (MvPolynomial ℕ L)}
    (hρ : IsMacdonaldRepresentation q t ρ) {c : ℕ → L} {e : ℤ}
    (hc : ∀ k : ℕ, 0 < k → SpecializesTo g (c k) (((s ^ e : Rˣ) : R) ^ k * qDiff s⁻¹ (-(k : ℤ))))
    (ι : MvPolynomial ℕ R →ₐ[R] AnnulusAlgebra v s)
    (hι : ∀ k, 0 < k → ι (SymmetricFunction.powerSum R k) = FramedAnnulus.powerSum v s k)
    (hschur : ∀ μ : YoungDiagram, IsIdempotentClosure v s μ (ι (schur R μ)))
    (T : ℤ × ℤ → TorusAlgebra v s)
    (hT : ∀ x Q, TorusAlgebra.IsSlopePowerSum v s x Q → Q = T x)
    (hbracket : ∀ x y, SkeinStructure.SatisfiesBracket s T x y)
    {ev : AnnulusAlgebra v s →ₗ[R] R} (hev : IsUnknotEvaluation v s ev)
    (hpow : ∀ k, 0 < k → ev (FramedAnnulus.powerSum v s k) =
      ((v : R)⁻¹ ^ k - (v : R) ^ k) / ((s : R) ^ k - (s : R)⁻¹ ^ k))
    (xs : List Index) (hxs : ∀ x ∈ xs, 0 < (x : ℤ × ℤ).1 ∧ deg (x : ℤ × ℤ) = 1) (d : ℕ) :
    ∃ a b : ℤ, ∀ φ : Index → MvPolynomial ℕ L →ₐ[L] nonnegative q t,
      (∀ x ∈ xs, IsRayMap c x (φ x)) → ∀ f f', IsWeightedHomogeneous partWeight f' d →
      PolySpecializesTo g f f' → ∃ r : R, SpecializesTo g
        (principalSpecialization t⁻¹ u (xs.foldr (fun x G => ρ (φ x G) 1) f)) r ∧
        ∀ γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ),
          γs.map (fun γ => (γ 0 0, γ 1 0)) = xs.map (fun x : Index => reflect x) →
          ((s ^ a * v ^ b : Rˣ) : R) * r =
            ev (γs.foldr (fun γ F => cableMap v s γ F) (ι f')) := by
  have hs' : ∀ n : ℤ, n ≠ 0 → s⁻¹ ^ n ≠ 1 := fun n hn e => hs n hn (by
    rwa [inv_zpow, inv_eq_one] at e)
  obtain ⟨U', hU', hU'10, hU'0⟩ := exists_specialisedRepresentation hq ht hs' hα hρ
  obtain ⟨ψ, hψ⟩ := exists_specialisedRayMap hq hs' hc hU'
  -- the reflected family
  set U : ℤ × ℤ → Module.End R (MvPolynomial ℕ R) := fun z =>
    (-((s ^ (2 * z.1) : Rˣ) : R)) • U' (reflect z) with hU
  have hU10 : ∀ a, (((s : R) ^ 2)⁻¹ - 1) • U (1, 0) a =
      SymmetricFunction.powerSum R 1 * a := fun a => by
    have h2 : ((s ^ (2 : ℤ) : Rˣ) : R) = (s : R) ^ 2 := by
      rw [zpow_ofNat, Units.val_pow_eq_pow_val]
    simp only [hU, reflect, neg_zero, mul_one, h2, ← hU'10, LinearMap.smul_apply, smul_smul,
      Units.val_inv_eq_inv_val, inv_pow, inv_inv]
    congr 1
    field_simp
    ring
  have hU0 : ∀ k : ℤ, k ≠ 0 → ∀ μ, U (0, k) (schur R μ) =
      verticalEigenvalue ((s : R) ^ 2) ((s : R) ^ 2) μ k • schur R μ := fun k hk μ => by
    have h0 : ((s ^ (2 * (0 : ℤ)) : Rˣ) : R) = 1 := by simp
    have h := hU'0 (-k) (neg_ne_zero.2 hk) μ
    simp only [hU, reflect, LinearMap.smul_apply, h0, h, smul_smul]
    congr 1
    rw [verticalEigenvalue_sq_sq, verticalEigenvalue_sq_sq, Int.sign_neg]
    push_cast
    rw [← mul_assoc, neg_one_mul, neg_neg]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    simp only [← zpow_mul, inv_zpow']
    congr 1
    ring
  obtain ⟨a, b, hab⟩ := exists_monomial_eval_foldr hs
    (fun x y hx he hx0 hy0 => reflected_triangle (U' := U') (fun z => rfl)
      (fun x y hx he hx0 hy0 =>
        specialisedFamily_triangle hq ht hs' (hα 1 one_pos) hU' hx he hx0 hy0) hx he hx0 hy0)
    hU10 hU0 ι hι hschur T hT hbracket hev hpow (ψ := fun x => ψ (reflect x))
    (e := fun x => e - 2 * x.1)
    (fun x hx hx0 k hk => by
      have hr : reflect x ≠ 0 := fun h => hx (by rw [← reflect_reflect x, h]; rfl)
      rw [(hψ ⟨reflect x, hr⟩ hx0).1 k hk]
      have hk' : reflect ((k : ℤ) • x) = (k : ℤ) • reflect x := by simp [reflect]
      have hpow : ((s ^ e : Rˣ) : R) ^ k =
          ((s ^ (e - 2 * x.1) : Rˣ) : R) ^ k * ((s ^ (2 * ((k : ℤ) • x).1) : Rˣ) : R) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
        congr 2
        simp only [Prod.smul_fst, smul_eq_mul]
        ring
      rw [hk', smul_smul, hpow, qDiff_inv]
      congr 1
      ring)
    (xs := xs.map fun x : Index => reflect x)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨(hxs y hy).1, by rw [deg_reflect]; exact (hxs y hy).2⟩) d
  set D : ℕ := ((xs.map fun x : Index => reflect x).map fun x : ℤ × ℤ => x.1.toNat).prod * d
  refine ⟨a + 2 * D, b + 2 * D, fun φ hφ f f' hf' hff' => ?_⟩
  obtain ⟨hhom, hval⟩ := hab f' hf'
  have hfold : (xs.map fun x : Index => reflect x).foldr (fun x p => ψ (reflect x) p 1) f' =
      (xs.map fun x : Index => (x : ℤ × ℤ)).foldr (fun x p => ψ x p 1) f' := by
    simp only [List.foldr_map, reflect_reflect]
  rw [hfold] at hhom hval
  refine ⟨_, (polySpecializesTo_cabling
    (fun x hx => (hψ x (hxs x hx).1.le).2) hφ hff').principalSpecialization
      (ht.inv (pow_ne_zero _ (Units.ne_zero _))) hu fun k hk e => ?_, fun γs hγs => ?_⟩
  · exact hs' ((2 * k : ℕ) : ℤ) (by omega) (Units.ext (by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, pow_mul, Units.val_one, ← inv_eq_one, ← inv_pow]
      exact e))
  · rw [← hval γs hγs, principalSpecialization_inv hs hhom, ← mul_assoc, ← Units.val_mul]
    congr 2
    rw [zpow_add, zpow_add, mul_mul_mul_comm, ← mul_zpow, mul_comm s v, zpow_mul, zpow_natCast,
      mul_assoc, ← mul_pow, zpow_ofNat, ← mul_pow, mul_inv_cancel, one_pow, one_pow, mul_one]

end FurtherTheory.IteratedCable

end
