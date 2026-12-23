/-
Iterated cables coloured by Macdonald functions at `q = t`.
-/
import Canon.Lemmas.SkeinStructure.Deformation.Assembly
import Canon.Lemmas.SkeinStructure.Independence.EmbeddingParameters
import Canon.Lemmas.SkeinStructure.SolidTorus.IdempotentUnique
import Canon.Lemmas.SkeinStructure.SolidTorus.PowerSumImage
import Canon.Lemmas.SkeinStructure.TorusLoops.Relations
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.Existence
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.PowerSumValue

/-!
# Cablings of Macdonald functions and the HOMFLYPT invariants of iterated cables

The principal specialisation of an iterated cabling of the Macdonald function `P_μ(q, t)` by the
representation of the elliptic Hall algebra is regular where `q` and `t` take the value `s²` and
`u` the value `v²`, and takes there, up to a monomial, the value of the unknot at the iterated
cable coloured by `Q_μ`.

## Main results

* `FurtherTheorems.MortonSamuelson.exists_monomial_eval_macdonald`: the comparison.
-/

noncomputable section

namespace FurtherTheorems.MortonSamuelson

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra Homfly
  Homfly.FramedAnnulus SkeinStructure SkeinStructure.Deformation SkeinStructure.UnknotEvaluation
  SkeinStructure.TorusLoops

variable {A R L : Type} [CommRing A] [Field R] [Field L] [CharZero L] [Algebra A L]
  [IsFractionRing A L] {g : A →+* R}
  [Algebra (MvPolynomial (Fin 2) ℚ) R] [IsFractionRing (MvPolynomial (Fin 2) ℚ) R]

/-- Over `R = ℚ(s, v)`: where `q` and `t` take the value `s²` and `u` the value `v²`, the principal
specialisation of a cabling of `P_μ(q, t)` by `ρ` takes as value, up to a monomial which depends on
the vectors and on `|μ|` alone, the evaluation of the iterated cable coloured by `Q_μ`. -/
theorem exists_monomial_eval_macdonald (s v : Rˣ)
    (hs : (s : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 0))
    (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 1)) {q t u : L}
    (hq : SpecializesTo g q ((s : R) ^ 2)) (ht : SpecializesTo g t ((s : R) ^ 2))
    (hu : SpecializesTo g u ((v : R) ^ 2)) (hα : ∀ i, 0 < i → alpha q t i ≠ 0)
    {ρ : nonnegative q t →ₐ[L] Module.End L (MvPolynomial ℕ L)}
    (hρ : IsMacdonaldRepresentation q t ρ) {c : ℕ → L} {e : ℤ}
    (hc : ∀ k : ℕ, 0 < k → SpecializesTo g (c k) (((s ^ e : Rˣ) : R) ^ k * qDiff s (-(k : ℤ))))
    {ev : AnnulusAlgebra v s →ₗ[R] R} (hev : IsUnknotEvaluation v s ev)
    (xs : List Index) (hxs : ∀ x ∈ xs, 0 < (x : ℤ × ℤ).1 ∧ deg (x : ℤ × ℤ) = 1) (d : ℕ) :
    ∃ a b : ℤ, ∀ φ : Index → MvPolynomial ℕ L →ₐ[L] nonnegative q t,
      (∀ x ∈ xs, IsRayMap c x (φ x)) → ∀ μ : YoungDiagram, μ.cells.card = d →
      ∀ P, IsMacdonaldFunction q t μ P → ∃ r : R, SpecializesTo g
        (principalSpecialization t⁻¹ u (xs.foldr (fun x G => ρ (φ x G) 1) P)) r ∧
        ∀ Q, IsIdempotentClosure v s μ Q → ∀ γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ),
          γs.map (fun γ => (γ 0 0, γ 1 0)) = xs.map Subtype.val →
          ((s ^ a * v ^ b : Rˣ) : R) * r = ev (γs.foldr (fun γ F => cableMap v s γ F) Q) := by
  have hsne : ∀ n : ℤ, n ≠ 0 → (s ^ n : Rˣ) ≠ 1 := fun n hn =>
    zpow_parameter_ne_one hs hn
  have hz : (s : R) - ↑s⁻¹ ≠ 0 := fun h => by
    refine hsne 2 two_ne_zero (Units.ext ?_)
    have h' : (s : R) = (↑s⁻¹ : R) := sub_eq_zero.1 h
    simp only [zpow_two, Units.val_mul, Units.val_one]
    nth_rw 2 [h']
    exact s.mul_inv
  have hv2 : (v : R) ^ 2 ≠ 1 := fun h => by
    have h' : s ^ (0 : ℤ) * v ^ (2 : ℤ) = 1 := Units.ext (by simpa [zpow_two, pow_two] using h)
    exact two_ne_zero ((zpow_mul_zpow_eq_one_iff hs hv).1 h').2
  have := charZero_of_algebra_mvPolynomial R
  have hst := (exists_subfield_transcendental_parameters hs hv).1
  obtain ⟨-, hclos⟩ := existsUnique_isUnknotEvaluation hz hv2
  obtain ⟨τ, hτ, htr, hblock⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨ι, -, -, hschur⟩ := exists_schurEmbedding_parameters s v hs hv
  obtain ⟨T, -, -, hT, hbracket⟩ := exists_bracketFamily_torus hsne
  obtain ⟨a, b, hab⟩ := exists_monomial_eval_cable hq ht hu hsne hα hρ hc ι
    (fun k hk => SkeinStructure.map_powerSum τ hτ htr hblock ι hschur hst k hk) hschur T hT
    hbracket hev (fun k hk => apply_powerSum_of_skeinTrace hsne hv2 (hclos ev hev) hk) xs hxs d
  have hroot : ∀ k : ℕ, 0 < k → ((s : R) ^ 2) ^ k ≠ 1 := fun k hk e =>
    hsne ((2 * k : ℕ) : ℤ) (by omega) (Units.ext (by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, pow_mul, e, Units.val_one]))
  refine ⟨a, b, fun φ hφ μ hμ P hP => ?_⟩
  obtain ⟨r, hr, hval⟩ := hab φ hφ P (schur R μ) (hμ ▸ isWeightedHomogeneous_schur R μ)
    (polySpecializesTo_of_isMacdonaldFunction hq ht hroot hP)
  refine ⟨r, hr, fun Q hQ γs hγs => ?_⟩
  rw [isIdempotentClosure_unique (τ _) (hτ _) hQ (hschur μ)]
  exact hval γs hγs

end FurtherTheorems.MortonSamuelson

end
