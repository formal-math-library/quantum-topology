/-
The deformation of the invariants of cables along reflected slopes.
-/
import Canon.Lemmas.FurtherTheory.IteratedCable.InverseVariables
import Canon.Lemmas.FurtherTheory.IteratedCable.InvertedCable
import Canon.Lemmas.SkeinStructure.Deformation.DiagonalSpecialisation
import Canon.Lemmas.SkeinStructure.Deformation.MacdonaldExists
import Canon.Lemmas.SkeinStructure.SolidTorus.IdempotentUnique

/-!
# The deformation in the parameters inverse to `σ`, `σ̄`, `v`

With `ρ` at `q = σ²`, `t = σ̄²`, the normalisation `σ^k - σ^(-k)` and the evaluation at `u = w^(-2)`
the cabling along slopes `(m, n)` specialises at `σ = σ̄ = s` to the invariants of the cables of
slopes `(m, -n)` in the parametrisation of `Homfly.FramedAnnulus.boundaryAction`, which are the
cables of slopes `(m, n)` for the meridian of linking number `+1`.

## Main results

* `FurtherTheory.IteratedCable.exists_monomial_eval_standard`: the comparison at `σ = σ̄ = s`.
* `FurtherTheory.IteratedCable.exists_isMacdonaldRepresentation_inv`: `ρ` exists at the inverse
  parameters and is unique.
-/

noncomputable section

namespace FurtherTheory.IteratedCable

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra Homfly
  Homfly.FramedAnnulus SkeinStructure SkeinStructure.Deformation

variable {R L : Type*} [Field R] [Field L]
  [Algebra (MvPolynomial (Fin 2) ℚ) R] [IsFractionRing (MvPolynomial (Fin 2) ℚ) R]
  [Algebra (MvPolynomial (Fin 3) ℚ) L] [IsFractionRing (MvPolynomial (Fin 3) ℚ) L]

variable (σ σ' : Lˣ) (hσ : (σ : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 0))
  (hσ' : (σ' : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 1))

include hσ hσ' in
/-- At the inverse parameters no `α_i` vanishes, the Macdonald functions span and `ρ` exists
uniquely. -/
theorem exists_isMacdonaldRepresentation_inv :
    (∀ i, 0 < i → alpha (((σ⁻¹ : Lˣ) : L) ^ 2) (((σ'⁻¹ : Lˣ) : L) ^ 2) i ≠ 0) ∧
    Submodule.span L {P | ∃ μ, IsMacdonaldFunction (((σ⁻¹ : Lˣ) : L) ^ 2)
      (((σ'⁻¹ : Lˣ) : L) ^ 2) μ P} = ⊤ ∧
    ∃! ρ, IsMacdonaldRepresentation (((σ⁻¹ : Lˣ) : L) ^ 2) (((σ'⁻¹ : Lˣ) : L) ^ 2) ρ := by
  have : CharZero L := charZero_of_injective_ringHom
    (f := (algebraMap (MvPolynomial (Fin 3) ℚ) L).comp (algebraMap ℚ (MvPolynomial (Fin 3) ℚ)))
    (RingHom.injective _)
  obtain ⟨f₀, hf₀, hf₀'⟩ := Macdonald.exists_ringHom_of_three (L := L)
  obtain ⟨f, hf⟩ := exists_ringHom_inv f₀
  have h0 : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0)) = ((σ⁻¹ : Lˣ) : L) := by
    rw [hf 0, hf₀, ← hσ, Units.val_inv_eq_inv_val]
  have h1 : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) = ((σ'⁻¹ : Lˣ) : L) := by
    rw [hf 1, hf₀', ← hσ', Units.val_inv_eq_inv_val]
  have hα : ∀ i, 0 < i → alpha (((σ⁻¹ : Lˣ) : L) ^ 2) (((σ'⁻¹ : Lˣ) : L) ^ 2) i ≠ 0 :=
    fun i hi => alpha_ne_zero f h0 h1 hi
  have hq : (((σ⁻¹ : Lˣ) : L) ^ 2)⁻¹ - 1 ≠ 0 := sub_ne_zero.2 fun e =>
    (zpow_sq_ne_one f h0 h1 one_ne_zero).1 (Units.ext (by
      rw [zpow_one, Units.val_pow_eq_pow_val, Units.val_one]
      exact inv_eq_one.1 e))
  have hspan := Macdonald.span_isMacdonaldFunction
    (Macdonald.independentParameters_of_ringHom f h0 h1)
  refine ⟨hα, hspan, ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_isMacdonaldRepresentation f h0 h1
  exact ⟨ρ, hρ, fun ρ' hρ' => isMacdonaldRepresentation_unique hα hq hspan hρ' hρ⟩

variable [CharZero R] [CharZero L] (s v : Rˣ) (w : Lˣ)
  (hs : (s : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 0))
  (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 1))
  (hw : (w : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 2))

include hσ hσ' hs hv hw in
/-- **The deformation of the cables of the slopes `(m, -n)`**: the value at `σ = σ̄ = s` of the
cabling by `ρ` at the inverse parameters is, up to a monomial, the evaluation of the iterated
cable. -/
theorem exists_monomial_eval_standard
    (ι : MvPolynomial ℕ R →ₐ[R] AnnulusAlgebra v s)
    (hι : ∀ k, 0 < k → ι (SymmetricFunction.powerSum R k) = FramedAnnulus.powerSum v s k)
    (hschur : ∀ μ : YoungDiagram, IsIdempotentClosure v s μ (ι (schur R μ)))
    (T : ℤ × ℤ → TorusAlgebra v s)
    (hT : ∀ x Q, TorusAlgebra.IsSlopePowerSum v s x Q → Q = T x)
    (hbracket : ∀ x y, SkeinStructure.SatisfiesBracket s T x y)
    {ρ : nonnegative (((σ⁻¹ : Lˣ) : L) ^ 2) (((σ'⁻¹ : Lˣ) : L) ^ 2) →ₐ[L]
      Module.End L (MvPolynomial ℕ L)}
    (hρ : IsMacdonaldRepresentation (((σ⁻¹ : Lˣ) : L) ^ 2) (((σ'⁻¹ : Lˣ) : L) ^ 2) ρ)
    {ev : AnnulusAlgebra v s →ₗ[R] R} (hev : IsUnknotEvaluation v s ev)
    (hpow : ∀ k, 0 < k → ev (FramedAnnulus.powerSum v s k) =
      ((v : R)⁻¹ ^ k - (v : R) ^ k) / ((s : R) ^ k - (s : R)⁻¹ ^ k))
    (xs : List Index) (hxs : ∀ x ∈ xs, 0 < (x : ℤ × ℤ).1 ∧ deg (x : ℤ × ℤ) = 1) (d : ℕ) :
    ∃ a b : ℤ, ∀ μ : YoungDiagram, μ.cells.card = d →
      ∀ φ : Index → MvPolynomial ℕ L →ₐ[L]
        nonnegative (((σ⁻¹ : Lˣ) : L) ^ 2) (((σ'⁻¹ : Lˣ) : L) ^ 2),
      (∀ x ∈ xs, IsRayMap (fun k => (((σ⁻¹ : Lˣ) : L))⁻¹ ^ k - ((σ⁻¹ : Lˣ) : L) ^ k) x (φ x)) →
      ∃ P D : MvPolynomial (Fin 3) ℚ,
        aeval (![X 0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℚ) D ≠ 0 ∧
        principalSpecialization ((((σ'⁻¹ : Lˣ) : L)) ^ 2)⁻¹ (((w⁻¹ : Lˣ) : L) ^ 2)
            (xs.foldr (fun x G => ρ (φ x G) 1) (schur L μ)) *
            algebraMap _ L D = algebraMap _ L P ∧
        ∀ Q, IsIdempotentClosure v s μ Q →
        ∀ γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ),
          γs.map (fun γ => (γ 0 0, γ 1 0)) = xs.map (fun x : Index => reflect x) →
          ((s ^ a * v ^ b : Rˣ) : R) *
              (algebraMap _ R (aeval (![X 0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℚ) P) /
                algebraMap _ R (aeval (![X 0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℚ) D)) =
            ev (γs.foldr (fun γ F => cableMap v s γ F) Q) := by
  obtain ⟨hα, -, -⟩ := exists_isMacdonaldRepresentation_inv σ σ' hσ hσ'
  obtain ⟨h0, h1, h2⟩ := specializesTo_diagonalEval s v σ σ' w hs hv hσ hσ' hw
  have hinv : ∀ {x : Lˣ} {c : Rˣ}, SpecializesTo (diagonalEval R) (x : L) (c : R) →
      SpecializesTo (diagonalEval R) ((x⁻¹ : Lˣ) : L) ((c⁻¹ : Rˣ) : R) := fun h => by
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    exact h.inv (Units.ne_zero _)
  obtain ⟨a, b, hab⟩ := exists_monomial_eval_reflected ((hinv h0).pow 2) ((hinv h1).pow 2)
    ((hinv h2).pow 2) (fun n hn => zpow_parameter_ne_one hs hn) hα hρ
    (c := fun k => (((σ⁻¹ : Lˣ) : L))⁻¹ ^ k - ((σ⁻¹ : Lˣ) : L) ^ k) (e := 0)
    (fun k _ => by
      simpa [qDiff, inv_zpow'] using (h0.pow k).sub ((h0.inv s.ne_zero).pow k))
    ι hι hschur T hT hbracket hev hpow xs hxs d
  refine ⟨a, b, fun μ hμ φ hφ => ?_⟩
  obtain ⟨r, hr, hval⟩ := hab φ hφ _ _ (hμ ▸ isWeightedHomogeneous_schur R μ)
    (polySpecializesTo_schur μ)
  obtain ⟨P, D, hD, hPD, rfl⟩ := exists_fraction_of_specializesTo hr
  obtain ⟨clo, hclo, -, -⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  refine ⟨P, D, hD, hPD, fun Q hQ γs hγs => ?_⟩
  rw [isIdempotentClosure_unique (clo _) (hclo _) hQ (hschur μ)]
  exact hval γs hγs

end FurtherTheory.IteratedCable

end
