/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CharacterTwist

/-!
# Shifts of the degree

The second factor of the torus that scales the space gives the degree in which differentials are
of degree one. Twisting by its character shifts that degree; twisting changes no total operator, so
maps and homotopies stay what they are.
-/

noncomputable section

open MatrixFactorization

namespace FurtherTheory.EquivariantTensor

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- The character of the second factor of the scaling torus. -/
def degreeCharacter (R₀ : Subalgebra ℂ (G → ℂ)) (n ℓ : ℕ) : TwistCharacter R₀ n ℓ where
  char := (MonoidHom.snd ℂˣ ℂˣ).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd G _))
  regular := Algebra.subset_adjoin (Or.inr (by simp))
  rootSubgroup_eq_one _ _ := rfl

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {χ : TwistCharacter R₀ n ℓ} {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}
  {d : S.Field W W} {d' : S.Field W' W'} {m : Finset (Root n ℓ) → S.Point → W}

/-- The total operator does not change when the representation is twisted. -/
theorem totalOp_twistRep : S.totalOp (twistRep χ ρ) σ d = S.totalOp ρ σ d :=
  funext fun m => congrArg (· + S.act σ σ d m) (ce_twistRep S m)

/-- A field that commutes with total operators does so for the twisted representations. -/
theorem comm_twistRep {f : S.Field W W'}
    (h : S.act σ σ' f (S.totalOp ρ σ d m) = S.totalOp ρ' σ' d' (S.act σ σ' f m)) :
    S.act σ σ' f (S.totalOp (twistRep χ ρ) σ d m) =
      S.totalOp (twistRep χ ρ') σ' d' (S.act σ σ' f m) := by
  rwa [totalOp_twistRep, totalOp_twistRep]

/-- A homotopy is one for the twisted representations. -/
theorem homotopy_twistRep {f k : S.Field W W'} (h : S.act σ σ' f m =
      S.totalOp ρ' σ' d' (S.act σ σ' k m) + S.act σ σ' k (S.totalOp ρ σ d m)) :
    S.act σ σ' f m = S.totalOp (twistRep χ ρ') σ' d' (S.act σ σ' k m) +
      S.act σ σ' k (S.totalOp (twistRep χ ρ) σ d m) := by
  rwa [totalOp_twistRep, totalOp_twistRep]

end FurtherTheory.EquivariantTensor
