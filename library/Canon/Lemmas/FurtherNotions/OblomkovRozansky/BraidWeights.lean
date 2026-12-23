/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.CrossingTwist
import Canon.Lemmas.OblomkovRozansky.ExchangedLetters
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandWord
import Canon.OblomkovRozansky.NormalisedHomology

/-!
# The weights in the homology of a braid

The complex `braidSheafComplex` of a braid is `braidComplex`, with another action of the two
scalings.  So the weights in its homology are the degrees in that of `braidComplex`, moved and
counted downwards.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_braidComplex_equiv`: the two complexes.
* `FurtherNotions.OblomkovRozansky.nonempty_weight_equiv`: a weight as a degree.
* `FurtherNotions.OblomkovRozansky.nonempty_unshiftedHypercohomology`: the same with the letters
  exchanged.
-/

noncomputable section

open Braid CategoryTheory MatrixFactorization EquivariantFactorization
open OblomkovRozansky FurtherTheory FurtherTheory.CrossingTwist

namespace FurtherNotions.OblomkovRozansky

section Closure

variable {n : ℕ} (X : MixedFactorization (configurationSpace n 2) (potential n)) (p r : ℤ)

/-- The action on the closure of a twist. -/
theorem rep_restrict_scaling (h : EquivGroup Unit n 1) (w : X.carrier) :
    (elementPullback (restrictToClosureObj (X.twist (scalingCharacter _ n 2 p r)))).rep h w =
      ((h.2.2.1 ^ p * h.2.2.2 ^ r : ℂˣ) : ℂ) •
        (elementPullback (restrictToClosureObj X)).rep h w := by
  show (closureCharacter n h : ℂ) • ((h.2.2.1 ^ p * h.2.2.2 ^ r : ℂˣ) : ℂ) •
      X.rep (closureHom n h) w =
    ((h.2.2.1 ^ p * h.2.2.2 ^ r : ℂˣ) : ℂ) • (closureCharacter n h : ℂ) • X.rep (closureHom n h) w
  rw [smul_comm]

/-- The identity is equivariant up to the character, from a factorization to its twist. -/
theorem isTwistMap_scaling : IsTwistMap (P := restrictToClosureObj X)
    (Q := restrictToClosureObj (X.twist (scalingCharacter _ n 2 p r))) LinearMap.id
      fun h => ((h.2.2.1 ^ p * h.2.2.2 ^ r : ℂˣ) : ℂ) where
  rep := rep_restrict_scaling X p r
  root _ _ := by
    show (((1 : ℂˣ) ^ p * (1 : ℂˣ) ^ r : ℂˣ) : ℂ) = 1
    simp
  sign _ := rfl
  diff _ _ _ := rfl

/-- And back, up to the inverse of the character. -/
theorem isTwistMap_unscaling :
    IsTwistMap (P := restrictToClosureObj (X.twist (scalingCharacter _ n 2 p r)))
      (Q := restrictToClosureObj X) LinearMap.id
        fun h => ((h.2.2.1 ^ p * h.2.2.2 ^ r : ℂˣ)⁻¹ : ℂˣ) where
  rep h w := by
    refine Eq.trans ?_ (congrArg _ (rep_restrict_scaling X p r h w)).symm
    show _ = (((h.2.2.1 ^ p * h.2.2.2 ^ r : ℂˣ)⁻¹ : ℂˣ) : ℂ) •
      ((h.2.2.1 ^ p * h.2.2.2 ^ r : ℂˣ) : ℂ) • _
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rfl
  root _ _ := by
    show ((((1 : ℂˣ) ^ p * (1 : ℂˣ) ^ r)⁻¹ : ℂˣ) : ℂ) = 1
    simp
  sign _ := rfl
  diff _ _ _ := rfl

/-- The constant function `1` goes with every character of `T_sc`. -/
theorem isTwistFunction_one {ψ : EquivGroup Unit n 1 → ℂ}
    (h : ∀ t, ψ (strongIncl Unit n 1 ((), t, 1)) = 1) :
    IsTwistFunction ψ (fun _ : (closureSpace n).Point => (1 : ℂ)) where
  regular := one_mem _
  root _ _ _ := rfl
  torus t _ := by rw [h, one_mul]

/-- **The closure of a twist.**  If the action of `T_sc` on a factorization is multiplied by the
character `λ^p μ^r`, so is the action on the complex of its closure, and nothing else changes. -/
theorem exists_closure_equiv :
    ∃ f : (closureComplex X).carrier ≃ₗ[FreeTriple.functions n]
        (closureComplex (X.twist (scalingCharacter _ n 2 p r))).carrier,
      (∀ x, f ((closureComplex X).differential x) = (closureComplex _).differential (f x)) ∧
      (∀ x, f ((closureComplex X).sign x) = (closureComplex _).sign (f x)) ∧
      ∀ h x, (closureComplex (X.twist (scalingCharacter _ n 2 p r))).rep h (f x) =
        ((h.2.2.1 ^ p * h.2.2.2 ^ r : ℂˣ) : ℂ) • f ((closureComplex X).rep h x) := by
  have h1 : IsTwistFunction (n := n) (fun h => ((h.2.2.1 ^ p * h.2.2.2 ^ r : ℂˣ) : ℂ)) fun _ => 1 :=
    isTwistFunction_one fun t => by simp [strongIncl]
  have h2 : IsTwistFunction (n := n) (fun h => (((h.2.2.1 ^ p * h.2.2.2 ^ r : ℂˣ)⁻¹ : ℂˣ) : ℂ))
      fun _ => 1 :=
    isTwistFunction_one fun t => by simp [strongIncl]
  refine ⟨LinearEquiv.ofLinearMap (scaleSections (isTwistMap_scaling X p r) h1)
    (scaleSections (isTwistMap_unscaling X p r) h2) ?_ ?_, fun x => ?_, fun x => ?_, fun h x => ?_⟩
  · exact LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z =>
      (one_smul ℂ _).trans (one_smul ℂ _))
  · exact LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z =>
      (one_smul ℂ _).trans (one_smul ℂ _))
  · exact scaleSections_differential _ _ x
  · exact scaleSections_sign _ _ x
  · exact scaleSections_rep (isTwistMap_scaling X p r) h1 h (fun z => rfl) x

end Closure

/-- In the derived category the complex of a braid is that of the factorization of a word, with
another action of the scalings. -/
theorem nonempty_braidSheafComplex_iso {n : ℕ} (β : BraidGroup n) :
    let e := Multiplicative.toAdd (BraidGroup.exponentSum n β)
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex β) ≅
      (stableQuasiIsos n).Q.obj (closureComplex
        ((wordFactorization (exists_braidWord β).choose).twist
          (scalingCharacter _ n 2 (n * (n - 1) + e) e)))) := by
  intro e
  obtain ⟨a⟩ := nonempty_crossingProduct_iso (exists_braidWord β).choose
  exact ⟨(closureFunctor n).mapIso (twistIso _ _ a) ≪≫ (closureFunctor_obj _).some⟩

/-- **The two complexes of a braid.**  In the derived category the complex `braidSheafComplex` of a
braid is `braidComplex`, with the action of `(λ, μ)` multiplied by a character: there are complexes
isomorphic to the two which differ by this character only. -/
theorem exists_braidComplex_equiv {n : ℕ} (β : BraidGroup n) :
    let e := Multiplicative.toAdd (BraidGroup.exponentSum n β)
    ∃ S P : PeriodicComplex n,
      Nonempty ((stableQuasiIsos n).Q.obj S ≅ (stableQuasiIsos n).Q.obj (braidComplex β)) ∧
      Nonempty ((stableQuasiIsos n).Q.obj P ≅ (stableQuasiIsos n).Q.obj (braidSheafComplex β)) ∧
      ∃ f : S.carrier ≃ₗ[FreeTriple.functions n] P.carrier,
        (∀ x, f (S.differential x) = P.differential (f x)) ∧
        (∀ x, f (S.sign x) = P.sign (f x)) ∧
        ∀ h x, P.rep h (f x) =
          ((h.2.2.1 ^ (n * (n - 1) + e) * h.2.2.2 ^ e : ℂˣ) : ℂ) • f (S.rep h x) := by
  obtain ⟨i⟩ := nonempty_braidComplex_iso β
  obtain ⟨j⟩ := nonempty_braidSheafComplex_iso β
  exact ⟨_, _, ⟨i.symm⟩, ⟨j.symm⟩, exists_closure_equiv _ _ _⟩

/-- The vectors of weight `q^i t^j` in `ℍ^m(β)` form the piece of `braidHypercohomology` of degree
`q^(n (n - 1) + e - i) t^(m + e - j)`, for exponent sum `e` of `β`. -/
theorem nonempty_weight_equiv {n : ℕ} (β : BraidGroup n) (m : ℕ) (ε : ZMod 2) (i j : ℤ) :
    let e := Multiplicative.toAdd (BraidGroup.exponentSum n β)
    Nonempty (unshiftedHypercohomology β m ε (i, j) ≃ₗ[ℂ]
      braidHypercohomology β m (n * (n - 1) + e - i) (m + e - j) ε) := by
  intro e
  obtain ⟨a⟩ := nonempty_closureHomology_twist
    (wordFactorization (exists_braidWord β).choose)
    (n * (n - 1) + e) e m (n * (n - 1) + e - i) (m + e - j) ε
  rw [show (n : ℤ) * (n - 1) + e - i - (n * (n - 1) + e) = -i by ring,
    show (m : ℤ) + e - j - e = m - j by ring] at a
  obtain ⟨s⟩ := nonempty_braidSheafComplex_iso β
  obtain ⟨c⟩ := nonempty_hypercohomology_of_iso s m (-i) (m - j) ε
  obtain ⟨u⟩ := nonempty_braidComplex_iso β
  obtain ⟨d⟩ := nonempty_hypercohomology_of_iso u m (n * (n - 1) + e - i) (m + e - j) ε
  exact ⟨(c.trans a.symm).trans d.symm⟩

/-- The vectors of weight `q^i t^j` in `ℍ^m(β)` as a piece of the homology of the mirrored braid for
the exchanged letters. -/
theorem nonempty_unshiftedHypercohomology {n : ℕ} (β : BraidGroup n) (m : ℕ) (ε : ZMod 2)
    (i j : ℤ) :
    let e := Multiplicative.toAdd (BraidGroup.exponentSum n β)
    Nonempty (unshiftedHypercohomology β m ε (i, j) ≃ₗ[ℂ]
      exchangedHypercohomology (BraidGroup.mirror n β) m (n * (n - 1) + e - i) (m + e - j) ε) := by
  intro e
  show Nonempty (unshiftedHypercohomology β m ε (i, j) ≃ₗ[ℂ] braidHypercohomology
    (BraidGroup.mirror n (BraidGroup.mirror n β)) m (n * (n - 1) + e - i) (m + e - j) ε)
  rw [BraidGroup.mirror_mirror]
  exact nonempty_weight_equiv β m ε i j

end FurtherNotions.OblomkovRozansky

end
