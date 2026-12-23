/-
The sandwich of correction terms for the minus complex of counts on generators.
-/
import Canon.Lemmas.HeegaardFloer.GradedTower
import Canon.Lemmas.HeegaardFloer.Involutive.Sandwich

/-!
# Involutive correction terms of a minus complex with levels

For counts on finitely many generators the localisation at `U` of `HF⁻` is `HF^∞`, because the
third group of their triangle, `HF⁺`, is torsion for `U`.  So a relative grading and
`HF^∞ = F[U, U⁻¹]` give the sandwich of the correction terms of every homotopy involution.

## Main results

* `HeegaardFloer.InvolutiveCone.localized_minus_equiv`: the localisation of `HF⁻` is `HF^∞`.
* `HeegaardFloer.InvolutiveCone.sandwich_levels`: the sandwich for such a complex.
-/

open scoped Polynomial
open Polynomial

namespace HeegaardFloer.InvolutiveCone

open Involutive PolynomialHomology FloerAnalysis.FlavourLevels
open KnotFloer (IsHomogeneous)

variable {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2}

/-- **The localisation of `HF⁻` at `U` is `HF^∞`.** -/
theorem localized_minus_equiv (hf : ∀ x y, {n | c x y n ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.infinity.levels ∘ₗ
      levelDifferential c Flavour.infinity.levels = 0) :
    Nonempty (LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) (levelHomology c
        Flavour.minus.levels) ≃ₗ[(ZMod 2)[X]]
      levelHomology c Flavour.infinity.levels) := by
  obtain ⟨i, p, k, N, h₁, h₂, h₃, hN⟩ := exists_reduced hf hneg hsq
  have hbij : ∀ n : ℕ, Function.Bijective fun v : levelHomology c Flavour.infinity.levels =>
      (X : (ZMod 2)[X]) ^ n • v := by
    intro n
    induction n with
    | zero => simp only [pow_zero, one_smul]; exact Function.bijective_id
    | succ n ih =>
      simp only [pow_succ, mul_smul]
      exact ih.comp (X_smul_bijective_infinity hf hneg)
  have hplus : BddBelow Flavour.plus.levels := bddBelow_Ici
  have : IsLocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) i := by
    refine ⟨fun ⟨_, n, hn⟩ => ?_, fun u => ?_, fun {a b} h => ?_⟩
    · subst hn
      exact (Module.End.isUnit_iff _).2 (hbij n)
    · obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero (c := c) hplus (p u)
      obtain ⟨v, hv⟩ := (h₁ ((X : (ZMod 2)[X]) ^ n • u)).1 (by rw [map_smul, hn])
      exact ⟨⟨v, ⟨_, n, rfl⟩⟩, hv.symm⟩
    · refine ⟨⟨_, N, rfl⟩, ?_⟩
      have := (hN N le_rfl).1 (a - b)
      rw [map_sub, sub_eq_zero, smul_sub, sub_eq_zero] at this
      exact this.2 h
  exact ⟨IsLocalizedModule.iso (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) i⟩

omit [Finite G] in
/-- `U` has degree minus two on any levels. -/
theorem isHomogeneous_lowerLevel (L : Set ℤ) (M : G → ℤ) :
    IsHomogeneous (levelDegree (L := L) M) (levelDegree M) (-2) (lowerLevel (ZMod 2) G L) := by
  classical
  rintro ⟨x, i⟩ ⟨y, k⟩ hq
  rw [Finsupp.mem_support_iff] at hq
  simp only [lowerLevel, Finsupp.linearCombination_single, one_smul] at hq
  by_cases h : (i : ℤ) - 1 ∈ L
  · rw [dif_pos h, Finsupp.single_apply, ne_eq, ite_eq_right_iff, not_forall] at hq
    obtain ⟨e, -⟩ := hq
    have e₁ : x = y := congrArg Prod.fst e
    have e₂ : (i : ℤ) - 1 = k := congrArg (fun p : G × L => (p.2 : ℤ)) e
    subst e₁
    simp only [levelDegree]
    omega
  · rw [dif_neg h] at hq
    exact absurd rfl hq

omit [Finite G] in
/-- `U` has degree minus two on the levels. -/
theorem isHomogeneous_U (M : G → ℤ) :
    IsHomogeneous (levelDegree (L := Flavour.minus.levels) M) (levelDegree M) (-2)
      (lowerLevel (ZMod 2) G Flavour.minus.levels) :=
  isHomogeneous_lowerLevel _ M

/-- With no indeterminacy the residue of a degree is the degree. -/
theorem levelResidue_zero {G : Type*} {L : Set ℤ} (M : G → ℤ) :
    levelResidue (L := L) 0 M = levelDegree M := by
  funext p
  simp [levelResidue]

/-- **The sandwich for a minus complex.**  If the counts have a relative grading and `HF^∞` is one
tower, the three correction terms exist for each homotopy involution and `d̲ ≤ d ≤ d̄`. -/
theorem sandwich_levels
    (hsq : levelDifferential c Flavour.infinity.levels ∘ₗ
      levelDifferential c Flavour.infinity.levels = 0)
    {M : G → ℤ} (H : FloerAnalysis.GradedTower.IsGradedBy c M)
    (he : Nonempty (levelHomology c Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (Localization
        (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))))
    {ι : Module.End (ZMod 2) (G × Flavour.minus.levels →₀ ZMod 2)}
    (hι : IsHomotopyInvolution (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (levelResidue 0 M) ι) (a : ℚ) :
    (Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))
        (Localized (lowerLevel (ZMod 2) G Flavour.minus.levels)
          (levelDifferential c Flavour.minus.levels) ι) ∧
      Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) (Localized
          (lowerLevel (ZMod 2) G Flavour.minus.levels)
          (levelDifferential c Flavour.minus.levels) ι) = 2 ∧
      Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) ↥(qLocalized
          (lowerLevel (ZMod 2) G Flavour.minus.levels)
          (levelDifferential c Flavour.minus.levels) ι) ∧
      Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) ↥(qLocalized
          (lowerLevel (ZMod 2) G Flavour.minus.levels)
          (levelDifferential c Flavour.minus.levels) ι) = 1 ∧
      Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) (Localized
          (lowerLevel (ZMod 2) G Flavour.minus.levels)
          (levelDifferential c Flavour.minus.levels) ι ⧸
        qLocalized (lowerLevel (ZMod 2) G Flavour.minus.levels)
          (levelDifferential c Flavour.minus.levels) ι) ∧
      Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) (Localized
          (lowerLevel (ZMod 2) G Flavour.minus.levels)
          (levelDifferential c Flavour.minus.levels) ι ⧸
        qLocalized (lowerLevel (ZMod 2) G Flavour.minus.levels)
          (levelDifferential c Flavour.minus.levels) ι) = 1) ∧
    ∃ dl d du : ℚ,
      IsLowerCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
        (levelDifferential c Flavour.minus.levels) (levelResidue 0 M) ι a dl ∧
      IsCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
        (levelDifferential c Flavour.minus.levels) (levelResidue 0 M) a d ∧
      IsUpperCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
        (levelDifferential c Flavour.minus.levels) (levelResidue 0 M) ι a du ∧
      dl ≤ d ∧ d ≤ du := by
  have hf := H.finite
  have hd : IsHomogeneous (levelDegree (L := Flavour.minus.levels) M) (levelDegree M) (-1)
      (levelDifferential c Flavour.minus.levels) := fun p q hq => by
    have := H.lowersByOne Flavour.minus.levels p q (Finsupp.mem_support_iff.1 hq)
    omega
  obtain ⟨e₁⟩ := localized_minus_equiv hf H.eq_zero_of_neg hsq
  obtain ⟨e₂⟩ := he
  obtain ⟨N, hN⟩ := (Set.finite_range M).bddAbove
  rw [levelResidue_zero] at hι ⊢
  refine sandwich (H.commute Flavour.minus) hd (isHomogeneous_U M) (N := N) ?_
    ⟨(e₁.trans e₂).extendScalarsOfIsLocalization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))
        (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))⟩ hι a
  rintro ⟨x, i⟩
  have hi : (i : ℤ) < 0 := i.2
  have := hN ⟨x, rfl⟩
  simp only [levelDegree]
  omega

end HeegaardFloer.InvolutiveCone
