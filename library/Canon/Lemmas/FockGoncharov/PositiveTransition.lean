/-
Positive changes of coordinates and positive rational maps of tori.
-/
import Canon.AlgebraicGeometry.Group.PositiveRationalMap
import Canon.FockGoncharov.HigherTeichmuller.PositiveTransition
import Canon.Lemmas.AlgebraicGeometry.PositiveQuotient
import Canon.Lemmas.AlgebraicGeometry.TorusRationalMap

/-!
# Positive changes of coordinates are positive rational maps

The pairs of coordinates of the points of a space are related by a positive change of coordinates
when a positive rational map of tori carries the first to the second.

## Main results

* `FockGoncharov.isPositiveTransition_iff`: the comparison.
-/

open AlgebraicGeometry MvPolynomial torusOfLattice

namespace FockGoncharov

variable {I J : Type}

/-- **Positive changes of coordinates are positive rational maps.**  The pairs in `R` are related
by a positive change of coordinates if and only if there is a positive rational map `f` of tori
with `y = f(x)` for all of them, and the general point `x` occurs in exactly one pair.  That
`y = f(x)` says that `y j * b(x) = a(x)` whenever the coordinate `j` of `f` is the ratio `a / b` of
two polynomials. -/
theorem isPositiveTransition_iff [Finite J]
    {R : ∀ (K : Type) [Field K], (I → K) → (J → K) → Prop} :
    IsPositiveTransition R ↔
      ∃ f : (torusOfLattice (I →₀ ℤ)).X.left ⤏ (torusOfLattice (J →₀ ℤ)).X.left,
        IsPositiveRationalMap f ∧
        (∀ (K : Type) [Field K] [CharZero K] (x : I → K) (y : J → K), R K x y →
          ∀ j (a b : MvPolynomial I ℤ),
            pullbackHom f (AddMonoidAlgebra.single (Finsupp.single j 1) 1) * torusPolynomial I b =
              torusPolynomial I a → y j * aeval x b = aeval x a) ∧
        ∃ Δ : MvPolynomial I ℤ, Δ ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
          (∀ i, x i ≠ 0) → aeval x Δ ≠ 0 → ∃! y, R K x y := by
  constructor
  · rintro ⟨h, hΔ⟩
    choose g hg hgR using h
    let φ : (J →₀ ℤ) →+ Additive (torusOfLattice (I →₀ ℤ)).X.left.functionFieldˣ :=
      Finsupp.liftAddHom fun j =>
        zmultiplesHom _ (Additive.ofMul (Units.mk0 (g j) (hg j).ne_zero))
    let ψ : AddMonoidAlgebra ℤ (J →₀ ℤ) →+* (torusOfLattice (I →₀ ℤ)).X.left.functionField :=
      (AddMonoidAlgebra.lift ℤ _ _ ((Units.coeHom _).comp (AddMonoidHom.toMultiplicativeLeft φ)) :
        AddMonoidAlgebra ℤ (J →₀ ℤ) →ₐ[ℤ] _)
    have hψ (v : J →₀ ℤ) : ψ (AddMonoidAlgebra.single v 1) = (φ v).toMul := by
      refine (AddMonoidAlgebra.lift_single _ _ _).trans ?_
      rw [one_smul]
      rfl
    have hψ' (j : J) : ψ (AddMonoidAlgebra.single (Finsupp.single j 1) 1) = g j := by
      rw [hψ]
      simp [φ]
    have : AddMonoid.FG (J →₀ ℤ) :=
      AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
    refine ⟨rationalMapOfPoint ψ, fun v => ?_, fun K _ _ x y h j a b hab => ?_, hΔ⟩
    · rw [coordinateAlong_compHom_character_eq, pullbackHom_rationalMapOfPoint, hψ]
      induction v using Finsupp.induction_linear with
      | zero =>
        rw [map_zero, toMul_zero, Units.val_one, ← map_one (toFunctionField (I →₀ ℤ))]
        exact .character 0
      | add v w hv hw =>
        rw [map_add, toMul_add, Units.val_mul]
        exact hv.mul hw
      | single j n =>
        have h (m : ℕ) : IsPositive (g j ^ m) := by
          induction m with
          | zero =>
            rw [pow_zero, ← map_one (toFunctionField (I →₀ ℤ))]
            exact .character 0
          | succ m ih =>
            rw [pow_succ]
            exact ih.mul (hg j)
        have e : ((φ (Finsupp.single j n)).toMul : (torusOfLattice (I →₀ ℤ)).X.left.functionField) =
            g j ^ n := by
          simp [φ]
        rw [e]
        obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
        · rw [zpow_natCast]
          exact h m
        · rw [zpow_neg, zpow_natCast]
          exact (h m).inv
    · rw [pullbackHom_rationalMapOfPoint, hψ'] at hab
      exact hgR j a b hab K x y h
  · rintro ⟨f, hf, hR, hΔ⟩
    exact ⟨fun j => ⟨_, hf (Finsupp.single j 1), fun a b hab K _ _ x y h =>
      hR K x y h j a b (by rwa [coordinateAlong_compHom_character_eq] at hab)⟩, hΔ⟩

end FockGoncharov
