/-
Integration along the fibre of the projective bundle over BU(2).
-/
import Canon.Lemmas.FurtherTheory.FibreIntegration.LineClass
import Canon.Lemmas.SingularCohomology.GysinPolynomial

/-!
# Combinations of the unit and the class of the quotient bundle

For `U(2)` a class of `H^*_{U(2)}(ℂP^1)` written `π^* a + π^* b ⌣ q`, with `q` the first Chern class
of the quotient bundle, integrates along the fibre to `b`; here are its components, and the
Frobenius pairing when `1` and `q` form a basis.

## Main results

* `FurtherTheory.apply_add`: the value on a combination.
* `FurtherTheory.existsUnique_pairing`: the pairing of a free extension is perfect.
-/

open AlgebraicTopology KhovanovB MulAction Topology DirectSum
open scoped LinearAlgebra.Projectivization

namespace FurtherTheory

/-- If `A` is free over `R` on `1` and `X`, commutative, and `f` is linear over `R` and takes
`π a + π b * X` to `b`, then every `g` linear over `R` is `x ↦ f (a * x)` for exactly one `a`. -/
theorem existsUnique_pairing_of_basis {R A : Type} [Ring R] [Ring A] (π : R →+* A) (X : A)
    (hbasis : Function.Bijective fun p : R × R => π p.1 + π p.2 * X)
    (hcomm : ∀ x y : A, x * y = y * x) {f : A →+ R}
    (hadd : ∀ a b, f (π a + π b * X) = b) (hf : ∀ b x, f (π b * x) = b * f x) (g : A →+ R)
    (hg : ∀ b x, g (π b * x) = b * g x) : ∃! a, ∀ x, f (a * x) = g x := by
  obtain ⟨⟨t, h⟩, hsq⟩ := hbasis.2 (X * X)
  change π t + π h * X = X * X at hsq
  have hone : ∀ a b, f ((π a + π b * X) * 1) = b := fun a b => by rw [mul_one, hadd]
  have hX : ∀ a b, f ((π a + π b * X) * X) = a + b * h := fun a b => by
    rw [add_mul, mul_assoc, ← hsq, mul_add, ← mul_assoc, ← map_mul, ← map_mul, add_left_comm,
      ← add_mul, ← map_add, hadd]
  have hlin : ∀ a b x, f (a * (π b * x)) = b * f (a * x) := fun a b x => by
    rw [← mul_assoc, hcomm a, mul_assoc, hf]
  have key : ∀ a, (∀ x, f (a * x) = g x) ↔ f (a * 1) = g 1 ∧ f (a * X) = g X := fun a => by
    refine ⟨fun H => ⟨H _, H _⟩, fun ⟨H1, H2⟩ x => ?_⟩
    obtain ⟨⟨c, d⟩, rfl⟩ := hbasis.2 x
    change f (a * (π c + π d * X)) = g (π c + π d * X)
    rw [mul_add, map_add, map_add, hlin, hg, H2, ← mul_one (π c), hlin, hg, H1]
  refine ⟨π (g X - g 1 * h) + π (g 1) * X, (key _).2 ⟨hone _ _, by rw [hX, sub_add_cancel]⟩,
    fun a ha => ?_⟩
  obtain ⟨⟨c, d⟩, rfl⟩ := hbasis.2 a
  obtain ⟨H1, H2⟩ := (key _).1 ha
  change π c + π d * X = _
  rw [← (hX c d).symm.trans H2, (hone c d).symm.trans H1, add_sub_cancel_right]

variable {q : singularCohomologyB ℤ
    (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}

/-- The class of the quotient bundle in the cohomology ring. -/
noncomputable abbrev ringClass (q : singularCohomologyB ℤ
    (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2) :
    ⨁ n, singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n :=
  DirectSum.of (fun k => singularCohomologyB ℤ
    (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k) 2 q

/-- The pull-back of the cohomology of `BU(2)`. -/
noncomputable abbrev linePullback :
    (⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) →+*
      ⨁ n, singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n :=
  equivariantPullback (ℙ ℂ (Fin 2 → ℂ))

/-- The component of degree `n + 2` of a combination is the combination of the components of
degrees `n + 2` and `n`. -/
theorem of_apply_pullback_add_mul (a b : ⨁ n, singularCohomologyB ℤ
      (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) (n : ℕ) :
    DirectSum.of (fun k => singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k) (n + 2)
        ((linePullback a + linePullback b * (ringClass q)) (n + 2)) =
      linePullback (DirectSum.of (fun k => singularCohomologyB ℤ
          (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) (n + 2) (a (n + 2))) +
        linePullback (DirectSum.of (fun k => singularCohomologyB ℤ
          (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) n (b n)) * (ringClass q) := by
  have hπ : ∀ m c, linePullback (DirectSum.of (fun k => singularCohomologyB ℤ
      (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) m c) =
      DirectSum.of (fun k => singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k) m
        (singularCohomologyB.map ℤ ℤ m (borelProjection _) c) := fun m c =>
    singularCohomologyRingMap_of ℤ _ m c
  have ha : linePullback a (n + 2) = singularCohomologyB.map ℤ ℤ (n + 2) (borelProjection _)
      (a (n + 2)) := singularCohomologyRingMap_apply _ a (n + 2)
  have hb : linePullback b n = singularCohomologyB.map ℤ ℤ n (borelProjection _) (b n) :=
    singularCohomologyRingMap_apply _ b n
  rw [DirectSum.add_apply, mul_of_apply_add, ha, hb, map_add, hπ, hπ, DirectSum.of_mul_of]
  rfl

variable {f : (⨁ n, singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n}

/-- **An integration along the fibre takes the coefficient of `q`.** -/
theorem apply_add (hf : IsFibreIntegration f) (hq : IsQuotientChernClass q)
    (a b : ⨁ n, singularCohomologyB ℤ
      (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) :
    f (linePullback a + linePullback b * (ringClass q)) = b :=
  apply_pullback_add_mul_class hf (isPointClass_map_fibreInclusion hq) a b

/-- **Integration along the fibre makes a free commutative extension on `1` and `q` a Frobenius
extension**: every map to the base that is linear over the base is `x ↦ ε (a x)` for exactly one
`a`. -/
theorem existsUnique_pairing (hf : IsFibreIntegration f) (hq : IsQuotientChernClass q)
    (hbasis : Function.Bijective fun p : (⨁ n, singularCohomologyB ℤ
        (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) × (⨁ n, singularCohomologyB ℤ
        (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) =>
      linePullback p.1 + linePullback p.2 * (ringClass q))
    (hcomm : ∀ x y : ⨁ n, singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n, x * y = y * x)
    (g : (⨁ n, singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n)
    (hg : ∀ b x, g (linePullback b * x) = b * g x) :
    ∃! a, ∀ x, f (a * x) = g x :=
  existsUnique_pairing_of_basis linePullback (ringClass q) hbasis hcomm (apply_add hf hq)
    (apply_equivariantPullback_mul hf) g hg

end FurtherTheory
