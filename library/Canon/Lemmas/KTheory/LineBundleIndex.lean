/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.LineBundleIndex
import Canon.Lemmas.KTheory.ConformalBlocks
import Canon.Lemmas.Verlinde.QuasiPolynomial

/-!
# The index of the line bundles on the moduli of flat connections is the Verlinde number

## Main results

* `KTheory.ConjugationTwisting.IsHilbertValue.unique`: the value at zero of a Hilbert polynomial
  does not depend on the ample line bundle.
* `KTheory.ConjugationTwisting.lineBundleIndex_eq_conformalBlockDim`: the index of `O(h)` is the
  dimension of its space of sections.
* `KTheory.ConjugationTwisting.lineBundleIndex_eq_number`: it is the Verlinde number.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands Filter LieAlgebra.IsKilling Module Polynomial
  QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

/-- The value at zero of a Hilbert polynomial does not depend on the steps. -/
theorem IsHilbertValue.unique {f : ℕ → ℕ} {h : ℕ} {i j : ℤ} (hi : IsHilbertValue f h i)
    (hj : IsHilbertValue f h j) : i = j := by
  obtain ⟨d, p, hd, hp, hpi⟩ := hi
  obtain ⟨e, q, he, hq, hqj⟩ := hj
  have h1 : Tendsto (fun n : ℕ => n * e) atTop atTop := tendsto_id.atTop_mul_const' he
  have h2 : Tendsto (fun n : ℕ => n * d) atTop atTop := tendsto_id.atTop_mul_const' hd
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1.eventually hp).and (h2.eventually hq))
  have heq : p.comp (C (e : ℚ) * X) = q.comp (C (d : ℚ) * X) := by
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((N + n : ℕ) : ℚ)) (fun m n hmn => by simpa using hmn) fun n => ?_)
    obtain ⟨ha, hb⟩ := hN (N + n) (Nat.le_add_right _ _)
    have ha' : p.eval (((N + n : ℕ) : ℚ) * e) = f (h + (N + n) * e * d) := by
      exact_mod_cast ha
    have hb' : q.eval (((N + n : ℕ) : ℚ) * d) = f (h + (N + n) * d * e) := by
      exact_mod_cast hb
    simp only [Set.mem_ofPred_eq, eval_comp, eval_mul, eval_C, eval_X]
    rw [mul_comm (e : ℚ), mul_comm (d : ℚ), ha', hb', mul_right_comm]
  have h0 := congrArg (eval 0) heq
  simp only [eval_comp, eval_mul, eval_C, eval_X, mul_zero] at h0
  exact_mod_cast hpi.symm.trans (h0.trans hqj)

variable {n L : Type} [Fintype n] [DecidableEq n] [LieRing L] [LieAlgebra ℂ L]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  [LieAlgebra.IsSimple ℂ L] {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {g : ℕ}
  (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {N : ℕ} {C : CartanDatum (Fin N)}
  {e : (Σ _ : Unit, Fin N) ≃ ↥b.support} (he : IsFactorDecomposition H b (fun _ => C) e)
  (hint : ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
    Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype))
  (hX : Surface.IsOfType (analyticPoints X) g 0 0)

include hG he hint hX

/-- The index of `O(h)` is the value at zero of its Hilbert polynomial, which is the dimension of
the space of its sections. -/
theorem isHilbertValue_conformalBlockDim (h : ℕ) :
    IsHilbertValue (conformalBlockDim hG X) h (conformalBlockDim hG X h) := by
  obtain ⟨C', m, hm, hC⟩ :=
    CartanDatum.exists_isMultiple_isSimple (he.isFiniteType ()) (he.isIndecomposable ())
  have hnum (k : ℕ) : (conformalBlockDim hG X k : ℂ) = Verlinde.number C' k g :=
    (conformalBlockDim_eq_number hG he hint hX k).trans (hm.number_eq k g).symm
  obtain ⟨d, p, hd, hp⟩ := Verlinde.exists_polynomial_number hC g h fun k => ⟨_, hnum k⟩
  have hp' : ∀ n : ℕ, p.eval (n : ℚ) = conformalBlockDim hG X (h + n * d) := fun n => by
    have h' := (hp n).trans (hnum _).symm
    exact_mod_cast h'
  exact ⟨d, p, hd, .of_forall hp', by simpa using hp' 0⟩

/-- **The index of `O(h)` is the dimension of the space of its sections**, as its higher cohomology
vanishes. -/
theorem lineBundleIndex_eq_conformalBlockDim (h : ℕ) :
    lineBundleIndex hG X h = conformalBlockDim hG X h := by
  have hi := isHilbertValue_conformalBlockDim hG he hint hX h
  rw [lineBundleIndex, dif_pos ⟨_, hi⟩]
  exact (Exists.choose_spec (p := IsHilbertValue (conformalBlockDim hG X) h) ⟨_, hi⟩).unique hi

/-- **The index of `O(h)` is the Verlinde number.** -/
theorem lineBundleIndex_eq_number (h : ℕ) :
    (lineBundleIndex hG X h : ℂ) = Verlinde.number C h g := by
  rw [lineBundleIndex_eq_conformalBlockDim hG he hint hX, Int.cast_natCast,
    conformalBlockDim_eq_number hG he hint hX]

end KTheory.ConjugationTwisting
