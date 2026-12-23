/-
The longitude of a knot on the empty skein, and the coloured Jones function.
-/
import Canon.ColoredJones.KnotFunction
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.FurtherNotions.ColouredJones.ClosureBracket
import Canon.Lemmas.Skein.PeripheralAction.EmptyValue

/-!
# The longitude of a knot on the empty skein

The skein algebra of the boundary torus acts on the skein module of the complement of a knot.  This
file computes what the longitude with the Chebyshev polynomial `S_n` does to the empty link, read in
the 3-sphere: up to the sign `(-1) ^ n` it is a multiple by the value at `T = A` of the coloured
Jones function of the knot, the quantum trace of a braid with this closure.

## Main results

* `FurtherNotions.ColouredJones.inclusion_collarAction_chebyshevS`: the value for a collar of the knot.
* `FurtherNotions.ColouredJones.inclusion_peripheralAction_eq_smul_iff`: the value for the action of the
  symmetric part of the quantum torus.
-/

open Polynomial Metric ColoredJones Skein Braid
open scoped Manifold LaurentPolynomial

noncomputable section

namespace FurtherNotions.ColouredJones

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {J : ℤ → ℤ[T;T⁻¹]}

/-- **The longitude on the empty skein**: `S_n` of the longitude of a knot, applied to the empty
link of the complement and read in the 3-sphere, is `(-1) ^ n` times the value at `T = A` of the
coloured Jones function of the knot at `n + 1`. -/
theorem inclusion_collarAction_chebyshevS (hJ : IsJonesFunction K J) {T : Knot.Tube K}
    (h : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T))
    (hz : T.IsZeroFramed) {R : Type*} [CommRing R] (A : Rˣ) (φ : SphereSkeinModule R A →ₗ[R] R)
    (hφ : φ (SphereSkeinModule.empty R A) = 1) (n : ℕ) :
    φ (inclusionToSphere K R A (collarAction h R A
        (aeval (torusThreaded R A (0, 1)) (Chebyshev.S R (n : ℤ)))
        (KnotSkeinModule.empty K R A))) =
      (-1) ^ n * LaurentPolynomial.eval₂ (Int.castRingHom R) A (J (n + 1)) := by
  obtain ⟨K₀, m, w, hK, hw, rfl⟩ := hJ
  obtain ⟨hm, hcyc⟩ := isCycleOn_of_isClosure w K₀ ⟨w, K₀, rfl, hw, Knot.Link.IsotopicB.refl _⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨D, ⟨comp, par, hP⟩, L', hL', hD⟩ := hw.isDiagramOf
  obtain ⟨e₀, -⟩ := hP.exists_componentEquiv
  have hiso : K.IsotopicB L'.toSphere := hK.trans hL'.toSphere
  have hwr : LinkPoly.KauffmanDescent.selfWrithe (closureDiagram w) = wordExponent w := by
    have : Subsingleton (closureDiagram w).Component := e₀.subsingleton
    rw [LinkPoly.KauffmanDescent.selfWrithe_eq _ (closureOrientation w), wordExponent,
      ← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl fun j _ => (if_pos (Subsingleton.elim _ _)).trans
      ((sign_closureOrientation w j).trans ?_)
    rw [← Bool.cond_eq_ite]
    rfl
  set t₀ : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit with ht₀
  have ht : (t₀ : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 := IsUnit.unit_spec _
  let f : ℤ[T;T⁻¹] →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) A
  have hf : f (t₀ : ℤ[T;T⁻¹]) = (A : R) := by
    rw [ht]
    change LaurentPolynomial.eval₂ (Int.castRingHom R) A (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  rw [inclusion_collarAction_chebyshevS_empty h hz hiso hP e₀ hD ht₀ f hf φ hφ n, hwr,
    multiBracketAt_closure ht fun g => midCount_ne_zero hcyc]
  have hval : ((((-1) ^ n * t₀ ^ (n * (n + 2))) ^ (-wordExponent w) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
      ((-1) ^ (n * (m + 1)) * LaurentPolynomial.invert (framed (n + 1) (m + 1) w)) =
        (-1) ^ n * wordFunction ℤ (m + 1) w (n + 1) := by
    obtain ⟨k, hk⟩ := even_of_isCycleOn m.succ_pos w hcyc
    have hsign : ((-1 : ℤ[T;T⁻¹]ˣ) ^ n) ^ (-wordExponent w) * (-1) ^ (n * (m + 1)) = (-1) ^ n := by
      have hsq : (((-1 : ℤ[T;T⁻¹]ˣ) ^ n) ^ k) * ((-1) ^ n) ^ k = 1 := by
        rw [← mul_zpow, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_zpow]
      rw [pow_mul, ← zpow_natCast _ (m + 1), ← zpow_add,
        show -wordExponent w + ((m + 1 : ℕ) : ℤ) = k + k + 1 by push_cast at hk ⊢; omega,
        zpow_add_one, zpow_add, hsq, one_mul]
    have hpow : ((-1) ^ n * t₀ ^ (n * (n + 2))) ^ (-wordExponent w) =
        ((-1) ^ n) ^ (-wordExponent w) *
          t₀ ^ (-((((n + 1 : ℕ) : ℤ) ^ 2 - 1) * wordExponent w)) := by
      rw [mul_zpow, ← zpow_natCast t₀, ← zpow_mul]
      congr 2
      push_cast
      ring
    have h := congrArg Units.val hsign
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h
    rw [wordFunction_natCast_add_one, unnormalized, map_mul, LaurentPolynomial.invert_T, hpow,
      Units.val_mul, val_zpow_eq_T ht, mul_one]
    linear_combination (LaurentPolynomial.T (-((((n + 1 : ℕ) : ℤ) ^ 2 - 1) * wordExponent w)) *
      LaurentPolynomial.invert (framed (n + 1) (m + 1) w)) * h
  rw [hval, map_mul, map_pow, map_neg, map_one]

/-- The same for the action of the boundary torus, of which there is exactly one: `S_n` of the
longitude carries the empty link to a multiple of the empty link of the 3-sphere. -/
theorem inclusion_peripheralAction_eq_smul_iff (hJ : IsJonesFunction K J) {R : Type*} [CommRing R]
    {A : Rˣ}
    {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[R] Module.End R (KnotSkeinModule K R A)}
    (hρ : IsKnotPeripheralAction K A ρ) (n : ℕ) (x : R) :
    inclusionToSphere K R A (ρ (aeval (QuantumTorus.threaded A detForm (0, 1))
        (Chebyshev.S R (n : ℤ))) (KnotSkeinModule.empty K R A)) = x • SphereSkeinModule.empty R A ↔
      x = (-1) ^ n * LaurentPolynomial.eval₂ (Int.castRingHom R) A (J (n + 1)) := by
  obtain ⟨T, hT, h, rfl⟩ := hρ
  obtain ⟨φ, ε, -, hφ, -⟩ :=
    SkeinModule.exists_linearEquiv_sphere (Manifold.sphereOrientation 3) A
  have hone : φ (SphereSkeinModule.empty R A) = 1 := hφ
  have ht : peripheralAction h R A (QuantumTorus.threaded A detForm (0, 1)) =
      collarAction h R A (torusThreaded R A (0, 1)) := by
    change collarAction h R A ((torusIdentification R A).symm _) = _
    rw [← torusIdentification_torusThreaded, AlgEquiv.symm_apply_apply]
  rw [← aeval_algHom_apply, ht, aeval_algHom_apply, ← φ.injective.eq_iff, map_smul, hone,
    smul_eq_mul, mul_one, eq_comm]
  exact Eq.congr_right (inclusion_collarAction_chebyshevS hJ h hT A φ.toLinearMap hφ n)

end FurtherNotions.ColouredJones
