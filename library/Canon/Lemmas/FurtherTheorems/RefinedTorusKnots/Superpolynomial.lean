/-
The superpolynomials of torus knots as evaluations in the double affine Hecke algebra.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Parameters
import Canon.Lemmas.DAHA.TypeA.Stable.StableValues
import Canon.Lemmas.FurtherTheory.IteratedJones.CableDegree
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.KnotElement

/-!
# Superpolynomials as evaluations

An element of the double affine Hecke algebra that commutes with the finite Hecke algebra takes the
polynomial `1` to a symmetric polynomial.  The value of a symmetric polynomial at `t^ρ` is the one
at `t^(-ρ)`, which has the same coordinates in reverse order, and the other points multiply the
value of a homogeneous polynomial by a power of `t`.  So the superpolynomial of a torus knot is such
a power times the evaluation of the image of the Macdonald polynomial under a word whose matrix has
the right first column.

## Main results

* `FurtherTheorems.RefinedTorusKnots.eval_eq_mul_evalRho`: the values at the two points.
* `FurtherTheorems.RefinedTorusKnots.isDAHASuperpolynomial_iff_evaluation`: the superpolynomial of a
  word.
-/

noncomputable section

open DAHA.TypeA

namespace FurtherTheorems.RefinedTorusKnots

section Values

variable {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}

/-- The coordinates of the point `t^(-ρ)`. -/
theorem evalRho_mon_eps (j : Fin (n + 1)) :
    evalRho v (mon (eps j) : Laurent K n) = (v ^ (2 * (j : ℤ) - n) : Kˣ) := by
  have h : evalRho v (mon (eps j) : Laurent K n) = (rhoScalar v (eps j) : Kˣ) := by
    simp [evalRho, mon]
  have h0 : ∀ i, i ≠ j → (2 * (i : ℤ) - n) * (eps j : Exponent n) i = 0 := fun i hi => by
    rw [eps, Pi.single_eq_of_ne hi, mul_zero]
  rw [h, rhoScalar, Fintype.sum_eq_single j h0, eps, Pi.single_eq_same, mul_one]

/-- **The value at the point** `t^(c/2) t^ρ` of a symmetric polynomial of degree `d` is
`t^(c d / 2)` times that at the centred point. -/
theorem eval_eq_mul_evalRho {c d : ℤ} {ε : Laurent K n →ₐ[K] K}
    (hε : ∀ j : Fin (n + 1), ε (mon (eps j)) = (v ^ (c + n - 2 * (j : ℤ))).val) {f : Laurent K n}
    (hf : f ∈ symmetricLaurent K n) (hd : f ∈ degreePart K n d) :
    ε f = (v ^ (c * d)).val * evalRho v f := by
  have h := algHom_apply_eq_of_symmetric (χ' := ε) (χ := (evalRho v).comp (degreeScaleHom (v ^ c)))
    (mem_symmetricLaurent.1 hf) Fin.revPerm fun j => by
      have hj : ((Fin.revPerm j : ℕ) : ℤ) = n - j := by
        rw [Fin.revPerm_apply, Fin.val_rev]
        omega
      have he : (mon (eps (Fin.revPerm j)) : Laurent K n) ∈ degreePart K n 1 :=
        mon_mem_degreePart (by simp [eps])
      rw [hε, AlgHom.comp_apply, degreeScaleHom_eq_smul he, map_smul, evalRho_mon_eps, hj,
        zpow_one, smul_eq_mul, ← Units.val_mul, ← zpow_add]
      congr 2
      ring
  rw [h, AlgHom.comp_apply, degreeScaleHom_eq_smul hd, map_smul, smul_eq_mul, ← zpow_mul]

/-- The image of a symmetric polynomial under a word takes `1` to a symmetric polynomial. -/
theorem tauWord_apply_one_mem {f : Laurent K n} (hf : f ∈ symmetricLaurent K n)
    (w : FreeGroup (Fin 2)) :
    polynomialRep n (r ^ 2) v (tauWord n r v w (ofLaurent f)) 1 ∈ symmetricLaurent K n :=
  mem_symmetricLaurent.2 <| simpleSwap_polynomialRep
    (mem_finiteHeckeCentralizer.1
      (tauWord_mem_finiteHeckeCentralizer w (ofLaurent_mem_finiteHeckeCentralizer hf)))
    fun _ => map_one _

/-- The unit of the spherical algebra on the right does not change the image of `1`. -/
theorem polynomialRep_mul_unit {e : DAHA.TypeA.Algebra n (r ^ 2) v}
    (he : ∀ f ∈ symmetricLaurent K n, polynomialRep n (r ^ 2) v e f = f)
    (H : DAHA.TypeA.Algebra n (r ^ 2) v) :
    polynomialRep n (r ^ 2) v (H * e) 1 = polynomialRep n (r ^ 2) v H 1 := by
  rw [map_mul, Module.End.mul_apply, he 1 (one_mem _)]

end Values

/-- In the field of rational functions no `1 + t + ⋯ + t^j` is zero: at `t = 1` it is `j + 1`. -/
theorem geom_sum_variable_ne_zero {V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hV : V.val = algebraMap (MvPolynomial (Fin 2) ℚ) _ (.X 1)) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), (V.val ^ 2) ^ i ≠ 0 := by
  have h : ∑ i ∈ Finset.range (j + 1), (V.val ^ 2) ^ i =
      algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
        (∑ i ∈ Finset.range (j + 1), (.X 1 ^ 2) ^ i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_pow, map_pow, hV]
  rw [h, Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  intro h0
  have h1 := congrArg (MvPolynomial.eval 1) h0
  simp only [map_sum, map_pow, MvPolynomial.eval_X, Pi.one_apply, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_one, map_zero] at h1
  exact Nat.cast_ne_zero.2 j.succ_ne_zero h1

/-- **The superpolynomial** is the evaluation of the image of the Macdonald polynomial `G` under any
word `w` whose matrix has the first column `(m, l)`, times a power of `t`, which is `1` for
`c = 0`. -/
theorem isDAHASuperpolynomial_iff_evaluation {n : ℕ} {μ : YoungDiagram}
    {R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    {G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n}
    (hR : R.val = algebraMap (MvPolynomial (Fin 2) ℚ) _ (.X 0))
    (hV : V.val = algebraMap (MvPolynomial (Fin 2) ℚ) _ (.X 1))
    (hG : IsMacdonaldPolynomial (R ^ 2) V μ G) {m l : ℤ} {w : FreeGroup (Fin 2)}
    (hw : (modularImage w).1 0 0 = m ∧ (modularImage w).1 1 0 = l)
    (y : FractionRing (MvPolynomial (Fin 2) ℚ)) (c : ℤ) :
    IsDAHASuperpolynomial n μ m l y c ↔ y = (V ^ (c * (m + l) * μ.card)).val *
      evaluation n (R ^ 2) V (tauWord n R V w (ofLaurent G)) := by
  have hGs := mem_symmetricLaurent.2 hG.symmetric
  have hGd := FurtherTheory.IteratedJones.mem_degreePart_of_isMacdonaldPolynomial hG
  obtain ⟨e, he, h1, -, -, hact⟩ := exists_spherical_unit (n := n) (r := R)
    fun j _ => geom_sum_variable_ne_zero hV j
  have hH := isTorusKnotElement_iff_smul (r := R) (v := V) hGs hGd ⟨he, h1⟩ hw
  have hmem := tauWord_apply_one_mem (r := R) (v := V) hGs w
  have hdeg : polynomialRep n (R ^ 2) V (tauWord n R V w (ofLaurent G)) 1 ∈
      degreePart _ n (m * μ.card) := by
    rw [← hw.1, ← add_zero (_ * _)]
    exact FurtherTheory.IteratedJones.wordAction_mem_degreePart R w hGd
      (mon_zero (K := FractionRing (MvPolynomial (Fin 2) ℚ)) (n := n) ▸
        mon_mem_degreePart (by simp))
  have hval : ∀ δ : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) n →ₐ[_] _,
      (∀ j : Fin (n + 1), δ (mon (eps j)) = (V ^ (c + n - 2 * (j : ℤ))).val) →
      δ (polynomialRep n (R ^ 2) V ((V ^ (c * l * μ.card)).val •
        (tauWord n R V w (ofLaurent G) * e)) 1) = (V ^ (c * (m + l) * μ.card)).val *
          evaluation n (R ^ 2) V (tauWord n R V w (ofLaurent G)) := fun δ hδ => by
    rw [map_smul, LinearMap.smul_apply, polynomialRep_mul_unit hact, map_smul, smul_eq_mul,
      eval_eq_mul_evalRho hδ hmem hdeg, ← mul_assoc, ← Units.val_mul, ← zpow_add,
      show c * l * μ.card + c * (m * μ.card) = c * (m + l) * μ.card by ring]
    rfl
  constructor
  · rintro ⟨R', V', G', H, δ, hR', hV', hG', hH', hδ, rfl⟩
    obtain rfl : R' = R := Units.ext (hR'.trans hR.symm)
    obtain rfl : V' = V := Units.ext (hV'.trans hV.symm)
    obtain rfl := hG'.unique (independentParameters_sq_variables hR hV) hG
    rw [(hH H c).1 hH', hval δ hδ]
  · rintro rfl
    have hδ := evalPoint_mon_eps fun j : Fin (n + 1) => V ^ (c + n - 2 * (j : ℤ))
    exact ⟨R, V, G, _, _, hR, hV, hG, (hH _ c).2 rfl, hδ, (hval _ hδ).symm⟩

end FurtherTheorems.RefinedTorusKnots

end
