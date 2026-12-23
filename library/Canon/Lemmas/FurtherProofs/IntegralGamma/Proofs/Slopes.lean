/-
Walker's `Γ` of a knot from one of its surgeries with a rational coefficient.
-/
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Inertia.DetSign
import Canon.Lemmas.LinkPoly.SymmetrizedAlexanderKnot
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.FurtherProofs.IntegralGamma.GammaAssociated
import Canon.Lemmas.FurtherProofs.IntegralGamma.Proofs.Chains
import Canon.Lemmas.FurtherProofs.IntegralGamma.Proofs.Knots

/-!
# `Γ` of a knot from one surgery with a rational coefficient

The surgery with coefficient `p / q` on a knot is the surgery on the knot with a chain of meridians
whose framings are the terms of a continued fraction.  Lescop's formula there, times `(-1)^(b₋)`, is
`Γ q / 2 - p s(q, p) / 2` with the Dedekind sum `s`.  So this number belongs to the oriented
manifold.

## Main results

* `FurtherProofs.IntegralGamma.exists_isSurgery_surgeryValue`
* `FurtherProofs.IntegralGamma.gamma_sub_dedekindSum_eq`
-/

noncomputable section

open Casson.IsWalkerInvariant Lescop Matrix
open scoped Manifold ContDiff LaurentPolynomial
open Metric (sphere)

namespace FurtherProofs.IntegralGamma

/-- The value of a chain whose continued fraction has a Dedekind sum. -/
theorem surgeryValue_chain {l : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1)}
    (hL : ∀ a, L.linkingMatrix a = chain a) {a : Fin (l + 1) → ℤ} (ha : chainState a 0 0 ≠ 0)
    {z : ℚ} (hsum : linkSum L (chain a) = z * chainState a 1 0 -
      (chainState a 0 0 * (∑ i, (a i : ℚ)) + chainState a 0 1) / 24)
    (hded : (∑ i, (a i : ℚ)) + ((chainState a 1 0 : ℚ) + chainState a 0 1) / chainState a 0 0
        - 3 * (((chain a).map (Int.cast : ℤ → ℝ)).signature : ℚ) =
      12 * dedekindSum (Int.sign (chainState a 0 0) * chainState a 1 0) (chainState a 0 0).natAbs) :
    surgeryValue ⟨L, a⟩ = (z + 1 / 24) * (Int.sign (chainState a 0 0) * chainState a 1 0 : ℤ) -
      (chainState a 0 0).natAbs / 2 *
        dedekindSum (Int.sign (chainState a 0 0) * chainState a 1 0) (chainState a 0 0).natAbs := by
  have hdet := det_eq_neg_one_pow_negInertia_mul_natAbs (chain_isSymm a)
  rw [det_chain_eq_chainState] at hdet
  have hsgn : (-1 : ℤ) ^ ((chain a).map (Int.cast : ℤ → ℝ)).negInertia =
      Int.sign (chainState a 0 0) := by
    refine mul_right_cancel₀ (Int.natCast_ne_zero.2 (Int.natAbs_ne_zero.2 ha)) ?_
    rw [← hdet, Int.sign_mul_natAbs]
  have hsgnq : (-1 : ℚ) ^ ((chain a).map (Int.cast : ℤ → ℝ)).negInertia =
      Int.sign (chainState a 0 0) := by exact_mod_cast hsgn
  rw [surgeryValue, IsLescopInvariant.ofFormulaValue, hL, hsgnq]
  change _ * (linkSum L (chain a) + _) = _
  have hP : (chainState a 0 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have habs : ((chainState a 0 0).natAbs : ℚ) = Int.sign (chainState a 0 0) * chainState a 0 0 := by
    have h : ((chainState a 0 0).natAbs : ℤ) = Int.sign (chainState a 0 0) * chainState a 0 0 := by
      rw [Int.sign_mul_self_eq_abs, Int.natCast_natAbs]
    exact (Int.cast_natCast _).symm.trans ((congrArg Int.cast h).trans (Int.cast_mul _ _))
  rw [hsum, det_chain_eq_chainState, habs]
  generalize dedekindSum _ _ = s at hded ⊢
  have key : (chainState a 0 0 : ℚ) * ∑ i, (a i : ℚ) = 12 * (chainState a 0 0 * s) +
      3 * (chainState a 0 0 * (((chain a).map (Int.cast : ℤ → ℝ)).signature : ℚ)) -
        (chainState a 1 0 + chainState a 0 1) := by
    field_simp at hded
    linear_combination hded
  rw [key]
  push_cast
  ring

/-- **The value of a surgery with a rational coefficient.** -/
theorem exists_isSurgery_surgeryValue
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) {p : ℕ} (hp : 0 < p) {q : ℤ} {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
      (fun _ => q) M.orientation) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L M.carrier M.orientation ∧
      surgeryValue L = (sphereZeta K + 1 / 24) * q - p / 2 * dedekindSum q p := by
  have hcop : IsCoprime (p : ℤ) q := by
    obtain ⟨-, -, -, -, r, s, -, -, -, -, -, -, hdet, -⟩ := hM
    exact ⟨s 0, -r 0, by linear_combination hdet 0⟩
  -- a chain for the coefficient, with its Dedekind sum
  obtain ⟨l, b, g, hb, hs, hded⟩ : ∃ (l : ℕ) (b : Fin l → ℤ) (g : ℤ), IsHeadRegular b ∧
      (chainState (Fin.snoc b g : Fin (l + 1) → ℤ) 0 0 = p ∧
          chainState (Fin.snoc b g : Fin (l + 1) → ℤ) 1 0 = q ∨
        chainState (Fin.snoc b g : Fin (l + 1) → ℤ) 0 0 = -p ∧
          chainState (Fin.snoc b g : Fin (l + 1) → ℤ) 1 0 = -q) ∧
      (∑ i, ((Fin.snoc b g : Fin (l + 1) → ℤ) i : ℚ)) +
          ((chainState (Fin.snoc b g : Fin (l + 1) → ℤ) 1 0 : ℚ) +
            chainState (Fin.snoc b g : Fin (l + 1) → ℤ) 0 1) /
              chainState (Fin.snoc b g : Fin (l + 1) → ℤ) 0 0 -
        3 * (((chain (Fin.snoc b g : Fin (l + 1) → ℤ)).map (Int.cast : ℤ → ℝ)).signature : ℚ) =
      12 * dedekindSum (Int.sign (chainState (Fin.snoc b g : Fin (l + 1) → ℤ) 0 0) *
        chainState (Fin.snoc b g : Fin (l + 1) → ℤ) 1 0)
        (chainState (Fin.snoc b g : Fin (l + 1) → ℤ) 0 0).natAbs := by
    rcases eq_or_ne q 0 with rfl | hq
    · obtain rfl : p = 1 := by
        have := Int.isUnit_iff.1 (isCoprime_zero_right.1 hcop)
        omega
      have hs : chainState (Fin.snoc (fun _ => 1) 0 : Fin 2 → ℤ) = !![-1, 1; 0, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [chainState, Matrix.mul_apply, Fin.sum_univ_two, Fin.tail, Fin.snoc]
      refine ⟨1, fun _ => 1, 0, ⟨by simp [chainState], trivial⟩, Or.inr ?_, ?_⟩
      · simp [hs]
      · rw [signature_chain_one_zero, hs]
        simp [Fin.snoc, dedekindSum]
    · obtain ⟨l, a, h0, h, hs⟩ := exists_large_chain_fraction (Int.natCast_pos.2 hp) hq hcop
      refine ⟨l, Fin.init a, a (Fin.last l), isHeadRegular_init_of_large a h0 h, ?_, ?_⟩ <;>
        rw [Fin.snoc_init_self]
      · exact hs
      · exact chain_dedekind a (isChainRegular_of_large a h0 h)
  set a : Fin (l + 1) → ℤ := Fin.snoc b g with ha
  have hcol : ∀ i, chainState a i 0 = chainState b i 0 * g - chainState b i 1 * 1 := fun i => by
    rw [ha, chainState_snoc]
    simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  obtain ⟨L, hL, hLM, hLF⟩ := exists_chainLink K l
  obtain ⟨U, hU, hUM⟩ := hLM M T b g 1 hT (hM.neg_coefficients fun _ => by
    rw [← hcol, ← hcol]
    exact hs)
  have hone : (Fin.snoc (fun _ => 1) 1 : Fin (l + 1) → ℤ) = fun _ => 1 :=
    funext fun i => Fin.lastCases (by simp) (fun i => by simp) i
  rw [hone] at hUM
  refine ⟨l + 1, ⟨L, a⟩, hUM.isSurgery_sphere hU, ?_⟩
  have hne : chainState a 0 0 ≠ 0 := by
    rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  rw [surgeryValue_chain hL hne (z := sphereZeta K) ?_ hded]
  · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Int.sign_eq_one_of_pos (by omega), one_mul, Int.natAbs_natCast]
    · rw [h1, h2, Int.sign_eq_neg_one_of_neg (by omega), Int.natAbs_neg, Int.natAbs_natCast]
      simp
  · rw [hLF b hb g, Fin.sum_univ_castSucc]
    simp [ha]

/-- `ζ` of a knot from any of its Alexander polynomials. -/
theorem sphereZeta_eq_of_isAlexanderPolynomial
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ) :
    sphereZeta K = gamma Δ / 2 - 1 / 24 := by
  obtain ⟨Δ₀, h₀, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  rw [sphereZeta_knot h₀]
  congr 2
  rcases h₀.1.associated_or hΔ with h | h
  · exact (gamma_congr h).symm
  · exact (gamma_congr h).symm.trans (gamma_mapDomain_neg Δ)

/-- An oriented surgery on a knot of the sphere has a closed oriented copy. -/
theorem exists_closed_copy {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Knot.Tube K} {p q : ℤ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM) :
    ∃ M₀ : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q)
        M₀.orientation ∧
      ∃ φ : M₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, M₀.orientation.Preserves oM φ := by
  have hcop : ∀ _i : Fin 1, IsCoprime p q := fun i => by
    obtain ⟨-, -, -, -, r, s, -, -, -, -, -, -, hdet, -⟩ := hM
    exact ⟨s i, -r i, by linear_combination hdet i⟩
  obtain ⟨M₀, h₀⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 } T hM.2.1
    (p := fun _ => p) (q := fun _ => q) hcop
  exact ⟨M₀, h₀, h₀.exists_diffeomorph hM⟩

/-- **One surgery with a rational coefficient.**  If the surgeries with coefficients `p / q` and
`p / q'` on two knots of the 3-sphere along zero-framed tubes are diffeomorphic by a map preserving
the orientations, then `q / p · Γ - s(q, p)` is the same for both, where `Γ` is read from any
Alexander polynomial and `s` is the Dedekind sum. -/
theorem gamma_sub_dedekindSum_eq
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) {T' : Knot.Tube K'} (hT' : T'.IsZeroFramed) {p : ℕ} (hp : 0 < p)
    {q q' : ℤ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
      (fun _ => q) oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' (fun _ => (p : ℤ))
      (fun _ => q') oN)
    (hd : oM.Diffeomorphic oN) {Δ Δ' : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ)
    (hΔ' : Alexander.IsAlexanderPolynomial K'.complement Δ') :
    (q : ℚ) / p * gamma Δ - dedekindSum q p = (q' : ℚ) / p * gamma Δ' - dedekindSum q' p := by
  obtain ⟨M₀, hM₀, α, hα⟩ := exists_closed_copy hM
  obtain ⟨N₀, hN₀, β, hβ⟩ := exists_closed_copy hN
  obtain ⟨f, hf⟩ := hd
  obtain ⟨m, L, hL, hLM⟩ := exists_isSurgery_surgeryValue hT hp hM₀
  obtain ⟨n, L', hL', hLN⟩ := exists_isSurgery_surgeryValue hT' hp hN₀
  have h := surgeryValue_eq_of_diffeomorphic hL hL'
    ⟨(α.trans f).trans β.symm, (hα.diffeomorph_trans hf).diffeomorph_trans hβ.diffeomorph_symm⟩
  rw [hLM, hLN, sphereZeta_eq_of_isAlexanderPolynomial hΔ,
    sphereZeta_eq_of_isAlexanderPolynomial hΔ'] at h
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  field_simp
  linear_combination -2 * h

end FurtherProofs.IntegralGamma

end
