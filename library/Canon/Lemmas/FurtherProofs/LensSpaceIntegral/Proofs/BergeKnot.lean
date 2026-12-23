/-
Lemmas only: the doubly primitive knot that shares a lens space surgery with a given knot.
-/
import Canon.Knot.DoublyPrimitive.Proofs.RealisedList
import Canon.Lemmas.FloerLinks.Greene.LensInverse
import Canon.Lemmas.Knot.DoublyPrimitiveUnknot
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.SurgeryClass
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.WideStaircase
import Canon.Lemmas.FurtherProofs.TorsionIdentity.Proofs.Surgery
import Canon.Surgery.UnknotCharacterisation.Proofs.Alternating

/-!
# The doubly primitive knot of a lens space surgery

A knot whose surgery of slope `n ≥ 1` is the oriented `L(n, q)` shares this surgery and its
Alexander polynomial with a doubly primitive knot.  For `n ≥ 2` the torsion of the lens space gives
the exponent `a` of the dual knot, `q a² ≡ -1`, and Walker's formula and the staircase of the knot
put it on the Berge list; the knot of the list has the torsion and the `Γ` of the given one.  For
`n = 1` Walker's formula gives `Γ = 0`, so the polynomial is that of the unknot.

## Main results

* `FurtherProofs.LensSpaceIntegral.exists_isDoublyPrimitive_alexander`
-/

open Metric LaurentPolynomial Manifold3 Knot
open _root_.Greene (IsBergeParameter)
open Knot.SphereTunnel (S3)
open FloerLinks.Greene FloerAnalysis.Surgery
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

variable {K : Link (𝓡 3) S3 1} {T : Tube K} {n : ℕ} {q : ℤ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L} {h : M ≃ₜ L}

/-- A knot whose surgery of slope `n ≥ 1` is an oriented `L(n, q)` has a staircase. -/
theorem exists_staircase (hT : T.IsZeroFramed) (hn : 1 ≤ n)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM)
    (hL : IsOrientedLensSpace n q oL) (h : M ≃ₜ L) :
    ∃ (G : Type) (_ : Fintype G) (D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2))
      (A M : G → ℤ), IsStaircaseOf K D A M := by
  obtain ⟨-, π, hπ, -⟩ := hL
  obtain ⟨e, -⟩ := hπ.exists_homeomorph_lensSpace
  exact exists_isStaircaseOf_of_lensSpace_surgery hT hn (hπ.isCoprime hn)
    (by simpa only [Matrix.cons_fin_one] using hM) (e.trans h.symm)

/-- The class and the degree of a lens space surgery of slope `n ≥ 2`: the exponent `a` of the dual
knot is on the Berge list up to sign and inversion, and the Alexander polynomial has degree at most
`n / 2`. -/
theorem exists_isBergeParameter (hT : T.IsZeroFramed) (hn : 2 ≤ n)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM)
    (hL : IsOrientedLensSpace n q oL) (hh : oM.HomeomorphPreserves oL h) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) {a : ℤ}
    (ha : (n : ℤ) ∣ q * a ^ 2 + 1) {ε : ℤˣ} {j : ℤ}
    (hA : ∀ t : ℂˣ, t ^ n = 1 → eval₂ (Int.castRingHom ℂ) t Δ *
      ((t : ℂ) ^ a - 1) * ((t : ℂ) ^ (q * a) - 1) =
        ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2) :
    (∃ k : ℤ, IsBergeParameter n k ∧
      ((n : ℤ) ∣ k - a ∨ (n : ℤ) ∣ k + a ∨ (n : ℤ) ∣ k * a - 1 ∨ (n : ℤ) ∣ k * a + 1)) ∧
      ∀ i, Δ.coeff i ≠ 0 → 2 * |i| ≤ (n : ℤ) := by
  obtain ⟨_, _, _, _, _, hC⟩ := exists_staircase hT (by omega) hM hL h
  obtain ⟨hval, halt, htop⟩ := hC.alexander_shape hΔ
  exact exists_isBergeParameter_of_shape hT hn hM hL hh hΔ hval halt htop ha hA

/-- A knot whose surgery of slope one is an oriented `L(1, q)`, the sphere, has the Alexander
polynomial one. -/
theorem eq_one_of_surgery_one (hT : T.IsZeroFramed)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![1] ![1] oM)
    (hL : IsOrientedLensSpace 1 q oL) (hh : oM.HomeomorphPreserves oL h) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) : Δ = 1 := by
  obtain ⟨_, _, _, _, _, hC⟩ := exists_staircase hT le_rfl (by exact_mod_cast hM) hL h
  obtain ⟨hval, halt, htop⟩ := hC.alexander_shape hΔ
  refine eq_one_of_alternating_of_gamma_eq_zero hΔ.2.1 hΔ.2.2 hval halt htop ?_
  have := gamma_eq_of_surgery hT one_pos (by exact_mod_cast hM) hL hh hΔ.1
  simpa [dedekindSum] using this

/-- **The doubly primitive knot of a lens space surgery.**  If the surgery of slope `n ≥ 1` on a
knot is an oriented lens space, then a doubly primitive knot has the same surgery and the same
Alexander polynomial. -/
theorem exists_isDoublyPrimitive_alexander (hT : T.IsZeroFramed) (hn : 1 ≤ n)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM)
    (hL : IsOrientedLensSpace n q oL) (hh : oM.HomeomorphPreserves oL h) :
    ∃ (B : Link (𝓡 3) S3 1) (T' : Tube B) (M' : Type) (_ : TopologicalSpace M')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M') (_ : IsManifold (𝓡 3) ∞ M')
      (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
      IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![(n : ℤ)] ![1] oM' ∧
        oM'.HomeomorphPreserves oL h' ∧
        ∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ∧
          Alexander.IsNormalizedAlexanderPolynomial ↥B.complement Δ := by
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · -- the sphere: the unknot
    obtain ⟨U, hU, hN⟩ : ∃ U : Tube unknot.toSphere, U.IsZeroFramed ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![1] ![1] oL :=
      SphereTube.greatCircle_eq_unknot_toSphere ▸
        ⟨SphereTube.tube 0, (SphereTube.tube_isZeroFramed_iff 0).2 rfl,
          by simpa using FarFloer.LensSpace.isOrientedDehnSurgery_tube_zero
              (FarFloer.LensSpace.isOrientedLensSpace_of_modEq hL (q' := -1) Int.modEq_one)⟩
    refine ⟨unknot.toSphere, U, L, inferInstance, inferInstance, inferInstance, oL, .refl L,
      isDoublyPrimitive_unknot, hU, by exact_mod_cast hN,
      Manifold.Orientation.homeomorphPreserves_id _, Δ, hΔ, ?_⟩
    obtain ⟨Δ', hΔ', -⟩ :=
      Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement unknot.toSphere
    rw [eq_one_of_surgery_one hT (by exact_mod_cast hM) hL hh hΔ,
      ← eq_one_of_surgery_one hU hN hL (h := .refl L)
        (Manifold.Orientation.homeomorphPreserves_id _) hΔ']
    exact hΔ'
  have hn0 : 0 < n := hn
  obtain ⟨-, π, hπ, ho⟩ := id hL
  have hq : IsCoprime (n : ℤ) q := hπ.isCoprime hn0
  obtain ⟨C, hC⟩ := exists_isSurgeryCore hM
  obtain ⟨a, ha⟩ := exists_hasExponent hπ.isQuotientMap hn0 hq hπ.eq_iff_exists_zpow
    (γ := fun t => h (C 0 t)) (h.continuous.comp (C.contMDiff 0).continuous)
    (by simpa using congrArg h (C.periodic 0 0))
  obtain ⟨hqa, ε, j, hid⟩ := TorsionIdentity.exists_torsion_identity K T hT n q hn2
    oM hM oL π hπ ho h hh C hC a ha Δ hΔ.1
  obtain ⟨⟨k₀, hk₀, hka₀⟩, hd⟩ := exists_isBergeParameter hT hn2 hM hL hh hΔ hqa hid
  obtain ⟨k, hB₀, hkk⟩ := exists_isLensRealised_of_isBergeParameter hn2 hk₀
  -- the parameter that goes with the class
  obtain ⟨r, s, hr, hrk, hpair⟩ := exists_parameter_of_class hq hqa (class_trans hkk hka₀)
  have hLr : IsOrientedLensSpace n r oL := by
    rcases hr with rfl | hr
    · exact hL
    · exact isOrientedLensSpace_inverse hL hr
  obtain ⟨B, T', M', i₁, i₂, i₃, oM', C', a', e, hB, hT', hM', hC', ha', he⟩ := hB₀
  obtain ⟨Δ', hΔ', -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement B
  have hγ : Continuous fun t => C' 0 t := (C'.contMDiff 0).continuous
  have hper : C' 0 (2 * Real.pi) = C' 0 0 := by simpa using C'.periodic 0 0
  have hrefl : oM'.HomeomorphPreserves oM' (Homeomorph.refl M') :=
    Manifold.Orientation.homeomorphPreserves_id _
  have htor := fun q' π' hπ' ho' hk' => TorsionIdentity.exists_torsion_identity B T' hT' n q' hn2
    oM' hM' oM' π' hπ' ho' (Homeomorph.refl M') hrefl C' hC' k hk' Δ' hΔ'.1
  obtain ⟨h', hh'⟩ := exists_homeomorphPreserves_of_exponent hM' ha' e hγ hper he
    (fun q' π' hπ' ho' hk' => (htor q' π' hπ' ho' hk').1) hLr hrk
  -- the Alexander polynomials agree
  obtain ⟨q', π', -, hπ', ho', hk'⟩ := exists_projection_of_homeomorph hM' hn0 ha' e hγ hper he
  obtain ⟨hqk, ε', j', hid'⟩ := htor q' π' hπ' ho' hk'
  obtain ⟨-, hd'⟩ :=
    exists_isBergeParameter hT' hn2 hM' ⟨hn0, π', hπ', ho'⟩ hrefl hΔ' hqk hid'
  have hqr : q' * k ≡ r * k [ZMOD n] := by
    obtain ⟨c, hc⟩ := hqk
    obtain ⟨d, hd⟩ := hrk
    exact Int.modEq_iff_dvd.2 ⟨q' * k * (-d) + r * k * c, by
      linear_combination r * k * hc - q' * k * hd⟩
  obtain ⟨j'', hid''⟩ := exists_torsion_congr (s := s) (x := a) (y := q * a) hid'
    (hpair.imp (And.imp_right hqr.trans) (And.imp_right hqr.trans))
  refine ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh', Δ, hΔ, ?_⟩
  rwa [eq_of_torsion hn2 hq hqa hΔ hΔ' hd hd' hid hid''
    (gamma_eq_of_surgery hT hn0 hM hL hh hΔ.1)
    (gamma_eq_of_surgery hT' hn0 hM' hL hh' hΔ'.1)]

end FurtherProofs.LensSpaceIntegral
