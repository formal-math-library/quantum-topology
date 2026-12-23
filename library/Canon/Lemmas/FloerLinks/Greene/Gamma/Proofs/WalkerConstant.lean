/-
Walker's `Γ` of a knot with an integral lens space surgery.
-/
import Canon.Lemmas.FloerLinks.Greene.Gamma.LensUnknot
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.NumberTheory.DedekindInverse
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Surgery.UnknotCharacterisation.Proofs.Gamma

/-!
# Walker's constant of a lens space surgery

If the `n`-surgery on a knot of the sphere is orientation-preservingly homeomorphic to `L(n, q)`,
`n ≥ 1`, then Walker's surgery formula, read on the knot and on the great circle, gives
`Γ = n (s(q, n) + s(1, n))` for the Alexander polynomial of the knot.

## Main results

* `FloerLinks.Greene.gamma_eq_of_lensSpace_surgery`: the value of `Γ`.
-/

noncomputable section

open Metric
open scoped Manifold ContDiff LaurentPolynomial

namespace FloerLinks.Greene

-- the statements of Walker's formula were elaborated without these instances
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

open Casson.IsWalkerInvariant

/-- A positive slope `p / q` on a knot of the sphere has Walker value
`-s(q, p) + q Γ / p`. -/
theorem exists_walkerValue_eq {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Knot.Tube K} (hT : T.IsZeroFramed) {p : ℕ} (hp : 0 < p) {q : ℤ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      (fun _ => (p : ℤ)) (fun _ => q) oM) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ) :
    ∃ (M₀ : BordismB.ClosedOrientedManifold 3) (φ : M₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
      (hS : Manifold3.IsRationalHomologySphere (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (hR : Manifold3.IsRationalHomologySphere (𝓡 3) M₀.carrier),
      M₀.orientation.Preserves oM φ ∧
        Lescop.walkerValue M₀ hR - Lescop.walkerValue
            { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
              orientation := Manifold.sphereOrientation 3 } hS =
          (q : ℚ) / p * gamma Δ - dedekindSum q p := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hcop : ∀ _i : Fin 1, IsCoprime (p : ℤ) q := fun i => by
    obtain ⟨-, -, -, -, r, s, -, -, -, -, -, -, hdet, -⟩ := hM
    exact ⟨s i, -r i, by linear_combination hdet i⟩
  obtain ⟨M₀, h₀⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 } T hM.2.1
    (p := fun _ => (p : ℤ)) (q := fun _ => q) hcop
  obtain ⟨φ, hφ⟩ := h₀.exists_diffeomorph hM
  have hS : Manifold3.IsRationalHomologySphere (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      haveI := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
        (X := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
      Finite.of_subsingleton⟩
  have hR := h₀.isRationalHomologySphere hT (Int.natCast_ne_zero.2 hp.ne')
  obtain ⟨ψ, hψ, -, hord⟩ := hΔ.forall_basepoint (T.basePoint 0)
  refine ⟨M₀, φ, hS, hR, hφ, ?_⟩
  rw [surgeryFormula_of_integral
    (fun _ _ hA hB hd => Lescop.walkerValue_diffeomorphic hA hB hd)
    Lescop.walkerValue_sub_eq_surgeryJump_of_unit
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
    M₀ hS hR K T ((p : ℤ), q) (1, 0) (0, 1) 1 ψ hψ Δ h₀ (isLongitude_of_isZeroFramed hT) hord]
  have hs : Int.sign (p : ℤ) = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hp)
  simp [surgeryJump, bracket, signedDedekindSum, dedekindSum, hs]
  ring

/-- **Walker's constant of a lens space surgery.**  If the `n`-surgery on a knot `K` is
orientation-preservingly homeomorphic to `L(n, q)`, then every Alexander polynomial of its
complement has `Γ = n (s(q, n) + s(1, n))`. -/
theorem gamma_eq_of_lensSpace_surgery
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Knot.Tube K} (hT : T.IsZeroFramed) {n : ℕ} (hn : 0 < n) {q : ℤ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM)
    {L : Type*} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L}
    (hL : Manifold3.IsOrientedLensSpace n q oL) {h : M ≃ₜ L}
    (hh : oM.HomeomorphPreserves oL h) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ) :
    gamma Δ = n * (dedekindSum q n + dedekindSum 1 n) := by
  have ep : (![(n : ℤ)] : Fin 1 → ℤ) = fun _ => (n : ℤ) := funext fun i => by fin_cases i; rfl
  have eq₁ : (![1] : Fin 1 → ℤ) = fun _ => 1 := funext fun i => by fin_cases i; rfl
  rw [ep, eq₁] at hM
  obtain ⟨u, v, huv⟩ := hL.2.choose_spec.1.isCoprime hn
  have hab : q * (-v) + 1 = u * n := by linear_combination -huv
  have hN := exists_isOrientedDehnSurgery_greatCircle hL hab
  obtain ⟨f, hf⟩ := Knot.diffeomorphic_of_surgery_homeomorphPreserves hM hN hh
  have h1 : Alexander.IsAlexanderPolynomial Knot.SphereTube.greatCircle.complement 1 := by
    rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
    exact (Alexander.isAlexanderPolynomial_unknot_complement_iff 1).2 isUnit_one
  obtain ⟨M₀, α, hS, hR, hα, e₁⟩ := exists_walkerValue_eq hT hn hM hΔ
  obtain ⟨N₀, β, hS', hR', hβ, e₂⟩ :=
    exists_walkerValue_eq ((Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl) hn hN h1
  have hd : M₀.orientation.Diffeomorphic N₀.orientation :=
    ⟨(α.trans f).trans β.symm, (hα.diffeomorph_trans hf).diffeomorph_trans hβ.diffeomorph_symm⟩
  rw [Lescop.walkerValue_diffeomorphic hR hR' hd] at e₁
  have e := e₁.symm.trans e₂
  have hneg : dedekindSum (-v) n = -dedekindSum q n := by
    refine dedekindSum_eq_neg_of_mul_modEq_neg_one ?_
    exact Int.modEq_iff_dvd.2 ⟨-u, by linear_combination -hab⟩
  rw [hneg, Knot.gamma_one] at e
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  field_simp at e
  push_cast at e
  linarith

end FloerLinks.Greene

end
