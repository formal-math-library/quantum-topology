/-
Walker's `Γ` of a knot from one of its integral surgeries.
-/
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.FurtherProofs.IntegralGamma.Proofs.SurgeryValue

/-!
# `Γ` of a knot from one integral surgery

On a framed knot Lescop's formula is `ζ` of the knot plus a term that depends on the framing alone,
and `ζ` is `Γ / 2 - 1 / 24`, where `Γ` is `Δ''(1)` for the normalised Alexander polynomial `Δ`.  So
two knots with the same surgery of slope `n`, as an oriented manifold, have the same `Γ`.

## Main results

* `FurtherProofs.IntegralGamma.gamma_eq_of_integralSurgery_diffeomorphic`
* `FurtherProofs.IntegralGamma.gamma_eq_zero_of_integralSurgery_diffeomorphic_unknot`
-/

noncomputable section

open Casson.IsWalkerInvariant Lescop
open scoped Manifold ContDiff LaurentPolynomial
open Metric (sphere)

namespace FurtherProofs.IntegralGamma

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Knots with the same framing and the same value have the same `ζ`. -/
theorem sphereZeta_eq_of_surgeryValue_eq {K K' : Knot.Link (𝓡 3) S3 1} {f : Fin 1 → ℤ}
    (h : surgeryValue ⟨K, f⟩ = surgeryValue ⟨K', f⟩) : sphereZeta K = sphereZeta K' := by
  have hM : K'.linkingMatrix f = K.linkingMatrix f := Matrix.ext fun i j => by
    rw [Subsingleton.elim j i, Knot.Link.linkingMatrix_apply_self,
      Knot.Link.linkingMatrix_apply_self]
  have hK : ∀ L : Knot.Link (𝓡 3) S3 1,
      sphereZeta (L.sublink ((Finset.univ : Finset (Fin 1)).orderEmbOfFin rfl).toEmbedding) =
        sphereZeta L := fun L =>
    sphereZeta_sublink_of_range (L := L) (f := .refl _) one_pos (by
      rw [RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin, Finset.coe_univ]
      exact Set.range_id.symm)
  have hsum : ∀ L : Knot.Link (𝓡 3) S3 1,
      formulaSum (K.linkingMatrix f)
        (fun J => sphereZeta (L.sublink (J.orderEmbOfFin rfl).toEmbedding)) =
      sphereZeta L +
        (-1) ^ 1 * (figureEightOn (K.linkingMatrix f) Finset.univ : ℚ) / 24 := fun L => by
    have : IsEmpty {i : Fin 1 // i ∉ (Finset.univ : Finset (Fin 1))} :=
      ⟨fun i => i.2 (Finset.mem_univ _)⟩
    rw [formulaSum, show ((Finset.univ : Finset (Finset (Fin 1))).filter (·.Nonempty)) =
      {Finset.univ} by decide, Finset.sum_singleton, Matrix.det_isEmpty, hK]
    simp
  rw [surgeryValue, surgeryValue, IsLescopInvariant.ofFormulaValue,
    IsLescopInvariant.ofFormulaValue, hM, hsum, hsum] at h
  have h' := mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h
  linarith

/-- A surgery of slope `n` on a knot along a zero-framed tube has a closed oriented copy, given by
the knot with framing `n`. -/
theorem exists_isSurgery_copy {K : Knot.Link (𝓡 3) S3 1} {T : Knot.Tube K} (hT : T.IsZeroFramed)
    {n : ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM) :
    ∃ M₀ : BordismB.ClosedOrientedManifold 3,
      Kirby.IsSurgery ⟨K, ![n]⟩ M₀.carrier M₀.orientation ∧
      ∃ φ : M₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, M₀.orientation.Preserves oM φ := by
  obtain ⟨M₀, h₀⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := S3, orientation := Manifold.sphereOrientation 3 } T hM.2.1
    (p := ![n]) (q := ![1]) fun i => by
      rw [Subsingleton.elim i 0]
      exact isCoprime_one_right
  refine ⟨M₀, ?_, h₀.exists_diffeomorph hM⟩
  have e : (![1] : Fin 1 → ℤ) = fun _ => 1 := funext fun i => by fin_cases i; rfl
  rw [e] at h₀
  obtain ⟨φ, g, hg⟩ := Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery h₀
  refine ⟨inferInstance, T.twist ![n], fun i => ?_, φ, g, hg⟩
  rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hM.2.1,
    (Knot.Tube.isZeroFramed_iff_corePair T).1 hT i, zero_add]

/-- Knots with diffeomorphic surgeries of slope `n` along zero-framed tubes have the same `ζ`. -/
theorem sphereZeta_eq_of_integralSurgery_diffeomorphic {K K' : Knot.Link (𝓡 3) S3 1}
    {T : Knot.Tube K} (hT : T.IsZeroFramed) {T' : Knot.Tube K'} (hT' : T'.IsZeroFramed) {n : ℤ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![n] ![1] oN)
    (hd : oM.Diffeomorphic oN) : sphereZeta K' = sphereZeta K := by
  obtain ⟨M₀, hM₀, α, hα⟩ := exists_isSurgery_copy hT hM
  obtain ⟨N₀, hN₀, β, hβ⟩ := exists_isSurgery_copy hT' hN
  obtain ⟨f, hf⟩ := hd
  exact sphereZeta_eq_of_surgeryValue_eq (surgeryValue_eq_of_diffeomorphic hM₀ hN₀
    ⟨(α.trans f).trans β.symm, (hα.diffeomorph_trans hf).diffeomorph_trans hβ.diffeomorph_symm⟩)

/-- **One integral surgery fixes `Γ`.**  If the surgeries of slope `n` on two knots of the 3-sphere
along zero-framed tubes are diffeomorphic by a map preserving the orientations, then the normalised
Alexander polynomials of the two knots have the same `Γ`. -/
theorem gamma_eq_of_integralSurgery_diffeomorphic {K K' : Knot.Link (𝓡 3) S3 1}
    {T : Knot.Tube K} (hT : T.IsZeroFramed) {T' : Knot.Tube K'} (hT' : T'.IsZeroFramed) {n : ℤ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![n] ![1] oN)
    (hd : oM.Diffeomorphic oN) {Δ Δ' : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (hΔ' : Alexander.IsNormalizedAlexanderPolynomial K'.complement Δ') :
    gamma Δ = gamma Δ' := by
  have h := sphereZeta_eq_of_integralSurgery_diffeomorphic hT hT' hM hN hd
  rw [sphereZeta_knot hΔ, sphereZeta_knot hΔ'] at h
  linarith

/-- A knot with the surgery of slope `n` of the unknot has `Γ = 0`. -/
theorem gamma_eq_zero_of_integralSurgery_diffeomorphic_unknot {K : Knot.Link (𝓡 3) S3 1}
    {T : Knot.Tube K} (hT : T.IsZeroFramed) {U : Knot.Tube Knot.unknot.toSphere}
    (hU : U.IsZeroFramed) {n : ℤ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![n] ![1] oN)
    (hd : oM.Diffeomorphic oN) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) : gamma Δ = 0 := by
  have h := sphereZeta_eq_of_integralSurgery_diffeomorphic hT hU hM hN hd
  rw [sphereZeta_unknot, sphereZeta_knot hΔ] at h
  linarith

end FurtherProofs.IntegralGamma

end
