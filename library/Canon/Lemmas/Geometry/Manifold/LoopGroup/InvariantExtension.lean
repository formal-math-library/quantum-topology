/-
Extension of an invariant form on the Lie algebra to the algebra of matrices.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.LieValues
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LoopVariation
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Invariant extensions of forms on the Lie algebra

A symmetric invariant bilinear form on the Lie algebra `𝔤` of a compact group of unitary elements
of a finite-dimensional C⋆-algebra `A` extends to a symmetric bilinear form on `A` invariant
under the group: compose it with the average of a projection onto `𝔤` over the Haar measure.

## Main results

* `LoopGauge.exists_equivariant_projection`: the averaged projection.
* `LoopGauge.exists_invariant_extension`: the extension, also infinitesimally invariant.
-/

open Filter Function Topology NormedSpace MeasureTheory QuasiHamiltonian
open scoped ContDiff

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {ι : G →* A} {𝔤 : Submodule ℝ A}

/-- A compact group of unitary elements has an equivariant projection of the algebra onto its
Lie algebra. -/
theorem exists_equivariant_projection (hι : Continuous ι) (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) :
    ∃ P : A →L[ℝ] 𝔤, (∀ X : 𝔤, P X = X) ∧
      ∀ g c, (P (ι g * c * star (ι g)) : A) = ι g * (P c : A) * star (ι g) := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have : IsProbabilityMeasure μ := ⟨by
    simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  let Ad : G → A →L[ℝ] A := fun g => (ContinuousLinearMap.mul ℝ A (ι g)).comp
    ((ContinuousLinearMap.mul ℝ A).flip (star (ι g)))
  have hAd : ∀ g c, Ad g c = ι g * c * star (ι g) := fun g c => by simp [Ad, mul_assoc]
  have hAdmul : ∀ g k c, Ad (g * k) c = Ad g (Ad k c) := fun g k c => by
    simp [hAd, mul_assoc]
  have hAdone : ∀ c, Ad 1 c = c := fun c => by simp [hAd]
  have hAdmem : ∀ g (X : 𝔤), Ad g X ∈ 𝔤 := fun g X => by
    rw [hAd]
    exact conj_mem hu h𝔤 g X.2
  let L : G → 𝔤 →L[ℝ] 𝔤 := fun g => (WittenVolume.proj 𝔤).comp ((Ad g).comp 𝔤.subtypeL)
  have hL : ∀ g (X : 𝔤), (L g X : A) = Ad g X := fun g X =>
    congrArg Subtype.val (WittenVolume.proj_apply 𝔤 ⟨_, hAdmem g X⟩)
  let Φ : G → A →L[ℝ] 𝔤 := fun g => (L g).comp ((WittenVolume.proj 𝔤).comp (Ad g⁻¹))
  have hAdc : Continuous Ad :=
    ((ContinuousLinearMap.mul ℝ A).continuous.comp hι).clm_comp
      ((ContinuousLinearMap.mul ℝ A).flip.continuous.comp (continuous_star.comp hι))
  have hΦc : Continuous Φ :=
    (continuous_const.clm_comp (hAdc.clm_comp continuous_const)).clm_comp
      (continuous_const.clm_comp (hAdc.comp continuous_inv))
  let : NormedAddCommGroup (A →L[ℝ] 𝔤) := inferInstance
  have hΦi : Integrable Φ μ := hΦc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have happ : ∀ c, (∫ g, Φ g ∂μ) c = ∫ g, Φ g c ∂μ := fun c =>
    ContinuousLinearMap.integral_apply hΦi c
  refine ⟨∫ g, Φ g ∂μ, fun X => ?_, fun h c => ?_⟩
  · rw [happ]
    have hX : ∀ g, Φ g X = X := fun g => by
      refine Subtype.ext ?_
      show (L g (WittenVolume.proj 𝔤 (Ad g⁻¹ X)) : A) = X
      rw [hL, show (WittenVolume.proj 𝔤 (Ad g⁻¹ X) : A) = Ad g⁻¹ X from
        congrArg Subtype.val (WittenVolume.proj_apply 𝔤 ⟨_, hAdmem g⁻¹ X⟩), ← hAdmul,
        mul_inv_cancel, hAdone]
    simp [hX]
  · rw [← hAd, happ, happ, ← integral_mul_left_eq_self _ h]
    have hk : ∀ k, Φ (h * k) (Ad h c) = L h (Φ k c) := fun k => by
      refine Subtype.ext ?_
      show (L (h * k) (WittenVolume.proj 𝔤 (Ad (h * k)⁻¹ (Ad h c))) : A) = _
      rw [← hAdmul, mul_inv_rev, inv_mul_cancel_right, hL, hAdmul, ← hL k, ← hL h]
      rfl
    simp_rw [hk]
    rw [ContinuousLinearMap.integral_comp_comm _ (hΦi.apply_continuousLinearMap c), hL, hAd]

/-- **Invariant extension.** An invariant symmetric form on the Lie algebra of a compact group of
unitary elements extends to a symmetric form on the algebra which is invariant under the group
and under the Lie algebra. -/
theorem exists_invariant_extension (hι : Continuous ι) (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
    (b : 𝔤 →L[ℝ] 𝔤 →L[ℝ] ℝ) (hbs : ∀ X Y, b X Y = b Y X)
    (hbinv : ∀ g (X Y X' Y' : 𝔤), (X' : A) = ι g * X * star (ι g) →
      (Y' : A) = ι g * Y * star (ι g) → b X' Y' = b X Y) :
    ∃ B : A →L[ℝ] A →L[ℝ] ℝ, (∀ X Y : 𝔤, B X Y = b X Y) ∧ (∀ c d, B c d = B d c) ∧
      (∀ g c d, B (ι g * c * star (ι g)) (ι g * d * star (ι g)) = B c d) ∧
      ∀ X ∈ 𝔤, ∀ c d, B (commutatorMap A X c) d + B c (commutatorMap A X d) = 0 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨P, hPX, hP⟩ := exists_equivariant_projection hι hu h𝔤
  let B : A →L[ℝ] A →L[ℝ] ℝ := b.bilinearComp P P
  have hB : ∀ c d, B c d = b (P c) (P d) := fun c d => rfl
  have hinv : ∀ g c d, B (ι g * c * star (ι g)) (ι g * d * star (ι g)) = B c d := fun g c d =>
    hbinv g _ _ _ _ (hP g c) (hP g d)
  refine ⟨B, fun X Y => by rw [hB, hPX, hPX], fun c d => hbs _ _, hinv, fun X hX c d => ?_⟩
  have h0 : HasDerivAt (fun δ : ℝ => exp (δ • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have hconj : ∀ e : A, HasDerivAt (fun δ : ℝ => exp (δ • X) * e * star (exp (δ • X)))
      (commutatorMap A X e) 0 := fun e => by
    refine ((h0.mul_const e).mul h0.star).congr_deriv ?_
    simp [star_eq_neg_of_mem hu h𝔤 hX, sub_eq_add_neg]
  have hd := (B.hasFDerivAt.comp_hasDerivAt 0 (hconj c)).clm_apply (hconj d)
  have hconst : (fun δ : ℝ => B (exp (δ • X) * c * star (exp (δ • X)))
      (exp (δ • X) * d * star (exp (δ • X)))) = fun _ => B c d := funext fun δ => by
    obtain ⟨g, hg⟩ := (h𝔤 X).1 hX δ
    rw [← hg, hinv]
  have h := (hasDerivAt_const (0 : ℝ) (B c d)).unique
    (hd.congr_of_eventuallyEq (EventuallyEq.of_eq hconst.symm))
  simpa using h.symm

end LoopGauge
