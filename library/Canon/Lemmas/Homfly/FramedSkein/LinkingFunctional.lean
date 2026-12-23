/-
The linking functional on the framed skein of three-space.
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Homfly.FramedSkein.Linking
import Canon.Lemmas.Skein.FramedSkein.LinkingInvariance
import Canon.Lemmas.Skein.FramedSkein.UnlinkLinking
import Canon.Lemmas.Skein.TrivialUnionLinking
import Canon.Lemmas.Skein.OrientedBall

/-!
# The linking functional

At `(a, z, δ) = (i, 2i, 1)` the power `i ^ ν` of the total linking number `ν` is a linear
functional on the framed skein of `ℝ³`.

## Main results

* `Homfly.FramedSkein.exists_linking_hom`: the functional exists.
-/


noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Set
open Skein Skein.HopfTriple

open Manifold.Orientation (euclidean)

/-- In `ℝ³` isotopic framed oriented links have the same total linking integral. -/
theorem totalLinkingIntegral_eq_of_isotopic {L L' : OrientedFramedLink 𝓘(ℝ, (EuclideanSpace ℝ (Fin
    3))) (EuclideanSpace ℝ (Fin 3))}
    (h : L.Isotopic L') : totalLinkingIntegral L.2.1 = totalLinkingIntegral L'.2.1 := by
  induction h with
  | rel L L' h =>
    obtain ⟨F, σ, e, hF, hfam, he, h0, h1⟩ := h
    exact totalLinkingIntegral_eq_of_isotopy L'.2.2 σ hF hfam he h0 h1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- In `ℝ³`, with `(a, z, δ) = (i, 2i, 1)`, a link can be sent to `i` to the power of its total
linking number. -/
theorem FramedSkein.exists_linking_hom :
    ∃ Ψ : FramedSkein (euclidean 3) Complex.I (2 * Complex.I) 1 →ₗ[ℂ] ℂ,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (EuclideanSpace ℝ (Fin 3))) (hb : IsBandFamily 𝓘(ℝ,
          (EuclideanSpace ℝ (Fin 3))) b) (k : ℤ),
        totalLinkingIntegral b = 4 * Real.pi * k →
        Ψ (FramedSkein.mk (euclidean 3) Complex.I (2 * Complex.I) 1 b hb) = Complex.I ^ k := by
  classical
  choose ν hν using fun L : OrientedFramedLink 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ
      (Fin 3)) =>
    L.2.2.exists_int_totalLinkingIntegral
  have hinj : ∀ k l : ℤ, (4 * Real.pi * k : ℝ) = 4 * Real.pi * l → k = l := fun k l h => by
    exact_mod_cast mul_left_cancel₀ (by positivity) h
  have hI : ∀ k l w : ℤ, k = l + 4 * w → Complex.I ^ k = Complex.I ^ l := fun k l w h => by
    rw [h, zpow_add₀ Complex.I_ne_zero, zpow_mul]
    norm_num [zpow_ofNat, Complex.I_pow_four]
  let f : OrientedLinkClass 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) → ℂ :=
      Quotient.lift (fun L => Complex.I ^ ν L)
    fun L L' h => by
      rw [hinj _ _ ((hν L).symm.trans ((totalLinkingIntegral_eq_of_isotopic h).trans (hν L')))]
  have hν' := fun {n : ℕ} (b : Fin n → ℝ × ℝ → (EuclideanSpace ℝ (Fin 3))) (hb : IsBandFamily 𝓘(ℝ,
      (EuclideanSpace ℝ (Fin 3))) b) =>
    hν ⟨n, b, hb⟩
  refine ⟨FramedSkein.lift f ?_ ?_ ?_, fun n b hb k hk => ?_⟩
  · intro n m bp bm bz hp hm hz h
    have hc : IsCrossingChange (euclidean 3) bp bm := by
      obtain ⟨φ, hφ, hp', hm', -, h₁, h₂, h₃, h₄, -⟩ := h
      exact ⟨φ, hφ, hp', hm', h₁, h₂, h₃, h₄⟩
    have h1 : ν ⟨n, bp, hp⟩ = 2 + ν ⟨n, bm, hm⟩ := hinj _ _ (by
      push_cast
      linarith [totalLinkingIntegral_eq_add_of_crossing hc, hν' bp hp, hν' bm hm])
    obtain ⟨w, hw⟩ := h.exists_int_totalLinkingIntegral_smoothing
    have h2 : ν ⟨m, bz, hz⟩ = ν ⟨n, bm, hm⟩ + 1 + 4 * w := hinj _ _ (by
      push_cast
      linarith [hν' bp hp, hν' bz hz, hν' bm hm,
        totalLinkingIntegral_eq_add_of_crossing hc])
    show Complex.I ^ ν ⟨n, bp, hp⟩ - Complex.I ^ ν ⟨n, bm, hm⟩ =
      (2 * Complex.I) • Complex.I ^ ν ⟨m, bz, hz⟩
    rw [h1, hI _ (ν ⟨n, bm, hm⟩ + 1) w h2, zpow_add₀ Complex.I_ne_zero,
      zpow_add₀ Complex.I_ne_zero, zpow_one, zpow_ofNat, Complex.I_sq, smul_eq_mul]
    linear_combination (-2 * Complex.I ^ ν ⟨n, bm, hm⟩) * Complex.I_mul_I
  · intro n b k c hb hc h
    have h1 : ν ⟨n, Function.update b k c, hc⟩ = 1 + ν ⟨n, b, hb⟩ := hinj _ _ (by
      push_cast
      linarith [totalLinkingIntegral_update_of_isFramingTwistAt h, hν' _ hc, hν' b hb])
    show Complex.I ^ ν ⟨n, Function.update b k c, hc⟩ = Complex.I • Complex.I ^ ν ⟨n, b, hb⟩
    rw [h1, zpow_add₀ Complex.I_ne_zero, zpow_one, smul_eq_mul]
  · intro n b φ hb hb' hφ hd
    have hset : bandSet (circleBand φ) = φ '' standardAnnulus := by
      have e : circleBand φ = fun _ p => φ (tiltedBand 0 p) := by
        funext i p
        simp only [circleBand]
        congr 1
        simp [tiltedBand, flatRing]
      rw [e, bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
    obtain ⟨-, w, hw⟩ := exists_int_totalLinkingIntegral_trivialUnion hb hb' hφ.1.contDiff
      hφ.injective_fderiv hφ.2.2 hd (by rw [bandSet_append, hset])
    show Complex.I ^ ν ⟨n + 1, _, hb'⟩ = (1 : ℂ) • Complex.I ^ ν ⟨n, b, hb⟩
    rw [one_smul]
    exact hI _ _ w (hinj _ _ (by push_cast; linarith [hν' _ hb', hν' b hb]))
  · rw [FramedSkein.lift_mk]
    show Complex.I ^ ν ⟨n, b, hb⟩ = _
    rw [hinj _ _ ((hν' b hb).symm.trans hk)]

end Homfly
