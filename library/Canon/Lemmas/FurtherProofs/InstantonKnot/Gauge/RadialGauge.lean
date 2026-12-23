/-
Gauges on balls which are nearly parallel.
-/
import Canon.Lemmas.Gauge.RadialGauge.Conjugation
import Canon.Lemmas.Gauge.RadialGauge.Transport
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Nearly parallel gauges

A connection on a ball about the origin with bounded curvature has a gauge in which its potential is
at most a multiple of the distance to the origin.

## Main result

* `FurtherProofs.InstantonKnot.exists_radialGauge`.
-/

open Set Metric Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The model space. -/
private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

open Gauge.RadialGauge

/-- The radial gauge of a form with values in an algebra. -/
private theorem exists_unitary_norm_le {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [StarRing 𝔸] [StarModule ℝ 𝔸] [CStarRing 𝔸] {R r K : ℝ} (hR : 0 < R)
    (hr : r ≤ R) {A : E₄ → E₄ →L[ℝ] 𝔸} (hA : ContDiffOn ℝ ∞ A (ball 0 R))
    (hskew : ∀ x ∈ ball (0 : E₄) R, ∀ w, star (A x w) = -A x w)
    (hK : ∀ x ∈ ball (0 : E₄) r, ∀ i j : Fin 4,
      ‖fderiv ℝ A x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ A x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
          (A x (EuclideanSpace.single i 1) * A x (EuclideanSpace.single j 1) -
            A x (EuclideanSpace.single j 1) * A x (EuclideanSpace.single i 1))‖ ≤ K) :
    ∃ g : E₄ → 𝔸, ContDiffOn ℝ ∞ g (ball 0 R) ∧ (∀ x ∈ ball (0 : E₄) R, g x ∈ unitary 𝔸) ∧
      g 0 = 1 ∧ ∀ x ∈ ball (0 : E₄) r, ∀ w,
        ‖fderiv ℝ g x w - g x * A x w‖ ≤ 16 * K * ‖x‖ * ‖w‖ := by
  have hcomplete : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  obtain ⟨u, hu, huu, hrad⟩ := exists_unitary_radial hA hskew
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis with hb
  have hbi (i : Fin 4) : b i = EuclideanSpace.single i 1 := by simp [hb]
  have hcoord (i : Fin 4) (w : E₄) : coordL b i w = w i := by simp [hb, coordL]
  have hsum (w : E₄) : w = ∑ i, w i • b i := by
    conv_lhs => rw [← b.sum_repr w]
    simp [hb]
  have hus : ContDiffOn ℝ ∞ (fun y => star (u y)) (ball 0 R) :=
    (starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).contDiff.comp_contDiffOn hu
  have hd {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : E₄ → W}
      (hg : ContDiffOn ℝ ∞ g (ball 0 R)) {y : E₄} (hy : y ∈ ball (0 : E₄) R) :
      DifferentiableAt ℝ g y :=
    (hg.differentiableOn (by simp) y hy).differentiableAt (isOpen_ball.mem_nhds hy)
  have hAb (e : Fin 4) : ContDiffOn ℝ ∞ (fun y => A y (b e)) (ball 0 R) :=
    hA.clm_apply contDiffOn_const
  have hAd {y : E₄} (hy : y ∈ ball (0 : E₄) R) (p e : Fin 4) :
      fderiv ℝ (fun z => A z (b e)) y (b p) = fderiv ℝ A y (b p) (b e) := by
    rw [fderiv_clm_apply (hd hA hy) (differentiableAt_const _)]
    simp
  set a : Fin 4 → E₄ → 𝔸 := fun e => transformed u (fun y => A y (b e)) (b e) with ha_def
  have ha (e : Fin 4) : ContDiffOn ℝ ∞ (a e) (ball 0 R) := ((hus.mul (hAb e)).mul hu).add
    (hus.mul ((hu.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const))
  -- the potential in the new gauge
  have hT (y w : E₄) : star (u y) * A y w * u y + star (u y) * fderiv ℝ u y w =
      ∑ e, w e • a e y := by
    conv_lhs => rw [hsum w]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_add_distrib, ← smul_add]
    rfl
  set br : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸 :=
    ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip with hbr
  set F : Fin 4 → Fin 4 → E₄ → 𝔸 := fun p e y =>
    fderiv ℝ (a e) y (b p) - fderiv ℝ (a p) y (b e) + br (a p y) (a e y) with hF
  have hFc (p e : Fin 4) : ContinuousOn (F p e) (ball 0 R) := by
    have h1 (p e : Fin 4) : ContinuousOn (fun y => fderiv ℝ (a e) y (b p)) (ball 0 R) :=
      ((ha e).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).clm_apply continuousOn_const
    exact ((h1 p e).sub (h1 e p)).add
      ((br.continuous.comp_continuousOn (ha p).continuousOn).clm_apply (ha e).continuousOn)
  have hFK (p e : Fin 4) (y : E₄) (hy : y ∈ ball (0 : E₄) r) : ‖F p e y‖ ≤ K := by
    have hyR := ball_subset_ball hr hy
    have h1 := curvature_transformed (A := fun y => A y (b p)) (B := fun y => A y (b e)) isOpen_ball
      (hu.of_le (WithTop.coe_le_coe.2 le_top)) (hd (hAb p) hyR) (hd (hAb e) hyR) huu hyR
      (b p) (b e)
    have h2 : F p e y = conj u (fun z => fderiv ℝ (fun z => A z (b e)) z (b p) -
        fderiv ℝ (fun z => A z (b p)) z (b e) +
          (A z (b p) * A z (b e) - A z (b e) * A z (b p))) y := by
      rw [← h1]
      simp [hF, hbr, ha_def]
    rw [h2, conj, CStarRing.norm_mul_mem_unitary _ (huu y hyR),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (huu y hyR)), hAd hyR, hAd hyR, hbi, hbi]
    exact hK y hy p e
  have hab (e : Fin 4) (x : E₄) (hx : x ∈ ball (0 : E₄) r) : ‖a e x‖ ≤ 4 * K * ‖x‖ := by
    have hsub := ball_subset_ball (x := (0 : E₄)) hr
    rw [eq_radialIntegral_of_radial b br (fun e => (ha e).mono hsub) (fun y hy => ?_)
      (F := F) (fun p e => (hFc p e).mono hsub) (fun p e y hy => rfl) e hx, radialIntegral]
    · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * K * ‖x‖)
        fun t ht => ?_).trans_eq (by simp)
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ((norm_sum_le _ _).trans ?_)
      have h1 (p : Fin 4) : ‖coordL b p x • F p e (t • x)‖ ≤ ‖x‖ * K := by
        rw [norm_smul, hcoord]
        exact mul_le_mul (PiLp.norm_apply_le x p) (hFK p e _ (smul_mem_ball hx ht'))
          (norm_nonneg _) (norm_nonneg _)
      exact (Finset.sum_le_sum fun p _ => h1 p).trans_eq (by simp; ring)
    · have h1 := (hrad y (hsub hy)).2
      rw [hT] at h1
      simpa only [hcoord] using h1
  refine ⟨fun y => star (u y), hus, fun x hx => Unitary.star_mem (huu x hx), ?_, fun x hx w => ?_⟩
  · show star (u 0) = 1
    rw [(hrad 0 (mem_ball_self hR)).1, star_one]
  have hxR := ball_subset_ball hr hx
  have h1 : fderiv ℝ (fun y => star (u y)) x w - star (u x) * A x w =
      -((∑ e, w e • a e x) * star (u x)) := by
    rw [fderiv_star_apply_of_unitary isOpen_ball (hd hu hxR) huu hxR, ← hT, add_mul,
      mul_assoc _ (u x), (Unitary.mem_iff.1 (huu x hxR)).2, mul_one]
    abel
  rw [h1, norm_neg, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (huu x hxR))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e _ => ?_).trans_eq
    (b := ∑ _ : Fin 4, ‖w‖ * (4 * K * ‖x‖)) (by simp; ring))
  rw [norm_smul]
  exact mul_le_mul (PiLp.norm_apply_le w e) (hab e x hx) (norm_nonneg _) (norm_nonneg _)

/-- The radial gauge of a form with values in a space with a product, isometric to an algebra. -/
private theorem exists_norm_le_of_equiv {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [StarRing 𝔸] [StarModule ℝ 𝔸] [CStarRing 𝔸] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (Φ : W ≃L[ℝ] 𝔸) {m : W → W → W}
    (hmul : ∀ L L', Φ (m L L') = Φ L * Φ L') (hnorm : ∀ L, ‖Φ L‖ = ‖L‖) {R r K : ℝ} (hR : 0 < R)
    (hr : r ≤ R) {A : E₄ → E₄ →L[ℝ] W} (hA : ContDiffOn ℝ ∞ A (ball 0 R))
    (hskew : ∀ x ∈ ball (0 : E₄) R, ∀ w, star (Φ (A x w)) = -Φ (A x w))
    (hK : ∀ x ∈ ball (0 : E₄) r, ∀ i j : Fin 4,
      ‖fderiv ℝ A x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ A x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
          (m (A x (EuclideanSpace.single i 1)) (A x (EuclideanSpace.single j 1)) -
            m (A x (EuclideanSpace.single j 1)) (A x (EuclideanSpace.single i 1)))‖ ≤ K) :
    ∃ g : E₄ → W, ContDiffOn ℝ ∞ g (ball 0 R) ∧ (∀ x ∈ ball (0 : E₄) R, Φ (g x) ∈ unitary 𝔸) ∧
      Φ (g 0) = 1 ∧ ∀ x ∈ ball (0 : E₄) r, ∀ w,
        ‖fderiv ℝ g x w - m (g x) (A x w)‖ ≤ 16 * K * ‖x‖ * ‖w‖ := by
  set A₀ := fun y => Φ.toContinuousLinearMap ∘L A y with hA₀
  have hAd {x : E₄} (hx : x ∈ ball (0 : E₄) R) (v w : E₄) :
      fderiv ℝ A₀ x v w = Φ (fderiv ℝ A x v w) := by
    have h1 : DifferentiableAt ℝ A x :=
      (hA.differentiableOn (by simp) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
    rw [hA₀, fderiv_clm_comp (differentiableAt_const _) h1]
    simp
  obtain ⟨g, hg, hgu, hg0, hgA⟩ := exists_unitary_norm_le hR hr
    (contDiffOn_const.clm_comp hA : ContDiffOn ℝ ∞ A₀ (ball 0 R)) hskew (K := K)
    fun x hx i j => by
      have h1 := hK x hx i j
      rw [← hnorm, map_add, map_sub, map_sub, hmul, hmul] at h1
      rwa [hAd (ball_subset_ball hr hx), hAd (ball_subset_ball hr hx)]
  refine ⟨fun x => Φ.symm (g x), Φ.symm.contDiff.comp_contDiffOn hg, fun x hx => ?_, ?_,
    fun x hx w => ?_⟩
  · rw [Φ.apply_symm_apply]
    exact hgu x hx
  · rw [Φ.apply_symm_apply, hg0]
  · have h1 : Φ (fderiv ℝ (fun x => Φ.symm (g x)) x w) = fderiv ℝ g x w := by
      have h3 : fderiv ℝ (fun x => Φ.symm (g x)) x = _ := Φ.symm.comp_fderiv (f := g) (x := x)
      rw [h3]
      simp
    rw [← hnorm, map_sub, hmul, Φ.apply_symm_apply, h1]
    exact hgA x hx w

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A nearly parallel gauge** of a connection with bounded curvature. -/
theorem exists_radialGauge {R r K : ℝ} (hR : 0 < R) (hr : r ≤ R) {A : E₄ → E₄ →L[ℝ] V →L[ℝ] V}
    (hA : ContDiffOn ℝ ∞ A (ball 0 R))
    (hskew : ∀ x ∈ ball (0 : E₄) R, ∀ w p q, ⟪A x w p, q⟫ + ⟪p, A x w q⟫ = 0)
    (hK : ∀ x ∈ ball (0 : E₄) r, ∀ i j : Fin 4,
      ‖fderiv ℝ A x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ A x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
          ⁅A x (EuclideanSpace.single i 1), A x (EuclideanSpace.single j 1)⁆‖ ≤ K) :
    ∃ g : E₄ → V →L[ℝ] V, ContDiffOn ℝ ∞ g (ball 0 R) ∧
      (∀ x ∈ ball (0 : E₄) R, ∀ p, ‖g x p‖ = ‖p‖) ∧ g 0 = 1 ∧ ∀ x ∈ ball (0 : E₄) r, ∀ w,
        ‖fderiv ℝ g x w - g x * A x w‖ ≤ 16 * K * ‖x‖ * ‖w‖ := by
  set φ := (stdOrthonormalBasis ℝ V).repr
  let Φ : (V →L[ℝ] V) ≃L[ℝ] (EuclideanSpace ℝ (Fin (finrank ℝ V)) →L[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ V))) :=
    φ.toContinuousLinearEquiv.arrowCongr φ.toContinuousLinearEquiv
  have hmul (L L' : V →L[ℝ] V) : Φ (L * L') = Φ L * Φ L' :=
    ContinuousLinearMap.ext fun q => congrArg (fun p => φ (L p))
      (φ.symm_apply_apply (L' (φ.symm q))).symm
  have hone : Φ 1 = 1 := ContinuousLinearMap.ext fun q => φ.apply_symm_apply q
  have hnorm (L : V →L[ℝ] V) : ‖Φ L‖ = ‖L‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q => ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q => ?_)
    · exact (φ.norm_map _).trans_le ((L.le_opNorm _).trans_eq
        (congrArg (‖L‖ * ·) (φ.symm.norm_map q)))
    · have h1 := (Φ L).le_opNorm (φ q)
      have h2 : Φ L (φ q) = φ (L q) := congrArg (fun p => φ (L p)) (φ.symm_apply_apply q)
      rwa [h2, φ.norm_map, φ.norm_map] at h1
  obtain ⟨g, hg, hgu, hg0, hgA⟩ := exists_norm_le_of_equiv Φ hmul hnorm hR hr hA
    (fun x hx w => by
      rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
      intro p q
      have h1 := hskew x hx w (φ.symm p) (φ.symm q)
      have h2 : ⟪φ (A x w (φ.symm p)), q⟫ = ⟪A x w (φ.symm p), φ.symm q⟫ := by
        rw [← φ.inner_map_map, φ.apply_symm_apply]
      have h3 : ⟪p, φ (A x w (φ.symm q))⟫ = ⟪φ.symm p, A x w (φ.symm q)⟫ := by
        rw [← φ.inner_map_map, φ.apply_symm_apply]
      show ⟪-φ (A x w (φ.symm p)), q⟫ = ⟪p, φ (A x w (φ.symm q))⟫
      rw [inner_neg_left, h2, h3]
      linarith) hK
  refine ⟨g, hg, fun x hx p => ?_, Φ.injective (hg0.trans hone.symm), hgA⟩
  have h1 : Φ (g x) (φ p) = φ (g x p) := congrArg (fun p => φ (g x p)) (φ.symm_apply_apply p)
  rw [← φ.norm_map, ← h1, ContinuousLinearMap.norm_map_of_mem_unitary (hgu x hx), φ.norm_map]

end FurtherProofs.InstantonKnot
