/-
Lemmas only: in a rotated chart of space all oriented tubes of a link turn the same way.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Oriented tubes in a chart of space

The tubes of an orientation preserving tube of a link of the sphere, read in space after an
isometry of the sphere and the stereographic projection, have differentials whose determinants
have one sign, the same for all components.

## Main results

* `FloerLinks.Detection.exists_sign_chart`
-/

noncomputable section

open Module Metric Filter Topology Knot
open scoped Manifold ContDiff

namespace FloerLinks.Detection

private instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A tube read in space after an isometry of the sphere. -/
def chartTube (T : Knot.Tube L) (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (i : Fin n) (q : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  stereoProj (Manifold.sphereEquiv A (T i q) : EuclideanSpace ℝ (Fin 4))

variable (T : Knot.Tube L) (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
  {i : Fin n} {q : ℝ × ℂ}

/-- Off the pole the projection undoes itself near the point. -/
theorem stereoInv_chartTube_eventually (h : Manifold.sphereEquiv A (T i q) ≠ spherePole) :
    stereoInv ∘ chartTube T A i =ᶠ[𝓝 q] fun q => Manifold.sphereEquiv A (T i q) := by
  have hc : Continuous fun q => Manifold.sphereEquiv A (T i q) :=
    (Manifold.contMDiff_sphereEquiv (n := 3) A).continuous.comp (T.contMDiff_self i).continuous
  filter_upwards [hc.continuousAt.eventually_ne h] with p hp
  exact stereoInv_stereoProj_of_ne_spherePole hp

/-- Off the pole a tube read in space is smooth. -/
theorem contDiffAt_chartTube (h : Manifold.sphereEquiv A (T i q) ≠ spherePole) :
    ContDiffAt ℝ ∞ (chartTube T A i) q := by
  refine ContMDiffAt.contDiffAt ?_
  exact (contMDiffOn_stereoProj_coe.contMDiffAt (isOpen_compl_singleton.mem_nhds h)).comp
    (f := fun q => Manifold.sphereEquiv A (T i q)) q
    (((Manifold.contMDiff_sphereEquiv A).of_le le_top).comp (T.contMDiff_self i)).contMDiffAt

/-- Off the pole the differential of a tube read in space is injective. -/
theorem injective_fderiv_chartTube (h : Manifold.sphereEquiv A (T i q) ≠ spherePole) :
    Function.Injective (fderiv ℝ (chartTube T A i) q) := by
  let Φ := Manifold.sphereDiffeomorph (n := 3) A
  have hd := (stereoInv_chartTube_eventually T A h).mfderiv_eq (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓡 3)
  rw [mfderiv_comp (I' := 𝓡 3) q (contMDiff_stereoInv.mdifferentiableAt (by simp))
      ((contDiffAt_chartTube T A h).contMDiffAt.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at hd
  have hΦ : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Manifold.sphereEquiv A) (T i q)) :=
    (Φ.mfderivToContinuousLinearEquiv (by simp) (T i q)).injective
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q => Manifold.sphereEquiv A (T i q)) q = _ :=
    mfderiv_comp (g := Manifold.sphereEquiv A) (f := T i) q
      (((Manifold.contMDiff_sphereEquiv A).of_le (m := ∞) le_top).mdifferentiableAt (by simp))
      ((T.contMDiff_self i).mdifferentiableAt (by simp))
  intro v w hvw
  refine T.mfderiv_self_injective i q (hΦ ?_)
  refine ((DFunLike.congr_fun hcomp v).symm.trans ?_).trans (DFunLike.congr_fun hcomp w)
  refine ((DFunLike.congr_fun hd v).symm.trans ?_).trans (DFunLike.congr_fun hd w)
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) stereoInv (chartTube T A i q)) hvw

/-- **All oriented tubes turn one way in the chart.** -/
theorem exists_sign_chart (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i q, Manifold.sphereEquiv A (T i q) ≠ spherePole →
      0 < σ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun j => fderiv ℝ (chartTube T A i) q (Manifold3.realComplexBasis j) := by
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv A
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv A).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv A.symm).of_le le_top }
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
  set std := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
  set o := Manifold.sphereOrientation 3
  set euc := Manifold.Orientation.euclidean 3
  -- the sign of the composite decides the sign of the tube in the chart
  have key : ∀ o', o.Preserves o' Φ → ∀ i q, Manifold.sphereEquiv A (T i q) ≠ spherePole →
      (o' = o → std.PreservesAt euc (chartTube T A i) q) ∧
        (o' = -o → ¬ std.PreservesAt euc (chartTube T A i) q) := by
    intro o' hΦ i q h
    have hcomp : std.PreservesAt o' (fun q => Manifold.sphereEquiv A (T i q)) q :=
      (hΦ (T i q)).comp (hT i q) (Φ.contMDiff.mdifferentiableAt (by simp))
        ((T.contMDiff_self i).mdifferentiableAt (by simp))
    have hψ := (contDiffAt_chartTube T A h).contMDiffAt.mdifferentiableAt (by simp)
    have hpos : std.PreservesAt euc (chartTube T A i) q →
        std.PreservesAt o (fun q => Manifold.sphereEquiv A (T i q)) q := fun hp =>
      ((preserves_stereoInv (chartTube T A i q)).comp hp
        (contMDiff_stereoInv.mdifferentiableAt (by simp)) hψ).congr_of_eventuallyEq
          (stereoInv_chartTube_eventually T A h)
    refine ⟨fun e => ?_, fun e hp => (hpos hp).not_neg (e ▸ hcomp)⟩
    have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (chartTube T A i) q) := by
      rw [mfderiv_eq_fderiv]
      exact ⟨injective_fderiv_chartTube T A h,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (fderiv ℝ (chartTube T A i) q).toLinearMap)
          (by rw [Manifold3.finrank_real_prod_complex, finrank_euclideanSpace_fin])).1
            (injective_fderiv_chartTube T A h)⟩
    refine (Manifold.Orientation.preservesAt_or_neg std euc hbij).resolve_right fun hn => ?_
    exact (e ▸ hcomp).not_neg (((Manifold.Orientation.preservesAt_neg_neg_iff.2
      (preserves_stereoInv (chartTube T A i q))).comp hn
        (contMDiff_stereoInv.mdifferentiableAt (by simp)) hψ).congr_of_eventuallyEq
          (stereoInv_chartTube_eventually T A h))
  -- and the sign is that of the determinant
  set b := Manifold3.realComplexBasis.reindex (finCongr Manifold3.finrank_real_prod_complex.symm)
  have hdet : ∀ i q, std.PreservesAt euc (chartTube T A i) q ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun j => fderiv ℝ (chartTube T A i) q (Manifold3.realComplexBasis j) := fun i q => by
    have hb : b.orientation = std.toFun q := Manifold3.stdOrientationRealComplex_eq.symm
    rw [Manifold.Orientation.preservesAt_euclidean_iff_det_pos Manifold3.finrank_real_prod_complex b
      hb]
    have hbj : ∀ j : Fin 3, b (Fin.cast Manifold3.finrank_real_prod_complex.symm j) =
        Manifold3.realComplexBasis j := fun j => by simp [b]
    simp only [mfderiv_eq_fderiv]
    refine iff_of_eq (congrArg _ (congrArg _ (funext fun j => ?_)))
    exact congrArg (fderiv ℝ (chartTube T A i) q) (hbj j)
  rcases Manifold.Orientation.preserves_or_neg_of_diffeomorph o o Φ with hΦ | hΦ
  · refine ⟨1, one_ne_zero, fun i q h => ?_⟩
    rw [one_mul]
    exact (hdet i q).1 ((key _ hΦ i q h).1 rfl)
  · refine ⟨-1, by norm_num, fun i q h => ?_⟩
    rw [neg_one_mul, neg_pos]
    refine lt_of_le_of_ne (not_lt.1 fun hp => (key _ hΦ i q h).2 rfl ((hdet i q).2 hp)) ?_
    have hli := Manifold3.realComplexBasis.linearIndependent.map'
      (fderiv ℝ (chartTube T A i) q).toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_fderiv_chartTube T A h))
    exact ((Basis.is_basis_iff_det _).1 ⟨hli,
      hli.span_eq_top_of_card_eq_finrank (by rw [finrank_euclideanSpace_fin]; rfl)⟩).ne_zero

end FloerLinks.Detection

end
