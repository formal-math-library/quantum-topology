/-
The angle of a tube frame on the surface of the tube has positive derivative across the band.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalBand

/-!
# The angle of a frame on the surface of the tube

The band of the meridian of a frame on the surface of the tube with tunnels is immersed in the
manifold, where the frame reads it by the height and the angle.  So the derivative of the angle
along the levels, which is not negative as the angle increases, is nowhere zero.

## Main results

* `FloerAnalysis.Surgery.IsTubeFrame.fderiv_angle_pos`: the derivative is positive.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open FloerAnalysis.Isotopy (bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open FurtherProofs.RationalSurgery

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}

/-- **The angle has positive derivative along the levels of the band.** -/
theorem IsTubeFrame.fderiv_angle_pos (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar oY T φ oX C) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    0 < fderiv ℝ σ p (1, 0) := by
  have hι : Injective (level C ∘ Φ) :=
    Injective.comp (fun x y e => congrArg Prod.fst (h.injective e)) Φ.injective
  have hσ : HasFDerivAt σ (fderiv ℝ σ p) p :=
    (W.contDiff_angle.differentiable (by simp) p).hasFDerivAt
  have hσ' : HasFDerivAt σ (fderiv ℝ σ p) (p.1, p.2) := hσ
  have hd : HasDerivAt (fun s => σ (s, p.2)) (fderiv ℝ σ p (1, 0)) p.1 :=
    hσ'.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  refine lt_of_le_of_ne ?_ fun e => ?_
  · rw [← hd.deriv]
    exact (KnotFloer.SurgeryFormula.strictMono_angle W hι hp).monotone.deriv_nonneg
  -- the reading of the band in the tube
  set P : ℝ × ℝ → ℝ × ℂ := fun r => (a₀ - δ₀ * r.2, (Circle.exp (σ r) : ℂ))
  have hP : DifferentiableAt ℝ P p := by
    have : DifferentiableAt ℝ σ p := hσ.differentiableAt
    simp only [P, Circle.coe_exp]
    fun_prop
  have hP0 : fderiv ℝ P p (1, 0) = 0 := by
    have h1 : HasDerivAt (fun s => P (s, p.2)) (fderiv ℝ P p (1, 0)) p.1 :=
      (show HasFDerivAt P (fderiv ℝ P p) (p.1, p.2) from hP.hasFDerivAt).comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have h2 := (hasDerivAt_const p.1 (a₀ - δ₀ * p.2)).prodMk
      ((hd.ofReal_comp.mul_const Complex.I).cexp)
    rw [h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [P]))]
    simp [← e]
  have hev : (level C ∘ Φ) ∘ F.band F.μ =ᶠ[𝓝 p] T 0 ∘ P := by
    filter_upwards [(isOpen_lt (continuous_snd.abs) continuous_const).mem_nhds hp] with r hr
    exact W.level_band r hr
  have hls : ContMDiff (𝓡 2) (𝓡 3) ∞ (level C) :=
    h.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hd' : HasMFDerivAt (𝓡 2) (𝓡 3) (level C) (Φ (F.band F.μ p))
      ((mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (Φ (F.band F.μ p), 0)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) :=
    (h.isLocalDiffeomorph.mdifferentiable (by simp) _).hasMFDerivAt.comp _
      ((hasMFDerivAt_id (I := 𝓡 2) _).prodMk
        (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ)) (0 : ℝ) _))
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ((level C ∘ Φ) ∘ F.band F.μ) p) := by
    have hb := (F.isBand F.μ).contMDiff.mdifferentiable (by simp) p
    have hΦ := Φ.mdifferentiable (by simp) (F.band F.μ p)
    rw [show (level C ∘ Φ) ∘ F.band F.μ = level C ∘ (Φ ∘ F.band F.μ) from rfl,
      mfderiv_comp p (hls.mdifferentiable (by simp) _) (hΦ.comp p hb), mfderiv_comp p hΦ hb]
    refine Injective.comp (g := mfderiv (𝓡 2) (𝓡 3) (level C) (Φ (F.band F.μ p))) ?_
      (Injective.comp (g := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ (F.band F.μ p))
        ((Φ.isLocalDiffeomorph (F.band F.μ p)).bijective_mfderiv (by simp)).1
        ((F.isBand F.μ).bandDeriv_injective hp))
    rw [hd'.mfderiv]
    exact Injective.comp (g := mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (Φ (F.band F.μ p), 0))
      ((h.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1
      fun x y hxy => congrArg Prod.fst hxy
  have hTs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact T.contMDiff 0
  have hT : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (T 0 ∘ P) p ((1, 0) : ℝ × ℝ) = 0 := by
    rw [mfderiv_comp p (hTs.mdifferentiable (by simp) _) hP.mdifferentiableAt,
      mfderiv_eq_fderiv]
    show mfderiv _ _ (T 0) (P p) (fderiv ℝ P p (1, 0)) = 0
    rw [hP0]
    exact map_zero _
  rw [← hev.mfderiv_eq] at hT
  exact one_ne_zero (α := ℝ) (congrArg Prod.fst (hinj (hT.trans (map_zero _).symm)))

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
