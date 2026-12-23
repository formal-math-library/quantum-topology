/-
Thin bands of germs, and framed curves along every tangle of bands.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.CoreBands
import Canon.Lemmas.Skein.BigonWallExchange.ThinGerm

/-!
# Thin bands and stated tangles

Thin bands of a germ run along the framed curves which follow the germ, and every tangle of bands is
isotopic to one which runs along a stated tangle.

## Main results

* `Published2.Links.StatedTangle.isBandsOf_thinBand`: thin bands of a germ run along its curves.
* `Published2.Links.StatedTangle.exists_represents_left`: framed curves for a tangle of bands.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

/-- The differential of a thin closed band at a point of its core line. -/
theorem mfderiv_thinBand {c : Fin n → ℝ × ℝ → F × ℝ} {i : Fin n}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (c i)) (w t : ℝ) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (thinBand w c i) (t, 0) v : Vec3) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0) (v.1, w * v.2) := by
  have e : widthAffine 0 w (t, 0) = (t, 0) := by simp [widthAffine]
  have h : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (widthAffine 0 w (t, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0)) := by
    rw [e]
    exact (hc.mdifferentiable (by simp) (t, 0)).hasMFDerivAt
  exact DFunLike.congr_fun
    (h.comp (t, 0) (hasFDerivAt_widthAffine 0 w (t, 0)).hasMFDerivAt).mfderiv v

/-- The differential of a thin band with ends at a point of its core line. -/
theorem mfderivWithin_thinBand {a : Fin m → ℝ × ℝ → F × ℝ} {j : Fin m}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ univ)) (w : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (thinBand w a j) bandRect (t, 0) v : Vec3) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) bandRect (t, 0) (v.1, w * v.2) := by
  rw [mfderivWithin_bandRect_eq_strip, mfderivWithin_bandRect_eq_strip,
    mfderivWithin_thinBand_strip ha w ht]
  rfl

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **Thin bands of a germ run along framed curves** which follow the germ. -/
theorem isBandsOf_thinBand {α : Canon.Skein.StatedTangle F}
    {c : Fin α.numLoops → ℝ × ℝ → F × ℝ} {a : Fin α.numArcs → ℝ × ℝ → F × ℝ}
    (hg : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hl : ∀ i t, Follows (α.loop i t) (c i (t, 0)) (loopVel (c i) (t, 0)) (loopAcross (c i) (t, 0)))
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      Follows (α.arc j t) (a j (t, 0)) (bandVel (a j) (t, 0)) (bandAcross (a j) (t, 0)))
    {w : ℝ} (hw : 0 < w)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (thinBand w c) (thinBand w a)) :
    IsBandsOf α (StatedTangle.ofParam hp fun j b => α.state (j, b)) := by
  have key : ∀ {p : FramedPoint F} {z z' : F × ℝ} {u v u' v' : Vec3}, Follows p z u v → z' = z →
      u' = u → v' = w • v → Follows p z' u' v' := by
    rintro p z _ u v _ _ h rfl rfl rfl
    exact ⟨h.1, fun x y e => (mul_pos_iff_of_pos_right hw).1 (h.2 x (y * w) (by rw [e, mul_smul]))⟩
  have hsmul : ∀ f : ℝ × ℝ →L[ℝ] Vec3, f (0, w * 1) = w • f (0, 1) := fun f => by
    rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul]
  refine ⟨_, _, hp, rfl, fun i t => key (hl i t) ?_ ?_ ?_, fun j t ht => key (ha j t ht) ?_ ?_ ?_⟩
  · rw [thinBand_apply, mul_zero]
  · exact (mfderiv_thinBand (hg.closed.1 i) w t (1, 0)).trans (by rw [mul_zero]; rfl)
  · exact (mfderiv_thinBand (hg.closed.1 i) w t (0, 1)).trans (hsmul _)
  · rw [thinBand_apply, mul_zero]
  · exact (mfderivWithin_thinBand (hg.contMDiffOn j) w ht (1, 0)).trans (by rw [mul_zero]; rfl)
  · exact (mfderivWithin_thinBand (hg.contMDiffOn j) w ht (0, 1)).trans (hsmul _)

/-- **Every tangle of bands is isotopic to one which runs along a stated tangle.** -/
theorem exists_represents_left [T2Space F] (T : StatedSurfaceTangle (𝓡∂ 2) F) :
    ∃ α, Represents α T := by
  obtain ⟨n, m, c, a, σ, hp, hB, he⟩ := T.2
  obtain ⟨A, hA0, hA, hent⟩ := exists_entersAcross hp.isTangleGerm_clampArc
  obtain ⟨w₁, hw₁, h₁⟩ := hA.thinIsotopic (L := ℤˣ)
  obtain ⟨w₂, hw₂, h₂⟩ := hA.exists_pos_forall_isTangleParam_thinBand
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hw : 0 < min (min w₁ w₂) (1 / 2) := lt_min (lt_min hw₁ hw₂) (by norm_num)
  obtain ⟨hp₀, i₀⟩ := hp.exists_isotopicB_thinBand_clampArc σ (T := T) (Prod.ext hB he) hw
    (min_le_right _ _)
  have hp₁ := h₂ 1 ho _ hw ((min_le_left _ _).trans (min_le_right _ _))
  have hg := hA.isTangleGerm ho
  have hent' : EntersAcross (thinBand (min (min w₁ w₂) (1 / 2)) (A 1)) := fun j b => by
    have e := mfderivWithin_thinBand (hg.contMDiffOn j) (min (min w₁ w₂) (1 / 2))
      (endTime_mem_Icc b) (1, 0)
    rw [mul_zero] at e
    exact (congrArg (fun v : Vec3 => v.1 0 ≠ 0) e).mpr (hent j b)
  obtain ⟨β, T', hβ, hT', hi⟩ := represents_core hp₁
    (isTallTangle_core (hg.thinBand hw) hent') σ (StatedTangle.ofParam_val hp₁ σ)
  refine ⟨_, β, T', hβ, hT', hi.trans (StatedTangle.IsotopicB.symm (i₀.trans
    (h₁ _ hw ((min_le_left _ _).trans (min_le_left _ _)) σ _ (StatedTangle.ofParam hp₁ σ) ?_
      rfl)))⟩
  rw [hA0]
  rfl

end Published2.Links.StatedTangle
