/-
Vertically framed tangles over immersed curves: framed curves and bands.
-/
import Canon.Lemmas.Links2.Proofs.Skein.RegularTangle
import Canon.Lemmas.Links2.Proofs.StatedTangle.Existence
import Canon.Lemmas.Links2.Proofs.StatedTangle.VerticalArc
import Canon.Lemmas.Links2.SurfaceTangle.VerticalFraming
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Placement

/-!
# The vertical framing by vectors and by bands

In the proofs the vertical framing of length `δ` along the curves of a tangle consists of vertical
vectors of length `δ`; officially it consists of vertical bands of half-width `δ`.  The vectors are
the velocities across the bands.  When the curves of a stated tangle project to immersed curves of
the surface, both framings give a stated tangle, and the bands of the official one run along the
curves of the other one.

## Main results

* `Published2.Links.StatedTangle.vertStrands_eq`: the vectors are the velocities across the bands.
* `Published2.Links.StatedTangle.isBandsOf_ofCurves`: the stated tangles with the vertical framing.
-/

noncomputable section

open Set Export Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel Published2.SurfaceTangle
open Published2.Links.RegularTangle (contMDiff_loopShadow contDiff_loopHeight contMDiffOn_arcShadow
  contDiffOn_arcHeight)
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The closed components of a tangle without their framing. -/
abbrev loopPoint (T : Tangle F) (i : Fin T.numLoops) (t : ℝ) : F × ℝ := (T.loop i t).proj

/-- The arcs of a tangle without their framing. -/
abbrev arcPoint (T : Tangle F) (j : Fin T.numArcs) (t : ℝ) : F × ℝ := (T.arc j t).proj

/-- The vertical band over an arc is smooth. -/
theorem contMDiffOn_verticalFraming (T : Tangle F) (r : ℝ) (j : Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (verticalFraming (arcPoint T) r j)
      (Icc 0 1 ×ˢ univ) :=
  contMDiffOn_curve_height (D := Icc 0 1) (ζ := fun p => (arcPoint T j p.1).2 + r * p.2)
    (fun _ hp => hp.1) (contMDiffOn_arcShadow j) (((contDiffOn_arcHeight j).comp (t := Icc 0 1)
      contDiff_fst.contDiffOn fun _ hp => hp.1).add (contDiff_const.mul contDiff_snd).contDiffOn)

/-- The velocity across the vertical band over a closed component. -/
theorem loopAcross_verticalFraming (T : Tangle F) (r : ℝ) (i : Fin T.numLoops) (t : ℝ) :
    loopAcross (verticalFraming (loopPoint T) r i) (t, 0) = (0, r) := by
  refine (DFunLike.congr_fun (mfderiv_verticalBand r
    ((contMDiff_loopShadow i).mdifferentiable (by simp) t)
    ((contDiff_loopHeight i).differentiable (by simp) t)) ((0 : ℝ), (1 : ℝ))).trans ?_
  refine Prod.ext (map_zero (mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun t => (loopPoint T i t).1) t)) ?_
  show deriv _ t * 0 + r * 1 = r
  ring

/-- The velocity across the vertical band over an arc. -/
theorem bandAcross_verticalFraming (T : Tangle F) (r : ℝ) (j : Fin T.numArcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    bandAcross (verticalFraming (arcPoint T) r j) (t, 0) = (0, r) := by
  rw [bandAcross_of_vertical (contMDiffOn_verticalFraming T r j) ht fun _ => rfl]
  ext <;> simp [verticalFraming, verticalBand]

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The middle curves of vertical bands. -/
theorem verticalFraming_zero {n : ℕ} (k : Fin n → ℝ → F × ℝ) (r : ℝ) (i : Fin n) (t : ℝ) :
    verticalFraming k r i (t, 0) = k i t :=
  Prod.ext rfl (by simp [verticalFraming, verticalBand])

/-- **The vertical framing of length `δ`** along the curves of a tangle, as it is used in the
proofs, consists of the velocities across the official vertical bands of half-width `δ`. -/
theorem vertStrands_eq (T : Tangle F) (δ : ℝ) :
    (∀ i t, T.vertStrands δ (.inl i) t = loopCurve (verticalFraming (loopPoint T) δ i) t) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
        T.vertStrands δ (.inr j) t = arcCurve (verticalFraming (arcPoint T) δ j) t :=
  ⟨fun i t => Canon.Skein.framedPoint_ext (verticalFraming_zero (loopPoint T) δ i t).symm
    (loopAcross_verticalFraming T δ i t).symm, fun j t ht => Canon.Skein.framedPoint_ext
      (verticalFraming_zero (arcPoint T) δ j t).symm (bandAcross_verticalFraming T δ j ht).symm⟩

/-- The vertical bands over the curves of a tangle with immersed projection form a germ. -/
theorem isTangleGerm_verticalFraming {T : Tangle F} (hT : T.HasImmersedShadow) :
    IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) (verticalFraming (loopPoint T) 1)
      (verticalFraming (arcPoint T) 1) := by
  have h := T.isTangleBand
  have hb {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) : ∃ b, endTime b = t := by
    rcases ht with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  refine ⟨⟨fun i => ?_, fun i s t => ?_, fun i s => ?_, fun i j s s' e => ?_, fun i s => ?_⟩,
    contMDiffOn_verticalFraming T 1, fun j t ht => ?_, fun j j' t ht t' ht' e => ?_,
    fun i s j t ht e => ?_, fun j t ht s => ?_, fun j t ht s => ⟨rfl, ?_⟩, fun j t ht => ?_,
    fun j j' t ht t' ht' e e' => ?_⟩
  · exact contMDiff_verticalBand (contMDiff_loopShadow i) (contDiff_loopHeight i) 1
  · exact congrArg (fun p : FramedPoint F => (p.proj.1, p.proj.2 + 1 * t)) (h.loops.periodic i s)
  · exact mfderiv_verticalBand_injective one_ne_zero
      ((contMDiff_loopShadow i).mdifferentiable (by simp) s)
      ((contDiff_loopHeight i).differentiable (by simp) s)
      fun h0 => hT.loop i s (DFunLike.congr_fun h0 (1 : ℝ))
  · rw [verticalFraming_zero, verticalFraming_zero] at e
    exact h.loops.injective i j s s' e
  · rw [verticalFraming_zero]
    exact Height.mem_interior_prod_real_iff.2 (h.loop_interior i s)
  · have hζ : HasFDerivWithinAt (fun q : ℝ × ℝ => (T.arc j q.1).height + 1 * q.2)
        ((fderivWithin ℝ (fun t => (T.arc j t).height) (Icc 0 1) t).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) :=
      (((contDiffOn_arcHeight j).differentiableOn (by simp) t ht).hasFDerivWithinAt.comp
        (g := fun t => (T.arc j t).height) (t, 0) hasFDerivWithinAt_fst fun _ hp => hp.1).add
          (hasFDerivWithinAt_snd.const_mul (1 : ℝ))
    have hd := hasMFDerivWithinAt_curve_height (I := 𝓡∂ 2) (p := (t, 0)) (fun _ hp => hp.1)
      ((contMDiffOn_arcShadow j).mdifferentiableOn (by simp) t ht).hasMFDerivWithinAt hζ
    have hu : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ univ : Set (ℝ × ℝ)) :=
      ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).uniqueMDiffOn
    have e := hd.mfderivWithin (hu (t, 0) ⟨ht, mem_univ _⟩)
    change Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel
      (fun q : ℝ × ℝ => (arcShadow T j q.1, (T.arc j q.1).height + 1 * q.2)) _ _)
    rw [e]
    exact injective_prod_comp_fst _ _ (fun h0 => hT.arc j t ht (DFunLike.congr_fun h0 (1 : ℝ)))
      (by simp)
  · rw [verticalFraming_zero, verticalFraming_zero] at e
    exact h.injective j j' t ht t' ht' e
  · rw [verticalFraming_zero, verticalFraming_zero] at e
    exact h.disjoint i j s t ht e
  · rw [TangleStack.mem_boundary_prod_real_iff]
    refine ⟨fun hbd => ?_, fun h01 => ?_⟩
    · obtain ⟨b, rfl⟩ := T.mem_endTimes_of_boundary j ht hbd
      cases b
      exacts [Or.inl rfl, Or.inr rfl]
    · obtain ⟨b, rfl⟩ := hb h01
      exact h.end_boundary j b
  · obtain ⟨b, rfl⟩ := hb ht
    exact h.end_boundary j b
  · simp [verticalFraming, verticalBand]
  · rw [verticalFraming_zero, verticalFraming_zero] at e e'
    obtain ⟨b, rfl⟩ := hb ht
    obtain ⟨b', rfl⟩ := hb ht'
    by_contra hne
    refine h.heights_ne (j, b) (j', b') (fun e => hne ?_) ?_ e'
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact ⟨rfl, rfl⟩
    · exact e.ge (mem_connectedComponentIn (h.end_boundary j' b'))

/-- **Stated tangles with the vertical framing.**  Let the curves of the stated tangle `α` project
to immersed curves of the surface.  Then the official vertical bands over these curves form a stated
tangle for some half-width `r`.  For every such half-width they run along the stated tangle of the
proofs with the vertical framing of any length `δ`, and the ends have the same states. -/
theorem isBandsOf_ofCurves [T2Space F] {α : Canon.Skein.StatedTangle F}
    (hα : α.HasImmersedShadow) {δ : ℝ} (hδ : 0 < δ) :
    (∃ r > 0, IsPresentation (𝓡∂ 2) (verticalFraming (loopPoint α.toTangle) r)
      (verticalFraming (arcPoint α.toTangle) r)) ∧
    ∀ r > 0, ∀ h : IsPresentation (𝓡∂ 2) (verticalFraming (loopPoint α.toTangle) r)
        (verticalFraming (arcPoint α.toTangle) r),
      IsBandsOf ⟨hα.verticalized hδ, α.state⟩ (ofCurves h fun j b => α.state (j, b)) := by
  refine ⟨?_, fun r hr h => ?_⟩
  · obtain ⟨r, hr, h⟩ := (isTangleGerm_verticalFraming hα).isTangleGermFamily_const
      |>.exists_pos_forall_isTangleParam_thinBand
    have h1 := h 0 (left_mem_Icc.2 zero_le_one) r hr le_rfl
    rw [thinBand_verticalFraming, thinBand_verticalFraming, mul_one] at h1
    exact ⟨r, hr, h1⟩
  · have e : ((0, δ) : Vec3) = (δ / r) • (0, r) := by
      rw [Prod.smul_mk, smul_zero, smul_eq_mul, div_mul_cancel₀ _ hr.ne']
    refine ⟨_, _, h, rfl, fun i t => ?_, fun j t ht => ?_⟩
    · refine follows_of_smul (div_pos hδ hr)
        (verticalFraming_zero (loopPoint α.toTangle) r i t).symm ?_
        (linearIndependent_pair_of_injective (v := (1, 0)) (w := (0, 1))
          (h.1.1.2.2.1 i t 0 (by simp)) (by simp))
      rw [loopAcross_verticalFraming]
      exact e
    · refine follows_of_smul (div_pos hδ hr)
        (verticalFraming_zero (arcPoint α.toTangle) r j t).symm ?_
        (linearIndependent_pair_of_injective (v := (1, 0)) (w := (0, 1))
          (h.1.2.2.1 j (t, 0) ⟨ht, by norm_num, zero_le_one⟩) (by simp))
      rw [bandAcross_verticalFraming _ _ _ ht]
      exact e

end Published2.Links.StatedTangle
