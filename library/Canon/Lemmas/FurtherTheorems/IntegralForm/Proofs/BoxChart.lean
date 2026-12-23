/-
Coordinates of a half space in the cylinder over a surface which reach the upper end over a window.
-/
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.BoxPlane
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.PositiveEmbedding
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingChart
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.LegChart

/-!
# A box in the cylinder over a surface

Coordinates of a surface and levels of the half plane `y ≤ 2` give coordinates of a half space in
the cylinder over the surface.  With the levels of `BoxPlane.lean` they reach the outgoing end over
a window, where they are its collar, and elsewhere they end before it.  They reverse the
orientation, as the levels go down.

## Main definitions

* `FurtherTheorems.IntegralForm.boxMap e θ lev`: the coordinates.

## Main results

* `FurtherTheorems.IntegralForm.boxMap_isChart`: the chart of the box in a 3-manifold.
-/

noncomputable section

open BordismB Function Set Module Filter
open Canon.Skein.LineKink (Space)
open GilmerMasbaum FurtherNotions.PointAction
open WRT (BandedPoints PointFilling)
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.IntegralForm

/-- The coordinates of the half space `y ≤ 2` in the cylinder over a surface given by coordinates
`e` of the surface and levels `lev` of the plane. -/
def boxMap {F : ClosedOrientedManifold 2} (e : EuclideanSpace ℝ (Fin 2) → F.carrier) (θ : ℝ → ℝ)
    (lev : ℝ × ℝ → ℝ) (q : Space) : (cylinder F).carrier :=
  (cylinderDiffeomorph F).symm
    (projIcc 0 1 zero_le_one (θ (lev (q 0, q 1))), e !₂[16 * q 0, q 2])

section Cylinder

variable {F : ClosedOrientedManifold 2} {e : EuclideanSpace ℝ (Fin 2) → F.carrier} {θ g : ℝ → ℝ}
  {u v : ℝ}

/-- The level and the point of the surface of a point of the box. -/
theorem cylinderDiffeomorph_boxMap {lev : ℝ × ℝ → ℝ} {q : Space}
    (h : θ (lev (q 0, q 1)) ∈ Icc (0 : ℝ) 1) :
    ((cylinderDiffeomorph F (boxMap e θ lev q)).1 : ℝ) = θ (lev (q 0, q 1)) ∧
      (cylinderDiffeomorph F (boxMap e θ lev q)).2 = e !₂[16 * q 0, q 2] := by
  rw [boxMap, Diffeomorph.apply_symm_apply]
  exact ⟨congrArg Subtype.val (projIcc_of_mem zero_le_one h), rfl⟩

/-- The levels of the half space. -/
theorem level_mem_Ioc (hθ : IsPictureLevels θ 1) (hgb : ∀ y, |g y| < 11) (huv : u ≤ v)
    {w : ℝ × ℝ} (hw : w.2 ≤ 2) :
    θ (boxLevel g u v w) ∈ Ioc (0 : ℝ) 1 ∧ (w.2 < 2 → θ (boxLevel g u v w) < 1) := by
  obtain ⟨h1, h0, hanti, hmem⟩ := hθ.bounds
  obtain ⟨⟨ha, hb⟩, hc⟩ := boxLevel_mem hgb huv hw
  have hm : boxLevel g u v w ∈ Icc (-24 : ℝ) 24 := ⟨ha, by linarith⟩
  refine ⟨⟨?_, (hmem _ hm).2⟩, fun h => ?_⟩
  · rw [← h0]
    exact hanti hm (right_mem_Icc.2 (by norm_num)) (by linarith)
  · rw [← h1]
    exact hanti (left_mem_Icc.2 (by norm_num)) hm (hc (.inl h))

/-- The inverse of the logistic function. -/
theorem sigmoid_log_sub_log {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.sigmoid (Real.log t - Real.log (1 - t)) = t := by
  have h1 : 0 < 1 - t := sub_pos.2 ht.2
  rw [Real.sigmoid_def, neg_sub, Real.exp_sub, Real.exp_log h1, Real.exp_log ht.1]
  have := ht.1.ne'
  field_simp
  ring

/-- The coordinates of the box reverse the orientation. -/
theorem preservesAt_boxMap (hθ : IsPictureLevels θ 1) (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ y, 0 < deriv g y) (hgb : ∀ y, |g y| < 11) (huv : u ≤ v)
    (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e)
    (heo : (Manifold.Orientation.euclidean 2).Preserves F.orientation e) {q : Space}
    (hq : q 1 < 2) :
    (Manifold.Orientation.euclidean 3).PreservesAt (-(cylinder F).orientation)
      (boxMap e θ (boxLevel g u v)) q := by
  set T : Space → ℝ := fun p => θ (boxLevel g u v (p 0, p 1)) with hT
  set l : Space → ℝ := fun p => Real.log (T p) - Real.log (1 - T p) with hl
  set L : Space → Space := fun p => !₂[3 + 24 * p 0, 7 / 2 - l p, p 2 + 1 / 2] with hL
  have hcoord : ∀ (k : Fin 3) (p : Space), HasFDerivAt (fun p : Space => p k)
      (EuclideanSpace.proj k : Space →L[ℝ] ℝ) p := fun k _ =>
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasFDerivAt
  have hmem : ∀ p : Space, p 1 < 2 → T p ∈ Ioo (0 : ℝ) 1 := fun p hp =>
    have h := level_mem_Ioc (w := (p 0, p 1)) hθ hgb huv hp.le
    ⟨h.1.1, h.2 hp⟩
  have hTs : ContDiff ℝ ∞ T := hθ.smooth.comp ((contDiff_boxLevel hg).comp
    ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff.prodMk
      (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff))
  have hls : ContDiffAt ℝ ∞ l q := (hTs.contDiffAt.log (hmem q hq).1.ne').sub
    ((contDiffAt_const.sub hTs.contDiffAt).log (sub_pos.2 (hmem q hq).2).ne')
  have hld := (hls.differentiableAt (by simp)).hasFDerivAt
  have hLs : ContDiffAt ℝ ∞ L q := contDiffAt_euclidean.2 fun i => by
    fin_cases i
    exacts [contDiffAt_const.add (contDiffAt_const.mul
      (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt),
      contDiffAt_const.sub hls,
      (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt.add contDiffAt_const]
  have hpos : 0 < fderiv ℝ l q (EuclideanSpace.single 1 (1 : ℝ)) := by
    have hm := (boxLevel_mem (g := g) (w := (q 0, q 1)) hgb huv hq.le).1
    have hb : HasDerivAt (fun y => boxLevel g u v (q 0, y))
        (deriv (fun y => boxLevel g u v (q 0, y)) (q 1)) (q 1) :=
      (((contDiff_boxLevel hg).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) (q 1)).hasDerivAt
    have hc := (hθ.smooth.differentiable (by simp) (boxLevel g u v (q 0, q 1))).hasDerivAt.comp
      (q 1) hb
    have hc0 := mul_pos_of_neg_of_neg (hθ.deriv_neg (boxLevel g u v (q 0, q 1)) ⟨hm.1, by
      linarith [hm.2]⟩) (deriv_boxLevel_neg hg hg' hgb huv (q 0) (q 1))
    have h1 := (hc.log (hmem q hq).1.ne').sub ((hc.const_sub 1).log (sub_pos.2 (hmem q hq).2).ne')
    have h2 : HasDerivAt (fun y : ℝ => q + (y - q 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (q 1) := by
      simpa using (((hasDerivAt_id (q 1)).sub_const (q 1)).smul_const
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add q
    have h3 := hld.comp_hasDerivAt_of_eq (q 1) h2 (by simp)
    rw [h3.unique (h1.congr_of_eventuallyEq (.of_forall fun y => by simp [hl, hT])), neg_div,
      sub_neg_eq_add]
    exact add_pos (div_pos hc0 (hmem q hq).1) (div_pos hc0 (sub_pos.2 (hmem q hq).2))
  have hdet : (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.Orientation.euclidean 3)
      L q := by
    refine Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg ?_
    have hd : ∀ v : Space, fderiv ℝ L q v = !₂[24 * v 0, -fderiv ℝ l q v, v 2] := fun v => by
      have h := (hLs.differentiableAt (by simp)).hasFDerivAt
      have hi : ∀ (k : Fin 3) (D : Space →L[ℝ] ℝ), HasFDerivAt (fun z => L z k) D q →
          fderiv ℝ L q v k = D v := fun k D hD =>
        congrArg (fun T : Space →L[ℝ] ℝ => T v)
          (((EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasFDerivAt.comp q h).unique hD)
      ext k
      fin_cases k
      · exact hi 0 _ (((hcoord 0 q).const_mul 24).const_add 3)
      · exact hi 1 _ (hld.const_sub _)
      · exact hi 2 _ ((hcoord 2 q).add_const _)
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, hd]
    linarith
  have heq : spotMap e ∘ L =ᶠ[𝓝 q] boxMap e θ (boxLevel g u v) := by
    filter_upwards [(EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).continuous.continuousAt
      |>.eventually_lt continuousAt_const hq] with p hp
    obtain ⟨s1, s2⟩ := cylinderDiffeomorph_spotMap (e := e) (L p)
    obtain ⟨b1, b2⟩ := cylinderDiffeomorph_boxMap (e := e) (Ioo_subset_Icc_self (hmem p hp))
    refine cylinder_ext (s1.trans (Eq.trans ?_ b1.symm)) (s2.trans (Eq.trans ?_ b2.symm))
    · exact (congrArg Real.sigmoid (sub_sub_cancel _ _)).trans (sigmoid_log_sub_log (hmem p hp))
    · refine congrArg (fun w => e (WithLp.toLp 2 w)) ?_
      ext k
      fin_cases k
      · change (3 + 24 * p 0 - 3) / (3 / 2) = 16 * p 0
        ring
      · exact add_sub_cancel_right _ _
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ heq
  exact Manifold.Orientation.PreservesAt.comp (preserves_spotMap he heo _).neg hdet
    ((contMDiff_spotMap he).mdifferentiable (by simp) _)
    (hLs.contMDiffAt.mdifferentiableAt (by simp))

end Cylinder

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- **The chart of the box.** -/
theorem boxMap_isChart {θ : ℝ → ℝ} (hθ : IsPictureLevels θ 1) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y) (hgb : ∀ y, |g y| < 11) {u v : ℝ}
    (huv : u ≤ v) {e : EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e) (hei : Injective e)
    (heo : (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation e)
    (G : PointFilling P) {X : ExtendedBordismB G.1.1 S}
    {j₁ : G.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → X.toBordismB.carrier}
    (hj : G.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      X j₁ j₂) :
    ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ (fun q => j₂ (boxMap e θ (boxLevel g u v) q)) {q | q 1 ≤ 2} ∧
    InjOn (fun q => j₂ (boxMap e θ (boxLevel g u v) q)) {q | q 1 ≤ 2} ∧
    (∀ q : Space, q 1 < 2 → (𝓡∂ 3).IsInteriorPoint (j₂ (boxMap e θ (boxLevel g u v) q))) ∧
    (∀ q : Space, q 1 < 2 → (Manifold.Orientation.euclidean 3).PreservesAt
      X.reverse.toBordismB.orientation (fun q => j₂ (boxMap e θ (boxLevel g u v) q)) q) ∧
    (∀ q : Space, q 1 < 2 → ∀ h : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 1)) = 3,
      Canon.IsPositiveFrame (X.reverse.toBordismB.toOther.orientation.orient
          (j₂ (boxMap e θ (boxLevel g u v) q))) fun l =>
        Canon.differential (N := X.reverse.toBordismB.toOther.carrier) (𝓡 3) (Canon.collarModel 2)
          (fun q => j₂ (boxMap e θ (boxLevel g u v) q)) q
          (EuclideanSpace.single (Fin.cast h l) (1 : ℝ))) ∧
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧ ∀ q : Space, u < q 0 → q 0 < v → 2 - d < q 1 → q 1 ≤ 2 →
      j₂ (boxMap e θ (boxLevel g u v) q) =
        X.reverse.toBordismB.inCollar (Manifold.halfLineMk (2 - q 1), e !₂[16 * q 0, q 2]) := by
  have hlev := fun {q : Space} (hq : q 1 ≤ 2) =>
    level_mem_Ioc (w := (q 0, q 1)) hθ hgb huv hq
  have hcoord : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : Space => p k := fun k =>
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).contDiff
  have hbox : ContMDiffOn (𝓡 3) (𝓡∂ (2 + 1)) ∞ (boxMap e θ (boxLevel g u v)) {q | q 1 ≤ 2} := by
    refine (cylinderDiffeomorph S.surface).symm.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk
      (contMDiffOn_projIcc.comp (hθ.smooth.comp ((contDiff_boxLevel hg).comp
        ((hcoord 0).prodMk (hcoord 1)))).contMDiff.contMDiffOn
          fun q hq => Ioc_subset_Icc_self (hlev hq).1) ?_)
    refine (he.comp (contDiff_euclidean.2 fun i => ?_).contMDiff).contMDiffOn
    fin_cases i
    exacts [contDiff_const.mul (hcoord 0), hcoord 2]
  have hcyl := fun {q : Space} (hq : q 1 ≤ 2) =>
    cylinderDiffeomorph_boxMap (e := e) (Ioc_subset_Icc_self (hlev hq).1)
  have hseam : ∀ q : Space, q 1 ≤ 2 → boxMap e θ (boxLevel g u v) q ∉
      (cylinder S.surface).inCollar '' {p | p.1.1 0 = 0} := fun q hq h => by
    rw [mem_inCollar_image_iff_of_cylinder (cylinder S.surface) (cylinderDiffeomorph S.surface)
      (fun _ => rfl), (hcyl hq).1] at h
    exact (hlev hq).1.1.ne' h
  have hloc := fun (q : Space) (hq : q 1 ≤ 2) => hj.1.2.2.2.2.1 _ (hseam q hq)
  have hbq := fun {q : Space} (hq : q 1 < 2) => (hbox.contMDiffAt
    (((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).continuous.continuousAt
      |>.eventually_lt continuousAt_const hq).mono fun p hp => hp.le)).mdifferentiableAt (by simp)
  have hjq := hj.1.contMDiff_right.mdifferentiable (by simp)
  have hpres : ∀ q : Space, q 1 < 2 → (Manifold.Orientation.euclidean 3).PreservesAt
      X.reverse.toBordismB.orientation (j₂ ∘ boxMap e θ (boxLevel g u v)) q := fun q hq =>
    (hloc q hq.le).2.neg.comp (preservesAt_boxMap hθ hg hg' hgb huv he heo hq) (hjq _) (hbq hq)
  refine ⟨hj.1.contMDiff_right.comp_contMDiffOn hbox, fun q hq q' hq' h => ?_, fun q hq => ?_,
    hpres, fun q hq h => ?_, ?_⟩
  · have h := hj.1.injective_right h
    have h0 := congrArg (cylinderDiffeomorph S.surface) h
    have h1 := (hcyl hq).1.symm.trans ((congrArg (fun z => (z.1 : ℝ)) h0).trans (hcyl hq').1)
    have h2 := hei ((hcyl hq).2.symm.trans ((congrArg Prod.snd h0).trans (hcyl hq').2))
    have e0 : 16 * q 0 = 16 * q' 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h2
    have e2 : q 2 = q' 2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h2
    have hm := fun {q : Space} (hq : q 1 ≤ 2) =>
      (boxLevel_mem (g := g) (w := (q 0, q 1)) hgb huv hq).1
    have h3 := hθ.bounds.2.2.1.injOn ⟨(hm hq).1, by linarith [(hm hq).2]⟩
      ⟨(hm hq').1, by linarith [(hm hq').2]⟩ h1
    have e0 : q 0 = q' 0 := by linarith
    have e1 : q 1 = q' 1 := (strictAnti_of_deriv_neg fun y =>
      deriv_boxLevel_neg hg hg' hgb huv (q 0) y).injective (by rw [h3, e0])
    ext k
    fin_cases k
    exacts [e0, e1, e2]
  · exact ((hloc q hq.le).1.isInteriorPoint_iff (by simp)).1 (isInteriorPoint_of_level
      ((hcyl hq.le).1 ▸ ⟨(hlev hq.le).1.1, (hlev hq.le).2 hq⟩))
  · exact (isPositiveFrame_single_iff h _).2 (Manifold.Orientation.PreservesAt.comp
      ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2
        X.reverse.toBordismB.isOrientationPreserving_toOtherDiffeomorph _) (hpres q hq)
      (X.reverse.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) _)
      ((hjq _).comp q (hbq hq)))
  · obtain ⟨δ, hδ, hedge⟩ := hθ.edges
    obtain ⟨ε, hε, hout⟩ := hj.1.exists_outCollar
    refine ⟨min (1 / 2) (min δ ε), by positivity, min_le_left _ _, fun q hu hv hd hq => ?_⟩
    have hs := lt_min_iff.1 (show 2 - q 1 < min (1 / 2) (min δ ε) by linarith)
    have hs' := lt_min_iff.1 hs.2
    have hh : Manifold.halfLineCoord (Manifold.halfLineMk (2 - q 1)) = 2 - q 1 :=
      Manifold.halfLineCoord_mk_of_nonneg (by linarith)
    refine (congrArg j₂ (cylinder_ext (y := (cylinder S.surface).outCollar
      (Manifold.halfLineMk (2 - q 1), e !₂[16 * q 0, q 2])) ((hcyl hq).1.trans ?_)
        (hcyl hq).2)).trans (hout _ (hh.trans_lt hs'.2))
    rw [boxLevel_of_mem (by linarith [hs.1]) ⟨hu.le, hv.le⟩]
    have h1 := (hedge (2 - q 1) ⟨by linarith, hs'.1.le⟩).1
    rw [one_mul, show -24 + (2 - q 1) = -22 - q 1 by ring] at h1
    exact h1.trans ((cylinderOutCollar_fst _).trans (by rw [hh])).symm

end FurtherTheorems.IntegralForm

end
