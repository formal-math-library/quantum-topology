import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Lemmas.Links2.Proofs.Lasagna.RoundUnknot
import Canon.Lemmas.Skein.BallStandard
import Canon.Lemmas.Skein.Kauffman.Basic
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples

/-!
# The round circle and the trivial framed knot

The proofs on ribbon graphs use the framed link `Canon.Skein.RibbonExamples.roundCircle` of `ℝ³`: a
circle in a horizontal plane, framed towards its centre.  The official notion is a trivial framed
knot, `Skein.IsTrivialKnot`: the image of a flat ring under an oriented coordinate ball.  The round
circle thickened along its framing is a flat ring, and a framed link is isotopic to the round circle
exactly when its official version is isotopic to a trivial framed knot.

The official round unknot `Lasagna.roundUnknot` of the 3-sphere carries a vertical field instead.
It comes from a framed link isotopic to the round circle.

## Main results

* `Published2.Links.FramedLink.isotopicB_of_isTrivialKnot`: the trivial framed knots of `ℝ³` are
  isotopic to each other.
* `Published2.Links.FramedLink.classEquiv_roundCircle`: the class of the round circle is that of
  every trivial framed knot.
* `Published2.Links.FramedLink.isIsotopic_roundCircle_iff`: which framed links are isotopic to the
  round circle.
* `Published2.Links.FramedLink.isIsotopic_uprightCircle`,
  `Published2.Links.FramedLink.image_support_uprightCircle`: the round unknot of the 3-sphere.
-/

open Set Function
open scoped Manifold ContDiff
open Canon.Skein.RibbonExamples (Space roundCircle)

noncomputable section

namespace Published2.Links.FramedLink

open _root_.Skein _root_.Skein.OtherBridge

/-- The trivial framed knots of `ℝ³` are isotopic to each other. -/
theorem isotopicB_of_isTrivialKnot {T T' : _root_.Skein.FramedLink (𝓡 3) Space}
    (h : IsTrivialKnot (Manifold.Orientation.euclidean 3) T)
    (h' : IsTrivialKnot (Manifold.Orientation.euclidean 3) T') : T.IsotopicB T' := by
  have key : ∀ {T : _root_.Skein.FramedLink (𝓡 3) Space},
      IsTrivialKnot (Manifold.Orientation.euclidean 3) T →
        ∃ K : _root_.Skein.FramedLink (𝓡 3) Space, (K : Set Space) = standardAnnulus ∧
          T.IsotopicB K := fun {T} h => by
    obtain ⟨φ, hφ, hT⟩ := isTrivialKnot_iff.1 h
    obtain ⟨J, hJ, hJφ⟩ := BallStandard.exists_isSlide_comp_eq hφ
    refine ⟨T.map J, ?_, hJ.2.2.2.1 T⟩
    rw [hJ.coe_map, hT, image_image]
    exact (image_congr fun x hx => hJφ x (standardAnnulus_subset_standardBall hx)).trans
      (image_id' _)
  obtain ⟨K, hK, hTK⟩ := key h
  obtain ⟨K', hK', hTK'⟩ := key h'
  obtain rfl : K = K' := SetLike.coe_injective (hK.trans hK'.symm)
  exact .trans _ _ _ hTK (.symm _ _ hTK')

/-- The scaling of `ℝ³` by `1 / 3`. -/
private def shrink (x : Space) : Space := (1 / 3 : ℝ) • x

private theorem contDiff_shrink : ContDiff ℝ ∞ shrink := by
  unfold shrink
  fun_prop

private theorem fderiv_shrink (x : Space) :
    fderiv ℝ shrink x = (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ Space :=
  ((1 / 3 : ℝ) • ContinuousLinearMap.id ℝ Space).hasFDerivAt.fderiv

private theorem shrink_injective : Injective shrink :=
  smul_right_injective Space (by norm_num : (1 / 3 : ℝ) ≠ 0)

/-- The scaling is an oriented coordinate ball. -/
private theorem isOrientedBall_shrink :
    IsOrientedBall (Manifold.Orientation.euclidean 3) shrink := by
  refine ⟨contDiff_shrink.contMDiff,
    (BallStandard.preserves_iff (contDiff_shrink.differentiable (by simp))).2 fun x => ?_,
    shrink_injective.injOn⟩
  rw [fderiv_shrink]
  have h : ((1 / 3 : ℝ) • ContinuousLinearMap.id ℝ Space).det =
      (1 / 3 : ℝ) ^ Module.finrank ℝ Space * LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space) :=
    LinearMap.det_smul _ _
  rw [h, LinearMap.det_id]
  positivity

/-- The plane band along the round circle: at the distance `a` from the core, towards the centre,
its points run round the circle of radius `1 / 2 - a`. -/
private def roundBand (_ : Fin 1) (p : ℝ × ℝ) : Space :=
  shrink (tiltedBand 0 (p.1, -(6 * p.2)))

/-- The band of width `1 / 6` along the round circle is the standard annulus scaled by `1 / 3`. -/
private theorem thinBand_roundBand : thinBand (1 / 6) roundBand =
    fun (_ : Fin 1) p => shrink (tiltedBand 0 (p.1, -p.2)) := by
  funext i ⟨s, t⟩
  rw [thinBand_apply, roundBand]
  congr 3
  ring

private theorem isBandFamily_roundBand :
    IsBandFamily (𝓡 3) (thinBand (1 / 6) roundBand) := by
  rw [thinBand_roundBand]
  have h1 := (isBandFamily_tiltedBand 0).comp_fibre_of_injOn (ψ := fun _ p => -p.2)
    (fun _ => contDiff_snd.neg) (fun _ _ _ => rfl) (fun _ _ t ht => by rwa [abs_neg])
    (fun _ s t _ => by simp [fderiv_snd]) (fun _ _ => neg_injective.injOn)
  refine h1.comp_of_injOn contDiff_shrink.contMDiff shrink_injective.injOn (fun x _ => ?_)
    fun _ _ => BoundarylessManifold.isInteriorPoint
  rw [mfderiv_eq_fderiv, fderiv_shrink]
  exact shrink_injective

private theorem bandSet_roundBand :
    bandSet (thinBand (1 / 6) roundBand) = shrink '' standardAnnulus := by
  rw [thinBand_roundBand, ← bandSet_tiltedBand_zero]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨_, ⟨i, s, -t, by rwa [abs_neg], rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, -t, by rwa [abs_neg], by simp⟩

/-- The band follows the round circle and its framing. -/
private theorem isGermOf_roundBand : IsGermOf roundCircle roundBand := by
  have hg : IsBandGerm (𝓡 3) roundBand := by
    have := IsBandGerm.thinBand isBandFamily_roundBand.isBandGerm (w := 6) (by norm_num)
    rwa [thinBand_thinBand, one_div, inv_mul_cancel₀ (by norm_num), thinBand_one] at this
  refine ⟨hg, fun i t => (tangentMap_core_eq_iff _ i t _).2 ⟨?_, ?_⟩⟩
  · ext k
    fin_cases k <;>
      simp [roundBand, shrink, tiltedBand, roundCircle, Canon.Skein.RibbonExamples.circleBand,
        Canon.Skein.Closure.cn, Canon.Skein.Closure.sn] <;> ring
  · have h1 : HasDerivAt (fun a => roundBand i (t, a)) (coreWidth (I := 𝓡 3) roundBand i t) 0 := by
      rw [show coreWidth (I := 𝓡 3) roundBand i t = fderiv ℝ (roundBand i) (t, 0) ((0 : ℝ), (1 : ℝ))
        from congrArg (fun φ : ℝ × ℝ →L[ℝ] Space => φ ((0 : ℝ), (1 : ℝ))) mfderiv_eq_fderiv]
      have h2 : DifferentiableAt ℝ (roundBand i) (t, 0) :=
        (contMDiff_iff_contDiff.1 (hg.1 i)).differentiable (by simp) _
      exact h2.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const _ t).prodMk (hasDerivAt_id 0))
    have h2 : (fun a => roundBand i (t, a)) = fun a : ℝ =>
        (!₂[Real.cos (2 * Real.pi * t) / 2, Real.sin (2 * Real.pi * t) / 2, 0] : Space) +
          a • !₂[-Real.cos (2 * Real.pi * t), -Real.sin (2 * Real.pi * t), 0] := by
      funext a
      ext k
      fin_cases k <;> simp [roundBand, shrink, tiltedBand] <;> ring
    rw [h2] at h1
    refine h1.unique ((((hasDerivAt_id (0 : ℝ)).smul_const
      (!₂[-Real.cos (2 * Real.pi * t), -Real.sin (2 * Real.pi * t), 0] : Space)).const_add
        _).congr_deriv (one_smul ℝ _))

/-- The flat ring along the round circle, between the circles of radius `1 / 3` and `2 / 3`. -/
def roundRing : _root_.Skein.FramedLink (𝓡 3) Space := ⟨_, _, _, isBandFamily_roundBand, rfl⟩

/-- The flat ring along the round circle is a trivial framed knot. -/
theorem isTrivialKnot_roundRing : IsTrivialKnot (Manifold.Orientation.euclidean 3) roundRing :=
  isTrivialKnot_iff.2 ⟨shrink, isOrientedBall_shrink, bandSet_roundBand⟩

/-- The isotopy class of the round circle of the proofs is the class of every trivial framed knot of
`ℝ³`. -/
theorem classEquiv_roundCircle {T : _root_.Skein.FramedLink (𝓡 3) Space}
    (h : IsTrivialKnot (Manifold.Orientation.euclidean 3) T) :
    classEquiv (Canon.standardOrientation 3) (by simp) (Canon.LinkClass.mk roundCircle) =
      Quotient.mk (FramedLink.isotopySetoid (𝓡 3) Space) T :=
  ((linkClass_eq_germClass isGermOf_roundBand).trans <| germClass_eq isGermOf_roundBand.1
    (by norm_num) isBandFamily_roundBand roundRing rfl).trans <|
      Quotient.sound (isotopicB_of_isTrivialKnot isTrivialKnot_roundRing h)

/-- **The round circle is the trivial framed knot.**  A framed link of the proofs is isotopic to the
round circle exactly when the official framed link that thickens it is isotopic to a trivial framed
knot. -/
theorem isIsotopic_roundCircle_iff {K : _root_.Skein.FramedLink (𝓡 3) Space}
    {L : Canon.FramedLink (𝓡 3) Space} (h : Thickens K L) :
    L.IsIsotopic roundCircle ↔ ∃ T : _root_.Skein.FramedLink (𝓡 3) Space,
      IsTrivialKnot (Manifold.Orientation.euclidean 3) T ∧ K.IsotopicB T := by
  have key : ∀ {T : _root_.Skein.FramedLink (𝓡 3) Space},
      IsTrivialKnot (Manifold.Orientation.euclidean 3) T →
        (L.IsIsotopic roundCircle ↔ K.IsotopicB T) := fun {T} hT => by
    have h1 := (classEquiv (Canon.standardOrientation 3) (by simp)).injective.eq_iff
      (a := Canon.LinkClass.mk L) (b := Canon.LinkClass.mk roundCircle)
    rw [classEquiv_mk _ _ h, classEquiv_roundCircle hT] at h1
    exact (Quotient.eq.symm.trans h1.symm).trans Quotient.eq
  exact ⟨fun hL => ⟨roundRing, isTrivialKnot_roundRing, (key isTrivialKnot_roundRing).1 hL⟩,
    fun ⟨T, hT, hK⟩ => (key hT).2 hK⟩

open Canon.Skein.RibbonExamples Canon.Skein.Closure in
/-- The circle of radius `1 - u / 2` in the horizontal plane with the framing turned from the
vertical direction towards the centre, as `u` runs from `0` to `1`. -/
private def turningBand (u t : ℝ) : TangentBundle (𝓡 3) Space :=
  framedPoint !₂[(1 - u / 2) * cn t, (1 - u / 2) * sn t, 0] !₂[-(u * cn t), -(u * sn t), 1 - u]

open Canon.Skein.RibbonExamples Canon.Skein.Closure in
private theorem hasDerivAt_turningBand (u t : ℝ) : HasDerivAt (fun s => (turningBand u s).proj)
    !₂[-((2 - u) * Real.pi * sn t), (2 - u) * Real.pi * cn t, 0] t := by
  have h : (fun s => (turningBand u s).proj) = fun s => (2 - u) • (circleBand s).proj := by
    funext s
    ext k
    fin_cases k <;> simp [turningBand, circleBand] <;> ring
  rw [h]
  refine ((hasDerivAt_circleBand t).fun_const_smul (2 - u)).congr_deriv ?_
  ext k
  fin_cases k <;> simp <;> ring

open Canon.Skein.RibbonExamples Canon.Skein.Closure in
private theorem isFramedLinkBand_turningBand {u : ℝ} (hu : u ≤ 1) :
    Canon.IsFramedLinkBand (n := 1) fun _ => turningBand u := by
  refine ⟨fun _ => contMDiff_framedPoint ?_ ?_, fun _ t => ?_,
    fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
  · refine contDiff_euclidean.2 fun j => ?_
    have := contDiff_sn
    have := contDiff_cn
    fin_cases j <;> simp <;> fun_prop
  · refine contDiff_euclidean.2 fun j => ?_
    have := contDiff_sn
    have := contDiff_cn
    fin_cases j <;> simp <;> fun_prop
  · simp only [turningBand, sn_add_one, cn_add_one]
  · have hr : 1 - u / 2 ≠ 0 := by linarith
    have e0 := congrArg (· 0) h
    have e1 := congrArg (· 1) h
    simp [turningBand, framedPoint, hr] at e0 e1
    exact exists_eq_add_int e1 e0
  · show LinearIndependent ℝ (M := Space)
      ![(Canon.curveVelocity (𝓡 3) (fun u' => (turningBand u u').proj) t : Space),
        !₂[-(u * cn t), -(u * sn t), 1 - u]]
    rw [Canon.curveVelocity_eq_deriv, (hasDerivAt_turningBand u t).deriv,
      LinearIndependent.pair_iff]
    intro a b hab
    have e0 := congrArg (fun p : Space => p 0) hab
    have e1 := congrArg (fun p : Space => p 1) hab
    have e2 := congrArg (fun p : Space => p 2) hab
    simp at e0 e1 e2
    have h2 := sn_sq_add_cn_sq t
    have ha : a * ((2 - u) * Real.pi) = 0 := by
      linear_combination (-sn t) * e0 + cn t * e1 - a * ((2 - u) * Real.pi) * h2
    have hb : b * u = 0 := by linear_combination (-cn t) * e0 - sn t * e1 - b * u * h2
    refine ⟨(mul_eq_zero.1 ha).resolve_right (mul_ne_zero (by linarith) Real.pi_ne_zero), ?_⟩
    rcases e2 with e2 | e2
    · exact e2
    · have : u = 1 := by linarith
      simpa [this] using hb

/-- The unit circle of the horizontal plane with the constant vertical field, as a framed link of
the proofs. -/
def uprightCircle : Canon.FramedLink (𝓡 3) Space :=
  ⟨1, fun _ => turningBand 0, isFramedLinkBand_turningBand zero_le_one⟩

private theorem turningBand_one (t : ℝ) :
    turningBand 1 t = Canon.Skein.RibbonExamples.circleBand t := by
  refine congrArg₂ Canon.Skein.RibbonExamples.framedPoint ?_ ?_ <;>
  · ext k
    fin_cases k <;> simp <;> ring

/-- The circle with the vertical field is isotopic to the round circle, which is framed towards its
centre. -/
theorem isIsotopic_uprightCircle : uprightCircle.IsIsotopic roundCircle := by
  refine .rel _ _ ⟨Equiv.refl (Fin 1), fun _ => false,
    fun _ p => turningBand (Real.smoothTransition p.1) p.2, fun _ => ?_,
    fun s => isFramedLinkBand_turningBand (Real.smoothTransition.le_one s),
    fun _ t => congrArg (turningBand · t) Real.smoothTransition.zero,
    fun _ t => (congrArg (turningBand · t) Real.smoothTransition.one).trans (turningBand_one t)⟩
  have h0 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 := Canon.Skein.Closure.contDiff_sn
  have h2 := Canon.Skein.Closure.contDiff_cn
  refine Canon.Skein.RibbonExamples.contMDiff_framedPoint ?_ ?_ <;>
  · refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp <;> fun_prop

/-- The official round unknot of the 3-sphere, as an unoriented framed link, is the image under the
official inverse stereographic projection of a framed link isotopic to the round circle. -/
theorem image_support_uprightCircle :
    tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv '' uprightCircle.support =
      Lasagna.roundUnknot.framing := by
  rw [← RoundUnknot.isMappedTo_flatUnknot.2]
  have h : ∀ (i : Fin Canon.CircleFraming.flatUnknot.numComponents) (t : ℝ),
      RoundUnknot.vector (Canon.CircleFraming.flatUnknot.curve i t)
        (Canon.CircleFraming.flatUnknot.framing i t) = turningBand 0 t := fun i t => by
    rw [show Canon.CircleFraming.flatUnknot.curve i = Canon.HopfPair.horizontalCircle from
      Canon.CircleFraming.curve_unlink_one i]
    refine congrArg₂ Canon.Skein.RibbonExamples.framedPoint ?_ ?_ <;>
    · ext k
      fin_cases k <;> simp [Canon.HopfPair.horizontalCircle, Canon.Skein.Closure.cn,
        Canon.Skein.Closure.sn, Canon.CircleFraming.flatUnknot, Canon.HopfPair.up]
  have h0 : Nonempty (Fin Canon.CircleFraming.flatUnknot.numComponents) := ⟨(0 : Fin 1)⟩
  refine congrArg _ (Set.ext fun v => ?_)
  simp only [Canon.FramedLink.support, mem_iUnion, mem_range]
  constructor
  · rintro ⟨-, t, rfl⟩
    exact ⟨h0.some, t, (h _ t).symm⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨(0 : Fin 1), t, (h i t).symm⟩

end Published2.Links.FramedLink
