import Canon.Bridge.Proofs.Skein.Thickening
import Canon.Lemmas.Links2.Proofs.FramedLink.Operations
import Canon.Lemmas.Links2.Proofs.FramedLink.RoundCircle
import Canon.Lemmas.Skein.ProjectiveSpace.Meridian
import Canon.Other.Proofs.Lemmas.Skein.PlanarCircle
import Canon.Other.Proofs.Skein.Torus.Orientation

/-!
# A horizontal circle and the trivial framed knot

The proofs use the unit circle at the height `h` of the thickened plane `ℝ² × (0, 1)`, with the
vertical field as its framing.  The official notion is a trivial framed knot,
`Skein.IsTrivialKnot`: the image of a flat ring under an oriented coordinate ball.  A framed link of
the thickened plane is isotopic to the horizontal circle exactly when its official version is
isotopic to a trivial framed knot, for every height and for both orientations.

## Main results

* `Published2.Links.FramedLink.isTrivialKnot_iff_bijective`,
  `Published2.Links.FramedLink.isTrivialKnot_iff_of_diffeomorph`: whether a framed knot is trivial
  does not depend on the orientation and is kept by diffeomorphisms.
* `Published2.Links.FramedLink.classEquiv_circleKnot`: the class of the horizontal circle is that of
  every trivial framed knot.
* `Published2.Links.FramedLink.isIsotopic_circleKnot_iff`: which framed links are isotopic to the
  horizontal circle.
-/

open Set Function
open scoped Manifold ContDiff
open Canon.Skein.PlanarCircle (Space planeModel circleKnot circleBand)
open Canon.Skein.RibbonExamples (roundCircle)

noncomputable section

namespace Published2.Links.FramedLink

open _root_.Skein _root_.Skein.OtherBridge
open Published2.FramedLinks (pushforward)

section Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [T2Space N]

/-- A framed knot is trivial when it is the image of the flat ring under a smooth map of `ℝ³` with
bijective differentials that is injective on the standard ball.  So whether it is trivial does not
depend on the orientation. -/
theorem isTrivialKnot_iff_bijective {o : Manifold.Orientation I M}
    {T : _root_.Skein.FramedLink I M} : IsTrivialKnot o T ↔
      ∃ φ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff (𝓡 3) I ∞ φ ∧
        (∀ x, Bijective (mfderiv (𝓡 3) I φ x)) ∧ InjOn φ standardBall ∧
          (T : Set M) = φ '' standardAnnulus := by
  constructor
  · intro h
    obtain ⟨φ, hφ, hT⟩ := isTrivialKnot_iff.1 h
    exact ⟨φ, hφ.1, fun x => ⟨injective_mfderiv_of_preserves hφ.2.1 x,
      surjective_mfderiv_of_preserves hφ.2.1 x⟩, hφ.2.2, hT⟩
  · rintro ⟨φ, hφ, hd, hi, hT⟩
    exact isTrivialUnion_empty_iff.1 (isTrivialUnion_of_bijective_mfderiv hφ hd hi (by simp)
      (by rw [hT, FramedLink.coe_empty, Set.empty_union]))

omit [IsManifold I ∞ M] [T2Space M] [IsManifold J ∞ N] [T2Space N] in
private theorem bijective_mfderiv (e : M ≃ₘ^∞⟮I, J⟯ N) (x : M) : Bijective (mfderiv I J e x) :=
  ((e.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective

private theorem isTrivialKnot_image {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N}
    (e : M ≃ₘ^∞⟮I, J⟯ N) {T : _root_.Skein.FramedLink I M} {T' : _root_.Skein.FramedLink J N}
    (h : (T' : Set N) = e '' T) (hT : IsTrivialKnot o T) : IsTrivialKnot o' T' := by
  obtain ⟨φ, hφ, hd, hi, hT⟩ := isTrivialKnot_iff_bijective.1 hT
  refine isTrivialKnot_iff_bijective.2 ⟨e ∘ φ, e.contMDiff.comp hφ, fun x => ?_,
    e.injective.comp_injOn hi, by rw [h, hT, image_comp]⟩
  rw [mfderiv_comp x (e.contMDiff.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))]
  exact (bijective_mfderiv e _).comp (hd x)

/-- A diffeomorphism carries the trivial framed knots to the trivial framed knots, whatever the
orientations. -/
theorem isTrivialKnot_iff_of_diffeomorph (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation J N) (e : M ≃ₘ^∞⟮I, J⟯ N) {T : _root_.Skein.FramedLink I M}
    {T' : _root_.Skein.FramedLink J N} (h : (T' : Set N) = e '' T) :
    IsTrivialKnot o T ↔ IsTrivialKnot o' T' :=
  ⟨isTrivialKnot_image e h, isTrivialKnot_image e.symm (by
    rw [h, image_image]
    exact ((image_congr fun x _ => e.symm_apply_apply x).trans (image_id' _)).symm)⟩

end Trivial

variable (h : Canon.openUnitInterval)

/-- The change of height from the line to the unit interval which has the value `h` and the
derivative `1` at `0`. -/
private def heightAt (z : ℝ) : Canon.openUnitInterval :=
  unitHeight (z / (h * (1 - h)) + lineHeight h)

private theorem heightAt_zero : heightAt h 0 = h := by
  rw [heightAt, zero_div, zero_add, unitHeight_lineHeight]

private theorem slope_pos : 0 < (h : ℝ) * (1 - h) := mul_pos h.2.1 (sub_pos.2 h.2.2)

private theorem contMDiff_heightAt : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (heightAt h) :=
  contMDiff_unitHeight.comp ((contDiff_id.div_const _).add contDiff_const).contMDiff

private theorem mfderiv_heightAt :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (heightAt h) 0 = ContinuousLinearMap.id ℝ ℝ := by
  have h1 : HasDerivAt (fun z => Real.sigmoid (z / (h * (1 - h)) + lineHeight h)) 1 0 := by
    have h2 : Real.sigmoid (0 / (h * (1 - h)) + lineHeight h) = h :=
      congrArg Subtype.val (heightAt_zero h)
    have h3 := (Real.hasDerivAt_sigmoid (0 / (h * (1 - h)) + lineHeight h)).comp (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).div_const (h * (1 - h) : ℝ)).add_const (lineHeight h))
    rw [h2, mul_one_div_cancel (slope_pos h).ne'] at h3
    exact h3
  have h4 := mfderiv_comp (I' := 𝓘(ℝ)) (0 : ℝ)
    ((contMDiff_subtype_val (I := 𝓘(ℝ)) (U := Canon.openUnitInterval) (n := 1)).mdifferentiableAt
      (x := heightAt h 0) one_ne_zero) ((contMDiff_heightAt h).mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at h4
  exact h4.symm.trans (h1.hasFDerivAt.hasMFDerivAt.mfderiv.trans (by ext; simp))

/-- The diffeomorphism of `ℝ³` to the thickened plane that keeps the first two coordinates and
changes the height by `heightAt h`. -/
private def fill : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, planeModel⟯ Space where
  toFun x := ((x 0, x 1), heightAt h (x 2))
  invFun p := !₂[p.1.1, p.1.2, (lineHeight p.2 - lineHeight h) * (h * (1 - h))]
  left_inv x := by
    ext k
    fin_cases k
    · rfl
    · rfl
    · show (lineHeight (heightAt h (x 2)) - lineHeight h) * (h * (1 - h)) = x 2
      rw [heightAt, lineHeight_unitHeight, add_sub_cancel_right,
        div_mul_cancel₀ _ (slope_pos h).ne']
  right_inv p := by
    refine Prod.ext rfl ?_
    show unitHeight ((lineHeight p.2 - lineHeight h) * (h * (1 - h)) / (h * (1 - h)) +
      lineHeight h) = p.2
    rw [mul_div_cancel_right₀ _ (slope_pos h).ne', sub_add_cancel, unitHeight_lineHeight]
  contMDiff_toFun := by
    have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 2 := by fun_prop
    exact h1.contMDiff.prodMk ((contMDiff_heightAt h).comp h2.contMDiff)
  contMDiff_invFun := by
    have h1 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (!₂[p.1.1, p.1.2,
        (p.2 - lineHeight h) * (h * (1 - h))] : EuclideanSpace ℝ (Fin 3)) := by
      refine contDiff_euclidean.2 fun k => ?_
      fin_cases k <;> simp <;> fun_prop
    exact h1.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_lineHeight.comp contMDiff_snd))

private theorem tangentMap_fill (t : ℝ) :
    tangentMap (𝓡 3) planeModel (fill h) (uprightCircle.band (0 : Fin 1) t) = circleBand h t := by
  let x : EuclideanSpace ℝ (Fin 3) := !₂[(1 - 0 / 2) * Canon.Skein.Closure.cn t,
    (1 - 0 / 2) * Canon.Skein.Closure.sn t, 0]
  let v : EuclideanSpace ℝ (Fin 3) := !₂[-(0 * Canon.Skein.Closure.cn t),
    -(0 * Canon.Skein.Closure.sn t), 1 - 0]
  have e : uprightCircle.band (0 : Fin 1) t = ⟨x, v⟩ := rfl
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) x
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
      (EuclideanSpace.proj (1 : Fin 3))).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ) (fun x : EuclideanSpace ℝ (Fin 3) => heightAt h (x 2)) x
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) := by
    have h3 := ((contMDiff_heightAt h).mdifferentiableAt (x := x 2) (by simp)).hasMFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasMFDerivAt
    rwa [show mfderiv 𝓘(ℝ) 𝓘(ℝ) (heightAt h) (x 2) = _ from mfderiv_heightAt h] at h3
  rw [e]
  refine Bundle.TotalSpace.ext (Prod.ext (Prod.ext ?_ ?_) (heightAt_zero h)) (heq_of_eq ?_)
  · show (1 - 0 / 2) * Canon.Skein.Closure.cn t = Real.cos (2 * Real.pi * t)
    rw [Canon.Skein.Closure.cn]
    ring
  · show (1 - 0 / 2) * Canon.Skein.Closure.sn t = Real.sin (2 * Real.pi * t)
    rw [Canon.Skein.Closure.sn]
    ring
  · show mfderiv (𝓡 3) planeModel (fill h) x v = _
    rw [show mfderiv (𝓡 3) planeModel (fill h) x = _ from (h1.prodMk h2).mfderiv]
    show ((v 0, v 1), v 2) = (((0 : ℝ × ℝ), (1 : ℝ)) : (ℝ × ℝ) × ℝ)
    simp [v]

/-- The image of the upright circle of `ℝ³` is the horizontal circle at the height `h`. -/
private theorem isIsotopic_map_fill :
    (uprightCircle.map (fill h).contMDiff (fill h).injective
      fun x => (bijective_mfderiv (fill h) x).1).IsIsotopic (circleKnot h) :=
  .rel _ _ (.of_band_eq (Equiv.refl (Fin 1)) (fun _ => false) fun _ t =>
    (tangentMap_fill h t).symm)

/-- **The class of the horizontal circle.**  The isotopy class of the horizontal circle of the
proofs, at any height, is the class of every trivial framed knot of the thickened plane. -/
theorem classEquiv_circleKnot (o : Canon.ManifoldOrientation planeModel Space)
    {o' : Manifold.Orientation planeModel Space} {T : _root_.Skein.FramedLink planeModel Space}
    (hT : IsTrivialKnot o' T) :
    classEquiv o (by simp) (Canon.LinkClass.mk (circleKnot h)) =
      Quotient.mk (FramedLink.isotopySetoid planeModel Space) T := by
  let T₀ : _root_.Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    pushforward T (fill h).symm (.of_forall (fill h).symm.contMDiff) (fill h).symm.injective.injOn
      (fun p _ => (bijective_mfderiv (fill h).symm p).1)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  have h1 : Canon.LinkClass.mk (circleKnot h) = (Canon.LinkClass.mk roundCircle).map
      (fill h).contMDiff (fill h).injective fun x => (bijective_mfderiv (fill h) x).1 :=
    Quotient.sound (.trans _ _ _ (.symm _ _ (isIsotopic_map_fill h))
      (isIsotopic_uprightCircle.map _ _ _))
  have hT₀ := (isTrivialKnot_iff_of_diffeomorph o' (Manifold.Orientation.euclidean 3)
    (fill h).symm (T' := T₀) rfl).1 hT
  rw [h1, classEquiv_map (Canon.standardOrientation 3) (by simp), classEquiv_roundCircle hT₀]
  refine congrArg (Quotient.mk _) (FramedLink.ext ?_)
  exact (image_image _ _ _).trans
    ((image_congr fun p _ => (fill h).apply_symm_apply p).trans (image_id' _))

/-- **The horizontal circle is the trivial framed knot.**  A framed link of the proofs in the
thickened plane is isotopic to the horizontal circle at the height `h` exactly when the official
framed link that thickens it is isotopic to a trivial framed knot. -/
theorem isIsotopic_circleKnot_iff (o : Manifold.Orientation planeModel Space)
    {K : _root_.Skein.FramedLink planeModel Space} {L : Canon.FramedLink planeModel Space}
    (hK : Thickens K L) :
    L.IsIsotopic (circleKnot h) ↔ ∃ T : _root_.Skein.FramedLink planeModel Space,
      IsTrivialKnot o T ∧ K.IsotopicB T := by
  have key : ∀ {T : _root_.Skein.FramedLink planeModel Space}, IsTrivialKnot o T →
      (L.IsIsotopic (circleKnot h) ↔ K.IsotopicB T) := fun {T} hT => by
    let o' := Canon.Skein.thickeningOrientation Canon.Skein.Torus.planeManifoldOrientation
    have h1 := (classEquiv o' (by simp)).injective.eq_iff
      (a := Canon.LinkClass.mk L) (b := Canon.LinkClass.mk (circleKnot h))
    rw [classEquiv_mk _ _ hK, classEquiv_circleKnot h _ hT] at h1
    exact (Quotient.eq.symm.trans h1.symm).trans Quotient.eq
  refine ⟨fun hL => ?_, fun ⟨T, hT, hKT⟩ => (key hT).2 hKT⟩
  have hT := (isTrivialKnot_iff_of_diffeomorph (Manifold.Orientation.euclidean 3) o (fill h)
    (T' := pushforward roundRing (fill h) (.of_forall (fill h).contMDiff) (fill h).injective.injOn
      (fun x _ => (bijective_mfderiv (fill h) x).1)
      fun _ _ => BoundarylessManifold.isInteriorPoint) rfl).1 isTrivialKnot_roundRing
  exact ⟨_, hT, (key hT).1 hL⟩

end Published2.Links.FramedLink
