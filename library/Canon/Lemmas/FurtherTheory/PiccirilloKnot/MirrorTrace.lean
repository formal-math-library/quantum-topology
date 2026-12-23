/-
The 0-trace of a mirror image is the 0-trace with the reversed orientation.
-/
import Canon.Kirby.ZeroTrace
import Canon.Knot.SphereMirror
import Canon.Lemmas.Kirby.ZeroTrace.Transport
import Canon.Lemmas.Knot.SphereLinkingMirror
import Canon.Lemmas.Knot.SphereMirrorReflected
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Traces of mirror images

The reflection of the 4-ball extends over the handle of a 0-trace, so the trace of the mirror
image of a knot is the trace of the knot with the opposite orientation.

## Main results

* `FurtherTheory.preservesAt_neg_ofModel_of_det_neg`: a map with negative Jacobian reverses the
  orientation of a vector space.
* `FurtherTheory.isZeroTrace_sphereMirror`: the statement on traces.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open Manifold in
/-- A map of a finite-dimensional real vector space with negative Jacobian determinant at `z`
carries, at `z`, the opposite of a constant orientation to that orientation. -/
theorem preservesAt_neg_ofModel_of_det_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (oV : _root_.Orientation ℝ V (Fin (Module.finrank ℝ V)))
    {F : V → V} {z : V} (hdet : (fderiv ℝ F z).det < 0) :
    (-Manifold.Orientation.ofModel 𝓘(ℝ, V) oV).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, V) oV) F z := by
  let A : V ≃ₗ[ℝ] V := LinearMap.equivOfDetNeZero (fderiv ℝ F z : V →ₗ[ℝ] V) hdet.ne
  have hA : (A : V →ₗ[ℝ] V) = (fderiv ℝ F z : V →ₗ[ℝ] V) := LinearEquiv.coe_ofIsUnitDet _
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : V →ₗ[ℝ] V => L v) hA
  · have h1 : _root_.Orientation.map (Fin (Module.finrank ℝ V)) A oV = -oV :=
      (_root_.Orientation.map_eq_neg_iff_det_neg oV A (by simp)).mpr (by rw [hA]; exact hdet)
    have h2 : _root_.Orientation.map (Fin (Module.finrank ℝ V)) A (-oV) = oV := by
      rw [_root_.Orientation.map_neg, h1]
      exact neg_neg oV
    exact (Manifold.Orientation.reindex_finCongr_self _ _).trans h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {o : Manifold.Orientation I W}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The 0-trace of the mirror image** is that of the knot with the opposite orientation. -/
theorem isZeroTrace_sphereMirror (h : Kirby.IsZeroTrace K W o) :
    Kirby.IsZeroTrace K.sphereMirror W (-o) := by
  obtain ⟨hW, T, hlk, φ, g, η, hg, hη, hgd, hηd, hor⟩ := h
  rw [Knot.Link.sphereMirror_eq_reflected]
  let R : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    Knot.reflectFour.toContinuousLinearEquiv
  let T' := T.mapDiffeo Braid.reflectDiffeomorph
  have hinv : ∀ x, R (R x) = x := fun x => by
    show Knot.reflectFour (Knot.reflectFour x) = x
    simp only [Knot.reflectFour_apply]
    ext i
    fin_cases i <;> simp
  have hn : ∀ x, ‖R x‖ = ‖x‖ := fun x => Knot.reflectFour.norm_map x
  let e : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    R.toHomeomorph.subtype fun x => by simp [hn]
  have hT : ∀ a b, R (Kirby.tubePoint T (a, b)) = Kirby.tubePoint T' (a, b) := fun a b => rfl
  obtain ⟨χ, hχb, hχh⟩ := Kirby.exists_traceHomeomorph (t := Kirby.attachingMap T)
    (t' := Kirby.attachingMap T') e (Homeomorph.refl _) (Equiv.refl _) (fun a => rfl)
    fun i a b => Subtype.ext (by
      obtain rfl := Subsingleton.elim i 0
      exact hT a b)
  refine ⟨hW, T', ?_, χ.symm.trans φ, g ∘ R, η, fun p => ?_, fun q => ?_, fun p hp => ?_,
    fun q hq => hηd q hq, fun p hp => ?_⟩
  · have hl := Knot.Link.sphereLinkingNumber_mapDiffeo_of_reverses (T.corePair 0)
      Braid.reflectDiffeomorph Braid.reflectDiffeomorph_reverses 0 1
    rw [hlk, neg_zero] at hl
    exact hl
  · show g (R p) = φ (χ.symm _)
    have hp : χ.symm (Kirby.Trace.ball (Kirby.attachingMap T') p) =
        Kirby.Trace.ball (Kirby.attachingMap T) (e p) := χ.injective (by
      rw [χ.apply_symm_apply, hχb]
      exact congrArg _ (Subtype.ext (hinv p).symm))
    rw [hp]
    exact hg (e p)
  · show η _ = φ (χ.symm _)
    rw [show χ.symm (Kirby.Trace.handle (Kirby.attachingMap T') 0 q) =
      Kirby.Trace.handle (Kirby.attachingMap T) 0 q from
      χ.injective (by rw [χ.apply_symm_apply, hχh]; rfl)]
    exact hη q
  · refine Kirby.IsLocalDiffeomorphWithinAt.comp_source (hgd (R p) ⟨by simpa [hn] using hp.1, ?_⟩)
      R.contDiff (by rw [R.fderiv]; exact R.bijective) fun x hx => by simpa [hn] using hx
    rintro ⟨x, ⟨q, hq, rfl⟩, hx⟩
    refine hp.2 ⟨T' 0 q, ⟨q, hq, rfl⟩, ?_⟩
    show R (T 0 q : EuclideanSpace ℝ (Fin 4)) = p
    rw [hx, hinv]
  · have hp' : R p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simpa [hn] using hp
    have hg' : MDifferentiableAt (𝓡 4) I g (R p) := by
      refine ((hgd (R p) ⟨ball_subset_closedBall hp', ?_⟩).1.contMDiffAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hp') ball_subset_closedBall)
        ).mdifferentiableAt (by simp)
      rintro ⟨x, -, hx⟩
      rw [mem_ball_zero_iff, ← hx, mem_sphere_zero_iff_norm.1 x.2] at hp'
      exact lt_irrefl _ hp'
    have hdet : (fderiv ℝ (R : EuclideanSpace ℝ (Fin 4) → _) p).det < 0 := by
      rw [R.fderiv]
      exact Braid.det_reflectFour_neg
    have h1 : (-Manifold.Orientation.euclidean 4).PreservesAt
        (Manifold.Orientation.euclidean 4) R p := preservesAt_neg_ofModel_of_det_neg _ hdet
    have h2 := (hor _ hp').comp h1 hg'
      ((R.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) p)
    have h3 := Manifold.Orientation.preservesAt_neg_neg_iff.2 h2
    have hee : -(-Manifold.Orientation.euclidean 4) = Manifold.Orientation.euclidean 4 :=
      Manifold.Orientation.ext fun x => neg_neg ((Manifold.Orientation.euclidean 4).toFun x)
    rwa [hee] at h3

end FurtherTheory

end
