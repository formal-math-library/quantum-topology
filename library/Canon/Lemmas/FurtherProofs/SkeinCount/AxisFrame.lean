/-
Frames of space that turn around an axis, and the spin structure for which they close up.
-/
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.FurtherProofs.SkeinCount.ImmersedThreefold

/-!
# Frames around an axis

Away from the vertical axis of space the direction around the axis, the vertical direction and the
radial direction form a positive frame.  It turns once along a circle around the axis, so it does
not close up there in the spin structure of space, but it does in another one.

## Main definitions and results

* `Manifold.exists_spinStructure_of_gauge`, `Manifold.exists_spinStructure_of_framing`: a threefold
  in space has a spin structure for which a given field of frames closes up.
* `SkeinCount.axisFrame`: the frames around the axis.
* `SkeinCount.exists_spinStructure_axisFrame`: they close up in one spin structure, and not in
  another one.
-/

open Manifold Module Set TopologicalSpace
open scoped ContDiff

noncomputable section

namespace Manifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Orientation I M} {g : M → EuclideanSpace ℝ (Fin 3)}

/-- A threefold in space has a spin structure that can be read off from the frames of space, after
multiplication by matrices `A`: constant loops have the value `1` and turning ones `-1`. -/
theorem exists_spinStructure_of_gauge (hg : ContMDiff I (𝓡 3) 1 g)
    (ho : o.Preserves (Orientation.euclidean 3) g) (A : C(M, Skein.FrameSign.Frame))
    (p₀ : OrientedFrameBundle o) :
    ∃ s : SpinStructureB o p₀, ∀ (γ : C(Circle, OrientedFrameBundle o)) (F : Skein.FrameSign.Frame),
      ∀ x, FundamentalGroup.RepresentsLoop x γ →
        ((∀ z, A (γ z).1.1 * OrientedFrameBundle.spaceFrame g hg ho (γ z) = F) → s.1 x = 1) ∧
        ∀ i j h, (∀ z, A (γ z).1.1 * OrientedFrameBundle.spaceFrame g hg ho (γ z) =
          Skein.FrameSign.turn F i j h z) → s.1 x = -1 := by
  let B : C(OrientedFrameBundle o, Skein.FrameSign.Frame) :=
    A.comp OrientedFrameBundle.proj * OrientedFrameBundle.spaceFrame g hg ho
  obtain ⟨ξ, hξ⟩ := ClosedBall.PositiveFrames.exists_monoidHom_four (Skein.FrameSign.toFour (B p₀))
  have h2 (γ : C(Circle, OrientedFrameBundle o)) (F i j h x)
      (hx : FundamentalGroup.RepresentsLoop x γ)
      (hF : ∀ z, B (γ z) = Skein.FrameSign.turn F i j h z) :
      ξ (FundamentalGroup.map (Skein.FrameSign.toFour.comp B) p₀ x) = -1 := by
    have h1 := hx.map (Skein.FrameSign.toFour.comp B)
    rw [ContinuousMap.comp_assoc, show B.comp γ = Skein.FrameSign.turn F i j h from
      ContinuousMap.ext hF, Skein.FrameSign.toFour_comp_turn] at h1
    exact hξ _ _ _ _ _ h1
  refine ⟨⟨ξ.comp (FundamentalGroup.map (Skein.FrameSign.toFour.comp B) p₀),
    fun q i j h x hx => ?_⟩, fun γ F x hx => ⟨fun hF => ?_, fun i j h => h2 γ F i j h x hx⟩⟩
  · refine h2 _ (B q) (finCongr finrank_euclideanSpace_fin i)
      (finCongr finrank_euclideanSpace_fin j)
      (fun hij => h ((finCongr finrank_euclideanSpace_fin).injective hij)) x hx fun z => ?_
    exact (congrArg (A q.1.1 * ·) (DFunLike.congr_fun
      (OrientedFrameBundle.spaceFrame_comp_rotationLoop hg ho q i j h) z)).trans
        (mul_assoc _ _ _).symm
  · have h1 := hx.map (Skein.FrameSign.toFour.comp B)
    rw [show (Skein.FrameSign.toFour.comp B).comp γ = .const _ (Skein.FrameSign.toFour F) from
      ContinuousMap.ext fun z => congrArg Skein.FrameSign.toFour (hF z)] at h1
    exact (congrArg ξ (h1.eq_one_iff_nullhomotopic.2 ⟨_, .refl _⟩)).trans (map_one ξ)

/-- **The spin structure of a framing.** A field of frames of a threefold in space closes up, along
each loop, in some spin structure. -/
theorem exists_spinStructure_of_framing (hg : ContMDiff I (𝓡 3) 1 g)
    (ho : o.Preserves (Orientation.euclidean 3) g) {f : C(M, OrientedFrameBundle o)}
    (hf : ∀ x, (f x).1.1 = x) (p₀ : OrientedFrameBundle o) :
    ∃ s : SpinStructureB o p₀, ∀ (γ : C(Circle, M)) x,
      FundamentalGroup.RepresentsLoop x (f.comp γ) → s.1 x = 1 := by
  let B : C(M, Skein.FrameSign.Frame) := (OrientedFrameBundle.spaceFrame g hg ho).comp f
  have hB : Continuous fun x => (B x).1 := continuous_subtype_val.comp B.continuous
  have h0 (x) : 0 < (B x).1.det := (B x).2
  let A : C(M, Skein.FrameSign.Frame) :=
    { toFun x := ⟨(B x).1⁻¹, by
        change 0 < (B x).1⁻¹.det
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact inv_pos.2 (h0 x)⟩
      continuous_toFun := by
        simp only [Matrix.inv_def, Ring.inverse_eq_inv']
        exact ((hB.matrix_det.inv₀ fun x => (h0 x).ne').smul hB.matrix_adjugate).subtype_mk _ }
  obtain ⟨s, hs⟩ := exists_spinStructure_of_gauge hg ho A p₀
  refine ⟨s, fun γ x hx => (hs _ 1 x hx).1 fun z => Subtype.ext ?_⟩
  change (A (f (γ z)).1.1).1 * (B (γ z)).1 = 1
  rw [hf]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (h0 _).ne')

end Manifold

namespace SkeinCount

/-- The matrix whose columns are the direction around the axis, the vertical direction and the
radial direction at the point `x`. -/
def axisMatrix (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-x 1, 0, x 0; x 0, 0, x 1; 0, 1, 0]

/-- The determinant of the frame around the axis is the square of the distance to the axis. -/
theorem det_axisMatrix (x : EuclideanSpace ℝ (Fin 3)) :
    (axisMatrix x).det = x 0 ^ 2 + x 1 ^ 2 := by
  simp [axisMatrix, Matrix.det_fin_three]
  ring

/-- Along a circle around the axis the matrix turns once around. -/
theorem axisMatrix_smul_circle (r : ℝ) (z : Circle) :
    axisMatrix (r • !₂[(z : ℂ).re, (z : ℂ).im, 0]) =
      axisMatrix (r • !₂[1, 0, 0]) * Matrix.planeRotation 2 0 (z : ℂ) := by
  ext l k
  rw [Matrix.mul_apply]
  fin_cases k <;> fin_cases l <;>
    simp [axisMatrix, Matrix.planeRotation_apply, Fin.sum_univ_three]

/-- Along the unit circle the matrix turns once around. -/
theorem axisMatrix_circle (z : Circle) : axisMatrix !₂[(z : ℂ).re, (z : ℂ).im, 0] =
    axisMatrix !₂[1, 0, 0] * Matrix.planeRotation 2 0 (z : ℂ) := by
  simpa only [one_smul] using axisMatrix_smul_circle 1 z

/-- The columns of the matrix, as vectors at the point `x`. -/
def axisVector (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun l => axisMatrix x l k

/-- The vectors of the frame around the axis are smooth. -/
theorem contDiff_axisVector (k : Fin 3) : ContDiff ℝ ∞ (axisVector k) := by
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.2 fun l => ?_)
  fin_cases k <;> fin_cases l <;> simp [axisMatrix] <;> fun_prop

variable {U : Opens (EuclideanSpace ℝ (Fin 3))}

/-- Off the axis the three vectors are an oriented frame. -/
theorem isOrientedFrame_axisVector {x : U} (hx : x.1 0 ≠ 0 ∨ x.1 1 ≠ 0) :
    IsOrientedFrame ((Orientation.euclidean 3).restrictOpens U)
      (x, fun k => ⟨x, axisVector (finCongr finrank_euclideanSpace_fin k) x.1⟩) := by
  let e : Fin 3 ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    finCongr finrank_euclideanSpace_fin.symm
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex e
  have hb : b.orientation = ((Orientation.euclidean 3).restrictOpens U).toFun x :=
    Basis.orientation_reindex _ _
  have hA : 0 < ((axisMatrix x.1).submatrix e.symm e.symm).det := by
    rw [Matrix.det_submatrix_equiv_self, det_axisMatrix]
    rcases hx with h | h <;> positivity
  have hk (k) : axisVector (e.symm k) x.1 =
      ∑ j, (axisMatrix x.1).submatrix e.symm e.symm j k • b j := by
    rw [← e.sum_comp]
    ext l
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, b, Basis.reindex_apply]
    fin_cases l <;> simp [axisVector, Fin.sum_univ_three]
  have h1 : (fun k => (⟨x, axisVector (e.symm k) x.1⟩ : TangentBundle (𝓡 3) U)) = fun k =>
      ⟨x, ∑ j, (axisMatrix x.1).submatrix e.symm e.symm j k • b j⟩ :=
    funext fun k => congrArg (Bundle.TotalSpace.mk x) (hk k)
  exact h1 ▸ OrientedFrameBundle.isOrientedFrame_sum_smul (x := x) b hb hA

/-- The frame around the axis at the points of an open set that misses the axis. -/
def axisFrame (hU : ∀ x ∈ U, x 0 ≠ 0 ∨ x 1 ≠ 0) :
    C(U, OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U)) where
  toFun x := ⟨(x, fun k => ⟨x, axisVector (finCongr finrank_euclideanSpace_fin k) x.1⟩),
    isOrientedFrame_axisVector (hU x.1 x.2)⟩
  continuous_toFun := (continuous_id.prodMk (continuous_pi fun _ =>
    (contMDiff_opens_vectorField (I := 𝓡 3)
      (contMDiff_vectorSpace_iff_contDiff.2 (contDiff_axisVector _))).continuous)).subtype_mk _

/-- **The spin structures of the frames around the axis.** These frames close up in one spin
structure, and in another one they do not close up along the circles around the axis. -/
theorem exists_spinStructure_axisFrame [ConnectedSpace U] (hU : ∀ x ∈ U, x 0 ≠ 0 ∨ x 1 ≠ 0)
    (p₀ : OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U)) :
    ∃ s t : SpinStructureB ((Orientation.euclidean 3).restrictOpens U) p₀, ∀ (γ : C(Circle, U)) x,
      FundamentalGroup.RepresentsLoop x ((axisFrame hU).comp γ) → s.1 x = 1 ∧
        ∀ r : ℝ, 0 < r → (∀ z, (γ z).1 = r • !₂[(z : ℂ).re, (z : ℂ).im, 0]) → t.1 x = -1 := by
  obtain ⟨s, hs⟩ := exists_spinStructure_of_framing contMDiff_subtype_val
    (Orientation.restrictOpens_preserves _ U) (f := axisFrame hU) (fun _ => rfl) p₀
  obtain ⟨t, ht⟩ := exists_spinStructure_of_gauge contMDiff_subtype_val
    (Orientation.restrictOpens_preserves _ U) 1 p₀
  refine ⟨s, t, fun γ x hx => ⟨hs γ x hx, fun r hr hγ => ?_⟩⟩
  refine (ht _ ⟨axisMatrix (r • !₂[1, 0, 0]), ?_⟩ x hx).2 2 0 (by decide) fun z => Subtype.ext ?_
  · change 0 < (axisMatrix _).det
    simp [det_axisMatrix, hr]
  · refine (one_mul _).trans (Eq.trans ?_ (axisMatrix_smul_circle r z))
    rw [← hγ]
    ext l k
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      L (axisVector k (γ z).1) l) (mfderiv_opens_subtype_val U (γ z))

end SkeinCount
