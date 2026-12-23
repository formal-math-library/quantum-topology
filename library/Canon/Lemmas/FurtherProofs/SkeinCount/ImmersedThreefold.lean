/-
A threefold immersed in three-space is spin.
-/
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Lemmas.Skein.FrameSign.Basic
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.SpinStructure
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Spin structures of threefolds immersed in three-space

The differential of an orientation preserving map `g` of a threefold to `ℝ³` carries its positive
frames to positive frames of `ℝ³`, and rotation loops to rotation loops.  So the homomorphism to
`{1, -1}` on the fundamental group of the frames of `ℝ³` gives a spin structure.

## Main definitions and results

* `Manifold.OrientedFrameBundle.spaceFrame g hg ho`: the map to the frames of `ℝ³`.
* `Manifold.nonempty_spinStructure_of_preserves_space`: the spin structure.
* `Manifold.nonempty_spinStructure_space`, `Manifold.nonempty_spinStructure_restrictOpens`:
  three-space and its connected open parts.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
  {g : M → EuclideanSpace ℝ (Fin 3)}

namespace OrientedFrameBundle

/-- The image of a vector of a frame under the differential of `g`. -/
def spaceVec (g : M → EuclideanSpace ℝ (Fin 3)) (p : OrientedFrameBundle o) (k : Fin 3) :
    EuclideanSpace ℝ (Fin 3) :=
  mfderiv I (𝓡 3) g p.1.1 (vec p (finCongr finrank_euclideanSpace_fin.symm k))

/-- The images of the vectors of a positive frame have positive determinant. -/
theorem det_spaceVec_pos (ho : o.Preserves (Orientation.euclidean 3) g)
    (p : OrientedFrameBundle o) : 0 < (Matrix.of fun l k => spaceVec g p k l).det := by
  obtain ⟨b, hb, hv⟩ := p.2
  have hvec : ∀ k, vec p k = b k := fun k => by
    change (p.1.2 k).2 = b k
    rw [hv k]
  obtain ⟨A, hA, hAo'⟩ := ho p.1.1
  have hAo : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A
      (o.toFun p.1.1) = (Orientation.euclidean 3).toFun (g p.1.1) :=
    (Orientation.reindex_finCongr_self _ _).symm.trans hAo'
  have h1 : (b.map A).orientation = (Orientation.euclidean 3).toFun (g p.1.1) :=
    (Basis.orientation_map _ _).trans ((congrArg _ hb).trans hAo)
  have h2 := (orientation_eq_euclidean_iff (b.map A) (g p.1.1)).1 h1
  have h3 : (Matrix.of fun l k => spaceVec g p k l) = Matrix.of fun a c : Fin 3 =>
      (show EuclideanSpace ℝ (Fin 3) from (b.map A)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm c)) a := by
    ext l k
    refine congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v l) ?_
    refine Eq.trans ?_ ((Basis.map_apply b A _).trans (hA _)).symm
    exact congrArg (mfderiv I (𝓡 3) g p.1.1) (hvec _)
  exact h3 ▸ h2

/-- The images of the vectors depend continuously on the frame. -/
theorem continuous_spaceVec (hg : ContMDiff I (𝓡 3) 1 g) (k : Fin 3) :
    Continuous fun p : OrientedFrameBundle o => spaceVec g p k := by
  have h1 : Continuous fun p : OrientedFrameBundle o =>
      p.1.2 (finCongr finrank_euclideanSpace_fin.symm k) :=
    (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)
  have h2 := ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph (𝓡 3)).continuous).comp
    (hg.continuous_tangentMap le_rfl)).comp h1
  refine h2.congr fun p => ?_
  change (tangentMap I (𝓡 3) g (p.1.2 (finCongr finrank_euclideanSpace_fin.symm k))).2 = _
  rw [← totalSpaceMk_vec p]
  rfl

/-- The map from the frames of the threefold to the frames of `ℝ³`. -/
def spaceFrame (g : M → EuclideanSpace ℝ (Fin 3)) (hg : ContMDiff I (𝓡 3) 1 g)
    (ho : o.Preserves (Orientation.euclidean 3) g) :
    C(OrientedFrameBundle o, Skein.FrameSign.Frame) where
  toFun p := ⟨Matrix.of fun l k => spaceVec g p k l, det_spaceVec_pos ho p⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun l => continuous_pi fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp (continuous_spaceVec hg k)) _

/-- The differential carries rotation loops to rotation loops. -/
theorem spaceFrame_comp_rotationLoop (hg : ContMDiff I (𝓡 3) 1 g)
    (ho : o.Preserves (Orientation.euclidean 3) g) (p : OrientedFrameBundle o)
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (h : i ≠ j) :
    (spaceFrame g hg ho).comp (rotationLoop p i j h) =
      Skein.FrameSign.turn (spaceFrame g hg ho p) (finCongr finrank_euclideanSpace_fin i)
        (finCongr finrank_euclideanSpace_fin j)
        (fun hij => h ((finCongr finrank_euclideanSpace_fin).injective hij)) := by
  refine ContinuousMap.ext fun z => Subtype.ext ?_
  rw [Skein.FrameSign.coe_turn]
  ext l k
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv I (𝓡 3) g p.1.1
  have hk : ∀ m : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))),
      finCongr finrank_euclideanSpace_fin.symm k = m ↔ k = finCongr finrank_euclideanSpace_fin m :=
    fun m => ⟨fun hm => by rw [← hm]; exact Fin.ext rfl, fun hm => by rw [hm]; exact Fin.ext rfl⟩
  have hD : ∀ (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 3)),
      D (a • v + b • w) l = a * D v l + b * D w l := fun a b v w => by simp
  change D (rotatedVec p i j z (finCongr finrank_euclideanSpace_fin.symm k)) l = _
  rw [Matrix.mul_apply]
  unfold rotatedVec
  simp only [hk]
  have hij : finCongr finrank_euclideanSpace_fin i ≠ finCongr finrank_euclideanSpace_fin j :=
    fun hij => h ((finCongr finrank_euclideanSpace_fin).injective hij)
  have hr : ∀ a b : Fin 3, a ≠ b → ∀ F : Fin 3 → ℝ,
      ∑ m, F m * Matrix.planeRotation a b (z : ℂ) m k =
      if k = a then (z : ℂ).re * F a + (z : ℂ).im * F b
      else if k = b then -(z : ℂ).im * F a + (z : ℂ).re * F b else F k := by
    intro a b hab F
    simp only [Matrix.planeRotation_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> fin_cases k <;> simp at hab ⊢ <;> ring
  rw [hr _ _ hij]
  split_ifs
  exacts [hD _ _ _ _, hD _ _ _ _, rfl]

end OrientedFrameBundle

/-- **A threefold with an orientation preserving map to three-space is spin.** -/
theorem nonempty_spinStructure_of_preserves_space [ConnectedSpace M] (hg : ContMDiff I (𝓡 3) 1 g)
    (ho : o.Preserves (Orientation.euclidean 3) g) (p₀ : OrientedFrameBundle o) :
    Nonempty (SpinStructureB o p₀) := by
  let F := OrientedFrameBundle.spaceFrame g hg ho
  obtain ⟨ξ, hξ⟩ := ClosedBall.PositiveFrames.exists_monoidHom_four (Skein.FrameSign.toFour (F p₀))
  refine ⟨⟨ξ.comp (FundamentalGroup.map (Skein.FrameSign.toFour.comp F) p₀),
    fun q i j h γ hγ => ?_⟩⟩
  have h1 := hγ.map (Skein.FrameSign.toFour.comp F)
  rw [ContinuousMap.comp_assoc, OrientedFrameBundle.spaceFrame_comp_rotationLoop,
    Skein.FrameSign.toFour_comp_turn] at h1
  exact hξ _ _ _ _ _ h1

/-- Three-space is spin. -/
theorem nonempty_spinStructure_space (p₀ : OrientedFrameBundle (Orientation.euclidean 3)) :
    Nonempty (SpinStructureB (Orientation.euclidean 3) p₀) :=
  nonempty_spinStructure_of_preserves_space contMDiff_id (Orientation.Preserves.id _) p₀

/-- A connected open part of three-space is spin. -/
theorem nonempty_spinStructure_restrictOpens (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    [ConnectedSpace U] (p₀ : OrientedFrameBundle ((Orientation.euclidean 3).restrictOpens U)) :
    Nonempty (SpinStructureB ((Orientation.euclidean 3).restrictOpens U) p₀) :=
  nonempty_spinStructure_of_preserves_space contMDiff_subtype_val
    (Orientation.restrictOpens_preserves _ U) p₀

end Manifold
