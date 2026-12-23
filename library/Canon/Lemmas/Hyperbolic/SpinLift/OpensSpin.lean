/-
The flat spin structure of an open subset of `ℂ × ℝ`.
-/
import Canon.Lemmas.Hyperbolic.SpinLift.LoopSign
import Canon.Lemmas.Manifold.FramesSpinClass
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Matrix.DetPosBlock
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The flat spin structure of an open subset of `ℂ × ℝ`

The vectors of a frame of an open subset `U` of `ℂ × ℝ` are vectors of `ℂ × ℝ`, so the frame
bundle maps to the space of positive frames of `ℝ³`, hence of `ℝ⁴`. The sign character of the
fundamental group of that space pulls back to a spin structure of `U`, whose value on a loop of
frames depends only on the vectors.

* `Hyperbolic.opensOrientation U`, `Hyperbolic.ambientVec`: the orientation and the vectors.
* `Hyperbolic.exists_flatSpinStructure`: the spin structure.
-/

open scoped Manifold
open Module Manifold

noncomputable section

namespace Hyperbolic

open OrientedFrameBundle

/-- The basis `(1, 0)`, `(i, 0)`, `(0, 1)` of `ℂ × ℝ`. -/
def halfSpaceBasis : Basis (Fin 3) ℝ (ℂ × ℝ) :=
  (Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv

/-- The first vector of the basis is `(1, 0)`. -/
theorem halfSpaceBasis_zero : halfSpaceBasis 0 = (1, 0) := by
  rw [show (0 : Fin 3) = finSumFinEquiv (m := 2) (n := 1) (Sum.inl 0) from rfl]
  rw [halfSpaceBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  simp [Basis.prod_apply]

/-- The second vector of the basis is `(i, 0)`. -/
theorem halfSpaceBasis_one : halfSpaceBasis 1 = (Complex.I, 0) := by
  rw [show (1 : Fin 3) = finSumFinEquiv (m := 2) (n := 1) (Sum.inl 1) from rfl]
  rw [halfSpaceBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  simp [Basis.prod_apply]

/-- The third vector of the basis is `(0, 1)`. -/
theorem halfSpaceBasis_two : halfSpaceBasis 2 = (0, 1) := by
  rw [show (2 : Fin 3) = finSumFinEquiv (m := 2) (n := 1) (Sum.inr 0) from rfl]
  rw [halfSpaceBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  simp [Basis.prod_apply]

/-- The model space has dimension three. -/
theorem finrank_halfSpace : finrank ℝ (ℂ × ℝ) = 3 := by simp [Complex.finrank_real_complex]

variable (U : TopologicalSpace.Opens (ℂ × ℝ))

/-- The orientation of `U` for which the basis `(1, 0)`, `(i, 0)`, `(0, 1)` is positive. -/
abbrev opensOrientation : Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) U :=
  (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ)
    (halfSpaceBasis.reindex (finCongr finrank_halfSpace.symm)).orientation).restrictOpens U

variable {U}

/-- The vectors of a frame of `U`, as vectors of `ℂ × ℝ`. -/
def ambientVec (p : OrientedFrameBundle (opensOrientation U)) (j : Fin 3) : ℂ × ℝ :=
  (tangentMap 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (Subtype.val : U → ℂ × ℝ)
    (p.1.2 (finCongr finrank_halfSpace.symm j))).2

/-- The ambient vectors depend continuously on the frame. -/
theorem continuous_ambientVec (j : Fin 3) :
    Continuous fun p : OrientedFrameBundle (opensOrientation U) => ambientVec p j := by
  have h1 : Continuous (tangentMap 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (Subtype.val : U → ℂ × ℝ)) :=
    (contMDiff_subtype_val (n := 1)).continuous_tangentMap le_rfl
  exact (continuous_snd.comp
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℝ)).continuous).comp
      (h1.comp ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)))

/-- The ambient vectors of a frame are its vectors. -/
theorem ambientVec_eq (p : OrientedFrameBundle (opensOrientation U)) (j : Fin 3) :
    ambientVec p j = vec p (finCongr finrank_halfSpace.symm j) := by
  unfold ambientVec
  rw [← totalSpaceMk_vec p]
  show mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (Subtype.val : U → ℂ × ℝ) p.1.1 _ = _
  rw [mfderiv_opens_subtype_val]
  rfl

/-- The matrix of the ambient vectors of a positive frame has positive determinant. -/
theorem det_ambientVec_pos (p : OrientedFrameBundle (opensOrientation U)) :
    0 < (halfSpaceBasis.toMatrix (ambientVec p)).det := by
  obtain ⟨b, hb, hv⟩ := p.2
  have hvec : ∀ i, b i = vec p i := fun i => by
    change b i = (p.1.2 i).2
    rw [hv i]
  rw [Orientation.restrictOpens_toFun] at hb
  have h := (Basis.orientation_eq_iff_det_pos
    (halfSpaceBasis.reindex (finCongr finrank_halfSpace.symm)) b).1 hb.symm
  have h2 : (halfSpaceBasis.reindex (finCongr finrank_halfSpace.symm)).det b =
      halfSpaceBasis.det (ambientVec p) := by
    refine (Basis.det_reindex halfSpaceBasis (fun i => (b i : ℂ × ℝ))
      (finCongr finrank_halfSpace.symm)).trans ?_
    congr 1
    funext j
    exact (hvec _).trans (ambientVec_eq p j).symm
  rw [← Basis.det_apply, ← h2]
  exact h

/-- The vectors of `ℝ⁴` of the matrix of a frame of `U`, enlarged by a unit vector. -/
def fourVec (p : OrientedFrameBundle (opensOrientation U)) (k : Fin 4) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun l => Matrix.succBlock (halfSpaceBasis.toMatrix (ambientVec p)) l k

/-- The enlarged vectors have positive determinant. -/
theorem fourVec_mem (p : OrientedFrameBundle (opensOrientation U)) :
    fourVec p ∈ ClosedBall.PositiveFrames 4 := by
  change 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (fourVec p)
  rw [Basis.det_apply]
  have h : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix (fourVec p) =
      Matrix.succBlock (halfSpaceBasis.toMatrix (ambientVec p)) := by
    ext l k
    simp [Basis.toMatrix_apply, fourVec]
  rw [h, Matrix.det_succBlock]
  exact det_ambientVec_pos p

variable (U) in
/-- The map of the frame bundle of `U` to the positive frames of `ℝ⁴`. -/
def fourFrames : C(OrientedFrameBundle (opensOrientation U), ClosedBall.PositiveFrames 4) where
  toFun p := ⟨fourVec p, fourVec_mem p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
    have h : Continuous fun p : OrientedFrameBundle (opensOrientation U) =>
        halfSpaceBasis.toMatrix (ambientVec p) :=
      continuous_pi fun a => continuous_pi fun b =>
        ((Finsupp.lapply a).comp halfSpaceBasis.repr.toLinearMap).continuous_of_finiteDimensional
          |>.comp (continuous_ambientVec b)
    exact (continuous_apply k).comp ((continuous_apply l).comp
      (Matrix.continuous_succBlock.comp h))

/-- The ambient vectors of a turned frame are the turned ambient vectors. -/
theorem ambientVec_rotationLoop (p : OrientedFrameBundle (opensOrientation U)) (i j : Fin 3)
    (hij : finCongr finrank_halfSpace.symm i ≠ finCongr finrank_halfSpace.symm j) (z : Circle)
    (k : Fin 3) :
    ambientVec (rotationLoop p (finCongr finrank_halfSpace.symm i)
        (finCongr finrank_halfSpace.symm j) hij z) k =
      if k = i then (z : ℂ).re • ambientVec p i + (z : ℂ).im • ambientVec p j
      else if k = j then -(z : ℂ).im • ambientVec p i + (z : ℂ).re • ambientVec p j
      else ambientVec p k := by
  rw [ambientVec_eq, ambientVec_eq, ambientVec_eq, ambientVec_eq]
  change rotatedVec p _ _ z (finCongr finrank_halfSpace.symm k) = _
  unfold rotatedVec
  simp only [(finCongr finrank_halfSpace.symm).injective.eq_iff]
  rfl

variable (U) in
/-- An open connected subset of `ℂ × ℝ` has a spin structure whose value on a closed path of
frames depends only on the ambient vectors of the frames. -/
theorem exists_flatSpinStructure [ConnectedSpace U]
    (p₀ : OrientedFrameBundle (opensOrientation U)) :
    ∃ σ : SpinStructureB (opensOrientation U) p₀,
      ∀ (p : OrientedFrameBundle (opensOrientation U)) (F G : Path p p),
        (∀ t j, ambientVec (F t) j = ambientVec (G t) j) →
          SpinStructureB.loopSign σ F = SpinStructureB.loopSign σ G := by
  obtain ⟨ξ, hξ⟩ := ClosedBall.PositiveFrames.exists_monoidHom_four (fourFrames U p₀)
  refine ⟨⟨ξ.comp (FundamentalGroup.map (fourFrames U) p₀), fun q i j h g hg => ?_⟩,
    fun p F G hFG => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i' : Fin 3, i = finCongr finrank_halfSpace.symm i' :=
      ⟨finCongr finrank_halfSpace i, Fin.ext (by simp)⟩
    obtain ⟨j, rfl⟩ : ∃ j' : Fin 3, j = finCongr finrank_halfSpace.symm j' :=
      ⟨finCongr finrank_halfSpace j, Fin.ext (by simp)⟩
    rw [MonoidHom.comp_apply]
    have h1 := hg.map (fourFrames U)
    have h2 : (fourFrames U).comp (rotationLoop q (finCongr finrank_halfSpace.symm i)
        (finCongr finrank_halfSpace.symm j) h) =
        ClosedBall.PositiveFrames.rotationLoop (fourFrames U q) i.succ j.succ
          (fun h' => h (congrArg _ (Fin.succ_injective _ h'))) := by
      ext1 z
      apply Subtype.ext
      funext k
      change fourVec (rotationLoop q _ _ h z) k =
        ClosedBall.PositiveFrames.rotate (fourVec q) i.succ j.succ z k
      ext l
      unfold ClosedBall.PositiveFrames.rotate fourVec
      refine Fin.cases ?_ (fun k' => ?_) k <;> refine Fin.cases ?_ (fun l' => ?_) l
      · simp [(Fin.succ_ne_zero _).symm]
      · simp [(Fin.succ_ne_zero _).symm]
      · simp only [Matrix.succBlock_zero_succ, Fin.succ_inj]
        split_ifs <;> simp
      · simp only [Matrix.succBlock_succ_succ, Fin.succ_inj, Basis.toMatrix_apply,
          ambientVec_rotationLoop]
        split_ifs <;> simp [Basis.toMatrix_apply]
    rw [h2] at h1
    exact hξ _ _ _ _ _ h1
  · let k := (OrientedFrameBundle.joined p p₀).somePath
    rw [SpinStructureB.loopSign_eq _ F k, SpinStructureB.loopSign_eq _ G k, MonoidHom.comp_apply,
      MonoidHom.comp_apply, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    congr 2
    show FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (F.map (fourFrames U).continuous)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (G.map (fourFrames U).continuous))
    congr 2
    refine Path.ext (funext fun t => Subtype.ext ?_)
    show fourVec (F t) = fourVec (G t)
    unfold fourVec
    rw [show ambientVec (F t) = ambientVec (G t) from funext (hFG t)]

end Hyperbolic
