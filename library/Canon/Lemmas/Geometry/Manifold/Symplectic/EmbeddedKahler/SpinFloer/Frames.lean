/-
Frames of submanifolds with spin structures and their complex linear extensions.
-/
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Basic
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.SmoothCurve
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CommonFrames

/-!
# Frames of submanifolds with spin structures

The complex linear extension of a frame of a submanifold carries `ℝ^d` onto its tangent space, and
is invertible if some invertible complex linear map does so.

## Main results

* `SpinFloer.SpinSubmanifold.range_deriv`
* `SpinFloer.SpinSubmanifold.image_complexFrame`
* `SpinFloer.SpinSubmanifold.bijective_complexFrame_of_isUnit`
* `SpinFloer.SpinSubmanifold.det_toMatrix_pos`
* `SpinFloer.SpinSubmanifold.exists_frame`
-/

open Set Function HeegaardFloer Module
open Manifold (OrientedFrameBundle)
open SeidelSmith (realMap)
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer.SpinSubmanifold

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {T : Set M}
  (A : SpinSubmanifold d T)

/-- The differential of the embedding. -/
def deriv (s : A.S) : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℂ) :=
  mfderiv (𝓡 d) 𝓘(ℝ, Fin d → ℂ) A.incl s

/-- The differential of the embedding is injective. -/
theorem injective_deriv [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] (s : A.S) : Injective (A.deriv s) :=
  (A.isSmoothEmbedding.isImmersion.isImmersionAt s).injective_mfderiv (by simp)

/-- **The tangent space** of the submanifold is the range of the differential. -/
theorem range_deriv (s : A.S) : range (A.deriv s) = tangentVectors T (A.incl s) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    obtain ⟨c, hc, rfl, hv⟩ := Manifold.exists_contMDiff_curve (I := 𝓡 d) s v
    refine ⟨A.incl ∘ c, A.isSmoothEmbedding.contMDiff.comp hc, ?_, rfl, ?_⟩
    · exact (range_comp_subset_range _ _).trans A.range_eq.subset
    · rw [((A.isSmoothEmbedding.contMDiff.mdifferentiable (by simp) (c 0)).hasMFDerivAt.comp 0
        hv).mfderiv]
      exact congrArg (A.deriv (c 0)) (one_smul ℝ v)
  · rintro _ ⟨c, hc, hcT, h0, rfl⟩
    choose g hg using fun t => A.range_eq.symm ▸ hcT (mem_range_self t)
    obtain rfl : A.incl ∘ g = c := funext hg
    have hgc : Continuous g := A.isSmoothEmbedding.isEmbedding.continuous_iff.2 hc.continuous
    have hgs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ g := fun t =>
      (ContMDiffAt.iff_comp_isImmersionAt (A.isSmoothEmbedding.isImmersion.isImmersionAt _)).2
        ⟨hgc.continuousAt, hc t⟩
    obtain rfl : g 0 = s := A.isSmoothEmbedding.isEmbedding.injective h0
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 d) g 0 (1 : ℝ), ?_⟩
    rw [mfderiv_comp 0 (A.isSmoothEmbedding.contMDiff.mdifferentiable (by simp) _)
      (hgs.mdifferentiable (by simp) 0)]
    rfl

variable (f : A.Frame)

/-- The vectors of a frame, as a basis of the model space. -/
def basis : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  f.2.choose.reindex (finCongr (by simp))

/-- The vectors of the basis are those of the frame. -/
theorem vec_eq_basis (i) : (f.vec i : EuclideanSpace ℝ (Fin d)) =
    A.basis f (finCongr (by simp) i) := by
  have h : f.vec i = f.2.choose i := by
    show (f.1.2 i).2 = _
    rw [f.2.choose_spec.2 i]
  rw [h]
  exact ((Basis.reindex_apply f.2.choose (finCongr (by simp)) _).trans
    (congrArg f.2.choose (Equiv.symm_apply_apply _ i))).symm

/-- The values of the complex linear extension. -/
theorem complexFrame_apply (v : Fin d → ℂ) :
    A.complexFrame f v = ∑ k, v k • A.deriv f.1.1 (A.basis f k) := by
  rw [complexFrame, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg (fun w => v k • A.deriv f.1.1 w)
    (A.vec_eq_basis f _)

/-- The values of the complex linear extension on real vectors. -/
theorem complexFrame_ofReal (r : Fin d → ℝ) :
    A.complexFrame f (fun k => (r k : ℂ)) = A.deriv f.1.1 (∑ k, r k • A.basis f k) := by
  rw [complexFrame_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, Complex.coe_smul]

/-- **A frame carries `ℝ^d` onto the tangent space.** -/
theorem image_complexFrame :
    A.complexFrame f '' realVectors d = tangentVectors T (A.incl f.1.1) := by
  rw [← A.range_deriv]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    rw [show v = fun k => ((v k).re : ℂ) from funext fun k => Complex.ext rfl (hv k),
      complexFrame_ofReal]
    exact mem_range_self _
  · rintro _ ⟨w, rfl⟩
    refine ⟨_, fun k => Complex.ofReal_im ((A.basis f).repr w k), ?_⟩
    rw [complexFrame_ofReal, (A.basis f).sum_repr]

/-- **A frame is invertible** where an invertible complex linear map carries `ℝ^d` to the tangent
space. -/
theorem bijective_complexFrame_of_isUnit {W : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hW : IsUnit W)
    (hI : Commute W (FloerAnalysis.Gauge.mulI d))
    (hr : ∀ v ∈ realVectors d, W v ∈ tangentVectors T (A.incl f.1.1)) :
    Bijective (A.complexFrame f) := by
  have hs : Surjective (A.complexFrame f) := fun w => by
    obtain ⟨u, rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hW).2 w
    rw [← A.image_complexFrame f] at hr
    obtain ⟨p, -, hp⟩ := hr (fun k => ((u k).re : ℂ)) fun k => Complex.ofReal_im _
    obtain ⟨q, -, hq⟩ := hr (fun k => ((u k).im : ℂ)) fun k => Complex.ofReal_im _
    refine ⟨p + Complex.I • q, ?_⟩
    have h := DFunLike.congr_fun hI.eq fun k => ((u k).im : ℂ)
    rw [map_add, map_smul, hp, hq]
    refine (congrArg (_ + ·) h.symm).trans ((map_add W _ _).symm.trans (congrArg W ?_))
    funext k
    show ((u k).re : ℂ) + Complex.I * (u k).im = u k
    rw [mul_comm, Complex.re_add_im]
  exact ⟨(A.complexFrame f : (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ).injective_iff_surjective.2 hs, hs⟩

/-- The orientation of the basis is that of the submanifold. -/
theorem orientation_basis : (A.basis f).orientation =
    Orientation.reindex ℝ (EuclideanSpace ℝ (Fin d)) (finCongr (by simp))
      (A.orientation.toFun f.1.1) := by
  rw [← f.2.choose_spec.1]
  exact f.2.choose.orientation_reindex (finCongr (by simp))

/-- The extensions of two frames over one point differ by the matrix of one in the other. -/
theorem complexFrame_eq {f f' : A.Frame} (h : f'.1.1 = f.1.1) (v : Fin d → ℂ) :
    A.complexFrame f' v =
      A.complexFrame f (realMap ((A.basis f).toMatrix (A.basis f')) v) := by
  have hr (j) : realMap ((A.basis f).toMatrix (A.basis f')) v j =
      ∑ k, ((A.basis f).toMatrix (A.basis f') j k : ℂ) * v k := rfl
  simp only [complexFrame_apply, h, hr, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [← (A.basis f).sum_toMatrix_smul_self (A.basis f') k, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, mul_comm, mul_smul, Complex.coe_smul]

/-- The **matrix of a frame** in another one over the same point has positive determinant. -/
theorem det_toMatrix_pos {f f' : A.Frame} (h : f'.1.1 = f.1.1) :
    0 < ((A.basis f).toMatrix (A.basis f')).det := by
  rw [← Basis.det_apply, ← Basis.orientation_eq_iff_det_pos, orientation_basis, orientation_basis]
  exact congrArg (fun s => Orientation.reindex ℝ (EuclideanSpace ℝ (Fin d)) (finCongr (by simp))
    (A.orientation.toFun s)) h.symm

/-- A matrix of positive determinant **changes a frame** to another one over the same point. -/
theorem exists_frame {P : Matrix (Fin d) (Fin d) ℝ} (hP : 0 < P.det) :
    ∃ f' : A.Frame, f'.1.1 = f.1.1 ∧ ∀ v, A.complexFrame f' v = A.complexFrame f (realMap P v) := by
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) ≃ Fin d := finCongr (by simp)
  let f' : A.Frame := OrientedFrameBundle.frameOfMatrix f ⟨P.submatrix e e, by
    show 0 < (P.submatrix e e).det
    rwa [Matrix.det_submatrix_equiv_self]⟩
  have h (k) : A.basis f' k = ∑ j, P j k • A.basis f j := by
    rw [← e.apply_symm_apply k, ← A.vec_eq_basis, ← e.sum_comp]
    refine (OrientedFrameBundle.vec_frameOfMatrix f _ _).trans
      (Finset.sum_congr rfl fun j _ => congrArg₂ _ ?_ (A.vec_eq_basis f j))
    exact congrArg (P (e j)) (e.apply_symm_apply k)
  refine ⟨f', rfl, fun v => ?_⟩
  have hP' : (A.basis f).toMatrix (A.basis f') = P := by
    ext j k
    rw [Basis.toMatrix_apply, h, (A.basis f).repr_sum_self]
  rw [A.complexFrame_eq (f := f) (f' := f') rfl, hP']

end SpinFloer.SpinSubmanifold
