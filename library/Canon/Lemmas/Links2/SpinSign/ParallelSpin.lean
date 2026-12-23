/-
The spin structure of a parallelized 3-manifold.
-/
import Canon.Lemmas.Links2.SpinSign.Parallelization
import Canon.Lemmas.Skein.BandFrameLoop
import Canon.Lemmas.Skein.FrameSign.SurfaceSpin

/-!
# The spin structure of a parallelization

A parallelization of an oriented 3-manifold turns frames of tangent vectors into frames of `ℝ³`. The
double covering of the frames of `ℝ³` pulls back to a double covering of the frame bundle, a spin
structure of the manifold.

## Main definitions

* `Published2.Links.FrameSign.frameMap`: the frames of `ℝ³` given by the frames of the manifold.
* `Published2.Links.FrameSign.parallelSpin`: the spin structure of a parallelization.
-/

noncomputable section

open Bundle Module Set Manifold FundamentalGroup
open scoped Manifold ContDiff Topology

namespace Published2.Links.FrameSign

open Skein.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {τ : TangentBundle I M → Fin 3 → ℝ} {o : Manifold.Orientation I M}

/-- The coordinates of the vectors of a frame, in columns. -/
def coordMatrix (τ : TangentBundle I M → Fin 3 → ℝ) (h : 3 = finrank ℝ E)
    (p : OrientedFrameBundle o) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun l k => τ (p.1.2 (Fin.cast h k)) l

theorem continuous_coordMatrix (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E) :
    Continuous (coordMatrix (o := o) τ h) :=
  continuous_pi fun l => continuous_pi fun k => (continuous_apply l).comp
    (hτ.continuous.comp ((continuous_apply (Fin.cast h k)).comp
      (continuous_snd.comp continuous_subtype_val)))

/-- The matrix of a basis of a tangent space is the matrix of its coordinates. -/
theorem coordMatrix_eq_toMatrix (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E)
    {p : OrientedFrameBundle o} {b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p.1.1)}
    (hb : ∀ i, p.1.2 i = ⟨p.1.1, b i⟩) : coordMatrix τ h p = (Pi.basisFun ℝ (Fin 3)).toMatrix
      ((b.reindex (finCongr h.symm)).map (equivAt hτ h p.1.1)) := by
  ext l k
  rw [coordMatrix, Matrix.of_apply, hb, Basis.toMatrix_apply, Pi.basisFun_repr, Basis.map_apply,
    Basis.reindex_apply, equivAt_apply]
  rfl

/-- The vectors of a frame have independent coordinates. -/
theorem det_coordMatrix_ne_zero (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E)
    (p : OrientedFrameBundle o) : (coordMatrix τ h p).det ≠ 0 := by
  obtain ⟨b, -, hb⟩ := p.2
  rw [coordMatrix_eq_toMatrix hτ h hb, ← Basis.det_apply]
  exact (Basis.isUnit_det _ _).ne_zero

/-- The coordinates of the vectors of a frame that turns in the plane of two of its vectors. -/
theorem apply_rotatedVec (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E)
    (p : OrientedFrameBundle o) (i j k : Fin 3) (z : Circle) :
    τ ⟨p.1.1, OrientedFrameBundle.rotatedVec p (Fin.cast h i) (Fin.cast h j) z (Fin.cast h k)⟩ =
      if k = i then (z : ℂ).re • (coordMatrix τ h p).col i + (z : ℂ).im • (coordMatrix τ h p).col j
      else if k = j then
        -(z : ℂ).im • (coordMatrix τ h p).col i + (z : ℂ).re • (coordMatrix τ h p).col j
      else (coordMatrix τ h p).col k := by
  have hcol : ∀ m, (coordMatrix τ h p).col m =
      τ ⟨p.1.1, OrientedFrameBundle.vec p (Fin.cast h m)⟩ := fun m =>
    congrArg τ (OrientedFrameBundle.totalSpaceMk_vec p (Fin.cast h m)).symm
  unfold OrientedFrameBundle.rotatedVec
  simp only [(Fin.cast_injective h).eq_iff, hcol]
  split_ifs
  · rw [hτ.map_add, hτ.map_smul, hτ.map_smul]
  · rw [hτ.map_add, hτ.map_smul, hτ.map_smul]
  · rfl

/-- The side of the parallelization: `1` if it preserves the orientation, and `-1` otherwise, read
off a frame. -/
def side (τ : TangentBundle I M → Fin 3 → ℝ) (h : 3 = finrank ℝ E) (p₀ : OrientedFrameBundle o) :
    ℝ :=
  if 0 < (coordMatrix τ h p₀).det then 1 else -1

theorem side_mul_side (h : 3 = finrank ℝ E) (p₀ : OrientedFrameBundle o) :
    side τ h p₀ * side τ h p₀ = 1 := by
  unfold side
  split_ifs <;> norm_num

variable [ConnectedSpace M]

/-- All frames are on the same side. -/
theorem side_mul_det_pos (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E)
    (p₀ p : OrientedFrameBundle o) : 0 < side τ h p₀ * (coordMatrix τ h p).det := by
  have := Skein.pathConnectedSpace_orientedFrameBundle p₀
  have hc : Continuous fun p : OrientedFrameBundle o => side τ h p₀ * (coordMatrix τ h p).det :=
    continuous_const.mul (continuous_coordMatrix hτ h).matrix_det
  have h0 : 0 < side τ h p₀ * (coordMatrix τ h p₀).det := by
    unfold side
    split_ifs with h1
    · rwa [one_mul]
    · rw [neg_one_mul, neg_pos]
      exact lt_of_le_of_ne (not_lt.1 h1) (det_coordMatrix_ne_zero hτ h p₀)
  by_contra hp
  obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨p, not_lt.1 hp⟩ ⟨p₀, h0.le⟩
  rcases mul_eq_zero.1 hq with h1 | h1
  · have h2 := side_mul_side (τ := τ) h p₀
    rw [h1, mul_zero] at h2
    exact zero_ne_one h2
  · exact det_coordMatrix_ne_zero hτ h q h1

theorem side_smul_mem (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E)
    (p₀ p : OrientedFrameBundle o) : side τ h p₀ • coordMatrix τ h p ∈ Matrix.DetPos (Fin 3) := by
  show 0 < (side τ h p₀ • coordMatrix τ h p).det
  rw [Matrix.det_smul, Fintype.card_fin, pow_succ, sq, side_mul_side, one_mul]
  exact side_mul_det_pos hτ h p₀ p

/-- The frame of `ℝ³` given by a frame of the manifold: its coordinates in columns, up to the sign
that makes the determinant positive. -/
def frameMap (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E) (p₀ : OrientedFrameBundle o) :
    C(OrientedFrameBundle o, Frame) where
  toFun p := ⟨side τ h p₀ • coordMatrix τ h p, side_smul_mem hτ h p₀ p⟩
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_coordMatrix hτ h).const_smul (side τ h p₀)) _

/-- A frame that turns in the plane of two of its vectors is turned in `ℝ³`. -/
theorem frameMap_comp_rotationLoop (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E)
    (p₀ p : OrientedFrameBundle o) (i j : Fin 3) (hij : Fin.cast h i ≠ Fin.cast h j) :
    (frameMap hτ h p₀).comp (OrientedFrameBundle.rotationLoop p (Fin.cast h i) (Fin.cast h j) hij) =
      turn (frameMap hτ h p₀ p) i j fun h' => hij (congrArg _ h') := by
  have hne : i ≠ j := fun h' => hij (congrArg _ h')
  refine ContinuousMap.ext fun z => Subtype.ext (Matrix.ext fun l k => ?_)
  have h1 := congrFun (apply_rotatedVec hτ h p i j k z) l
  refine (congrArg (side τ h p₀ * ·) h1).trans ?_
  rw [coe_turn, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.planeRotation_apply, frameMap, ContinuousMap.coe_mk, Matrix.smul_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hne ⊢ <;> ring

/-- **The spin structure of a parallelization** of an oriented 3-manifold: the double covering of
the frame bundle pulled back from the nontrivial double covering of the frames of `ℝ³`. -/
def parallelSpin (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E) (p₀ : OrientedFrameBundle o) :
    SpinStructureB o p₀ :=
  ⟨spinPullback (frameMap hτ h p₀) p₀, fun p i j hij g hg => by
    obtain ⟨i, rfl⟩ : ∃ i', Fin.cast h i' = i := ⟨Fin.cast h.symm i, by simp⟩
    obtain ⟨j, rfl⟩ : ∃ j', Fin.cast h j' = j := ⟨Fin.cast h.symm j, by simp⟩
    rw [spinPullback_eq_seg _ hg]
    exact (congrArg (fun c : C(Circle, Frame) =>
      seg (fun t : ℝ => c (Circle.exp (2 * Real.pi * t))) 0 1)
        (frameMap_comp_rotationLoop hτ h p₀ p i j hij)).trans (seg_turn _ _ _ _)⟩

end Published2.Links.FrameSign
