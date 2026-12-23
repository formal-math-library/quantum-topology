/-
A column of the unit ball that turns around its centre.
-/
import Canon.Lemmas.DGGPR.CubeFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.FurtherNotions.SurfaceGluing.BentArc
import Canon.FurtherNotions.SurfaceGluing.ForkBall

/-!
# A column of the ball

The column over the cube is bent around the centre of the unit ball.  Figures in this column, and
all other ribbons in the ball, are compared by their coordinates in space.

## Main definitions

* `FurtherNotions.SurfaceGluing.columnTurn`: the column in space.
* `FurtherNotions.SurfaceGluing.columnChart M`: the column in the ball.
* `FurtherNotions.SurfaceGluing.reading M`: a point of a ribbon, with its vectors, in space.

## Main results

* `FurtherNotions.SurfaceGluing.isSpaceChart_columnChart`: the column is embedded in the ball.
* `FurtherNotions.SurfaceGluing.image_columnChart_fst`,
  `FurtherNotions.SurfaceGluing.image_columnChart_snd`: ribbons and coupons of the column, read in
  space.
-/

open CategoryTheory BordismB RibbonGraphB Set DefectTQFT DefectTQFT.ArcBall
open DGGPR.Spanning (column columnSlab columnSlab_subset_column)
open LatticeConjectures.Skein (IsSpaceChart)
open scoped Manifold ContDiff Real

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

/-! ### The column in space -/

/-- The column as a part of the cube that is swept around the centre. -/
def columnPoint (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 4 + p.1 / 2, 1 / 12 + 5 / 6 * p.2.1, columnRadius p.2.2)

/-- The column in space: the height becomes the distance from the origin. -/
def columnTurn (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ArcBall.rotation (sweep (columnPoint p))

theorem contDiff_columnPoint : ContDiff ℝ ∞ columnPoint := by
  unfold columnPoint columnRadius
  fun_prop

theorem contDiff_columnTurn : ContDiff ℝ ∞ columnTurn :=
  ArcBall.rotation.contDiff.comp (contDiff_sweep.comp contDiff_columnPoint)

theorem fderiv_columnPoint (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ columnPoint p v = (v.1 / 2, 5 / 6 * v.2.1, v.2.2 / 8) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => 1 / 4 + p.1 / 2)
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_fst.mul_const _).const_add _
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => 1 / 12 + 5 / 6 * p.2.1)
      ((5 / 6 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      p := (hasFDerivAt_snd.fst.const_mul _).const_add _
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => columnRadius p.2.2)
      ((32 : ℝ)⁻¹ • (4 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((hasFDerivAt_snd.snd.const_mul (4 : ℝ)).const_add 5).mul_const _
  refine (congrArg (· v) (show HasFDerivAt columnPoint _ p from
    h1.prodMk (h2.prodMk h3)).fderiv).trans ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The middle plane of the column. -/
theorem columnTurn_mid (y t : ℝ) : columnTurn (1 / 2, y, t) =
    (columnRadius t * Real.sin (π * (5 * y - 1) / 3), 0,
      -(columnRadius t * Real.cos (π * (5 * y - 1) / 3))) := by
  have h : 2 * π * (1 / 12 + 5 / 6 * y) = π * (5 * y - 1) / 3 + π / 2 := by ring
  rw [columnTurn, sweep, ArcBall.rotation_apply]
  simp only [direction, columnPoint, h, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  norm_num

/-- Its normal vectors. -/
theorem fderiv_columnTurn_mid (y t : ℝ) :
    fderiv ℝ columnTurn (1 / 2, y, t) (1, 0, 0) = (0, columnRadius t / 2, 0) := by
  have h1 := HasFDerivAt.comp _
    (contDiff_sweep.differentiable (by simp) (columnPoint (1 / 2, y, t))).hasFDerivAt
    ((contDiff_columnPoint.differentiable (by simp) (1 / 2, y, t)).hasFDerivAt)
  refine (congrArg (· ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (show HasFDerivAt columnTurn _ _ from
    ArcBall.rotation.hasFDerivAt.comp _ h1).fderiv).trans ?_
  show ArcBall.rotation (fderiv ℝ sweep _ (fderiv ℝ columnPoint _ _)) = _
  rw [fderiv_columnPoint, fderiv_sweep, fderiv_direction, ArcBall.rotation_apply]
  norm_num [columnPoint]
  ring

/-! ### The column in the ball -/

/-- The column lies in the domain of the sweep. -/
theorem columnPoint_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ column) : columnPoint p ∈ openCube := by
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hp
  dsimp only at h1 h2 h3 h4
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [columnPoint, columnRadius] <;> linarith

variable (M : CGP.UnitBall.Model)

/-- The column in the ball. -/
def columnChart (p : ℝ × ℝ × ℝ) : M.W.carrier :=
  forkChart M (columnPoint p)

/-- **The column is embedded in the ball.** -/
theorem isSpaceChart_columnChart :
    IsSpaceChart M.W.orientation (columnChart M) (columnPoint ⁻¹' openCube) where
  isOpen := isOpen_openCube.preimage contDiff_columnPoint.continuous
  contMDiffOn := (contMDiffOn_forkChart M).comp contDiff_columnPoint.contMDiff.contMDiffOn
    fun _ h => h
  injOn p hp q hq h := by
    have h1 := injOn_forkChart M hp hq h
    simp only [columnPoint, columnRadius, Prod.mk.injEq] at h1
    exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
  preservesAt p hp := by
    refine (preservesAt_forkChart M hp).comp (preservesAt_space_of_det3_pos ?_)
      (((contMDiffOn_forkChart M).contMDiffAt (isOpen_openCube.mem_nhds hp)).mdifferentiableAt
        (by simp)) (contDiff_columnPoint.differentiable (by simp) p).mdifferentiableAt
    simp only [fderiv_columnPoint, det3]
    norm_num

theorem ballPoint_columnChart {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    ballPoint M (columnChart M p) = columnTurn p :=
  congrArg ArcBall.rotation (ι_forkChart M (columnPoint_mem hp))

theorem mfderiv_ballPoint_columnChart {p : ℝ × ℝ × ℝ} (hp : p ∈ column) (v : ℝ × ℝ × ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) (columnChart M p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (columnChart M) p v) : ℝ × ℝ × ℝ) =
      fderiv ℝ columnTurn p v := by
  have hO := (isSpaceChart_columnChart M).isOpen
  refine (mfderiv_comp_apply p ((contMDiff_ballPoint M).mdifferentiable (by simp) _)
    ((isSpaceChart_columnChart M).mdifferentiableAt (columnPoint_mem hp)) v).symm.trans ?_
  have he : ballPoint M ∘ columnChart M =ᶠ[nhds p] columnTurn :=
    (hO.eventually_mem (columnPoint_mem hp)).mono fun q hq =>
      congrArg ArcBall.rotation (ι_forkChart M hq)
  rw [he.mfderiv_eq, mfderiv_eq_fderiv]
  rfl

/-! ### Ribbons in space -/

variable {C : Type u}

/-- A point of a ribbon in the ball, with its two vectors, read in space. -/
def reading (z : Σ x : M.W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
  (ballPoint M z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) z.1 z.2.1,
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) z.1 z.2.2.1, z.2.2.2)

theorem reading_injective : Function.Injective (reading M (C := C)) := by
  rintro ⟨x, τ, n, X⟩ ⟨x', τ', n', X'⟩ h
  obtain rfl : x = x' := ballPoint_injective M (congrArg Prod.fst h)
  obtain rfl : τ = τ' := mfderiv_ballPoint_injective M x (congrArg (fun z => z.2.1) h)
  obtain rfl : n = n' := mfderiv_ballPoint_injective M x (congrArg (fun z => z.2.2.1) h)
  obtain rfl : X = X' := congrArg (fun z => z.2.2.2) h
  rfl

/-- **Ribbons of the column, read in space.** -/
theorem image_columnChart_fst [Category.{v} C] {F : Figure C} (hF : ∀ z ∈ F.1, z.1 ∈ column) :
    (Figure.image (𝓡∂ (2 + 1)) (columnChart M) F).1 = reading M ⁻¹' (F.map columnTurn).1 := by
  have key : ∀ z ∈ F.1, reading M ⟨columnChart M z.1,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (columnChart M) z.1 z.2.1,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (columnChart M) z.1 z.2.2.1, z.2.2.2⟩ =
      (columnTurn z.1, fderiv ℝ columnTurn z.1 z.2.1, fderiv ℝ columnTurn z.1 z.2.2.1, z.2.2.2) :=
    fun z hz => Prod.ext (ballPoint_columnChart M (hF z hz))
      (Prod.ext (mfderiv_ballPoint_columnChart M (hF z hz) _)
        (Prod.ext (mfderiv_ballPoint_columnChart M (hF z hz) _) rfl))
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (key z hz).symm⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz, reading_injective M ((key z hz).trans h)⟩

/-- **Coupons of the column, read in space.** -/
theorem image_columnChart_snd [Category.{v} C] {F : Figure C}
    (hF : ∀ w ∈ F.2, ∀ q, w.1 q ∈ column) :
    (Figure.image (𝓡∂ (2 + 1)) (columnChart M) F).2 = {w | ∃ w₀ ∈ F.2, w.2 = w₀.2 ∧
      IsSameCoupon (columnTurn ∘ w₀.1) (ballPoint M ∘ w.1)} := by
  refine Set.ext fun w => exists_congr fun w₀ =>
    and_congr_right fun hw => and_congr_right fun _ => ?_
  have h : ballPoint M ∘ columnChart M ∘ w₀.1 = columnTurn ∘ w₀.1 :=
    funext fun q => ballPoint_columnChart M (hF w₀ hw q)
  rw [← h]
  exact ⟨fun h => h.comp_left _, fun ⟨ρ, hρ, h⟩ => ⟨ρ, fun q => ballPoint_injective M (hρ q), h⟩⟩

end FurtherNotions.SurfaceGluing

end
