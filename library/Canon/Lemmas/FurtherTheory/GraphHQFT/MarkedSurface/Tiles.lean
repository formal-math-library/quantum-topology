/-
Squares around the marked points of a surface.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.BoxOver
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Bare
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Meridians

/-!
# Squares around marked points

A marked point is the middle of a square in its chart, whose second coordinate is the tangent
direction.  The boxes over these squares are embedded in the cylinder over the surface.

## Main definitions

* `MarkedSurface.tile`: the square around a marked point.

## Main results

* `MarkedSurface.isThick_tile`: the box over this square.
-/

open Set HQFT RibbonGraphB Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace MarkedSurface

variable {X : Type*} [TopologicalSpace X] {x : X} {M : MarkedSurface X x} {a : M.marks} {r : ℝ}

/-- The place in the chart, seen from the marked point `a`, of the point of a square with the
coordinates `q`: the second coordinate runs in the direction of `a`. -/
def place (a : M.marks) (r : ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((r / 2) • axis (M.direction a)) -
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      ((r * spinSign a) • rot (Real.pi / 2) (axis (M.direction a)))

theorem place_apply (v : ℝ × ℝ) : place a r v =
    v.2 • (r / 2) • axis (M.direction a) -
      v.1 • (r * spinSign a) • rot (Real.pi / 2) (axis (M.direction a)) :=
  rfl

theorem spinSign_sq (a : M.marks) : spinSign a ^ 2 = 1 := by
  rcases Int.units_eq_one_or (M.orientation.sign a) with h | h <;>
    by_cases h' : M.sign a <;> simp [spinSign, h, h']

theorem norm_place_sq (v : ℝ × ℝ) :
    ‖place a r v‖ ^ 2 = (r / 2) ^ 2 * ((2 * v.1) ^ 2 + v.2 ^ 2) := by
  have hu : axis (M.direction a) 0 ^ 2 + axis (M.direction a) 1 ^ 2 = 1 := by
    have h := norm_axis (v := M.direction a)
    have h' := EuclideanSpace.norm_sq_eq (axis (M.direction a))
    rw [h, Fin.sum_univ_two] at h'
    simpa using h'.symm
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, place_apply]
  simp [rot]
  linear_combination (r / 2) ^ 2 * ((2 * v.1) ^ 2 + v.2 ^ 2) * hu +
    r ^ 2 * v.1 ^ 2 * (axis (M.direction a) 0 ^ 2 + axis (M.direction a) 1 ^ 2) * spinSign_sq a

/-- The point with the coordinates `q` of the square around the marked point `a`, whose middle is
`(1/2, 0)`. -/
def tile (a : M.marks) (r : ℝ) (q : ℝ × ℝ) : M.M :=
  (extChartAt (𝓡 2) (a : M.M)).symm
    (extChartAt (𝓡 2) (a : M.M) a + place a r (q - (1 / 2, 0)))

/-- The coordinates of points of the disc of radius `r` around `a`. -/
def patch (a : M.marks) (r : ℝ) : Set (ℝ × ℝ) :=
  {q | ‖place a r (q - (1 / 2, 0))‖ < r}

theorem isOpen_patch : IsOpen (patch a r) :=
  isOpen_lt (by fun_prop) continuous_const

theorem convex_patch : Convex ℝ (patch a r) := by
  have h : patch a r = (fun q : ℝ × ℝ => q + -(1 / 2, 0)) ⁻¹'
      (place a r ⁻¹' Metric.ball 0 r) := by
    ext q
    simp [patch, sub_eq_add_neg]
  rw [h]
  exact ((convex_ball 0 r).linear_preimage (place a r).toLinearMap).translate_preimage_left _

theorem subset_patch (hr : 0 < r) : Icc 0 1 ×ˢ Icc (-1) 1 ⊆ patch a r := by
  rintro ⟨s, z⟩ ⟨⟨h₀, h₁⟩, h₂, h₃⟩
  refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
  rw [norm_place_sq]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at *
  have h₄ : (2 * (s - 1 / 2)) ^ 2 ≤ 1 := by nlinarith
  have h₅ : z ^ 2 ≤ 1 := by nlinarith
  have := pow_pos hr 2
  nlinarith

theorem tile_mem (hr : IsSmall a r) {q : ℝ × ℝ} (hq : q ∈ patch a r) :
    extChartAt (𝓡 2) (a : M.M) a + place a r (q - (1 / 2, 0)) ∈
      (extChartAt (𝓡 2) (a : M.M)).target :=
  (hr.2 _ (by rwa [mem_ball_iff_norm, add_sub_cancel_left])).1

theorem extChartAt_tile (hr : IsSmall a r) {q : ℝ × ℝ} (hq : q ∈ patch a r) :
    extChartAt (𝓡 2) (a : M.M) (tile a r q) =
      extChartAt (𝓡 2) (a : M.M) a + place a r (q - (1 / 2, 0)) :=
  (extChartAt (𝓡 2) (a : M.M)).right_inv (tile_mem hr hq)

theorem tile_centre : tile a r (1 / 2, 0) = a := by
  simp [tile]

theorem tile_half (z : ℝ) : tile a r (1 / 2, z) = shift a (r / 2 * z) := by
  rw [tile, shift, place_apply]
  simp [smul_smul, mul_comm]

theorem injective_place (hr : 0 < r) : Function.Injective (place a r) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h := norm_place_sq (a := a) (r := r) v
  rw [hv, norm_zero] at h
  have h' : (2 * v.1) ^ 2 + v.2 ^ 2 = 0 := by
    have := pow_pos (half_pos hr) 2
    nlinarith [sq_nonneg (2 * v.1), sq_nonneg v.2]
  have h₁ := sq_nonneg v.1
  have h₂ := sq_nonneg v.2
  exact Prod.ext ((pow_eq_zero_iff two_ne_zero).1 (by nlinarith))
    ((pow_eq_zero_iff two_ne_zero).1 (by nlinarith))

theorem contMDiffOn_tile (hr : IsSmall a r) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (tile a r) (patch a r) := by
  refine (contMDiffOn_extChartAt_symm (a : M.M)).comp (ContDiff.contMDiff ?_).contMDiffOn
    fun q hq => tile_mem hr hq
  fun_prop

theorem injOn_tile (hr : IsSmall a r) : InjOn (tile a r) (patch a r) := by
  intro q hq q' hq' h
  have h' := congrArg (extChartAt (𝓡 2) (a : M.M)) h
  rw [extChartAt_tile hr hq, extChartAt_tile hr hq'] at h'
  exact sub_left_injective (injective_place hr.1 (add_left_cancel h'))

theorem hasFDerivAt_place (q : ℝ × ℝ) : HasFDerivAt (fun q : ℝ × ℝ =>
    extChartAt (𝓡 2) (a : M.M) a + place a r (q - (1 / 2, 0))) (place a r) q :=
  (((place a r).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const _)).const_add _).congr_fderiv
    (ContinuousLinearMap.comp_id _)

theorem injective_mfderiv_tile (hr : IsSmall a r) {q : ℝ × ℝ} (hq : q ∈ patch a r) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (tile a r) q) := by
  have hs : tile a r q ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) (a : M.M)).source := by
    rw [← extChartAt_source (𝓡 2)]
    exact (extChartAt (𝓡 2) (a : M.M)).map_target (tile_mem hr hq)
  have h := mfderiv_comp q (mdifferentiableAt_extChartAt hs)
    (((contMDiffOn_tile hr).contMDiffAt (isOpen_patch.mem_nhds hq)).mdifferentiableAt (by simp))
  have he : extChartAt (𝓡 2) (a : M.M) ∘ tile a r =ᶠ[𝓝 q] fun q =>
      extChartAt (𝓡 2) (a : M.M) a + place a r (q - (1 / 2, 0)) := by
    filter_upwards [isOpen_patch.mem_nhds hq] with q hq
    exact extChartAt_tile hr hq
  rw [he.mfderiv_eq, mfderiv_eq_fderiv, (hasFDerivAt_place q).fderiv] at h
  intro v w hvw
  refine injective_place hr.1 (a := a) ?_
  exact (DFunLike.congr_fun h v).trans ((congrArg (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (extChartAt (𝓡 2) (a : M.M)) (tile a r q)) hvw).trans (DFunLike.congr_fun h w).symm)

/-- The derivative of a map to a surface, read in the chart at its value. -/
theorem mfderiv_eq_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → M.M}
    {q : E} {b : M.M} (hb : f q = b) (hf : ContinuousAt f q) {L : E →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hL : HasFDerivAt (extChartAt (𝓡 2) b ∘ f) L q) :
    (show E →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, E) (𝓡 2) f q) = L := by
  subst hb
  exact HasMFDerivAt.mfderiv ⟨hf, hL.hasFDerivWithinAt⟩

theorem mfderiv_tile_centre (hr : IsSmall a r) :
    (show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (tile a r) (1 / 2, 0)) = place a r := by
  have hc : ((1 / 2 : ℝ), (0 : ℝ)) ∈ patch a r :=
    subset_patch hr.1 ⟨by norm_num, by norm_num⟩
  have hn := isOpen_patch.mem_nhds hc
  refine mfderiv_eq_of_hasFDerivAt tile_centre ((contMDiffOn_tile hr).continuousOn.continuousAt hn)
    ((hasFDerivAt_place (a := a) (r := r) _).congr_of_eventuallyEq ?_)
  filter_upwards [hn] with q hq
  exact extChartAt_tile hr hq

/-- **The boxes over the marked points.**  The box over the square around a marked point is embedded
in the cylinder as an arc of a ribbon graph is that has the sign of this point. -/
theorem isThick_tile (hr : IsSmall a r) :
    IsThick M.bare.cylinderCobordism.toCobordism univ (boxOver M.bare (M.sign a) (tile a r)) := by
  refine isThick_boxOver (M := M.bare) isOpen_patch convex_patch (subset_patch hr.1)
    (contMDiffOn_tile hr) (injOn_tile hr) (fun q hq => injective_mfderiv_tile hr hq) ?_
  have hu : axis (M.direction a) 0 ^ 2 + axis (M.direction a) 1 ^ 2 = 1 := by
    have h := norm_axis (v := M.direction a)
    have h' := EuclideanSpace.norm_sq_eq (axis (M.direction a))
    rw [h, Fin.sum_univ_two] at h'
    simpa using h'.symm
  have hd : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
      place a r (Basis.finTwoProd ℝ i)) = r ^ 2 / 2 * spinSign a := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, place_apply]
    simp [rot]
    linear_combination r ^ 2 / 2 * spinSign a * hu
  have hs : speed (M.sign a) * (((M.orientation.sign a : ℤˣ) : ℤ) : ℝ) = -spinSign a := by
    by_cases h : M.sign a <;> simp [spinSign, speed, h]
  have hs' := (congrArg (fun m => speed (M.sign a) * (((M.orientation.sign m : ℤˣ) : ℤ) : ℝ))
    (tile_centre (a := a) (r := r))).trans hs
  have hd' := (congrArg (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (funext fun i =>
    DFunLike.congr_fun (mfderiv_tile_centre hr) (Basis.finTwoProd ℝ i))).trans hd
  refine (congrArg₂ (· * ·) hs' hd').trans_lt ?_
  have := pow_pos hr.1 2
  nlinarith [spinSign_sq a]

end MarkedSurface

end FurtherTheory.GraphHQFT
