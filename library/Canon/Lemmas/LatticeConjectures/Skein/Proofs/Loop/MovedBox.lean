/-
The box of the part of a moved loop and a state at a vertex.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Model.CollarShape
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# The box of a vertex at the end of the move

The cube is carried into the chart of a vertex with its rows along the first coordinate, its
height along the second and its first coordinate across the sheets, towards the top sheet. Its
quarter heights are the levels of the layers at the end of the move: the arches and the coupon
up to `25 / 32`, the crossing lanes up to `61 / 64`, the caps and legs above. The middle of the
row lies between the places of the top sheet in the body and the coupon.

## Main definitions

* `LatticeConjectures.Skein.StackProfile`: the functions that define the coordinates.
* `LatticeConjectures.Skein.StackProfile.coords`: the coordinates.
* `LatticeConjectures.Skein.StackProfile.back`: the inverse of the coordinates.

## Main results

* `LatticeConjectures.Skein.StackProfile.isPositiveMap_coords`: the coordinates are positive.
-/

open Set RibbonGraphB Real Function
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

/-- The functions of the coordinates of the box of a vertex at the end of the move: along the row
and along the height. -/
structure StackProfile where
  /-- The position along the row. -/
  across : ℝ → ℝ
  /-- The position along the height. -/
  upright : ℝ → ℝ
  contDiff_across : ContDiff ℝ ∞ across
  contDiff_upright : ContDiff ℝ ∞ upright
  deriv_across_pos : ∀ r, 0 < deriv across r
  deriv_upright_pos : ∀ h, 0 < deriv upright h
  across_mem : ∀ r, across r ∈ Ioo (-(3 / 2) : ℝ) (3 / 2)
  upright_mem : ∀ h, upright h ∈ Ioo (-(1 / 2) : ℝ) (5 / 4)
  across_zero : across 0 = -(95 / 64)
  across_half : across (1 / 2) = -(39 / 32)
  across_one : across 1 = 11 / 8
  upright_zero : upright 0 = 0
  upright_quarter : upright (1 / 4) = 25 / 32
  upright_half : upright (1 / 2) = 61 / 64

/-- The height across the sheets of a point of the cube. -/
def depthPlace (d : ℝ) : ℝ :=
  squash (d - 1 / 2) / 4

/-- The middle of the cube lies in the plane of the vertex. -/
theorem depthPlace_half : depthPlace (1 / 2) = 0 := by simp [depthPlace, squash_zero]

/-- The height across the sheets grows with the first coordinate of the cube. -/
theorem hasDerivAt_depthPlace (d : ℝ) :
    ∃ c > 0, HasDerivAt depthPlace c d :=
  ⟨2 / π * (1 / (1 + (d - 1 / 2) ^ 2)) * 1 / 4, by positivity,
    by
      have := ((hasDerivAt_squash (d - 1 / 2)).comp d
        ((hasDerivAt_id d).sub_const (1 / 2))).div_const 4
      change HasDerivAt (fun x => squash (x - 1 / 2) / 4) _ d
      simpa [Function.comp_def] using this⟩

/-- The cube reaches beyond `1 / 16` across the sheets. -/
theorem depthPlace_mem : depthPlace 0 < -(1 / 16) ∧ 1 / 16 < depthPlace 1 := by
  have h := two_mul_arctan (x := 1 / 2) (by norm_num) (by norm_num)
  have h' : arctan 1 < arctan (2 * (1 / 2) / (1 - (1 / 2) ^ 2)) :=
    arctan_strictMono (by norm_num)
  rw [arctan_one, ← h] at h'
  have hq : 1 / 4 < squash (1 / 2) := by
    rw [squash, div_mul_eq_mul_div, lt_div_iff₀ pi_pos]
    linarith
  constructor <;> simp only [depthPlace]
  · rw [show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num, squash_neg]
    linarith
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    linarith

namespace StackProfile

variable (K : StackProfile)

/-- The coordinates in the chart of a vertex of a point of the cube. -/
def coords (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (K.across p.2.1, K.upright p.2.2, depthPlace p.1)

/-- The coordinates lie in the core of the chart. -/
theorem coords_mem (p : ℝ × ℝ × ℝ) :
    (K.coords p : ℝ × ℝ × ℝ) ∈ vertexCoreDom := by
  refine ⟨K.across_mem _, K.upright_mem _, ?_⟩
  have := squash_mem_Ioo (p.1 - 1 / 2)
  constructor <;> simp only [coords, depthPlace] <;> linarith [this.1, this.2]

/-- The coordinates are smooth. -/
theorem contDiff_coords : ContDiff ℝ ∞ K.coords :=
  (K.contDiff_across.comp (contDiff_fst.comp contDiff_snd)).prodMk
    ((K.contDiff_upright.comp (contDiff_snd.comp contDiff_snd)).prodMk
      ((contDiff_squash.comp (contDiff_fst.sub contDiff_const)).div_const 4))

/-- The differential of the coordinates. -/
theorem fderiv_coords_apply (p w : ℝ × ℝ × ℝ) :
    fderiv ℝ K.coords p w = (deriv K.across p.2.1 * w.2.1, deriv K.upright p.2.2 * w.2.2,
      deriv depthPlace p.1 * w.1) := by
  obtain ⟨c, -, hc⟩ := hasDerivAt_depthPlace p.1
  rw [hc.deriv]
  have h1 := ((K.contDiff_across.differentiable (by simp)) p.2.1).hasDerivAt.comp_hasFDerivAt p
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
  have h2 := ((K.contDiff_upright.differentiable (by simp)) p.2.2).hasDerivAt.comp_hasFDerivAt p
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
  have h3 := hc.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have h : HasFDerivAt K.coords _ p := h1.prodMk (h2.prodMk h3)
  rw [h.fderiv]
  simp

/-- The coordinates are a positive map. -/
theorem isPositiveMap_coords : IsPositiveMap K.coords univ where
  contDiffOn := K.contDiff_coords.contDiffOn
  injOn p _ q _ h := by
    simp only [coords, Prod.mk.injEq] at h
    obtain ⟨hr, hh, hd⟩ := h
    have hd' : StrictMono depthPlace := fun a b hab =>
      div_lt_div_of_pos_right (strictMono_squash (by linarith)) (by norm_num)
    exact Prod.ext (hd'.injective hd)
      (Prod.ext ((strictMono_of_deriv_pos K.deriv_across_pos).injective hr)
        ((strictMono_of_deriv_pos K.deriv_upright_pos).injective hh))
  det_pos p _ := by
    obtain ⟨c, hc₀, hc⟩ := hasDerivAt_depthPlace p.1
    have := K.deriv_across_pos p.2.1
    have := K.deriv_upright_pos p.2.2
    simp only [fderiv_coords_apply, hc.deriv, det3]
    simp only [mul_zero, mul_one, zero_mul, sub_zero, zero_add]
    ring_nf
    positivity

/-- The coordinates of a point of the chart as a point of space round the cube. -/
def back : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  invFunOn K.coords univ

/-- The inverse undoes the coordinates. -/
theorem back_coords (p : ℝ × ℝ × ℝ) : K.back (K.coords p) = p :=
  K.isPositiveMap_coords.injOn.leftInvOn_invFunOn (mem_univ p)

/-- The coordinates have an open range, and their inverse is smooth there. -/
theorem contDiffOn_back : IsOpen (range K.coords) ∧ ContDiffOn ℝ ∞ K.back (range K.coords) := by
  rw [← image_univ]
  exact Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ K.contDiff_coords.contDiffOn
    K.isPositiveMap_coords.injOn fun p hp => by
      have h := injective_of_det3_pos _ (K.isPositiveMap_coords.det_pos p hp)
      exact ⟨h, LinearMap.surjective_of_injective
        (f := (fderiv ℝ K.coords p).toLinearMap) h⟩

end StackProfile

end LatticeConjectures.Skein
