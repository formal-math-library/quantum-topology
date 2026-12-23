/-
A family of maps of the open solid torus continued over the circle times the 3-ball.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Maps of `S¹ × B³` from isotopies of the open solid torus

Coordinates are `(u, a, b) : ℂ × ℝ × ℂ` with `u ≠ 0`, the ring being
`‖u‖ = 1, a² + ‖b‖² ≤ 1`.  A point with `‖b‖ < 1` has the height `s = a / √(1 - ‖b‖²)`, which is
`1` on the upper half sphere and `-1` on the lower one.  A family `Ψ s` of maps of the pairs
`(u, b)`, the identity for `‖b‖` near `1`, acts by `(u', b') = Ψ s (u, b)` with the height kept.
A constant family gives the cone extension of a map of the solid torus; a family that is the
identity at `-1` moves the upper half sphere alone.

## Main results

* `Kirby.solidTorusMap`, `Kirby.solidTorusMap_solidTorusMap`.
* `Kirby.contDiffOn_solidTorusMap`, `Kirby.det_fderiv_solidTorusMap_pos`.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Kirby

/-- The pairs `(u, b)` with `u ≠ 0` and `‖b‖ < 1`. -/
def openSolidTorus : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ ‖p.2‖ < 1}

/-- A smooth family of maps of the open solid torus, keeping `‖u‖`, with the identity for
`ρ ≤ ‖b‖`, and the inverse family. -/
structure SolidTorusFamily where
  /-- The family. -/
  toFun : ℝ → ℂ × ℂ → ℂ × ℂ
  /-- The inverse family. -/
  invFun : ℝ → ℂ × ℂ → ℂ × ℂ
  /-- The radius outside which the maps are the identity. -/
  radius : ℝ
  radius_lt_one : radius < 1
  contDiffOn_toFun : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℂ => toFun x.1 x.2) (univ ×ˢ openSolidTorus)
  contDiffOn_invFun :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℂ => invFun x.1 x.2) (univ ×ˢ openSolidTorus)
  mapsTo_toFun : ∀ s, MapsTo (toFun s) openSolidTorus openSolidTorus
  mapsTo_invFun : ∀ s, MapsTo (invFun s) openSolidTorus openSolidTorus
  left_inv : ∀ s, ∀ p ∈ openSolidTorus, invFun s (toFun s p) = p
  right_inv : ∀ s, ∀ p ∈ openSolidTorus, toFun s (invFun s p) = p
  norm_fst : ∀ s, ∀ p ∈ openSolidTorus, ‖(toFun s p).1‖ = ‖p.1‖
  toFun_eq_self : ∀ s, ∀ p ∈ openSolidTorus, radius ≤ ‖p.2‖ → toFun s p = p

namespace SolidTorusFamily

variable (Ψ : SolidTorusFamily)

/-- The inverse family fixes what the family fixes. -/
theorem invFun_eq_self (s : ℝ) {p : ℂ × ℂ} (hp : p ∈ openSolidTorus) (h : Ψ.radius ≤ ‖p.2‖) :
    Ψ.invFun s p = p := by
  conv_lhs => rw [← Ψ.toFun_eq_self s p hp h]
  exact Ψ.left_inv s p hp

/-- The inverse family as a family. -/
@[simps toFun invFun radius]
def symm : SolidTorusFamily where
  toFun := Ψ.invFun
  invFun := Ψ.toFun
  radius := Ψ.radius
  radius_lt_one := Ψ.radius_lt_one
  contDiffOn_toFun := Ψ.contDiffOn_invFun
  contDiffOn_invFun := Ψ.contDiffOn_toFun
  mapsTo_toFun := Ψ.mapsTo_invFun
  mapsTo_invFun := Ψ.mapsTo_toFun
  left_inv := Ψ.right_inv
  right_inv := Ψ.left_inv
  norm_fst s p hp := by
    conv_rhs => rw [← Ψ.right_inv s p hp]
    exact (Ψ.norm_fst s _ (Ψ.mapsTo_invFun s hp)).symm
  toFun_eq_self s _ hp h := Ψ.invFun_eq_self s hp h

end SolidTorusFamily

/-- The height of a point `(u, a, b)` with `‖b‖ < 1`. -/
def ringHeight (x : ℂ × ℝ × ℂ) : ℝ := x.2.1 / √(1 - ‖x.2.2‖ ^ 2)

/-- The map of `(u, a, b)` given by a family: apply the member of the height, keep the height. -/
def solidTorusMap (Ψ : SolidTorusFamily) (x : ℂ × ℝ × ℂ) : ℂ × ℝ × ℂ :=
  if ‖x.2.2‖ < 1 then
    ((Ψ.toFun (ringHeight x) (x.1, x.2.2)).1,
      ringHeight x * √(1 - ‖(Ψ.toFun (ringHeight x) (x.1, x.2.2)).2‖ ^ 2),
      (Ψ.toFun (ringHeight x) (x.1, x.2.2)).2)
  else x

variable (Ψ : SolidTorusFamily)

theorem sqrt_one_sub_sq_pos {b : ℂ} (hb : ‖b‖ < 1) : 0 < √(1 - ‖b‖ ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [norm_nonneg b])

/-- Where `ρ ≤ ‖b‖` nothing moves. -/
theorem solidTorusMap_eq_self {x : ℂ × ℝ × ℂ} (hx : x.1 ≠ 0) (h : Ψ.radius ≤ ‖x.2.2‖) :
    solidTorusMap Ψ x = x := by
  rw [solidTorusMap]
  split_ifs with hb
  · rw [Ψ.toFun_eq_self _ _ ⟨hx, hb⟩ h]
    dsimp only
    rw [ringHeight, div_mul_cancel₀ _ (sqrt_one_sub_sq_pos hb).ne']
  · rfl

/-- The points with `u ≠ 0` are mapped to such points. -/
theorem mapsTo_solidTorusMap :
    MapsTo (solidTorusMap Ψ) {x | x.1 ≠ 0} {x | x.1 ≠ 0} := fun x hx => by
  rw [solidTorusMap]
  split_ifs with hb
  · exact (Ψ.mapsTo_toFun (ringHeight x) (show (x.1, x.2.2) ∈ openSolidTorus from ⟨hx, hb⟩)).1
  · exact hx

/-- `‖u‖` is kept. -/
theorem norm_solidTorusMap_fst {x : ℂ × ℝ × ℂ} (hx : x.1 ≠ 0) :
    ‖(solidTorusMap Ψ x).1‖ = ‖x.1‖ := by
  rw [solidTorusMap]
  split_ifs with hb
  · exact Ψ.norm_fst _ _ ⟨hx, hb⟩
  · rfl

/-- The height is kept. -/
theorem ringHeight_solidTorusMap {x : ℂ × ℝ × ℂ} (hx : x.1 ≠ 0) (hb : ‖x.2.2‖ < 1) :
    ringHeight (solidTorusMap Ψ x) = ringHeight x := by
  rw [solidTorusMap, if_pos hb]
  exact mul_div_cancel_right₀ _
    (sqrt_one_sub_sq_pos (Ψ.mapsTo_toFun (ringHeight x)
      (show (x.1, x.2.2) ∈ openSolidTorus from ⟨hx, hb⟩)).2).ne'

/-- The inverse family gives the inverse map. -/
theorem solidTorusMap_solidTorusMap {x : ℂ × ℝ × ℂ} (hx : x.1 ≠ 0) :
    solidTorusMap Ψ.symm (solidTorusMap Ψ x) = x := by
  by_cases hb : ‖x.2.2‖ < 1
  · have hp : (x.1, x.2.2) ∈ openSolidTorus := ⟨hx, hb⟩
    have h := ringHeight_solidTorusMap Ψ hx hb
    have hm := (Ψ.mapsTo_toFun (ringHeight x) hp).2
    have hval : solidTorusMap Ψ x = ((Ψ.toFun (ringHeight x) (x.1, x.2.2)).1,
        ringHeight x * √(1 - ‖(Ψ.toFun (ringHeight x) (x.1, x.2.2)).2‖ ^ 2),
        (Ψ.toFun (ringHeight x) (x.1, x.2.2)).2) := if_pos hb
    rw [solidTorusMap, if_pos (by rw [hval]; exact hm), h, hval]
    simp only [SolidTorusFamily.symm_toFun, Prod.mk.eta, Ψ.left_inv _ _ hp]
    rw [ringHeight, div_mul_cancel₀ _ (sqrt_one_sub_sq_pos hb).ne']
  · have hval : solidTorusMap Ψ x = x := if_neg hb
    rw [hval]
    exact if_neg hb

/-- The map is smooth where `u ≠ 0`. -/
theorem contDiffOn_solidTorusMap : ContDiffOn ℝ ∞ (solidTorusMap Ψ) {x | x.1 ≠ 0} := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  by_cases hb : ‖x.2.2‖ < 1
  · have ha : ContDiffAt ℝ ∞ ringHeight x :=
      (contDiff_fst.comp contDiff_snd).contDiffAt.div
        (ContDiffAt.sqrt (f := fun y : ℂ × ℝ × ℂ => 1 - ‖y.2.2‖ ^ 2)
          (contDiffAt_const.sub ((contDiff_snd.comp contDiff_snd).norm_sq ℝ).contDiffAt)
          (by nlinarith [norm_nonneg x.2.2]))
        (sqrt_one_sub_sq_pos hb).ne'
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ openSolidTorus) :=
      isOpen_univ.prod ((isOpen_ne.preimage continuous_fst).inter
        (isOpen_lt continuous_snd.norm continuous_const))
    have hΨ : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ × ℂ => Ψ.toFun (ringHeight x) (x.1, x.2.2)) x :=
      (Ψ.contDiffOn_toFun.contDiffAt (hopen.mem_nhds (show ((ringHeight x, x.1, x.2.2) : ℝ × ℂ × ℂ) ∈ univ ×ˢ openSolidTorus from
        ⟨trivial, hx, hb⟩))).comp x
        (f := fun x : ℂ × ℝ × ℂ => (ringHeight x, x.1, x.2.2))
        (ha.prodMk (contDiffAt_fst.prodMk (contDiff_snd.comp contDiff_snd).contDiffAt))
    have hm := (Ψ.mapsTo_toFun (ringHeight x) (show (x.1, x.2.2) ∈ openSolidTorus from ⟨hx, hb⟩)).2
    have hsqrt : ContDiffAt ℝ ∞
        (fun x : ℂ × ℝ × ℂ => √(1 - ‖(Ψ.toFun (ringHeight x) (x.1, x.2.2)).2‖ ^ 2)) x :=
      (contDiffAt_const.sub (ContDiffAt.norm_sq ℝ hΨ.snd)).sqrt
        (by nlinarith [norm_nonneg (Ψ.toFun (ringHeight x) (x.1, x.2.2)).2])
    refine (hΨ.fst.prodMk ((ha.mul hsqrt).prodMk hΨ.snd)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt ((continuous_snd.comp continuous_snd).norm)
      continuous_const).mem_nhds hb] with y hy
    exact if_pos hy
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    have hr : Ψ.radius < ‖x.2.2‖ := Ψ.radius_lt_one.trans_le (not_lt.1 hb)
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hx,
      (isOpen_lt continuous_const ((continuous_snd.comp continuous_snd).norm)).mem_nhds hr]
      with y h1 h2
    exact solidTorusMap_eq_self Ψ h1 h2.le

/-- The ring is mapped to itself. -/
theorem solidTorusMap_sq_le_one {x : ℂ × ℝ × ℂ} (hx : x.1 ≠ 0)
    (h : x.2.1 ^ 2 + ‖x.2.2‖ ^ 2 ≤ 1) :
    (solidTorusMap Ψ x).2.1 ^ 2 + ‖(solidTorusMap Ψ x).2.2‖ ^ 2 ≤ 1 := by
  by_cases hb : ‖x.2.2‖ < 1
  · rw [solidTorusMap, if_pos hb]
    have hm := (Ψ.mapsTo_toFun (ringHeight x) (show (x.1, x.2.2) ∈ openSolidTorus from ⟨hx, hb⟩)).2
    set b' := (Ψ.toFun (ringHeight x) (x.1, x.2.2)).2
    have hs : ringHeight x ^ 2 ≤ 1 := by
      rw [ringHeight, div_pow, Real.sq_sqrt (by nlinarith [norm_nonneg x.2.2]),
        div_le_one (by nlinarith [norm_nonneg x.2.2])]
      linarith
    have h1 : (0 : ℝ) ≤ 1 - ‖b'‖ ^ 2 := by nlinarith [norm_nonneg b']
    rw [mul_pow, Real.sq_sqrt h1]
    linarith [mul_le_mul_of_nonneg_right hs h1]
  · rwa [solidTorusMap, if_neg hb]

/-- The boundary of the ring is mapped to itself. -/
theorem solidTorusMap_sq_eq_one {x : ℂ × ℝ × ℂ} (hx : x.1 ≠ 0)
    (h : x.2.1 ^ 2 + ‖x.2.2‖ ^ 2 = 1) :
    (solidTorusMap Ψ x).2.1 ^ 2 + ‖(solidTorusMap Ψ x).2.2‖ ^ 2 = 1 := by
  by_cases hb : ‖x.2.2‖ < 1
  · rw [solidTorusMap, if_pos hb]
    have hm := (Ψ.mapsTo_toFun (ringHeight x) (show (x.1, x.2.2) ∈ openSolidTorus from ⟨hx, hb⟩)).2
    set b' := (Ψ.toFun (ringHeight x) (x.1, x.2.2)).2
    have hs : ringHeight x ^ 2 = 1 := by
      rw [ringHeight, div_pow, Real.sq_sqrt (by nlinarith [norm_nonneg x.2.2]),
        div_eq_one_iff_eq (by nlinarith [norm_nonneg x.2.2])]
      linarith
    rw [mul_pow, Real.sq_sqrt (by nlinarith [norm_nonneg b']), hs]
    ring
  · rwa [solidTorusMap, if_neg hb]

/-- On the half spheres the map is the member `Ψ (±1)` in the graph coordinates. -/
theorem solidTorusMap_graph {σ : ℝ} {u b : ℂ} (hb : ‖b‖ < 1) :
    solidTorusMap Ψ (u, σ * √(1 - ‖b‖ ^ 2), b) =
      ((Ψ.toFun σ (u, b)).1, σ * √(1 - ‖(Ψ.toFun σ (u, b)).2‖ ^ 2), (Ψ.toFun σ (u, b)).2) := by
  have h : ringHeight ((u, σ * √(1 - ‖b‖ ^ 2), b) : ℂ × ℝ × ℂ) = σ :=
    mul_div_cancel_right₀ _ (sqrt_one_sub_sq_pos hb).ne'
  rw [solidTorusMap, if_pos hb, h]

/-- The points of height `s` with `Ψ s (u, b) = (u, b)` are fixed. -/
theorem solidTorusMap_eq_self_of_fixed {x : ℂ × ℝ × ℂ} (hb : ‖x.2.2‖ < 1)
    (h : Ψ.toFun (ringHeight x) (x.1, x.2.2) = (x.1, x.2.2)) : solidTorusMap Ψ x = x := by
  rw [solidTorusMap, if_pos hb, h]
  dsimp only
  rw [ringHeight, div_mul_cancel₀ _ (sqrt_one_sub_sq_pos hb).ne']

/-- The map preserves the orientation. -/
theorem det_fderiv_solidTorusMap_pos {x : ℂ × ℝ × ℂ} (hx : x.1 ≠ 0) :
    0 < (fderiv ℝ (solidTorusMap Ψ) x).det := by
  set O : Set (ℂ × ℝ × ℂ) := {x | x.1 ≠ 0}
  have hO : IsOpen O := isOpen_ne.preimage continuous_fst
  have hconn : IsPreconnected O := by
    have he : O = ({0}ᶜ : Set ℂ) ×ˢ (univ : Set (ℝ × ℂ)) := by ext; simp [O]
    rw [he]
    refine (IsConnected.isPreconnected ?_).prod isPreconnected_univ
    exact isConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; exact_mod_cast one_lt_two) 0
  have hdiff : ∀ Φ : SolidTorusFamily, ∀ y ∈ O, DifferentiableAt ℝ (solidTorusMap Φ) y :=
    fun Φ y hy => ((contDiffOn_solidTorusMap Φ).contDiffAt (hO.mem_nhds hy)).differentiableAt
      (by simp)
  have hne : ∀ y ∈ O, (fderiv ℝ (solidTorusMap Ψ) y).det ≠ 0 := fun y hy h0 => by
    have hid : fderiv ℝ (solidTorusMap Ψ.symm ∘ solidTorusMap Ψ) y = ContinuousLinearMap.id ℝ _ :=
      by
        have hev : solidTorusMap Ψ.symm ∘ solidTorusMap Ψ =ᶠ[nhds y] id :=
          Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz => solidTorusMap_solidTorusMap Ψ hz
        rw [hev.fderiv_eq]
        exact fderiv_id
    rw [fderiv_comp y (hdiff _ _ (mapsTo_solidTorusMap Ψ hy)) (hdiff _ _ hy)] at hid
    have := congrArg ContinuousLinearMap.det hid
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id] at this h0
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hcont : ContinuousOn (fun y => (fderiv ℝ (solidTorusMap Ψ) y).det) O :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((contDiffOn_solidTorusMap Ψ).continuousOn_fderiv_of_isOpen hO (by simp))
  have h1 : ((1, 0, 1) : ℂ × ℝ × ℂ) ∈ O := one_ne_zero
  have hone : 0 < (fderiv ℝ (solidTorusMap Ψ) (1, 0, 1)).det := by
    have hev : solidTorusMap Ψ =ᶠ[nhds ((1, 0, 1) : ℂ × ℝ × ℂ)] id := by
      filter_upwards [hO.mem_nhds h1, (isOpen_lt continuous_const
        ((continuous_snd.comp continuous_snd).norm)).mem_nhds
          (show Ψ.radius < ‖((1, 0, 1) : ℂ × ℝ × ℂ).2.2‖ by simpa using Ψ.radius_lt_one)]
        with y h1 h2
      exact solidTorusMap_eq_self Ψ h1 h2.le
    rw [hev.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  by_contra hle
  obtain ⟨y, hy, hy0⟩ := hconn.intermediate_value₂ hx h1 hcont continuousOn_const
    (not_lt.1 hle) hone.le
  exact hne y hy hy0

end Kirby
