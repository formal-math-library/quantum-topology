/-
Coordinates of four-space in which the small two-sphere is a plane.
-/
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The small two-sphere as a plane

Inversion in the point `q = (0, 0, 1/2, 0)`, followed by a reflection and a translation, carries
the two-sphere `‖x‖ = 1/2`, `x₃ = 0` less `q` to the plane `x₂ = x₃ = 0` and preserves
orientation.  A compactly supported family of diffeomorphisms in these coordinates which keeps
the plane gives a diffeomorphism of four-space which keeps the two-sphere and is the identity
outside a compact part of the open unit ball.

## Main definitions and results

* `Lasagna.CapChart.toPlane`, `Lasagna.CapChart.ofPlane`: the coordinates.
* `Lasagna.CapChart.exists_diffeomorph_of_supported`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.CapChart

/-- Four-space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere of radius `1/2` in `x₃ = 0`. -/
def smallSphere : Set E4 := {x | ‖x‖ = 1 / 2 ∧ x 3 = 0}

/-- The plane `x₂ = x₃ = 0`. -/
def planeSubmodule : Submodule ℝ E4 where
  carrier := {x | x 2 = 0 ∧ x 3 = 0}
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c a ha := ⟨by simp [ha.1], by simp [ha.2]⟩

theorem mem_planeSubmodule {x : E4} : x ∈ planeSubmodule ↔ x 2 = 0 ∧ x 3 = 0 := Iff.rfl

/-- The point of the small sphere which goes to infinity. -/
def centre : E4 := EuclideanSpace.single (2 : Fin 4) (1 / 2 : ℝ)

/-- The image of infinity. -/
def origin : E4 := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)

/-- The reflection in `x₃ = 0`. -/
def reflect (v : E4) : E4 := !₂[v 0, v 1, v 2, -v 3]

/-- Inversion in the unit sphere, with the origin fixed. -/
def invert (v : E4) : E4 := (‖v‖ ^ 2)⁻¹ • v

/-- The coordinates in which the small sphere less `centre` is the plane. -/
def toPlane (x : E4) : E4 := reflect (invert (x - centre)) + origin

/-- The inverse coordinates. -/
def ofPlane (y : E4) : E4 := centre + invert (reflect (y - origin))

@[simp] theorem reflect_reflect (v : E4) : reflect (reflect v) = v := by
  ext i; fin_cases i <;> simp [reflect]

theorem norm_reflect (v : E4) : ‖reflect v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, reflect]

@[simp] theorem invert_invert (v : E4) : invert (invert v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [invert]
  · have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    simp only [invert, norm_smul, norm_inv, norm_pow, norm_norm, smul_smul]
    rw [show ((((‖v‖ ^ 2)⁻¹ * ‖v‖) ^ 2)⁻¹ * (‖v‖ ^ 2)⁻¹) = 1 by field_simp]
    exact one_smul ℝ v

theorem invert_eq_zero {v : E4} : invert v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, invert]⟩
  rw [← invert_invert v, h]
  simp [invert]

@[simp] theorem ofPlane_toPlane (x : E4) : ofPlane (toPlane x) = x := by
  simp [ofPlane, toPlane]

@[simp] theorem toPlane_ofPlane (y : E4) : toPlane (ofPlane y) = y := by
  simp [ofPlane, toPlane]

theorem toPlane_eq_origin {x : E4} : toPlane x = origin ↔ x = centre := by
  rw [toPlane, add_eq_right]
  constructor
  · intro h
    have := congrArg reflect h
    rw [reflect_reflect] at this
    have h0 : reflect (0 : E4) = 0 := by ext i; fin_cases i <;> simp [reflect]
    rw [h0, invert_eq_zero, sub_eq_zero] at this
    exact this
  · rintro rfl
    ext i; fin_cases i <;> simp [invert, reflect]

@[simp] theorem ofPlane_origin : ofPlane origin = centre := by
  rw [← toPlane_eq_origin.2 rfl, ofPlane_toPlane]

theorem contDiff_reflect : ContDiff ℝ ∞ reflect := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun v : E4 => v j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [reflect]
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · exact (hc 3).neg

theorem contDiffAt_invert {v : E4} (hv : v ≠ 0) : ContDiffAt ℝ ∞ invert v :=
  ((contDiff_norm_sq ℝ).contDiffAt.inv (by positivity)).smul contDiffAt_id

theorem contDiffAt_toPlane {x : E4} (hx : x ≠ centre) : ContDiffAt ℝ ∞ toPlane x := by
  have h1 : ContDiffAt ℝ ∞ (invert ∘ fun z : E4 => z - centre) x :=
    ContDiffAt.comp (g := invert) x (contDiffAt_invert (sub_ne_zero.2 hx))
      (contDiffAt_id.sub contDiffAt_const)
  have h2 : ContDiffAt ℝ ∞ (reflect ∘ (invert ∘ fun z : E4 => z - centre)) x :=
    ContDiffAt.comp (g := reflect) x contDiff_reflect.contDiffAt h1
  exact h2.add contDiffAt_const

theorem contDiffAt_ofPlane {y : E4} (hy : y ≠ origin) : ContDiffAt ℝ ∞ ofPlane y := by
  have hne : reflect (y - origin) ≠ 0 := fun h => hy <| sub_eq_zero.1 <| by
    rw [← reflect_reflect (y - origin), h]
    ext i; fin_cases i <;> simp [reflect]
  have h1 : ContDiffAt ℝ ∞ (reflect ∘ fun z : E4 => z - origin) y :=
    ContDiffAt.comp (g := reflect) y contDiff_reflect.contDiffAt
      (contDiffAt_id.sub contDiffAt_const)
  have h2 : ContDiffAt ℝ ∞ (invert ∘ (reflect ∘ fun z : E4 => z - origin)) y :=
    ContDiffAt.comp (g := invert) y (contDiffAt_invert hne) h1
  exact contDiffAt_const.add h2

theorem origin_notMem_plane : origin ∉ planeSubmodule := fun h => by
  simp [mem_planeSubmodule, origin] at h

theorem norm_sq_sub_centre (x : E4) :
    ‖x - centre‖ ^ 2 = ‖x‖ ^ 2 - x 2 + 1 / 4 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, centre]
  ring

/-- Off `centre` the small sphere is the preimage of the plane. -/
theorem toPlane_mem_plane {x : E4} (hx : x ≠ centre) :
    toPlane x ∈ planeSubmodule ↔ x ∈ smallSphere := by
  have hpos : 0 < ‖x - centre‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hx)
    positivity
  rw [mem_planeSubmodule]
  simp [toPlane, reflect, invert, origin, centre, smallSphere]
  rw [show EuclideanSpace.single (2 : Fin 4) (2⁻¹ : ℝ) = centre by simp [centre]]
  constructor
  · rintro ⟨h2, h3⟩
    have h3' : x 3 = 0 := h3.resolve_left (sub_ne_zero.2 hx)
    refine ⟨?_, h3'⟩
    have h4 := norm_sq_sub_centre x
    have h5 : x 2 - 2⁻¹ = -1 * ‖x - centre‖ ^ 2 := by
      have : (‖x - centre‖ ^ 2)⁻¹ * (x 2 - 2⁻¹) = -1 := add_eq_zero_iff_eq_neg.1 h2
      rwa [inv_mul_eq_div, div_eq_iff hpos.ne'] at this
    have h6 : ‖x‖ ^ 2 = (2⁻¹ : ℝ) ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 h6
  · rintro ⟨h1, h3⟩
    refine ⟨?_, Or.inr h3⟩
    have h4 := norm_sq_sub_centre x
    rw [h1] at h4
    have h5 : x 2 - 2⁻¹ = -1 * ‖x - centre‖ ^ 2 := by linarith
    rw [h5, neg_one_mul, mul_neg, inv_mul_cancel₀ hpos.ne']
    norm_num

theorem ofPlane_mem_smallSphere {y : E4} (hy : y ∈ planeSubmodule) : ofPlane y ∈ smallSphere := by
  have h : ofPlane y ≠ centre := fun h => origin_notMem_plane <| by
    rw [← toPlane_eq_origin.2 h, toPlane_ofPlane]
    exact hy
  exact (toPlane_mem_plane h).1 (by rwa [toPlane_ofPlane])

/-- The open unit ball less `centre`, in the coordinates. -/
def chartBall : Set E4 := {y | y ≠ origin ∧ ‖ofPlane y‖ < 1}

theorem isOpen_chartBall : IsOpen chartBall := by
  have hc : ContinuousOn (fun y => ‖ofPlane y‖) {origin}ᶜ := fun y hy =>
    (contDiffAt_ofPlane hy).continuousAt.norm.continuousWithinAt
  exact hc.isOpen_inter_preimage isOpen_compl_singleton isOpen_Iio

theorem plane_subset_chartBall : (planeSubmodule : Set E4) ⊆ chartBall := fun y hy =>
  ⟨fun h => origin_notMem_plane (h ▸ hy), by
    rw [(ofPlane_mem_smallSphere hy).1]; norm_num⟩

/-- A supported family in the coordinates which keeps the plane gives a diffeomorphism which keeps
the small sphere and is supported in the open unit ball. -/
theorem exists_diffeomorph_of_supported {Θ : ℝ → E4 → E4}
    (hΘ : Manifold.IsSupportedFamily chartBall Θ)
    (hkeep : ∀ t x, Θ t x ∈ planeSubmodule ↔ x ∈ planeSubmodule) :
    ∃ f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (∀ x, f x = ofPlane (Θ 1 (toPlane x))) ∧
      f '' closedBall 0 1 = closedBall 0 1 ∧
      (∀ p ∈ sphere (0 : E4) 1, f p = p) ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f ∧
      ∀ x, f x ∈ smallSphere ↔ x ∈ smallSphere := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hfix : ∀ {Φ : ℝ → E4 → E4}, Manifold.IsSupportedFamily chartBall Φ →
      Φ 1 origin = origin := fun hΦ => hΦ.eq_of_notMem 1 fun h => h.1 rfl
  have smooth : ∀ {Φ : ℝ → E4 → E4}, Manifold.IsSupportedFamily chartBall Φ →
      ContDiff ℝ ∞ fun x => ofPlane (Φ 1 (toPlane x)) := by
    intro Φ hΦ
    obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hΦ
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases eq_or_ne x centre with rfl | hx
    · have hK : IsCompact (ofPlane '' C) := hC.image_of_continuousOn fun y hy =>
        (contDiffAt_ofPlane (hCO hy).1).continuousAt.continuousWithinAt
      have hmem : centre ∉ ofPlane '' C := by
        rintro ⟨y, hy, he⟩
        exact (hCO hy).1 (by rw [← toPlane_ofPlane y, he, toPlane_eq_origin.2 rfl])
      refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hmem] with z hz
      show ofPlane (Φ 1 (toPlane z)) = z
      rw [hid 1 _ fun h => hz ⟨_, h, ofPlane_toPlane z⟩, ofPlane_toPlane]
    · have hne : Φ 1 (toPlane x) ≠ origin := fun h => hx <| toPlane_eq_origin.1 <|
        (hΦ.bijective 1).1 (h.trans (hfix hΦ).symm)
      have h1 : ContDiffAt ℝ ∞ (Φ 1 ∘ toPlane) x :=
        ContDiffAt.comp (g := Φ 1) x (hΦ.contDiff 1).contDiffAt (contDiffAt_toPlane hx)
      exact ContDiffAt.comp (g := ofPlane) x (contDiffAt_ofPlane hne) h1
  let f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := fun x => ofPlane (Θ 1 (toPlane x))
      invFun := fun x => ofPlane (Θ' 1 (toPlane x))
      left_inv := fun x => by simp [(hinv 1 _).1]
      right_inv := fun x => by simp [(hinv 1 _).2]
      contMDiff_toFun := contMDiff_iff_contDiff.2 (smooth hΘ)
      contMDiff_invFun := contMDiff_iff_contDiff.2 (smooth hΘ') }
  have hout : ∀ x : E4, x ∉ ball (0 : E4) 1 → f x = x := fun x hx => by
    show ofPlane (Θ 1 (toPlane x)) = x
    rw [hΘ.eq_of_notMem 1 fun h => hx (mem_ball_zero_iff.2 (by simpa using h.2)), ofPlane_toPlane]
  refine ⟨f, fun _ => rfl, ?_, fun p hp => hout p fun h => ?_, ?_, fun x => ?_⟩
  · have hmaps : ∀ g : E4 → E4, Injective g → (∀ x, x ∉ ball (0 : E4) 1 → g x = x) →
        MapsTo g (closedBall 0 1) (closedBall 0 1) := fun g hg hgo x hx => by
      by_contra hne
      exact hne (by rw [hg (hgo (g x) fun h => hne (ball_subset_closedBall h))]; exact hx)
    refine subset_antisymm (hmaps f f.injective hout).image_subset fun x hx =>
      ⟨f.symm x, hmaps f.symm f.symm.injective (fun y hy => ?_) hx, f.apply_symm_apply x⟩
    exact f.injective ((f.apply_symm_apply y).trans (hout y hy).symm)
  · exact absurd (mem_ball_zero_iff.1 h) (by simp [mem_sphere_zero_iff_norm.1 hp])
  · refine Manifold.Orientation.preserves_diffeomorph_of_eq_off (by simp) _ f
      (D := univ) (C := closedBall 0 1) isPreconnected_univ isClosed_closedBall (subset_univ _)
      (fun x hx => hout x fun h => hx (ball_subset_closedBall h))
      (x₀ := EuclideanSpace.single (0 : Fin 4) (2 : ℝ)) (mem_univ _) ?_
    simp
  · show ofPlane (Θ 1 (toPlane x)) ∈ smallSphere ↔ _
    rcases eq_or_ne x centre with rfl | hx
    · rw [toPlane_eq_origin.2 rfl, hfix hΘ, ofPlane_origin]
    · have hne : ofPlane (Θ 1 (toPlane x)) ≠ centre := fun h => hx <| toPlane_eq_origin.1 <|
        (hΘ.bijective 1).1 <| by rw [hfix hΘ, ← toPlane_eq_origin.2 h, toPlane_ofPlane]
      rw [← toPlane_mem_plane hne, toPlane_ofPlane, hkeep, toPlane_mem_plane hx]

end Lasagna.CapChart

end
