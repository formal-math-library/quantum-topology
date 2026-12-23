/-
The sum of a knot with its reversed mirror image, placed symmetrically in a plane.
-/
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.StandardSymmetries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The symmetric sum of a knot with its reversed mirror image

Every knot `K` of `ℝ³` has a connected sum with its reversed mirror image that is symmetric in
a plane: the double of an arc.  This is the classical position in which such a sum, for example
the square knot, the sum of the two trefoils, is seen to bound a disc in the four-ball.

Take a representative `γ` of `K` that runs along the right half of the round circle of the
plane `x₂ = 0` and keeps its knotted part in the half-space `x₀ < 0`.  Its image under the
reflection in the plane `x₀ = 0`, run backwards, represents the reversed mirror image of `K`
and has its cap on the left; the two curves are in sum position, and their sum is symmetric in
the plane `x₀ = 0`, which it crosses in the points `(0, ±1, 0)`.  After a quarter turn of the
parameter the sum is the knot `s ↦ (P₀(cos s) sin s, P₁(cos s), P₂(cos s))` of a smooth profile
`P` with `P₀ > 0`, where `P(a) = (-γ₀(u) / √(1 - a²), γ₁(u), γ₂(u))` with
`u = 3π/2 - arccos a` for `|a| < 1`; near `a = ±1` the profile is `(1, -a, 0)`, the profile of
the round circle.

## Main definitions and results

* `Knot.SliceSum.reflect`: the reflected knot, which is left-capped when the knot is
  right-capped (`Knot.SliceSum.isLeftCapped_reflect`) and is isotopic to the reversed mirror
  image (`Knot.SliceSum.reflect_isotopic`).
* `Knot.SliceSum.profile`: the profile of the sum of a right-capped curve and its reflection.
* `Knot.exists_spunProfile_mirror_reverse`: every knot has a connected sum with its reversed
  mirror image that is the double of a smooth profile.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Knot

namespace SliceSum

/-- The cosine of `3π/2 - θ`. -/
theorem cos_three_pi_div_two_sub (θ : ℝ) : Real.cos (3 * Real.pi / 2 - θ) = -Real.sin θ := by
  have h : 3 * Real.pi / 2 - θ = (Real.pi / 2 - θ) + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_two_sub]

/-- The sine of `3π/2 - θ`. -/
theorem sin_three_pi_div_two_sub (θ : ℝ) : Real.sin (3 * Real.pi / 2 - θ) = -Real.cos θ := by
  have h : 3 * Real.pi / 2 - θ = (Real.pi / 2 - θ) + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_two_sub]

/-- The image of a knot of `ℝ³` under the reflection in the plane `x₀ = 0`, with the parameter
`t` replaced by `π - t`: the reversed mirror image of the knot, placed so that a cap on the
right of the knot becomes a cap on the left. -/
def reflect (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  ((k.mirror.reverse).mapEquiv (rotX Real.pi)).swapSides

/-- The points of the reflected knot. -/
theorem reflect_apply (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (t : ℝ) :
    reflect k 0 t =
      !₂[-(k 0 (Real.pi - t)) 0, (k 0 (Real.pi - t)) 1, (k 0 (Real.pi - t)) 2] := by
  have h : reflect k 0 t =
      rotZ Real.pi (rotX Real.pi (mirrorMap (k 0 (-(t + Real.pi))))) := rfl
  have hper : k 0 (-(t + Real.pi)) = k 0 (Real.pi - t) := by
    rw [← k.periodic 0 (-(t + Real.pi))]
    congr 1
    ring
  rw [h, hper, rotZ_pi, rotX_pi_apply, mirrorMap_apply]
  ext i
  fin_cases i <;> simp

/-- The reflected knot is isotopic to the reversed mirror image. -/
theorem reflect_isotopic
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (reflect k).IsotopicB k.mirror.reverse :=
  (Link.isotopic_swapSides _).trans (Link.isotopic_mapEquiv_rotX _ Real.pi).symm

/-- The reflection of a right-capped knot is left-capped. -/
theorem isLeftCapped_reflect
    {k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsRightCapped (k 0)) : IsLeftCapped (reflect k 0) :=
  h.mirror.reverse.swap

/-- The profile of the sum of a right-capped curve `γ` and its reflection, away from the two
points on the plane of the reflection: the point with parameter `3π/2 - arccos a` of the curve,
reflected, with its first coordinate divided by `√(1 - a²)`. -/
def profileAux (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(γ (3 * Real.pi / 2 - Real.arccos a)) 0 / Real.sqrt (1 - a ^ 2),
    (γ (3 * Real.pi / 2 - Real.arccos a)) 1, (γ (3 * Real.pi / 2 - Real.arccos a)) 2]

/-- The profile of the sum of a right-capped curve `γ` and its reflection: `profileAux` on
`(-1, 1)`, and the profile `a ↦ (1, -a, 0)` of the round circle elsewhere. -/
def profile (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if a ^ 2 < 1 then profileAux γ a else !₂[1, -a, 0]

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ}

/-- Where the curve runs along the round circle, its profile is the profile of the circle. -/
theorem profileAux_eq_of_cap (hc : c < 0)
    (hcap : ∀ t, c < Real.cos t → γ t = !₂[Real.cos t, Real.sin t, 0]) {a : ℝ}
    (ha : a ^ 2 < 1) (hac : 1 - c ^ 2 < a ^ 2) : profileAux γ a = !₂[1, -a, 0] := by
  have ha' : |a| < 1 := (sq_lt_one_iff_abs_lt_one a).1 ha
  have hpos : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hlt : Real.sqrt (1 - a ^ 2) < -c := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hcos : Real.cos (Real.arccos a) = a :=
    Real.cos_arccos (abs_lt.1 ha').1.le (abs_lt.1 ha').2.le
  have hγ := hcap (3 * Real.pi / 2 - Real.arccos a) (by
    rw [cos_three_pi_div_two_sub, Real.sin_arccos]
    linarith)
  rw [cos_three_pi_div_two_sub, sin_three_pi_div_two_sub, Real.sin_arccos, hcos] at hγ
  rw [profileAux, hγ]
  ext i
  fin_cases i
  · simp [hpos.ne']
  · simp
  · simp

/-- The profile is the profile of the round circle near the ends of `[-1, 1]` and beyond. -/
theorem profile_eq_of_cap (hc : c < 0)
    (hcap : ∀ t, c < Real.cos t → γ t = !₂[Real.cos t, Real.sin t, 0]) {a : ℝ}
    (hac : 1 - c ^ 2 < a ^ 2) : profile γ a = !₂[1, -a, 0] := by
  rw [profile]
  split_ifs with ha
  · exact profileAux_eq_of_cap hc hcap ha hac
  · rfl

/-- The profile of a smooth right-capped curve is smooth. -/
theorem contDiff_profile (hγ : ContDiff ℝ ∞ γ) (hc : c < 0)
    (hcap : ∀ t, c < Real.cos t → γ t = !₂[Real.cos t, Real.sin t, 0]) :
    ContDiff ℝ ∞ (profile γ) := by
  refine contDiff_iff_contDiffAt.2 fun a => ?_
  by_cases ha : a ^ 2 < 1
  · have ha' : |a| < 1 := (sq_lt_one_iff_abs_lt_one a).1 ha
    have hev : profile γ =ᶠ[𝓝 a] profileAux γ := by
      filter_upwards [(isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds ha] with x hx
      exact if_pos hx
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have harc : ContDiffAt ℝ ∞ Real.arccos a :=
      Real.contDiffAt_arccos (abs_lt.1 ha').1.ne' (abs_lt.1 ha').2.ne
    have hu : ContDiffAt ℝ ∞ (fun x : ℝ => γ (3 * Real.pi / 2 - Real.arccos x)) a :=
      hγ.contDiffAt.comp a (contDiffAt_const.sub harc)
    have hui := fun i : Fin 3 => contDiffAt_euclidean.1 hu i
    have hsq : ContDiffAt ℝ ∞ (fun x : ℝ => Real.sqrt (1 - x ^ 2)) a :=
      (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by simp only [id]; linarith)
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact ((hui 0).neg.div hsq (Real.sqrt_pos.2 (by linarith)).ne').congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp [profileAux])
    · exact (hui 1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp [profileAux])
    · exact (hui 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp [profileAux])
  · have hac : 1 - c ^ 2 < a ^ 2 := by nlinarith
    have hev : profile γ =ᶠ[𝓝 a] fun x => !₂[1, -x, 0] := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.pow 2)).mem_nhds hac] with x hx
      exact profile_eq_of_cap hc hcap hx
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp)
    · exact contDiffAt_id.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp)

/-- The first coordinate of the profile is positive. -/
theorem profile_apply_zero_pos (hrest : ∀ t, Real.cos t < 0 → (γ t) 0 < 0) (a : ℝ) :
    0 < profile γ a 0 := by
  rw [profile]
  split_ifs with ha
  · have hpos : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.2 (by linarith)
    have h := hrest (3 * Real.pi / 2 - Real.arccos a) (by
      rw [cos_three_pi_div_two_sub, Real.sin_arccos]
      linarith)
    have h2 : profileAux γ a 0 =
        -(γ (3 * Real.pi / 2 - Real.arccos a)) 0 / Real.sqrt (1 - a ^ 2) := by
      simp [profileAux]
    rw [h2]
    exact div_pos (by linarith) hpos
  · simp

/-- The sum of a right-capped curve `γ` and its reflection, with the parameter shifted by a
quarter turn, is the double of the profile of `γ`. -/
theorem sum_apply_sub (hper : Function.Periodic γ (2 * Real.pi)) (hc : c < 0)
    (hcap : ∀ t, c < Real.cos t → γ t = !₂[Real.cos t, Real.sin t, 0])
    {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hκ : ∀ t, κ t = if Real.cos t ≤ 0 then γ t
      else !₂[-(γ (Real.pi - t)) 0, (γ (Real.pi - t)) 1, (γ (Real.pi - t)) 2]) (s : ℝ) :
    κ (s - Real.pi / 2) = !₂[profile γ (Real.cos s) 0 * Real.sin s, profile γ (Real.cos s) 1,
      profile γ (Real.cos s) 2] := by
  have hcos : Real.cos (s - Real.pi / 2) = Real.sin s := Real.cos_sub_pi_div_two s
  rw [hκ, hcos]
  by_cases h1 : Real.cos s ^ 2 < 1
  · have hsq : 1 - Real.cos s ^ 2 = Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
    have hsin : Real.sin s ≠ 0 := by
      intro h0
      rw [h0] at hsq
      linarith
    have hcosθ : Real.cos (Real.arccos (Real.cos s)) = Real.cos s :=
      Real.cos_arccos (Real.neg_one_le_cos s) (Real.cos_le_one s)
    have hsinθ : Real.sin (Real.arccos (Real.cos s)) = |Real.sin s| := by
      rw [Real.sin_arccos, hsq, Real.sqrt_sq_eq_abs]
    have hP : profile γ (Real.cos s) = profileAux γ (Real.cos s) := if_pos h1
    rw [hP]
    simp only [profileAux]
    rw [hsq, Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hsin with hneg | hpos
    · rw [if_pos hneg.le, abs_of_neg hneg]
      rw [abs_of_neg hneg] at hsinθ
      obtain ⟨n, hn⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq
        (a := s) (b := -Real.arccos (Real.cos s)) (by rw [Real.cos_neg, hcosθ])
        (by rw [Real.sin_neg, hsinθ, neg_neg])
      have hs : s - Real.pi / 2 =
          3 * Real.pi / 2 - Real.arccos (Real.cos s) + (n - 1 : ℤ) * (2 * Real.pi) := by
        push_cast
        linarith
      rw [hs, (hper.int_mul (n - 1)) _]
      ext i
      fin_cases i
      · simp
        field_simp
      · simp
      · simp
    · rw [if_neg (not_le.2 hpos), abs_of_pos hpos]
      rw [abs_of_pos hpos] at hsinθ
      obtain ⟨n, hn⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq
        (a := s) (b := Real.arccos (Real.cos s)) hcosθ.symm hsinθ.symm
      have hs : Real.pi - (s - Real.pi / 2) =
          3 * Real.pi / 2 - Real.arccos (Real.cos s) + (-n : ℤ) * (2 * Real.pi) := by
        push_cast
        linarith
      rw [hs, (hper.int_mul (-n)) _]
      ext i
      fin_cases i
      · simp
        field_simp
      · simp
      · simp
  · have hsq : Real.sin s ^ 2 = 1 - Real.cos s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
    have hsin : Real.sin s = 0 := by
      have h2 : Real.cos s ^ 2 ≤ 1 := Real.cos_sq_le_one s
      have h3 : Real.sin s ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
    have hP : profile γ (Real.cos s) = !₂[1, -Real.cos s, 0] := if_neg h1
    rw [hP, hsin, if_pos le_rfl, hcap _ (by rw [hcos, hsin]; exact hc), hcos, hsin,
      Real.sin_sub_pi_div_two]
    ext i
    fin_cases i <;> simp

end SliceSum

open SliceSum in
/-- **Doubling a knot.**  Every knot `K` of `ℝ³` has a connected sum with its reversed mirror
image that is symmetric in the plane `x₀ = 0`: the knot
`s ↦ (P₀(cos s) sin s, P₁(cos s), P₂(cos s))` of a smooth profile `P` with `P₀ > 0`. -/
theorem exists_spunProfile_mirror_reverse
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (P : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsConnectedSum K K.mirror.reverse k ∧ ContDiff ℝ ∞ P ∧ (∀ a, 0 < P a 0) ∧
        ∀ s, k 0 s =
          !₂[P (Real.cos s) 0 * Real.sin s, P (Real.cos s) 1, P (Real.cos s) 2] := by
  obtain ⟨k₁, hk₁, hcapped⟩ := exists_isotopic_isRightCapped K
  obtain ⟨k, hk, hsum⟩ := exists_isSumPosition_of_capped k₁ (reflect k₁) hcapped
    (isLeftCapped_reflect hcapped)
  obtain ⟨c, hc, hcap, hrest⟩ := id hcapped
  have hφ : ContDiff ℝ ∞ fun t : ℝ => t - Real.pi / 2 := contDiff_id.sub contDiff_const
  refine ⟨k.reparam (fun _ t => t - Real.pi / 2) (fun _ => hφ) (fun _ t => ?_) (fun _ t => ?_),
    profile (k₁ 0), ?_, contDiff_profile (k₁.contDiff 0) hc hcap, profile_apply_zero_pos hrest,
    fun s => ?_⟩
  · have hd : HasDerivAt (fun t : ℝ => t - Real.pi / 2) 1 t :=
      (hasDerivAt_id t).sub_const (Real.pi / 2)
    rw [hd.deriv]
    exact one_pos
  · ring
  · exact (IsConnectedSum.of_isSumPosition hsum).congr hk₁
      ((reflect_isotopic k₁).trans hk₁.mirror.reverse) (Link.isotopic_reparam _ _ _ _ _)
  · rw [Link.reparam_apply]
    exact sum_apply_sub (k₁.periodic 0) hc hcap
      (fun t => by rw [hk t, reflect_apply]) s

end Knot
