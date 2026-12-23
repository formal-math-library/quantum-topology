/-
A map of space that puts a kink into every horizontal radial segment on both sides of a cylinder.
-/
import Canon.Lemmas.Khovanov.Mutation.KinkCurve
import Canon.Lemmas.Khovanov.Mutation.TurnedMap
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Kinks on the four rays

For `0 < δ < 1` the map `Knot.radialKink δ c` moves a point at distance `r` from the vertical
axis by amounts that depend on `r` only, in the radial and angular horizontal directions and
upwards.  It is the identity except for `|r - (1 ± δ / 2)| < δ / 8`, and on the horizontal
segment `|r - 1| ≤ δ` of a ray it is, on each of the two sides, the arc of
`Canon/Lemmas/Khovanov/Mutation/KinkCurve.lean` scaled by `δ / 8`.

## Main results

* `Knot.contDiff_radialKink`: the map is smooth in both arguments.
* `Knot.radialKink_smul_wallPoint`: its values on the four rays.
* `Knot.kinkRadX_eq`, `Knot.kinkRadY_eq`, `Knot.kinkRadZ_eq`: the arc on one side.
* `Knot.eq_of_kinkRad_eq`, `Knot.kinkRad_double`: it is embedded in space and has one transversal
  double point in the plane on each side.
-/

open scoped ContDiff Topology

noncomputable section

namespace Knot

/-- The radius of the middle of the kink on the side `ε` of the cylinder. -/
def kinkRadius (δ ε : ℝ) : ℝ := 1 + ε * (δ / 2)

/-- The parameter of the kink on the side `ε` at the radius `r`. -/
def kinkParam (δ ε r : ℝ) : ℝ := (r - kinkRadius δ ε) / (δ / 8)

/-- The radial coordinate of the point into which the point of radius `r` is moved. -/
def kinkRadX (δ c r : ℝ) : ℝ :=
  r + δ / 8 * (kinkX c (kinkParam δ 1 r) - kinkParam δ 1 r) +
    δ / 8 * (kinkX c (kinkParam δ (-1) r) - kinkParam δ (-1) r)

/-- The horizontal coordinate across the ray of the point into which the point of radius `r` is
moved. -/
def kinkRadY (δ c r : ℝ) : ℝ :=
  δ / 8 * kinkY c (kinkParam δ 1 r) + δ / 8 * kinkY c (kinkParam δ (-1) r)

/-- The height by which the point of radius `r` is lifted. -/
def kinkRadZ (δ c r : ℝ) : ℝ :=
  δ / 8 * kinkZ c (kinkParam δ 1 r) + δ / 8 * kinkZ c (kinkParam δ (-1) r)

/-- The map that puts the kinks into the rays. -/
def radialKink (δ c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let r := ‖Diagram.vertProj x‖
  !₂[x 0 + (kinkRadX δ c r - r) / r * x 0 - kinkRadY δ c r / r * x 1,
    x 1 + (kinkRadX δ c r - r) / r * x 1 + kinkRadY δ c r / r * x 0, x 2 + kinkRadZ δ c r]

variable {δ c r : ℝ}

/-- The parameter of a kink on a ray is smooth in the radius. -/
theorem contDiff_kinkParam (δ ε : ℝ) : ContDiff ℝ ∞ (kinkParam δ ε) :=
  (contDiff_id.sub contDiff_const).div_const _

/-- The three radial coordinates of the kinks are smooth in both variables. -/
theorem contDiff_kinkRad (δ : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => kinkRadX δ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => kinkRadY δ q.1 q.2) ∧
        ContDiff ℝ ∞ fun q : ℝ × ℝ => kinkRadZ δ q.1 q.2 := by
  have hp : ∀ ε, ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, kinkParam δ ε q.2) := fun ε =>
    contDiff_fst.prodMk ((contDiff_kinkParam δ ε).comp contDiff_snd)
  exact ⟨(contDiff_snd.add (contDiff_const.mul ((contDiff_kinkX.comp (hp 1)).sub
      ((contDiff_kinkParam δ 1).comp contDiff_snd)))).add
      (contDiff_const.mul ((contDiff_kinkX.comp (hp (-1))).sub
        ((contDiff_kinkParam δ (-1)).comp contDiff_snd))),
    (contDiff_const.mul (contDiff_kinkY.comp (hp 1))).add
      (contDiff_const.mul (contDiff_kinkY.comp (hp (-1)))),
    (contDiff_const.mul (contDiff_kinkZ.comp (hp 1))).add
      (contDiff_const.mul (contDiff_kinkZ.comp (hp (-1))))⟩

/-- Where neither kink is, nothing moves. -/
theorem kinkRad_of_one_le (h₁ : 1 ≤ |kinkParam δ 1 r|) (h₂ : 1 ≤ |kinkParam δ (-1) r|) :
    kinkRadX δ c r = r ∧ kinkRadY δ c r = 0 ∧ kinkRadZ δ c r = 0 := by
  simp [kinkRadX, kinkRadY, kinkRadZ, kinkX_of_one_le, kinkY_of_one_le, kinkZ_of_one_le, h₁, h₂]

/-- Without a kink the radius is unchanged. -/
theorem kinkRadX_zero_left (δ r : ℝ) : kinkRadX δ 0 r = r := by simp [kinkRadX]

/-- Without a kink the map is the identity. -/
theorem radialKink_zero_left (δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : radialKink δ 0 x = x := by
  ext j
  fin_cases j <;> simp [radialKink, kinkRadX_zero_left, kinkRadY, kinkRadZ]

variable (hδ : 0 < δ)
include hδ

/-- The parameter is outside the open interval exactly at distance `δ / 8` or more from the
radius of the kink. -/
theorem one_le_abs_kinkParam_iff {ε : ℝ} :
    1 ≤ |kinkParam δ ε r| ↔ δ / 8 ≤ |r - kinkRadius δ ε| := by
  have h8 : (0 : ℝ) < δ / 8 := by linarith
  rw [kinkParam, abs_div, abs_of_pos h8, one_le_div h8]

/-- Away from the two windows the map is the identity. -/
theorem kinkRad_of_far (h : 5 * δ / 8 ≤ |r - 1| ∨ |r - 1| ≤ 3 * δ / 8) :
    kinkRadX δ c r = r ∧ kinkRadY δ c r = 0 ∧ kinkRadZ δ c r = 0 := by
  refine kinkRad_of_one_le ((one_le_abs_kinkParam_iff hδ).2 ?_)
    ((one_le_abs_kinkParam_iff hδ).2 ?_) <;> rw [kinkRadius]
  · rcases h with h | h
    · rcases le_abs.1 h with h' | h'
      · exact le_abs.2 (Or.inl (by linarith))
      · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inr (by linarith [(abs_le.1 h).2]))
  · rcases h with h | h
    · rcases le_abs.1 h with h' | h'
      · exact le_abs.2 (Or.inl (by linarith))
      · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl (by linarith [(abs_le.1 h).1]))

/-- The map fixes the points away from both kinks. -/
theorem radialKink_of_far {x : EuclideanSpace ℝ (Fin 3)}
    (h : 5 * δ / 8 ≤ |‖Diagram.vertProj x‖ - 1| ∨ |‖Diagram.vertProj x‖ - 1| ≤ 3 * δ / 8) :
    radialKink δ c x = x := by
  obtain ⟨h₁, h₂, h₃⟩ := kinkRad_of_far (c := c) hδ h
  ext j
  fin_cases j <;> simp [radialKink, h₁, h₂, h₃]

/-- The map is smooth in both arguments. -/
theorem contDiff_radialKink (hδ1 : δ < 1) :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => radialKink δ q.1 q.2 := by
  obtain ⟨hX, hY, hZ⟩ := contDiff_kinkRad δ
  have hvp : ContDiff ℝ ∞
      fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Diagram.vertProj q.2 := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [Diagram.vertProj] <;>
      exact (EuclideanSpace.proj (𝕜 := ℝ) (_ : Fin 3)).contDiff.comp contDiff_snd
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases h0 : Diagram.vertProj q.2 = 0
  · have hr : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 q,
        ‖Diagram.vertProj p.2‖ < 1 - 5 * δ / 8 :=
      (isOpen_lt hvp.continuous.norm continuous_const).mem_nhds
        (show ‖Diagram.vertProj q.2‖ < 1 - 5 * δ / 8 by rw [h0, norm_zero]; linarith)
    refine contDiffAt_snd.congr_of_eventuallyEq (hr.mono fun p hp => ?_)
    exact radialKink_of_far hδ (Or.inl (le_abs.2 (Or.inr (by linarith))))
  have hr : ContDiffAt ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ‖Diagram.vertProj p.2‖) q :=
    hvp.contDiffAt.norm ℝ h0
  have hpair : ContDiffAt ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (p.1, ‖Diagram.vertProj p.2‖)) q :=
    contDiffAt_fst.prodMk hr
  have hc : ∀ j, ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 j) q := fun j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd).contDiffAt
  have hu := ((hX.contDiffAt.comp q hpair).sub hr).div hr (norm_ne_zero_iff.2 h0)
  have hv := (hY.contDiffAt.comp q hpair).div hr (norm_ne_zero_iff.2 h0)
  refine contDiffAt_euclidean.2 fun j => ?_
  fin_cases j <;> simp [radialKink]
  · exact ((hc 0).add (hu.mul (hc 0))).sub (hv.mul (hc 1))
  · exact ((hc 1).add (hu.mul (hc 1))).add (hv.mul (hc 0))
  · exact (hc 2).add (hZ.contDiffAt.comp q hpair)

/-- The radius at the parameter of a kink. -/
theorem kinkRadius_add_mul_kinkParam (ε r : ℝ) :
    kinkRadius δ ε + δ / 8 * kinkParam δ ε r = r := by
  rw [kinkParam, mul_div_cancel₀ _ (by positivity)]
  ring

/-- The radial coordinate on one side. -/
theorem kinkRadX_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h : -(δ / 4) < ε * (r - 1)) :
    kinkRadX δ c r = kinkRadius δ ε + δ / 8 * kinkX c (kinkParam δ ε r) := by
  have e := kinkRadius_add_mul_kinkParam hδ ε r
  have ho : 1 ≤ |kinkParam δ (-ε) r| := by
    rw [one_le_abs_kinkParam_iff hδ, kinkRadius]
    rcases hε with rfl | rfl
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  rcases hε with rfl | rfl
  · rw [kinkRadX, kinkX_of_one_le ho]
    linarith
  · rw [neg_neg] at ho
    rw [kinkRadX, kinkX_of_one_le ho]
    linarith

/-- The coordinate across the ray on one side. -/
theorem kinkRadY_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h : -(δ / 4) < ε * (r - 1)) :
    kinkRadY δ c r = δ / 8 * kinkY c (kinkParam δ ε r) := by
  have ho : 1 ≤ |kinkParam δ (-ε) r| := by
    rw [one_le_abs_kinkParam_iff hδ, kinkRadius]
    rcases hε with rfl | rfl
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  rcases hε with rfl | rfl
  · simp [kinkRadY, kinkY_of_one_le ho]
  · rw [neg_neg] at ho
    simp [kinkRadY, kinkY_of_one_le ho]

/-- The height on one side. -/
theorem kinkRadZ_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h : -(δ / 4) < ε * (r - 1)) :
    kinkRadZ δ c r = δ / 8 * kinkZ c (kinkParam δ ε r) := by
  have ho : 1 ≤ |kinkParam δ (-ε) r| := by
    rw [one_le_abs_kinkParam_iff hδ, kinkRadius]
    rcases hε with rfl | rfl
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  rcases hε with rfl | rfl
  · simp [kinkRadZ, kinkZ_of_one_le ho]
  · rw [neg_neg] at ho
    simp [kinkRadZ, kinkZ_of_one_le ho]

omit hδ in
/-- The value of the map on one of the four rays. -/
theorem radialKink_smul_wallPoint (hr : 0 < r) (k : ZMod 4) :
    radialKink δ c (r • wallPoint k) = kinkRadX δ c r • wallPoint k +
      kinkRadY δ c r • wallPoint (k + 1) + EuclideanSpace.single 2 (kinkRadZ δ c r) := by
  have hn : ‖Diagram.vertProj (r • wallPoint k)‖ = r := by
    rw [Diagram.vertProj_smul, norm_smul, norm_vertProj_wallPoint, mul_one, Real.norm_eq_abs,
      abs_of_pos hr]
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  simp only [radialKink, hn]
  have hX : r + (kinkRadX δ c r - r) / r * r = kinkRadX δ c r := by field_simp; ring
  have hY : kinkRadY δ c r / r * r = kinkRadY δ c r := by field_simp
  obtain rfl | rfl | rfl | rfl := hk k <;> ext j <;> fin_cases j <;>
    simp +decide [wallPoint] <;> field_simp <;> ring

/-- Two radii with the same radial coordinate lie on a common side. -/
theorem exists_common_side (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {s : ℝ}
    (h : kinkRadX δ c r = kinkRadX δ c s) :
    ∃ ε, (ε = 1 ∨ ε = -1) ∧ -(δ / 4) < ε * (r - 1) ∧ -(δ / 4) < ε * (s - 1) := by
  have hlow : ∀ x, x ≤ 1 - δ / 4 → kinkRadX δ c x < 1 := by
    intro x hx
    rw [kinkRadX_eq hδ (Or.inr rfl) (show -(δ / 4) < -1 * (x - 1) by linarith), kinkRadius]
    have h1 := abs_kinkX_le hc0 hc1 (kinkParam δ (-1) x)
    rcases le_or_gt |kinkParam δ (-1) x| 1 with h2 | h2
    · nlinarith [(abs_le.1 (h1.trans h2)).2]
    · rw [kinkX_of_one_le h2.le]
      have e := kinkRadius_add_mul_kinkParam hδ (-1) x
      rw [kinkRadius] at e
      linarith
  have hhigh : ∀ x, 1 + δ / 4 ≤ x → 1 < kinkRadX δ c x := by
    intro x hx
    rw [kinkRadX_eq hδ (Or.inl rfl) (show -(δ / 4) < 1 * (x - 1) by linarith), kinkRadius]
    have h1 := abs_kinkX_le hc0 hc1 (kinkParam δ 1 x)
    rcases le_or_gt |kinkParam δ 1 x| 1 with h2 | h2
    · nlinarith [(abs_le.1 (h1.trans h2)).1]
    · rw [kinkX_of_one_le h2.le]
      have e := kinkRadius_add_mul_kinkParam hδ 1 x
      rw [kinkRadius] at e
      linarith
  by_cases h1 : r < 1 + δ / 4 ∧ s < 1 + δ / 4
  · exact ⟨-1, Or.inr rfl, by linarith [h1.1], by linarith [h1.2]⟩
  by_cases h2 : 1 - δ / 4 < r ∧ 1 - δ / 4 < s
  · exact ⟨1, Or.inl rfl, by linarith [h2.1], by linarith [h2.2]⟩
  exfalso
  rcases not_and_or.1 h1 with h3 | h3 <;> rcases not_and_or.1 h2 with h4 | h4
  · linarith
  · linarith [hhigh r (not_lt.1 h3), hlow s (not_lt.1 h4)]
  · linarith [hlow r (not_lt.1 h4), hhigh s (not_lt.1 h3)]
  · linarith

/-- The arcs are embedded in space. -/
theorem eq_of_kinkRad_eq (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {s : ℝ}
    (hX : kinkRadX δ c r = kinkRadX δ c s) (hZ : kinkRadZ δ c r = kinkRadZ δ c s) : r = s := by
  obtain ⟨ε, hε, h1, h2⟩ := exists_common_side hδ hc0 hc1 hX
  rw [kinkRadX_eq hδ hε h1, kinkRadX_eq hδ hε h2] at hX
  rw [kinkRadZ_eq hδ hε h1, kinkRadZ_eq hδ hε h2] at hZ
  have h8 : δ / 8 ≠ 0 := by positivity
  have hp := eq_of_kink_eq (mul_left_cancel₀ h8 (add_left_cancel hX)) (mul_left_cancel₀ h8 hZ)
  linarith [kinkRadius_add_mul_kinkParam hδ ε r, kinkRadius_add_mul_kinkParam hδ ε s,
    congrArg (fun v => δ / 8 * v) hp]

/-- The velocities of the three coordinates on one side. -/
theorem hasDerivAt_kinkRad {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h : -(δ / 4) < ε * (r - 1)) :
    HasDerivAt (kinkRadX δ c) (deriv (kinkX c) (kinkParam δ ε r)) r ∧
      HasDerivAt (kinkRadY δ c) (deriv (kinkY c) (kinkParam δ ε r)) r ∧
        HasDerivAt (kinkRadZ δ c) (deriv (kinkZ c) (kinkParam δ ε r)) r := by
  have h8 : δ / 8 ≠ 0 := by positivity
  have hp : HasDerivAt (kinkParam δ ε) (δ / 8)⁻¹ r := by
    refine (((hasDerivAt_id r).sub_const (kinkRadius δ ε)).div_const (δ / 8)).congr_deriv ?_
    rw [one_div]
  have hev : ∀ᶠ x in 𝓝 r, -(δ / 4) < ε * (x - 1) :=
    (isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const))
      ).mem_nhds h
  have key : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' (kinkParam δ ε r) →
      HasDerivAt (fun x => δ / 8 * f (kinkParam δ ε x)) (deriv f (kinkParam δ ε r)) r := by
    intro f f' hf
    refine ((hf.comp r hp).const_mul (δ / 8)).congr_deriv ?_
    rw [hf.deriv]
    field_simp
  exact ⟨((key (hasDerivAt_kinkX c _)).const_add _).congr_of_eventuallyEq
      (hev.mono fun x hx => kinkRadX_eq hδ hε hx),
    (key (hasDerivAt_kinkY c _)).congr_of_eventuallyEq
      (hev.mono fun x hx => kinkRadY_eq hδ hε hx),
    (key (hasDerivAt_kinkZ c _)).congr_of_eventuallyEq
      (hev.mono fun x hx => kinkRadZ_eq hδ hε hx)⟩

omit hδ in
/-- Every radius lies on one of the two sides. -/
theorem exists_side (hδ : 0 < δ) (r : ℝ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ -(δ / 4) < ε * (r - 1) := by
  rcases le_or_gt r 1 with h | h
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩

/-- The arcs are immersed in space. -/
theorem kinkRad_deriv_ne_zero (c r : ℝ) :
    ¬ (deriv (kinkRadX δ c) r = 0 ∧ deriv (kinkRadZ δ c) r = 0) := by
  obtain ⟨ε, hε, h⟩ := exists_side hδ r
  obtain ⟨h1, -, h3⟩ := hasDerivAt_kinkRad (c := c) hδ hε h
  rw [h1.deriv, h3.deriv]
  exact kink_deriv_ne_zero _ _

/-- The last arcs are immersed in the plane. -/
theorem kinkRad_planeDeriv_ne_zero (r : ℝ) :
    ¬ (deriv (kinkRadX δ 1) r = 0 ∧ deriv (kinkRadY δ 1) r = 0) := by
  obtain ⟨ε, hε, h⟩ := exists_side hδ r
  obtain ⟨h1, h2, -⟩ := hasDerivAt_kinkRad (c := 1) hδ hε h
  rw [h1.deriv, h2.deriv]
  exact kink_planeDeriv_ne_zero _

/-- The double point in the plane: two different radii over one point are symmetric about the
middle of a kink, and the velocities are independent. -/
theorem kinkRad_double {s : ℝ} (hne : r ≠ s) (hX : kinkRadX δ 1 r = kinkRadX δ 1 s)
    (hY : kinkRadY δ 1 r = kinkRadY δ 1 s) :
    (∃ ε, (ε = 1 ∨ ε = -1) ∧ r + s = 2 * kinkRadius δ ε ∧ |r - kinkRadius δ ε| < δ / 8) ∧
      deriv (kinkRadX δ 1) r * deriv (kinkRadY δ 1) s -
        deriv (kinkRadX δ 1) s * deriv (kinkRadY δ 1) r ≠ 0 := by
  obtain ⟨ε, hε, h1, h2⟩ := exists_common_side hδ zero_le_one le_rfl hX
  rw [kinkRadX_eq hδ hε h1, kinkRadX_eq hδ hε h2] at hX
  rw [kinkRadY_eq hδ hε h1, kinkRadY_eq hδ hε h2] at hY
  have h8 : δ / 8 ≠ 0 := by positivity
  have hr := kinkRadius_add_mul_kinkParam hδ ε r
  have hs := kinkRadius_add_mul_kinkParam hδ ε s
  have hp : kinkParam δ ε r ≠ kinkParam δ ε s := fun he => hne (by rw [← hr, ← hs, he])
  obtain ⟨he, hb, hdet⟩ := kink_double hp (mul_left_cancel₀ h8 (add_left_cancel hX))
    (mul_left_cancel₀ h8 hY)
  refine ⟨⟨ε, hε, ?_, ?_⟩, ?_⟩
  · rw [he] at hs
    linarith
  · refine lt_of_not_ge fun hle => ?_
    rw [kinkBump_eq_zero ((one_le_abs_kinkParam_iff hδ).2 hle)] at hb
    norm_num at hb
  · obtain ⟨a1, a2, -⟩ := hasDerivAt_kinkRad (c := 1) hδ hε h1
    obtain ⟨b1, b2, -⟩ := hasDerivAt_kinkRad (c := 1) hδ hε h2
    rwa [a1.deriv, a2.deriv, b1.deriv, b2.deriv]

/-- Each kink has a double point. -/
theorem exists_kinkRad_double {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ r s, |r - kinkRadius δ ε| < δ / 8 ∧ |s - kinkRadius δ ε| < δ / 8 ∧ r ≠ s ∧
      kinkRadX δ 1 r = kinkRadX δ 1 s ∧ kinkRadY δ 1 r = kinkRadY δ 1 s := by
  obtain ⟨σ, ⟨h0, h1⟩, hX, hY⟩ := exists_kink_double
  have hp : ∀ τ, kinkParam δ ε (kinkRadius δ ε + δ / 8 * τ) = τ := fun τ => by
    rw [kinkParam]
    field_simp
    ring
  have habs : ∀ τ, |τ| < 1 → |kinkRadius δ ε + δ / 8 * τ - kinkRadius δ ε| < δ / 8 := by
    intro τ hτ
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < δ / 8)]
    exact mul_lt_of_lt_one_right (by linarith) hτ
  have hside : ∀ τ, |τ| < 1 → -(δ / 4) < ε * (kinkRadius δ ε + δ / 8 * τ - 1) := by
    intro τ hτ
    obtain ⟨a, b⟩ := abs_lt.1 hτ
    rw [kinkRadius]
    rcases hε with rfl | rfl <;> nlinarith
  have hσ : |σ| < 1 := by rw [abs_of_pos h0]; exact h1
  have hσ' : |-σ| < 1 := by rwa [abs_neg]
  refine ⟨_, _, habs σ hσ, habs (-σ) hσ', ?_, ?_, ?_⟩
  · intro h
    nlinarith
  · rw [kinkRadX_eq hδ hε (hside σ hσ), kinkRadX_eq hδ hε (hside (-σ) hσ'), hp, hp, hX]
  · rw [kinkRadY_eq hδ hε (hside σ hσ), kinkRadY_eq hδ hε (hside (-σ) hσ'), hp, hp, hY]

/-- Bounds on one side inside the band. -/
theorem kinkRad_mem (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hr : |r - 1| ≤ δ) :
    0 ≤ kinkRadY δ c r ∧
      (|r - 1| ≤ 3 * δ / 8 → kinkRadX δ c r = r ∧ kinkRadY δ c r = 0) ∧
        (r < 1 - δ / 8 → kinkRadX δ c r + kinkRadY δ c r < 1 - δ / 8 ∧
          1 - δ ≤ kinkRadX δ c r) ∧
          (1 + δ / 8 < r → 1 + δ / 8 < kinkRadX δ c r ∧
            kinkRadX δ c r + kinkRadY δ c r ≤ 1 + δ) := by
  obtain ⟨hl, hu⟩ := abs_le.1 hr
  refine ⟨?_, fun h => ⟨(kinkRad_of_far hδ (Or.inr h)).1, (kinkRad_of_far hδ (Or.inr h)).2.1⟩,
    fun h => ?_, fun h => ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) (kinkY_nonneg hc0 _))
      (mul_nonneg (by linarith) (kinkY_nonneg hc0 _))
  · have hs : -(δ / 4) < -1 * (r - 1) := by linarith
    rw [kinkRadX_eq hδ (Or.inr rfl) hs, kinkRadY_eq hδ (Or.inr rfl) hs]
    have e := kinkRadius_add_mul_kinkParam hδ (-1) r
    simp only [kinkRadius] at e ⊢
    rcases lt_or_ge |kinkParam δ (-1) r| 1 with h2 | h2
    · obtain ⟨a, b⟩ := abs_le.1 ((abs_kinkX_le hc0 hc1 _).trans h2.le)
      have := kinkY_le_one hc1 (kinkParam δ (-1) r)
      constructor <;> nlinarith
    · rw [kinkX_of_one_le h2, kinkY_of_one_le h2]
      constructor <;> linarith
  · have hs : -(δ / 4) < 1 * (r - 1) := by linarith
    rw [kinkRadX_eq hδ (Or.inl rfl) hs, kinkRadY_eq hδ (Or.inl rfl) hs]
    have e := kinkRadius_add_mul_kinkParam hδ 1 r
    simp only [kinkRadius] at e ⊢
    rcases lt_or_ge |kinkParam δ 1 r| 1 with h2 | h2
    · obtain ⟨a, b⟩ := abs_le.1 ((abs_kinkX_le hc0 hc1 _).trans h2.le)
      have := kinkY_le_one hc1 (kinkParam δ 1 r)
      constructor <;> nlinarith
    · rw [kinkX_of_one_le h2, kinkY_of_one_le h2]
      constructor <;> linarith

end Knot
