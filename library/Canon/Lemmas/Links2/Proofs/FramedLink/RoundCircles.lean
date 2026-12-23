import Canon.Lemmas.Links2.Proofs.Skein.VerticalField
import Canon.Other.Proofs.Lemmas.Skein.RoundCircles
import Canon.Published2.FramedUnlink.Basic

/-!
# Round circles in a plane and the zero-framed unlink

The proofs use disjoint round circles in a horizontal plane, with the vertical framing:
`Canon.Skein.Closure.roundCircles`, with given radii and centres on one axis.  One choice of radii
and centres is the official zero-framed unlink, and for every choice, nested circles included, the
framed link is isotopic to it.

## Main results

* `Published2.Links.FramedUnlink.roundCircles_eq_zeroFramedUnlink`: the official model is the case
  of circles of radius `1 / 4` around the first lattice points.
* `Published2.Links.FramedUnlink.isZeroFramedUnlink_roundCircles`: all of them are zero-framed
  unlinks.
-/

open Real Published2.FramedUnlink
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FramedUnlink

variable {n : ℕ} {c R : Fin n → ℝ} {z : ℝ}

/-- The velocity of a round circle in a horizontal plane. -/
theorem hasDerivAt_circle (a r z t : ℝ) :
    HasDerivAt (fun t => (!₂[a + r * cos t, r * sin t, z] : EuclideanSpace ℝ (Fin 3)))
      !₂[r * -sin t, r * cos t, 0] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact ((hasDerivAt_cos t).const_mul r).const_add a
  · exact (hasDerivAt_sin t).const_mul r
  · exact hasDerivAt_const t z

/-- Disjoint round circles in a horizontal plane with the vertical framing are a zero-framed unlink,
also when some of them lie inside others: the circles rise to different heights, where they move to
the lattice points without meeting. -/
theorem isZeroFramedUnlink_of_circles (hR : ∀ i, 0 < R i)
    (h : ∀ i j x y, (x - c i) ^ 2 + y ^ 2 = R i ^ 2 → (x - c j) ^ 2 + y ^ 2 = R j ^ 2 → i = j)
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hL : ∀ i t, L.toFun i t = !₂[c i + R i * cos t, R i * sin t, z]) (hb : L.IsBlackboard) :
    IsZeroFramedUnlink L := by
  have hr : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (1 - u) * R i + u / 4 := fun u hu i => by
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using hR i
    · have := mul_nonneg (sub_nonneg.2 hu.2) (hR i).le
      positivity
  have h1 : ∀ (i : Fin n) (t : ℝ), (!₂[(1 - 1) * c i + 1 * i + ((1 - 1) * R i + 1 / 4) * cos t,
      ((1 - 1) * R i + 1 / 4) * sin t, (1 - 1) * z + 1 * (1 - 1) * i] : EuclideanSpace ℝ (Fin 3)) =
        Knot.latticeCircle i t := fun i t => by
    simp [Knot.latticeCircle, div_eq_inv_mul]
  have hd := fun (u : ℝ) (i : Fin n) (t : ℝ) => (hasDerivAt_circle ((1 - u) * c i + u * i)
    ((1 - u) * R i + u / 4) ((1 - u) * z + u * (1 - u) * i) t).deriv
  refine Knot.FramedLink.isotopic_of_family _ _
    (fun u i t => !₂[(1 - u) * c i + u * i + ((1 - u) * R i + u / 4) * cos t,
      ((1 - u) * R i + u / 4) * sin t, (1 - u) * z + u * (1 - u) * i])
    (fun _ _ _ => EuclideanSpace.single 2 1) (fun i => ?_) (fun _ => contDiff_const)
    (fun u _ i t => by simp only [cos_add_two_pi, sin_add_two_pi]) (fun u hu i t e => ?_)
    (fun u hu i j s t e => ?_) (fun _ _ _ _ => rfl) (fun u hu i t a e => ?_) (fun i t => ?_)
    (fun i t => (hb i t).symm) (fun i t => ?_) fun _ _ => rfl
  · rw [contDiff_euclidean]
    intro k
    fin_cases k <;> simp <;> fun_prop
  · rw [hd] at e
    have e0 : ((1 - u) * R i + u / 4) * -sin t = 0 := congrFun (congrArg WithLp.ofLp e) 0
    have e1 : ((1 - u) * R i + u / 4) * cos t = 0 := congrFun (congrArg WithLp.ofLp e) 1
    have h0 := (mul_eq_zero.1 e0).resolve_left (hr u hu i).ne'
    have h1 := (mul_eq_zero.1 e1).resolve_left (hr u hu i).ne'
    have := sin_sq_add_cos_sq t
    rw [neg_eq_zero.1 h0, h1] at this
    norm_num at this
  · have e0 : (1 - u) * c i + u * i + ((1 - u) * R i + u / 4) * cos s =
      (1 - u) * c j + u * j + ((1 - u) * R j + u / 4) * cos t := congrFun (congrArg WithLp.ofLp e) 0
    have e1 : ((1 - u) * R i + u / 4) * sin s = ((1 - u) * R j + u / 4) * sin t :=
      congrFun (congrArg WithLp.ofLp e) 1
    have e2 : (1 - u) * z + u * (1 - u) * i = (1 - u) * z + u * (1 - u) * j :=
      congrFun (congrArg WithLp.ofLp e) 2
    have hij : i = j := by
      rcases hu.1.eq_or_lt with rfl | h0
      · simp only [sub_zero, one_mul, zero_mul, add_zero, zero_div] at e0 e1
        exact h i j (c i + R i * cos s) (R i * sin s)
          (by linear_combination R i ^ 2 * sin_sq_add_cos_sq s)
          (by rw [e0, e1]; linear_combination R j ^ 2 * sin_sq_add_cos_sq t)
      · rcases hu.2.eq_or_lt with rfl | hlt
        · exact Fin.ext (Knot.latticeCircle_injective ((h1 i s).symm.trans (e.trans (h1 j t)))).1
        · have := mul_left_cancel₀ (mul_pos h0 (sub_pos.2 hlt)).ne' (add_left_cancel e2)
          exact Fin.ext (by exact_mod_cast this)
    subst hij
    refine ⟨rfl, Knot.unknotCurve_injective ?_⟩
    have hc := mul_left_cancel₀ (hr u hu i).ne' (add_left_cancel e0)
    have hs := mul_left_cancel₀ (hr u hu i).ne' e1
    simp only [Knot.unknotCurve, hc, hs]
  · rw [hd] at e
    simpa using congrFun (congrArg WithLp.ofLp e) 2
  · rw [hL]
    simp
  · exact h1 i t

variable {hR : ∀ i, 0 < R i}
  {h : ∀ i j x y, (x - c i) ^ 2 + y ^ 2 = R i ^ 2 → (x - c j) ^ 2 + y ^ 2 = R j ^ 2 → i = j}

/-- The components of the round circles of the proofs, in the parameter of period `2π`. -/
theorem toFun_roundCircles (i : Fin n) (t : ℝ) :
    (Skein.spaceLinkEquiv (Canon.Skein.Closure.roundCircles z c R hR h)).2.toFun i t =
      !₂[c i + R i * cos t, R i * sin t, z] := by
  have e : 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity) t
  have e' : (Skein.spaceLinkEquiv (Canon.Skein.Closure.roundCircles z c R hR h)).2.toFun i t =
      Canon.Skein.Closure.pt
        (c i + R i * (cos (2 * π * ((2 * π)⁻¹ * t)) - sin (2 * π * ((2 * π)⁻¹ * t))))
        (c i + R i * (cos (2 * π * ((2 * π)⁻¹ * t)) + sin (2 * π * ((2 * π)⁻¹ * t)))) z := rfl
  rw [e', e]
  ext k
  fin_cases k <;> simp [Canon.Skein.Closure.pt] <;> ring

/-- **Round circles.**  The round circles of the proofs are an official zero-framed unlink, for all
their radii, centres and heights. -/
theorem isZeroFramedUnlink_roundCircles :
    IsZeroFramedUnlink (Skein.spaceLinkEquiv (Canon.Skein.Closure.roundCircles z c R hR h)).2 :=
  isZeroFramedUnlink_of_circles hR h toFun_roundCircles
    ((Skein.isVertical_iff_isBlackboard _).1 Canon.Skein.Closure.isVertical_roundCircles)

/-- The circles of radius `1 / 4` around different lattice points of an axis do not meet. -/
theorem eq_of_lattice (i j : Fin n) (x y : ℝ) (hi : (x - i) ^ 2 + y ^ 2 = (1 / 4) ^ 2)
    (hj : (x - j) ^ 2 + y ^ 2 = (1 / 4) ^ 2) : i = j := by
  have h1 : |x - i| ≤ 1 / 4 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) (by norm_num)
  have h2 : |x - j| ≤ 1 / 4 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) (by norm_num)
  rw [abs_le] at h1 h2
  have h3 : (i : ℝ) < j + 1 := by linarith [h1.1, h2.2]
  have h4 : (j : ℝ) < i + 1 := by linarith [h1.2, h2.1]
  norm_cast at h3 h4
  omega

/-- The official zero-framed unlink is one of the round circles of the proofs: the circles of radius
`1 / 4` around the lattice points `(i, 0, 0)`. -/
theorem roundCircles_eq_zeroFramedUnlink (n : ℕ) :
    Skein.spaceLinkEquiv (Canon.Skein.Closure.roundCircles 0 (fun i : Fin n => (i : ℝ))
      (fun _ => 1 / 4) (fun _ => by norm_num) eq_of_lattice) = ⟨n, zeroFramedUnlink n⟩ := by
  refine congrArg (Sigma.mk n) (Knot.FramedLink.ext' (fun i t => ?_) fun i t => rfl)
  refine (toFun_roundCircles i t).trans ?_
  show _ = Knot.latticeCircle i t
  simp [Knot.latticeCircle, div_eq_inv_mul]

end Published2.Links.FramedUnlink
