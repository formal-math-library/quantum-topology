/-
Closed curves with double points in Euclidean 3-space and families of curves resolving them.
-/
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Curves with double points and families resolving them

Explicit closed curves `ℝ → EuclideanSpace ℝ (Fin 3)` of period `2π` that cross themselves or each
other, and explicit families of curves in which such a crossing appears for one value of the
parameter only.  Everything is stated for plain curves and plain families, with no reference to
the types of links and singular links, so that it can be used to test those notions.

* `Knot.lemniscateFamily u`: the plane figure-eight curve with its two branches through the origin
  pushed apart vertically by `u`; the double point is there for `u = 0` only.
* `Knot.crossingFamily u`: the plane unit circle and a unit circle of the plane `y = 0` that is
  pushed through it; the Hopf link at `u = -1`, a single common point at `u = 0`, two circles far
  apart at `u = 1`.
* `Knot.splitFamily a`: the plane unit circle and a distant circle rotated into its plane.
* `Knot.kissingCurve`: two coplanar circles touching in a point.
* `Knot.planeCircleCurve`: the unit circle of the plane `ℝ²`, where three vectors are never independent.

For each of them the file proves smoothness, the velocities, and the exact list of coincidences.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

section Glue

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a curve in a normed space, the differential between manifolds applied to the unit vector
of the line is the usual derivative. -/
theorem mfderiv_apply_one_eq_deriv (γ : ℝ → F) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t (1 : ℝ) = deriv γ t := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ γ t (1 : ℝ) = deriv γ t
  exact fderiv_apply_one_eq_deriv

/-- A family of curves in a normed space, parametrized by `k` real numbers, is jointly smooth as a
map between manifolds exactly when it is smooth in the usual sense. -/
theorem contMDiff_pi_prod_iff_contDiff {k : ℕ} {f : (Fin k → ℝ) × ℝ → F} :
    ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ f ↔ ContDiff ℝ ∞ f := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contMDiff_iff_contDiff

/-- Three vectors of `ℝ³` are linearly independent as soon as no nontrivial combination of them
vanishes in all three coordinates. -/
theorem linearIndependent_three {a b c : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ x y z : ℝ, (∀ i, x * a i + y * b i + z * c i = 0) → x = 0 ∧ y = 0 ∧ z = 0) :
    LinearIndependent ℝ ![a, b, c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 : ∀ i, g 0 * a i + g 1 * b i + g 2 * c i = 0 := by
    intro i
    have := congrFun (congrArg WithLp.ofLp hg) i
    simpa [Fin.sum_univ_three] using this
  obtain ⟨h0, h1, h2⟩ := h _ _ _ h1
  intro i
  fin_cases i <;> assumption

/-- Two vectors of `ℝ³` are linearly independent as soon as no nontrivial combination of them
vanishes in all three coordinates. -/
theorem linearIndependent_two {a b : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ x y : ℝ, (∀ i, x * a i + y * b i = 0) → x = 0 ∧ y = 0) :
    LinearIndependent ℝ ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  apply h
  intro i
  have := congrFun (congrArg WithLp.ofLp hxy) i
  simpa using this

/-- A curve in a normed space with nonzero derivative at `t` has nonzero differential at `t` as a
map between manifolds. -/
theorem mfderiv_ne_zero_of_deriv_ne_zero {γ : ℝ → F} {t : ℝ} (h : deriv γ t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t ≠ 0 := by
  intro h0
  apply h
  rw [← mfderiv_apply_one_eq_deriv, h0]
  rfl

/-- A smooth family of curves with one real parameter is a smooth family with parameter in
`ℝ ^ 1`. -/
theorem contDiff_comp_pi_zero {f : ℝ × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x : (Fin 1 → ℝ) × ℝ => f (x.1 0, x.2) := by
  have h : ContDiff ℝ ∞ fun x : (Fin 1 → ℝ) × ℝ => (x.1 0, x.2) :=
    ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst).prodMk contDiff_snd
  exact hf.comp h

/-- Two vectors with vanishing sum are not linearly independent. -/
theorem not_linearIndependent_of_add_eq_zero {a b : F} (h : a + b = 0) :
    ¬ LinearIndependent ℝ ![a, b] := by
  intro hl
  rw [LinearIndependent.pair_iff] at hl
  have := (hl 1 1 (by simpa using h)).1
  exact one_ne_zero this

end Glue

/-! ### Angles -/

/-- Two real numbers with the same sine and opposite cosines add up to `π` modulo `2π`. -/
theorem exists_int_sub_eq_of_sin_eq_of_cos_eq_neg {a b : ℝ} (hs : Real.sin a = Real.sin b)
    (hc : Real.cos a = -Real.cos b) : ∃ k : ℤ, a - (Real.pi - b) = k * (2 * Real.pi) :=
  exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [Real.cos_pi_sub, hc])
    (by rw [Real.sin_pi_sub, hs])

/-- A real number with vanishing sine and cosine `1` is a multiple of `2π`. -/
theorem exists_int_eq_of_sin_eq_zero_of_cos_eq_one {a : ℝ} (hs : Real.sin a = 0)
    (hc : Real.cos a = 1) : ∃ k : ℤ, a - 0 = k * (2 * Real.pi) :=
  exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [hc, Real.cos_zero]) (by rw [hs, Real.sin_zero])

/-- A real number with vanishing sine and cosine `-1` is `π` modulo `2π`. -/
theorem exists_int_sub_pi_eq_of_sin_eq_zero_of_cos_eq_neg_one {a : ℝ} (hs : Real.sin a = 0)
    (hc : Real.cos a = -1) : ∃ k : ℤ, a - Real.pi = k * (2 * Real.pi) :=
  exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [hc, Real.cos_pi]) (by rw [hs, Real.sin_pi])

/-- If `a - b` is a multiple of `2π` then `a` and `b` have the same cosine. -/
theorem cos_eq_of_sub_eq_int_mul {a b : ℝ} (h : ∃ k : ℤ, a - b = k * (2 * Real.pi)) :
    Real.cos a = Real.cos b := by
  obtain ⟨k, hk⟩ := h
  have : a = b + k * (2 * Real.pi) := by linarith
  rw [this, Real.cos_add_int_mul_two_pi]

/-- If `a - b` is a multiple of `2π` then `a` and `b` have the same sine. -/
theorem sin_eq_of_sub_eq_int_mul {a b : ℝ} (h : ∃ k : ℤ, a - b = k * (2 * Real.pi)) :
    Real.sin a = Real.sin b := by
  obtain ⟨k, hk⟩ := h
  have : a = b + k * (2 * Real.pi) := by linarith
  rw [this, Real.sin_add_int_mul_two_pi]

/-- The number `π` is not an integer multiple of `2π`. -/
theorem pi_ne_int_mul_two_pi (k : ℤ) : Real.pi ≠ k * (2 * Real.pi) := by
  intro h
  have hpi := Real.pi_pos
  have h1 : (k : ℝ) * 2 = 1 := by
    have : (k : ℝ) * 2 * Real.pi = 1 * Real.pi := by linarith
    exact mul_right_cancel₀ hpi.ne' this
  have h2 : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- A periodic function takes the same value at two points that differ by a multiple of the
period. -/
theorem eq_of_periodic_of_sub_eq_int_mul {α : Type*} {f : ℝ → α} {c s t : ℝ}
    (hf : Function.Periodic f c) (h : ∃ k : ℤ, s - t = k * c) : f s = f t := by
  obtain ⟨k, hk⟩ := h
  have : s = t + k * c := by linarith
  rw [this]
  exact (hf.int_mul k) t

/-! ### The figure-eight curve lifted off the plane -/

/-- The family of closed curves `t ↦ (sin t, sin t cos t, u cos t)`: for `u = 0` the plane
figure-eight curve, which crosses itself at the origin for `t = 0` and `t = π`; for `u ≠ 0` the
two branches through the origin are pushed apart vertically, to `(0, 0, u)` and `(0, 0, -u)`. -/
def lemniscateFamily (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin t, Real.sin t * Real.cos t, u * Real.cos t]

/-- At `u = 0` the lifted figure-eight curve is the plane figure-eight curve. -/
theorem lemniscateFamily_zero : lemniscateFamily 0 = lemniscateCurve := by
  funext t
  simp [lemniscateFamily, lemniscateCurve]

/-- The lifted figure-eight curves form a jointly smooth family. -/
theorem contDiff_lemniscateFamily_uncurry :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => lemniscateFamily p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin.comp contDiff_snd
  · exact (Real.contDiff_sin.comp contDiff_snd).mul (Real.contDiff_cos.comp contDiff_snd)
  · exact contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)

/-- Each lifted figure-eight curve is smooth. -/
theorem contDiff_lemniscateFamily (u : ℝ) : ContDiff ℝ ∞ (lemniscateFamily u) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin
  · exact Real.contDiff_sin.mul Real.contDiff_cos
  · exact contDiff_const.mul Real.contDiff_cos

/-- Each lifted figure-eight curve has period `2π`. -/
theorem periodic_lemniscateFamily (u : ℝ) : Function.Periodic (lemniscateFamily u) (2 * Real.pi) := by
  intro t
  simp only [lemniscateFamily, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of a lifted figure-eight curve. -/
theorem hasDerivAt_lemniscateFamily (u t : ℝ) : HasDerivAt (lemniscateFamily u)
    (!₂[Real.cos t, Real.cos t * Real.cos t + Real.sin t * (-Real.sin t), u * (-Real.sin t)] :
      EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_sin t
  · exact (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)
  · exact (Real.hasDerivAt_cos t).const_mul u

/-- The velocity of a lifted figure-eight curve vanishes nowhere. -/
theorem deriv_lemniscateFamily_ne_zero (u t : ℝ) : deriv (lemniscateFamily u) t ≠ 0 := by
  rw [(hasDerivAt_lemniscateFamily u t).deriv]
  intro h0
  have h1 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 0
  have h2 : Real.cos t * Real.cos t + Real.sin t * (-Real.sin t) = 0 :=
    congrFun (congrArg WithLp.ofLp h0) 1
  have := Real.sin_sq_add_cos_sq t
  rw [h1] at h2 this
  nlinarith

/-- The velocity at which a point of the lifted figure-eight curve moves as the height parameter
`u` varies. -/
theorem hasDerivAt_lemniscateFamily_param (u t : ℝ) :
    HasDerivAt (fun s : ℝ => lemniscateFamily s t)
      (!₂[0, 0, Real.cos t] : EuclideanSpace ℝ (Fin 3)) u := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_const u (Real.sin t)
  · exact hasDerivAt_const u (Real.sin t * Real.cos t)
  · have h := (hasDerivAt_id u).mul_const (Real.cos t)
    rw [one_mul] at h
    exact h

/-- The coincidences of a lifted figure-eight curve: two parameters have the same image exactly
when they agree modulo `2π`, or the curve is the plane one (`u = 0`) and the parameters are `0`
and `π` modulo `2π`, in either order. -/
theorem lemniscateFamily_eq_iff {u s t : ℝ} :
    lemniscateFamily u s = lemniscateFamily u t ↔
      (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨
        (u = 0 ∧
          (((∃ k : ℤ, s - 0 = k * (2 * Real.pi)) ∧ ∃ k : ℤ, t - Real.pi = k * (2 * Real.pi)) ∨
            ((∃ k : ℤ, s - Real.pi = k * (2 * Real.pi)) ∧ ∃ k : ℤ, t - 0 = k * (2 * Real.pi)))) := by
  constructor
  · intro h
    have h0 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : Real.sin s * Real.cos s = Real.sin t * Real.cos t :=
      congrFun (congrArg WithLp.ofLp h) 1
    have h2 : u * Real.cos s = u * Real.cos t := congrFun (congrArg WithLp.ofLp h) 2
    have hs := Real.sin_sq_add_cos_sq s
    have ht := Real.sin_sq_add_cos_sq t
    have hc : Real.cos s = Real.cos t ∨ Real.cos s = -Real.cos t := by
      have : Real.cos s ^ 2 = Real.cos t ^ 2 := by rw [h0] at hs; linarith
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    rcases hc with hc | hc
    · exact Or.inl (exists_int_sub_eq_of_cos_eq_of_sin_eq hc h0)
    · by_cases hct : Real.cos t = 0
      · left
        exact exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [hc, hct, neg_zero]) h0
      · right
        have hst : Real.sin t = 0 := by
          rw [h0, hc] at h1
          have : Real.sin t * Real.cos t = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact h
          · exact absurd h hct
        have hu : u = 0 := by
          rw [hc] at h2
          have : u * Real.cos t = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact h
          · exact absurd h hct
        refine ⟨hu, ?_⟩
        have hss : Real.sin s = 0 := h0.trans hst
        have hct2 : Real.cos t = 1 ∨ Real.cos t = -1 := by
          have : Real.cos t ^ 2 = 1 ^ 2 := by rw [hst] at ht; linarith
          exact sq_eq_sq_iff_eq_or_eq_neg.mp this
        rcases hct2 with h | h
        · right
          exact ⟨exists_int_sub_pi_eq_of_sin_eq_zero_of_cos_eq_neg_one hss (by rw [hc, h]),
            exists_int_eq_of_sin_eq_zero_of_cos_eq_one hst h⟩
        · left
          exact ⟨exists_int_eq_of_sin_eq_zero_of_cos_eq_one hss (by rw [hc, h, neg_neg]),
            exists_int_sub_pi_eq_of_sin_eq_zero_of_cos_eq_neg_one hst h⟩
  · rintro (h | ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · simp only [lemniscateFamily, cos_eq_of_sub_eq_int_mul h, sin_eq_of_sub_eq_int_mul h]
    · simp [lemniscateFamily, sin_eq_of_sub_eq_int_mul h1, sin_eq_of_sub_eq_int_mul h2]
    · simp [lemniscateFamily, sin_eq_of_sub_eq_int_mul h1, sin_eq_of_sub_eq_int_mul h2]

/-! ### A circle pushed through another circle -/

/-- The centre abscissa `2 + 2u / (1 + u²)` of the moving circle: it stays in `[1, 3]`, equals `1`,
`2`, `3` at `u = -1`, `0`, `1`, and equals `2` only at `u = 0`. -/
def crossingCentre (u : ℝ) : ℝ := 2 + 2 * u / (1 + u ^ 2)

/-- The centre abscissa at `u = -1` is `1`. -/
theorem crossingCentre_neg_one : crossingCentre (-1) = 1 := by
  norm_num [crossingCentre]

/-- The centre abscissa at `u = 0` is `2`. -/
theorem crossingCentre_zero : crossingCentre 0 = 2 := by
  norm_num [crossingCentre]

/-- The centre abscissa at `u = 1` is `3`. -/
theorem crossingCentre_one : crossingCentre 1 = 3 := by
  norm_num [crossingCentre]

/-- The centre abscissa equals `2` only at `u = 0`. -/
theorem crossingCentre_eq_two_iff {u : ℝ} : crossingCentre u = 2 ↔ u = 0 := by
  have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
  unfold crossingCentre
  constructor
  · intro h
    have h1 : 2 * u / (1 + u ^ 2) = 0 := by linarith
    rcases div_eq_zero_iff.mp h1 with h2 | h2
    · linarith
    · exact absurd h2 hpos.ne'
  · rintro rfl
    norm_num

/-- The centre abscissa is at least `1`. -/
theorem one_le_crossingCentre (u : ℝ) : 1 ≤ crossingCentre u := by
  have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
  unfold crossingCentre
  have : -1 ≤ 2 * u / (1 + u ^ 2) := by
    rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg (u + 1)]
  linarith

/-- The centre abscissa is at most `3`. -/
theorem crossingCentre_le_three (u : ℝ) : crossingCentre u ≤ 3 := by
  have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
  unfold crossingCentre
  have : 2 * u / (1 + u ^ 2) ≤ 1 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg (u - 1)]
  linarith

/-- The centre abscissa is a smooth function of `u`. -/
theorem contDiff_crossingCentre : ContDiff ℝ ∞ crossingCentre := by
  unfold crossingCentre
  exact contDiff_const.add ((contDiff_const.mul contDiff_id).div
    (contDiff_const.add (contDiff_id.pow 2)) (fun u => by positivity))

/-- The centre abscissa has derivative `2` at `u = 0`. -/
theorem hasDerivAt_crossingCentre_zero : HasDerivAt crossingCentre 2 0 := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * u) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun u : ℝ => 1 + u ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (1 : ℝ)
  have h3 := (h1.div h2 (by norm_num)).const_add (2 : ℝ)
  have e : (2 * (1 + (0 : ℝ) ^ 2) - 2 * 0 * 0) / (1 + (0 : ℝ) ^ 2) ^ 2 = 2 := by norm_num
  rw [e] at h3
  exact h3

/-- The family of pairs of circles whose first member is the unit circle of the plane `z = 0` and
whose second member is the unit circle of the plane `y = 0` centred at `(crossingCentre u, 0, 0)`.
At `u = -1` this is the Hopf link; at `u = 0` the two circles meet in the single point
`(1, 0, 0)`; at `u = 1` they are far apart. -/
def crossingFamily (u : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then xyCircle 0 t else xzCircle (crossingCentre u) t

/-- The first circle of the pair is the plane unit circle, for every `u`. -/
theorem crossingFamily_zero_apply (u : ℝ) : crossingFamily u 0 = xyCircle 0 := rfl

/-- The second circle of the pair is the unit circle of the plane `y = 0` centred at
`(crossingCentre u, 0, 0)`. -/
theorem crossingFamily_one_apply (u : ℝ) : crossingFamily u 1 = xzCircle (crossingCentre u) := rfl

/-- At `u = -1` the pair of circles is the Hopf link. -/
theorem crossingFamily_neg_one : crossingFamily (-1) = hopfCurve := by
  funext i t
  fin_cases i
  · show xyCircle 0 t = hopfCurve 0 t
    rw [hopfCurve_zero, unknotCurve_eq_xyCircle]
  · show xzCircle (crossingCentre (-1)) t = hopfCurve 1 t
    rw [hopfCurve_one, crossingCentre_neg_one]

/-- The pairs of circles form a jointly smooth family. -/
theorem contDiff_crossingFamily_uncurry (i : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => crossingFamily p.1 i p.2 := by
  fin_cases i
  · exact (contDiff_xyCircle 0).comp contDiff_snd
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => xzCircle (crossingCentre p.1) p.2
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact (contDiff_crossingCentre.comp contDiff_fst).add (Real.contDiff_cos.comp contDiff_snd)
    · exact contDiff_const
    · exact Real.contDiff_sin.comp contDiff_snd

/-- Each circle of the pair is a smooth curve. -/
theorem contDiff_crossingFamily (u : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (crossingFamily u i) := by
  fin_cases i
  · exact contDiff_xyCircle 0
  · exact contDiff_xzCircle _

/-- Each circle of the pair has period `2π`. -/
theorem periodic_crossingFamily (u : ℝ) (i : Fin 2) :
    Function.Periodic (crossingFamily u i) (2 * Real.pi) := by
  fin_cases i
  · exact periodic_xyCircle 0
  · exact periodic_xzCircle _

/-- The velocity of each circle of the pair vanishes nowhere. -/
theorem deriv_crossingFamily_ne_zero (u : ℝ) (i : Fin 2) (t : ℝ) :
    deriv (crossingFamily u i) t ≠ 0 := by
  fin_cases i
  · exact deriv_xyCircle_ne_zero 0 t
  · exact deriv_xzCircle_ne_zero _ t

/-- The coincidences of the pair of circles: two parameter points have the same image exactly when
they are the same point of the same circle, or `u = 0` and they are the point `0` of the first
circle and the point `π` of the second one, in either order. -/
theorem crossingFamily_eq_iff {u : ℝ} {i j : Fin 2} {s t : ℝ} :
    crossingFamily u i s = crossingFamily u j t ↔
      (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨
        (u = 0 ∧
          ((i = 0 ∧ j = 1 ∧ (∃ k : ℤ, s - 0 = k * (2 * Real.pi)) ∧
              ∃ k : ℤ, t - Real.pi = k * (2 * Real.pi)) ∨
            (i = 1 ∧ j = 0 ∧ (∃ k : ℤ, s - Real.pi = k * (2 * Real.pi)) ∧
              ∃ k : ℤ, t - 0 = k * (2 * Real.pi)))) := by
  have key : ∀ a b : ℝ, xyCircle 0 a = xzCircle (crossingCentre u) b ↔
      u = 0 ∧ (∃ k : ℤ, a - 0 = k * (2 * Real.pi)) ∧ ∃ k : ℤ, b - Real.pi = k * (2 * Real.pi) := by
    intro a b
    constructor
    · intro h
      have h0 : 0 + Real.cos a = crossingCentre u + Real.cos b := congrFun (congrArg WithLp.ofLp h) 0
      have h1 : Real.sin a = 0 := congrFun (congrArg WithLp.ofLp h) 1
      have h2 : 0 = Real.sin b := congrFun (congrArg WithLp.ofLp h) 2
      have hc1 := one_le_crossingCentre u
      have ha := Real.cos_le_one a
      have hb := Real.neg_one_le_cos b
      have hca : Real.cos a = 1 := by
        have := Real.sin_sq_add_cos_sq a
        rw [h1] at this
        have h3 : Real.cos a ^ 2 = 1 ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h4 | h4
        · exact h4
        · linarith
      have hcb : Real.cos b = -1 := by
        have := Real.sin_sq_add_cos_sq b
        rw [← h2] at this
        have h3 : Real.cos b ^ 2 = 1 ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h4 | h4
        · linarith
        · exact h4
      have hu : crossingCentre u = 2 := by linarith
      exact ⟨crossingCentre_eq_two_iff.mp hu, exists_int_eq_of_sin_eq_zero_of_cos_eq_one h1 hca,
        exists_int_sub_pi_eq_of_sin_eq_zero_of_cos_eq_neg_one h2.symm hcb⟩
    · rintro ⟨rfl, ha, hb⟩
      have e1 := cos_eq_of_sub_eq_int_mul ha
      have e2 := sin_eq_of_sub_eq_int_mul ha
      have e3 := cos_eq_of_sub_eq_int_mul hb
      have e4 := sin_eq_of_sub_eq_int_mul hb
      simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi] at e1 e2 e3 e4
      simp only [xyCircle, xzCircle, crossingCentre_zero, e1, e2, e3, e4]
      norm_num
  fin_cases i <;> fin_cases j
  · show xyCircle 0 s = xyCircle 0 t ↔ _
    constructor
    · intro h
      exact Or.inl ⟨rfl, xyCircle_injective h⟩
    · rintro (⟨-, h⟩ | ⟨-, ⟨-, h, -⟩ | ⟨h, -⟩⟩)
      · simp only [xyCircle, cos_eq_of_sub_eq_int_mul h, sin_eq_of_sub_eq_int_mul h]
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · show xyCircle 0 s = xzCircle (crossingCentre u) t ↔ _
    rw [key]
    constructor
    · rintro ⟨hu, hs, ht⟩
      exact Or.inr ⟨hu, Or.inl ⟨rfl, rfl, hs, ht⟩⟩
    · rintro (⟨h, -⟩ | ⟨hu, ⟨-, -, hs, ht⟩ | ⟨h, -⟩⟩)
      · exact absurd h (by decide)
      · exact ⟨hu, hs, ht⟩
      · exact absurd h (by decide)
  · show xzCircle (crossingCentre u) s = xyCircle 0 t ↔ _
    rw [eq_comm, key]
    constructor
    · rintro ⟨hu, ht, hs⟩
      exact Or.inr ⟨hu, Or.inr ⟨rfl, rfl, hs, ht⟩⟩
    · rintro (⟨h, -⟩ | ⟨hu, ⟨h, -⟩ | ⟨-, -, hs, ht⟩⟩)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨hu, ht, hs⟩
  · show xzCircle (crossingCentre u) s = xzCircle (crossingCentre u) t ↔ _
    constructor
    · intro h
      exact Or.inl ⟨rfl, xzCircle_injective h⟩
    · rintro (⟨-, h⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h, -⟩⟩)
      · simp only [xzCircle, cos_eq_of_sub_eq_int_mul h, sin_eq_of_sub_eq_int_mul h]
      · exact absurd h (by decide)
      · exact absurd h (by decide)

/-- The first circle does not move with the parameter `u`. -/
theorem hasDerivAt_crossingFamily_param_zero (u t : ℝ) :
    HasDerivAt (fun s : ℝ => crossingFamily s 0 t) (0 : EuclideanSpace ℝ (Fin 3)) u :=
  hasDerivAt_const u (xyCircle 0 t)

/-- At `u = 0` the second circle moves with velocity `(2, 0, 0)` as the parameter `u` varies. -/
theorem hasDerivAt_crossingFamily_param_one (t : ℝ) :
    HasDerivAt (fun s : ℝ => crossingFamily s 1 t)
      (!₂[2, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 := by
  show HasDerivAt (fun s : ℝ => xzCircle (crossingCentre s) t) _ 0
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_crossingCentre_zero.add_const (Real.cos t)
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact hasDerivAt_const (0 : ℝ) (Real.sin t)

/-! ### A circle rotated out of the plane of another -/

/-- The family of pairs of circles whose first member is the unit circle of the plane `z = 0` and
whose second member is the unit circle centred at `(3, 0, 0)` in the plane through the `x`-axis
that makes the angle `a` with the plane `y = 0`.  The two circles are disjoint for every `a`; at
`a = 0` the second one lies in the plane `y = 0`, at `a = π / 2` in the plane `z = 0`. -/
def splitFamily (a : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then xyCircle 0 t
  else !₂[3 + Real.cos t, Real.sin a * Real.sin t, Real.cos a * Real.sin t]

/-- At the angle `0` the second circle is the unit circle of the plane `y = 0` centred at
`(3, 0, 0)`. -/
theorem splitFamily_zero_right (t : ℝ) : splitFamily 0 1 t = xzCircle 3 t := by
  show (!₂[3 + Real.cos t, Real.sin 0 * Real.sin t, Real.cos 0 * Real.sin t] :
    EuclideanSpace ℝ (Fin 3)) = xzCircle 3 t
  simp [xzCircle]

/-- At the angle `π / 2` the pair of circles is the standard trivial link with two components. -/
theorem splitFamily_pi_div_two (i : Fin 2) (t : ℝ) :
    splitFamily (Real.pi / 2) i t = unlinkCurve i t := by
  fin_cases i
  · show xyCircle 0 t = unlinkCurve 0 t
    simp [unlinkCurve, xyCircle]
  · show (!₂[3 + Real.cos t, Real.sin (Real.pi / 2) * Real.sin t,
      Real.cos (Real.pi / 2) * Real.sin t] : EuclideanSpace ℝ (Fin 3)) = unlinkCurve 1 t
    simp [unlinkCurve]

/-- The pairs of circles form a jointly smooth family in the angle and the parameter of the
circles. -/
theorem contDiff_splitFamily_uncurry (i : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => splitFamily p.1 i p.2 := by
  fin_cases i
  · exact (contDiff_xyCircle 0).comp contDiff_snd
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[3 + Real.cos p.2, Real.sin p.1 * Real.sin p.2,
      Real.cos p.1 * Real.sin p.2] : EuclideanSpace ℝ (Fin 3))
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact contDiff_const.add (Real.contDiff_cos.comp contDiff_snd)
    · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
    · exact (Real.contDiff_cos.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)

/-- Each circle of the rotated pair has period `2π`. -/
theorem periodic_splitFamily (a : ℝ) (i : Fin 2) :
    Function.Periodic (splitFamily a i) (2 * Real.pi) := by
  fin_cases i
  · exact periodic_xyCircle 0
  · intro t
    show (!₂[3 + Real.cos (t + 2 * Real.pi), Real.sin a * Real.sin (t + 2 * Real.pi),
      Real.cos a * Real.sin (t + 2 * Real.pi)] : EuclideanSpace ℝ (Fin 3)) =
      !₂[3 + Real.cos t, Real.sin a * Real.sin t, Real.cos a * Real.sin t]
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of each circle of the rotated pair vanishes nowhere. -/
theorem deriv_splitFamily_ne_zero (a : ℝ) (i : Fin 2) (t : ℝ) :
    deriv (splitFamily a i) t ≠ 0 := by
  fin_cases i
  · exact deriv_xyCircle_ne_zero 0 t
  · have h : HasDerivAt (splitFamily a 1)
        (!₂[-Real.sin t, Real.sin a * Real.cos t, Real.cos a * Real.cos t] :
          EuclideanSpace ℝ (Fin 3)) t := by
      rw [hasDerivAt_euclidean_iff]
      intro j
      fin_cases j
      · exact (Real.hasDerivAt_cos t).const_add 3
      · exact (Real.hasDerivAt_sin t).const_mul (Real.sin a)
      · exact (Real.hasDerivAt_sin t).const_mul (Real.cos a)
    show deriv (splitFamily a 1) t ≠ 0
    rw [h.deriv]
    intro h0
    have h1 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h0) 0
    have h2 : Real.sin a * Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 1
    have h3 : Real.cos a * Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 2
    have ht := Real.sin_sq_add_cos_sq t
    have ha := Real.sin_sq_add_cos_sq a
    have h4 : Real.cos t = 0 := by
      have : (Real.sin a ^ 2 + Real.cos a ^ 2) * Real.cos t = 0 := by
        have e : (Real.sin a ^ 2 + Real.cos a ^ 2) * Real.cos t =
            Real.sin a * (Real.sin a * Real.cos t) + Real.cos a * (Real.cos a * Real.cos t) := by
          ring
        rw [e, h2, h3]
        ring
      rw [ha, one_mul] at this
      exact this
    have h5 : Real.sin t = 0 := by linarith
    rw [h4, h5] at ht
    norm_num at ht

/-- The two circles of the rotated pair are disjoint, and each is injective modulo its period. -/
theorem splitFamily_injective {a : ℝ} {i j : Fin 2} {s t : ℝ}
    (h : splitFamily a i s = splitFamily a j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have key : ∀ x y : ℝ, xyCircle 0 x ≠ splitFamily a 1 y := by
    intro x y hxy
    have h0 : 0 + Real.cos x = 3 + Real.cos y := congrFun (congrArg WithLp.ofLp hxy) 0
    linarith [Real.cos_le_one x, Real.neg_one_le_cos y]
  fin_cases i <;> fin_cases j
  · exact ⟨rfl, xyCircle_injective h⟩
  · exact absurd h (key s t)
  · exact absurd h.symm (key t s)
  · refine ⟨rfl, ?_⟩
    have h0 : 3 + Real.cos s = 3 + Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : Real.sin a * Real.sin s = Real.sin a * Real.sin t :=
      congrFun (congrArg WithLp.ofLp h) 1
    have h2 : Real.cos a * Real.sin s = Real.cos a * Real.sin t :=
      congrFun (congrArg WithLp.ofLp h) 2
    have ha := Real.sin_sq_add_cos_sq a
    have h3 : Real.sin s = Real.sin t := by
      have e : ∀ x : ℝ, x = Real.sin a * (Real.sin a * x) + Real.cos a * (Real.cos a * x) := by
        intro x
        have : Real.sin a * (Real.sin a * x) + Real.cos a * (Real.cos a * x) =
            (Real.sin a ^ 2 + Real.cos a ^ 2) * x := by ring
        rw [this, ha, one_mul]
      rw [e (Real.sin s), e (Real.sin t), h1, h2]
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) h3

/-! ### Two circles touching in a point -/

/-- Two unit circles of the plane `z = 0`, centred at the origin and at `(2, 0, 0)`: they touch
at the point `(1, 0, 0)`, where their tangent lines coincide. -/
def kissingCurve (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then xyCircle 0 t else xyCircle 2 t

/-- Each of the two touching circles is a smooth curve. -/
theorem contDiff_kissingCurve (i : Fin 2) : ContDiff ℝ ∞ (kissingCurve i) := by
  fin_cases i
  · exact contDiff_xyCircle 0
  · exact contDiff_xyCircle 2

/-- The velocity of each of the two touching circles vanishes nowhere. -/
theorem deriv_kissingCurve_ne_zero (i : Fin 2) (t : ℝ) : deriv (kissingCurve i) t ≠ 0 := by
  fin_cases i
  · exact deriv_xyCircle_ne_zero 0 t
  · exact deriv_xyCircle_ne_zero 2 t

/-- The velocities of the two touching circles at the point of contact are opposite. -/
theorem deriv_kissingCurve_add {s t : ℝ} (hs : ∃ k : ℤ, s - 0 = k * (2 * Real.pi))
    (ht : ∃ k : ℤ, t - Real.pi = k * (2 * Real.pi)) :
    deriv (kissingCurve 0) s + deriv (kissingCurve 1) t = 0 := by
  have h0 : deriv (kissingCurve 0) s = _ := (hasDerivAt_xyCircle 0 s).deriv
  have h1 : deriv (kissingCurve 1) t = _ := (hasDerivAt_xyCircle 2 t).deriv
  rw [h0, h1, cos_eq_of_sub_eq_int_mul hs, sin_eq_of_sub_eq_int_mul hs,
    cos_eq_of_sub_eq_int_mul ht, sin_eq_of_sub_eq_int_mul ht]
  ext i
  fin_cases i <;> simp

/-- The coincidences of the two touching circles: two parameter points have the same image
exactly when they are the same point of the same circle, or they are the point `0` of the first
circle and the point `π` of the second one, in either order. -/
theorem kissingCurve_eq_iff {i j : Fin 2} {s t : ℝ} :
    kissingCurve i s = kissingCurve j t ↔
      (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨
        (i = 0 ∧ j = 1 ∧ (∃ k : ℤ, s - 0 = k * (2 * Real.pi)) ∧
            ∃ k : ℤ, t - Real.pi = k * (2 * Real.pi)) ∨
          (i = 1 ∧ j = 0 ∧ (∃ k : ℤ, s - Real.pi = k * (2 * Real.pi)) ∧
            ∃ k : ℤ, t - 0 = k * (2 * Real.pi)) := by
  have key : ∀ a b : ℝ, xyCircle 0 a = xyCircle 2 b ↔
      (∃ k : ℤ, a - 0 = k * (2 * Real.pi)) ∧ ∃ k : ℤ, b - Real.pi = k * (2 * Real.pi) := by
    intro a b
    constructor
    · intro h
      have h0 : 0 + Real.cos a = 2 + Real.cos b := congrFun (congrArg WithLp.ofLp h) 0
      have h1 : Real.sin a = Real.sin b := congrFun (congrArg WithLp.ofLp h) 1
      have ha := Real.cos_le_one a
      have hb := Real.neg_one_le_cos b
      have hca : Real.cos a = 1 := by linarith
      have hcb : Real.cos b = -1 := by linarith
      have hsa : Real.sin a = 0 := by
        have := Real.sin_sq_add_cos_sq a
        rw [hca] at this
        nlinarith
      exact ⟨exists_int_eq_of_sin_eq_zero_of_cos_eq_one hsa hca,
        exists_int_sub_pi_eq_of_sin_eq_zero_of_cos_eq_neg_one (h1 ▸ hsa) hcb⟩
    · rintro ⟨ha, hb⟩
      have e1 := cos_eq_of_sub_eq_int_mul ha
      have e2 := sin_eq_of_sub_eq_int_mul ha
      have e3 := cos_eq_of_sub_eq_int_mul hb
      have e4 := sin_eq_of_sub_eq_int_mul hb
      simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi] at e1 e2 e3 e4
      simp only [xyCircle, e1, e2, e3, e4]
      norm_num
  fin_cases i <;> fin_cases j
  · show xyCircle 0 s = xyCircle 0 t ↔ _
    constructor
    · intro h
      exact Or.inl ⟨rfl, xyCircle_injective h⟩
    · rintro (⟨-, h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩)
      · simp only [xyCircle, cos_eq_of_sub_eq_int_mul h, sin_eq_of_sub_eq_int_mul h]
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · show xyCircle 0 s = xyCircle 2 t ↔ _
    rw [key]
    constructor
    · rintro ⟨hs, ht⟩
      exact Or.inr (Or.inl ⟨rfl, rfl, hs, ht⟩)
    · rintro (⟨h, -⟩ | ⟨-, -, hs, ht⟩ | ⟨h, -⟩)
      · exact absurd h (by decide)
      · exact ⟨hs, ht⟩
      · exact absurd h (by decide)
  · show xyCircle 2 s = xyCircle 0 t ↔ _
    rw [eq_comm, key]
    constructor
    · rintro ⟨ht, hs⟩
      exact Or.inr (Or.inr ⟨rfl, rfl, hs, ht⟩)
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, hs, ht⟩)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨ht, hs⟩
  · show xyCircle 2 s = xyCircle 2 t ↔ _
    constructor
    · intro h
      exact Or.inl ⟨rfl, xyCircle_injective h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩)
      · simp only [xyCircle, cos_eq_of_sub_eq_int_mul h, sin_eq_of_sub_eq_int_mul h]
      · exact absurd h (by decide)
      · exact absurd h (by decide)

/-! ### The double point of the plane figure-eight curve -/

/-- The two parameter points of the double point of the plane figure-eight curve: the parameters
`0` and `π`. -/
def lemniscateBranch (_ : Fin 1) (b : Bool) : Fin 1 × ℝ := (0, bif b then 0 else Real.pi)

/-- The coincidences of the lifted figure-eight curves, in terms of the two parameter points of
the double point. -/
theorem lemniscateFamily_eq_iff_branch (u : Fin 1 → ℝ) (p q : Fin 1 × ℝ) :
    lemniscateFamily (u 0) p.2 = lemniscateFamily (u 0) q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨
        ∃ (j : Fin 1) (b : Bool), u j = 0 ∧
          (p.1 = (lemniscateBranch j b).1 ∧
            ∃ m : ℤ, p.2 - (lemniscateBranch j b).2 = m * (2 * Real.pi)) ∧
          (q.1 = (lemniscateBranch j !b).1 ∧
            ∃ m : ℤ, q.2 - (lemniscateBranch j !b).2 = m * (2 * Real.pi)) := by
  rw [lemniscateFamily_eq_iff]
  constructor
  · rintro (h | ⟨hu, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩)
    · exact Or.inl ⟨Subsingleton.elim _ _, h⟩
    · exact Or.inr ⟨0, true, hu, ⟨Subsingleton.elim _ _, hs⟩, ⟨Subsingleton.elim _ _, ht⟩⟩
    · exact Or.inr ⟨0, false, hu, ⟨Subsingleton.elim _ _, hs⟩, ⟨Subsingleton.elim _ _, ht⟩⟩
  · rintro (⟨-, h⟩ | ⟨j, b, hu, ⟨-, hp⟩, ⟨-, hq⟩⟩)
    · exact Or.inl h
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      cases b
      · exact Or.inr ⟨hu, Or.inr ⟨hp, hq⟩⟩
      · exact Or.inr ⟨hu, Or.inl ⟨hp, hq⟩⟩

/-- The coincidences of the plane figure-eight curve, in terms of the two parameter points of its
double point. -/
theorem lemniscateCurve_eq_iff_branch (p q : Fin 1 × ℝ) :
    lemniscateCurve p.2 = lemniscateCurve q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨
        ∃ (j : Fin 1) (b : Bool),
          (p.1 = (lemniscateBranch j b).1 ∧
            ∃ m : ℤ, p.2 - (lemniscateBranch j b).2 = m * (2 * Real.pi)) ∧
          (q.1 = (lemniscateBranch j !b).1 ∧
            ∃ m : ℤ, q.2 - (lemniscateBranch j !b).2 = m * (2 * Real.pi)) := by
  have h := lemniscateFamily_eq_iff_branch 0 p q
  simp only [Pi.zero_apply, lemniscateFamily_zero, true_and] at h
  exact h

/-- The two parameter points of the double point of the figure-eight curve are distinct points of
the circle. -/
theorem lemniscateBranch_injective (j : Fin 1) (b : Bool) (j' : Fin 1) (b' : Bool)
    (h : (lemniscateBranch j b).1 = (lemniscateBranch j' b').1 ∧
      ∃ m : ℤ, (lemniscateBranch j b).2 - (lemniscateBranch j' b').2 = m * (2 * Real.pi)) :
    j = j' ∧ b = b' := by
  refine ⟨Subsingleton.elim _ _, ?_⟩
  obtain ⟨-, m, hm⟩ := h
  cases b <;> cases b'
  · rfl
  · exact absurd (show Real.pi = m * (2 * Real.pi) by
      simp only [lemniscateBranch, cond_false, cond_true] at hm; linarith) (pi_ne_int_mul_two_pi m)
  · exact absurd (show Real.pi = (-m : ℤ) * (2 * Real.pi) by
      simp only [lemniscateBranch, cond_false, cond_true] at hm; push_cast; linarith)
      (pi_ne_int_mul_two_pi (-m))
  · rfl

/-- At the double point of the plane figure-eight curve the two branches of every lifted curve
have linearly independent velocities, and these are independent of the velocity at which the
two branches separate as the height parameter varies. -/
theorem lemniscateFamily_transversal (u : ℝ) (j : Fin 1) :
    LinearIndependent ℝ
      ![deriv (lemniscateFamily u) (lemniscateBranch j true).2,
        deriv (lemniscateFamily u) (lemniscateBranch j false).2,
        deriv (fun s : ℝ => lemniscateFamily s (lemniscateBranch j true).2) 0 -
          deriv (fun s : ℝ => lemniscateFamily s (lemniscateBranch j false).2) 0] := by
  rw [(hasDerivAt_lemniscateFamily u _).deriv, (hasDerivAt_lemniscateFamily u _).deriv,
    (hasDerivAt_lemniscateFamily_param 0 _).deriv, (hasDerivAt_lemniscateFamily_param 0 _).deriv]
  apply linearIndependent_three
  intro x y z h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [lemniscateBranch] at h0 h1 h2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- At its double point the two branches of the plane figure-eight curve have linearly independent
velocities. -/
theorem lemniscateCurve_transversal (j : Fin 1) :
    LinearIndependent ℝ
      ![deriv lemniscateCurve (lemniscateBranch j true).2,
        deriv lemniscateCurve (lemniscateBranch j false).2] := by
  rw [← lemniscateFamily_zero, (hasDerivAt_lemniscateFamily 0 _).deriv,
    (hasDerivAt_lemniscateFamily 0 _).deriv]
  apply linearIndependent_two
  intro x y h
  have h0 := h 0
  have h1 := h 1
  simp [lemniscateBranch] at h0 h1
  refine ⟨by linarith, by linarith⟩

/-! ### The common point of the two circles -/

/-- The two parameter points of the common point of the plane unit circle and the unit circle of
the plane `y = 0` centred at `(2, 0, 0)`: the parameter `0` of the first circle and the parameter
`π` of the second one. -/
def crossingBranch (_ : Fin 1) (b : Bool) : Fin 2 × ℝ := bif b then (0, 0) else (1, Real.pi)

/-- The coincidences of the pairs of circles, in terms of the two parameter points of the common
point. -/
theorem crossingFamily_eq_iff_branch (u : Fin 1 → ℝ) (p q : Fin 2 × ℝ) :
    crossingFamily (u 0) p.1 p.2 = crossingFamily (u 0) q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨
        ∃ (j : Fin 1) (b : Bool), u j = 0 ∧
          (p.1 = (crossingBranch j b).1 ∧
            ∃ m : ℤ, p.2 - (crossingBranch j b).2 = m * (2 * Real.pi)) ∧
          (q.1 = (crossingBranch j !b).1 ∧
            ∃ m : ℤ, q.2 - (crossingBranch j !b).2 = m * (2 * Real.pi)) := by
  rw [crossingFamily_eq_iff]
  constructor
  · rintro (h | ⟨hu, ⟨hi, hj, hs, ht⟩ | ⟨hi, hj, hs, ht⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨0, true, hu, ⟨hi, hs⟩, ⟨hj, ht⟩⟩
    · exact Or.inr ⟨0, false, hu, ⟨hi, hs⟩, ⟨hj, ht⟩⟩
  · rintro (h | ⟨j, b, hu, ⟨hi, hp⟩, ⟨hj, hq⟩⟩)
    · exact Or.inl h
    · have hj0 : j = 0 := Subsingleton.elim _ _
      subst hj0
      cases b
      · exact Or.inr ⟨hu, Or.inr ⟨hi, hj, hp, hq⟩⟩
      · exact Or.inr ⟨hu, Or.inl ⟨hi, hj, hp, hq⟩⟩

/-- The two parameter points of the common point of the two circles are distinct points of the
circles. -/
theorem crossingBranch_injective (j : Fin 1) (b : Bool) (j' : Fin 1) (b' : Bool)
    (h : (crossingBranch j b).1 = (crossingBranch j' b').1 ∧
      ∃ m : ℤ, (crossingBranch j b).2 - (crossingBranch j' b').2 = m * (2 * Real.pi)) :
    j = j' ∧ b = b' := by
  refine ⟨Subsingleton.elim _ _, ?_⟩
  obtain ⟨h1, -⟩ := h
  cases b <;> cases b'
  · rfl
  · exact absurd (show (1 : Fin 2) = 0 from h1) (by decide)
  · exact absurd (show (0 : Fin 2) = 1 from h1) (by decide)
  · rfl

/-- At the common point of the two circles their velocities are linearly independent, and
independent of the velocity at which the second circle is pushed through the first. -/
theorem crossingFamily_transversal (j : Fin 1) :
    LinearIndependent ℝ
      ![deriv (crossingFamily 0 (crossingBranch j true).1) (crossingBranch j true).2,
        deriv (crossingFamily 0 (crossingBranch j false).1) (crossingBranch j false).2,
        deriv (fun s : ℝ => crossingFamily s (crossingBranch j true).1 (crossingBranch j true).2)
            0 -
          deriv (fun s : ℝ => crossingFamily s (crossingBranch j false).1
            (crossingBranch j false).2) 0] := by
  have e1 : deriv (crossingFamily 0 (crossingBranch j true).1) (crossingBranch j true).2 = _ :=
    (hasDerivAt_xyCircle 0 0).deriv
  have e2 : deriv (crossingFamily 0 (crossingBranch j false).1) (crossingBranch j false).2 = _ :=
    (hasDerivAt_xzCircle (crossingCentre 0) Real.pi).deriv
  have e3 : deriv (fun s : ℝ => crossingFamily s (crossingBranch j true).1
      (crossingBranch j true).2) 0 = _ := (hasDerivAt_crossingFamily_param_zero 0 0).deriv
  have e4 : deriv (fun s : ℝ => crossingFamily s (crossingBranch j false).1
      (crossingBranch j false).2) 0 = _ := (hasDerivAt_crossingFamily_param_one Real.pi).deriv
  rw [e1, e2, e3, e4]
  apply linearIndependent_three
  intro x y z h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp at h0 h1 h2
  exact ⟨h1, h2, h0⟩

/-- The coincidences of the two touching circles, in terms of the two parameter points of the
point of contact. -/
theorem kissingCurve_eq_iff_branch (p q : Fin 2 × ℝ) :
    kissingCurve p.1 p.2 = kissingCurve q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨
        ∃ (j : Fin 1) (b : Bool),
          (p.1 = (crossingBranch j b).1 ∧
            ∃ m : ℤ, p.2 - (crossingBranch j b).2 = m * (2 * Real.pi)) ∧
          (q.1 = (crossingBranch j !b).1 ∧
            ∃ m : ℤ, q.2 - (crossingBranch j !b).2 = m * (2 * Real.pi)) := by
  rw [kissingCurve_eq_iff]
  constructor
  · rintro (h | ⟨hi, hj, hs, ht⟩ | ⟨hi, hj, hs, ht⟩)
    · exact Or.inl h
    · exact Or.inr ⟨0, true, ⟨hi, hs⟩, ⟨hj, ht⟩⟩
    · exact Or.inr ⟨0, false, ⟨hi, hs⟩, ⟨hj, ht⟩⟩
  · rintro (h | ⟨j, b, ⟨hi, hp⟩, ⟨hj, hq⟩⟩)
    · exact Or.inl h
    · cases b
      · exact Or.inr (Or.inr ⟨hi, hj, hp, hq⟩)
      · exact Or.inr (Or.inl ⟨hi, hj, hp, hq⟩)

/-! ### Further facts used to build links from these families -/

/-- The first two of three linearly independent vectors are linearly independent. -/
theorem linearIndependent_pair_of_three {F : Type*} [AddCommGroup F] [Module ℝ F] {a b c : F}
    (h : LinearIndependent ℝ ![a, b, c]) : LinearIndependent ℝ ![a, b] := by
  have h2 := h.comp (Fin.castSucc : Fin 2 → Fin 3) (Fin.castSucc_injective 2)
  have e : (![a, b, c] ∘ (Fin.castSucc : Fin 2 → Fin 3)) = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at h2
  exact h2

/-- A lifted figure-eight curve with `u ≠ 0` is injective modulo its period. -/
theorem lemniscateFamily_injective {u : ℝ} (hu : u ≠ 0) {s t : ℝ}
    (h : lemniscateFamily u s = lemniscateFamily u t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  rcases lemniscateFamily_eq_iff.1 h with h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd h1 hu

/-- For `u ≠ 0` the two circles of the pair are disjoint, and each is injective modulo its
period. -/
theorem crossingFamily_injective {u : ℝ} (hu : u ≠ 0) {i j : Fin 2} {s t : ℝ}
    (h : crossingFamily u i s = crossingFamily u j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  rcases crossingFamily_eq_iff.1 h with h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd h1 hu

/-- The coincidences of the pair of circles at `u = 0`, in terms of the two parameter points of
the common point. -/
theorem crossingFamily_zero_eq_iff_branch (p q : Fin 2 × ℝ) :
    crossingFamily 0 p.1 p.2 = crossingFamily 0 q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨
        ∃ (j : Fin 1) (b : Bool),
          (p.1 = (crossingBranch j b).1 ∧
            ∃ m : ℤ, p.2 - (crossingBranch j b).2 = m * (2 * Real.pi)) ∧
          (q.1 = (crossingBranch j !b).1 ∧
            ∃ m : ℤ, q.2 - (crossingBranch j !b).2 = m * (2 * Real.pi)) := by
  have h := crossingFamily_eq_iff_branch 0 p q
  simp only [Pi.zero_apply, true_and] at h
  exact h

/-- At their common point the two circles of the pair at `u = 0` have linearly independent
velocities. -/
theorem crossingFamily_zero_transversal (j : Fin 1) :
    LinearIndependent ℝ
      ![deriv (crossingFamily 0 (crossingBranch j true).1) (crossingBranch j true).2,
        deriv (crossingFamily 0 (crossingBranch j false).1) (crossingBranch j false).2] :=
  linearIndependent_pair_of_three (crossingFamily_transversal j)

/-- At the angle `0` the rotated pair of circles is the pair of circles at `u = 1`. -/
theorem splitFamily_zero (i : Fin 2) (t : ℝ) : splitFamily 0 i t = crossingFamily 1 i t := by
  fin_cases i
  · rfl
  · show splitFamily 0 1 t = xzCircle (crossingCentre 1) t
    rw [splitFamily_zero_right, crossingCentre_one]

/-- In the family `t ↦ (sin t, sin t cos t, u² cos t)` no point moves to first order at `u = 0`. -/
theorem deriv_lemniscateFamily_sq (t : ℝ) :
    deriv (fun s : ℝ => lemniscateFamily (s ^ 2) t) 0 = 0 := by
  have h : HasDerivAt (fun s : ℝ => lemniscateFamily (s ^ 2) t)
      (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 := by
    rw [hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact hasDerivAt_const (0 : ℝ) (Real.sin t)
    · exact hasDerivAt_const (0 : ℝ) (Real.sin t * Real.cos t)
    · have h3 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (Real.cos t)
      have e : ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * Real.cos t = 0 := by norm_num
      rw [e] at h3
      exact h3
  rw [h.deriv]
  ext i
  fin_cases i <;> rfl

/-- The velocities of the two circles of the pair at the parameters `0` and `π` are linearly
independent, for every position `u` of the second circle. -/
theorem crossingFamily_pair_transversal (u : ℝ) (j : Fin 1) :
    LinearIndependent ℝ
      ![deriv (crossingFamily u (crossingBranch j true).1) (crossingBranch j true).2,
        deriv (crossingFamily u (crossingBranch j false).1) (crossingBranch j false).2] := by
  have e1 : deriv (crossingFamily u (crossingBranch j true).1) (crossingBranch j true).2 = _ :=
    (hasDerivAt_xyCircle 0 0).deriv
  have e2 : deriv (crossingFamily u (crossingBranch j false).1) (crossingBranch j false).2 = _ :=
    (hasDerivAt_xzCircle (crossingCentre u) Real.pi).deriv
  rw [e1, e2]
  apply linearIndependent_two
  intro x y h
  have h1 := h 1
  have h2 := h 2
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- For `u ≠ 0` the points of parameter `0` of the first circle and `π` of the second circle of
the pair are distinct. -/
theorem crossingFamily_branch_ne {u : ℝ} (hu : u ≠ 0) (j : Fin 1) :
    crossingFamily u (crossingBranch j true).1 (crossingBranch j true).2 ≠
      crossingFamily u (crossingBranch j false).1 (crossingBranch j false).2 := by
  intro h
  exact absurd (show (0 : Fin 2) = 1 from (crossingFamily_injective hu h).1) (by decide)

/-- Translating a curve by a constant vector does not change its derivative. -/
theorem deriv_add_const' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (γ : ℝ → F) (c : F)
    (t : ℝ) : deriv (fun s => γ s + c) t = deriv γ t :=
  deriv_add_const c

/-! ### The unit circle of the plane -/

/-- The unit circle of the plane `ℝ²`, run counterclockwise. -/
def planeCircleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos t, Real.sin t]

/-- The plane unit circle is a smooth curve. -/
theorem contDiff_planeCircleCurve : ContDiff ℝ ∞ planeCircleCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

/-- The plane unit circle has period `2π`. -/
theorem periodic_planeCircleCurve : Function.Periodic planeCircleCurve (2 * Real.pi) := by
  intro t
  simp only [planeCircleCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the plane unit circle vanishes nowhere. -/
theorem deriv_planeCircleCurve_ne_zero (t : ℝ) : deriv planeCircleCurve t ≠ 0 := by
  have h : HasDerivAt planeCircleCurve (!₂[-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2)) t := by
    rw [hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
  rw [h.deriv]
  intro h0
  have h1 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h0) 0
  have h2 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 1
  have := Real.sin_sq_add_cos_sq t
  nlinarith

/-- The plane unit circle is injective modulo its period. -/
theorem planeCircleCurve_injective {s t : ℝ} (h : planeCircleCurve s = planeCircleCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  exists_int_sub_eq_of_cos_eq_of_sin_eq (congrFun (congrArg WithLp.ofLp h) 0)
    (congrFun (congrArg WithLp.ofLp h) 1)

/-- The points of parameters `0` and `π` of the plane unit circle are distinct. -/
theorem planeCircleCurve_zero_ne_pi : planeCircleCurve 0 ≠ planeCircleCurve (0 + Real.pi) := by
  intro h
  have h0 : Real.cos 0 = Real.cos (0 + Real.pi) := congrFun (congrArg WithLp.ofLp h) 0
  rw [zero_add, Real.cos_zero, Real.cos_pi] at h0
  norm_num at h0

/-- Three vectors of the plane are never linearly independent. -/
theorem not_linearIndependent_three_plane (a b c : EuclideanSpace ℝ (Fin 2)) :
    ¬ LinearIndependent ℝ ![a, b, c] := by
  intro h
  have h1 := h.fintype_card_le_finrank
  simp at h1

end Knot
