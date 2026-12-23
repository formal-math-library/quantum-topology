/-
The height of a family of knots perturbed by a polynomial field, damped in the time.
-/
import Canon.Knot.Morse
import Canon.Lemmas.Tangle.HeightJets
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The perturbed height of a family of knots

For a smooth family `F` of knots in `ℝ³` the third coordinate of the knot `F u` is moved by the
second coordinate of the polynomial field `Reidemeister.Smooth.pertField S D p`, evaluated along
the knot and multiplied by the damping function `Kontsevich.Invariance.timeCut u` of the time,
which vanishes at the times `0` and `1` with nonzero derivative and nowhere between them.

## Main definitions

* `Kontsevich.Invariance.timeCut`: the damping function of the time.
* `Kontsevich.Invariance.pertHeight`: the perturbed height of the family.

## Main results

* `Kontsevich.Invariance.contDiff_timeCut`, `Kontsevich.Invariance.timeCut_ne_zero`,
  `Kontsevich.Invariance.abs_timeCut_le_one`, `Kontsevich.Invariance.deriv_timeCut_zero`,
  `Kontsevich.Invariance.deriv_timeCut_one`: the properties of the damping function.
* `Kontsevich.Invariance.contDiff_pertHeight`, `Kontsevich.Invariance.periodic_pertHeight`: the
  perturbed height is jointly smooth and periodic in the parameter.
* `Kontsevich.Invariance.hgtL_jets_pertCurve`: the heights of the jets of the perturbed vertical
  plane curves are the derivatives of the perturbed height.
* `Kontsevich.Invariance.goodPts_of_mem_Ioo`: pairwise different points of the circle are good
  for the perturbation at the times strictly between `0` and `1`.
-/

open scoped Manifold ContDiff Topology
open Set Reidemeister.Smooth

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The damping function of the time: `u (1 - u) / 2` between `0` and `1`, smooth, with compact
support and absolute value at most one. -/
def timeCut (u : ℝ) : ℝ :=
  u * (1 - u) * Real.smoothTransition (u + 1) * Real.smoothTransition (2 - u) / 2

/-- The height of the family of knots `F` perturbed by the polynomial field with coefficients
`p`, damped in the time. -/
def pertHeight (S D : ℕ) (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (u s : ℝ) : ℝ :=
  F u 0 s 2 + timeCut u * (pertField S D p (F u 0 s)) 1

/-- The product of the two cut-off factors of the damping function is smooth. -/
theorem contDiff_timeCut_aux :
    ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (u + 1) * Real.smoothTransition (2 - u) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The damping function is the product of the polynomial `u (1 - u) / 2` and the two cut-off
factors. -/
theorem timeCut_eq_mul : timeCut = fun u : ℝ =>
    u * (1 - u) / 2 * (Real.smoothTransition (u + 1) * Real.smoothTransition (2 - u)) := by
  funext u
  unfold timeCut
  ring

/-- The damping function is smooth. -/
theorem contDiff_timeCut : ContDiff ℝ ∞ timeCut := by
  rw [timeCut_eq_mul]
  exact ((contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const 2).mul contDiff_timeCut_aux

/-- The damping function vanishes at the time `0`. -/
theorem timeCut_zero : timeCut 0 = 0 := by simp [timeCut]

/-- The damping function vanishes at the time `1`. -/
theorem timeCut_one : timeCut 1 = 0 := by simp [timeCut]

/-- The cut-off factors of the damping function are equal to one from the time `0` to the
time `1`. -/
theorem timeCut_aux_eq_one {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Real.smoothTransition (u + 1) * Real.smoothTransition (2 - u) = 1 := by
  rw [Real.smoothTransition.one_of_one_le (by linarith [hu.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hu.2]), mul_one]

/-- From the time `0` to the time `1` the damping function is `u (1 - u) / 2`. -/
theorem timeCut_eq_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    timeCut u = u * (1 - u) / 2 := by
  rw [timeCut_eq_mul]
  simp only [timeCut_aux_eq_one hu, mul_one]

/-- The damping function does not vanish strictly between `0` and `1`. -/
theorem timeCut_ne_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : timeCut u ≠ 0 := by
  rw [timeCut_eq_of_mem_Icc ⟨hu.1.le, hu.2.le⟩]
  have h : 0 < u * (1 - u) := mul_pos hu.1 (by linarith [hu.2])
  exact (div_pos h two_pos).ne'

/-- The damping function vanishes at the times at most `-1`. -/
theorem timeCut_of_le_neg_one {u : ℝ} (hu : u ≤ -1) : timeCut u = 0 := by
  unfold timeCut
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The damping function vanishes at the times at least `2`. -/
theorem timeCut_of_two_le {u : ℝ} (hu : 2 ≤ u) : timeCut u = 0 := by
  unfold timeCut
  rw [Real.smoothTransition.zero_of_nonpos (x := 2 - u) (by linarith)]
  ring

/-- The damping function has absolute value at most one. -/
theorem abs_timeCut_le_one (u : ℝ) : |timeCut u| ≤ 1 := by
  rcases le_or_gt u (-1) with h1 | h1
  · simp [timeCut_of_le_neg_one h1]
  rcases le_or_gt 2 u with h2 | h2
  · simp [timeCut_of_two_le h2]
  have ha : |u * (1 - u)| ≤ 2 :=
    abs_le.2 ⟨by nlinarith [mul_pos (sub_pos.2 h2) (neg_lt_iff_pos_add.1 h1)],
      by nlinarith [sq_nonneg (u - 1 / 2)]⟩
  have hb := Real.smoothTransition.nonneg (u + 1)
  have hb' := Real.smoothTransition.le_one (u + 1)
  have hc := Real.smoothTransition.nonneg (2 - u)
  have hc' := Real.smoothTransition.le_one (2 - u)
  have hbc : Real.smoothTransition (u + 1) * Real.smoothTransition (2 - u) ≤ 1 :=
    mul_le_one₀ hb' hc hc'
  rw [timeCut_eq_mul]
  simp only
  rw [abs_mul, abs_div, abs_two, abs_of_nonneg (mul_nonneg hb hc)]
  calc |u * (1 - u)| / 2 * (Real.smoothTransition (u + 1) * Real.smoothTransition (2 - u))
      ≤ 2 / 2 * 1 := by gcongr
    _ = 1 := by norm_num

/-- The damping function vanishes outside the interval from `-1` to `2`. -/
theorem timeCut_eq_zero_of_notMem {u : ℝ} (hu : u ∉ Icc (-1 : ℝ) 2) : timeCut u = 0 := by
  rcases le_or_gt u (-1) with h1 | h1
  · exact timeCut_of_le_neg_one h1
  rcases le_or_gt 2 u with h2 | h2
  · exact timeCut_of_two_le h2
  exact absurd ⟨h1.le, h2.le⟩ hu

/-- The derivative of the damping function at a zero `u` of the polynomial `u (1 - u)`, which
is the time `0` or the time `1`: the cut-off factors are equal to one there and the term with
their derivative is multiplied by zero. -/
theorem hasDerivAt_timeCut_of_mul_eq_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h0 : u * (1 - u) = 0) : HasDerivAt timeCut ((1 - 2 * u) / 2) u := by
  have hq : DifferentiableAt ℝ
      (fun v : ℝ => Real.smoothTransition (v + 1) * Real.smoothTransition (2 - v)) u :=
    (contDiff_timeCut_aux.differentiable (by simp)) u
  have hp : HasDerivAt (fun v : ℝ => v * (1 - v) / 2) ((1 - 2 * u) / 2) u := by
    have h1 : HasDerivAt (fun v : ℝ => v * (1 - v)) (1 * (1 - u) + u * (0 - 1)) u :=
      (hasDerivAt_id u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
    exact (h1.div_const 2).congr_deriv (by ring)
  have h := hp.mul hq.hasDerivAt
  rw [timeCut_aux_eq_one hu, h0] at h
  rw [timeCut_eq_mul]
  exact h.congr_deriv (by ring)

/-- The derivative of the damping function at the time `0`. -/
theorem deriv_timeCut_zero : deriv timeCut 0 = 1 / 2 := by
  have h := (hasDerivAt_timeCut_of_mul_eq_zero (u := 0) ⟨le_rfl, zero_le_one⟩ (by ring)).deriv
  rw [h]
  norm_num

/-- The derivative of the damping function at the time `1`. -/
theorem deriv_timeCut_one : deriv timeCut 1 = -(1 / 2) := by
  have h := (hasDerivAt_timeCut_of_mul_eq_zero (u := 1) ⟨zero_le_one, le_rfl⟩ (by ring)).deriv
  rw [h]
  norm_num

/-- The height functional of the plane commutes with the iterated derivatives of a smooth plane
curve. -/
theorem iteratedDeriv_hgtL_comp (n : ℕ) {c : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ContDiff ℝ ∞ c) (t : ℝ) :
    iteratedDeriv n (fun τ => hgtL (c τ)) t = hgtL (iteratedDeriv n c t) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have hdiff : Differentiable ℝ c := hc.differentiable (by simp)
    have h1 : deriv (fun τ => hgtL (c τ)) = fun τ => hgtL (deriv c τ) :=
      funext fun τ => (hgtL.hasFDerivAt.comp_hasDerivAt τ (hdiff τ).hasDerivAt).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', h1]
    exact ih ((contDiff_infty_iff_deriv.1 hc).2)

variable {F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The components of a jointly smooth family of knots are jointly smooth. -/
theorem contDiff_knotFamily (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2) (i : Fin 1) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2 := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact hF

/-- The vertical plane curves that carry the heights of a jointly smooth family of knots are
jointly smooth. -/
theorem contDiff_vert_knotFamily (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2) (i : Fin 1) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => vert (F q.1 i q.2 2) := by
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (contDiff_knotFamily hF i)
  have hv : (fun q : ℝ × ℝ => vert (F q.1 i q.2 2)) = fun q => F q.1 i q.2 2 • vert 1 := by
    funext q
    ext j
    fin_cases j <;> simp [vert]
  rw [hv]
  exact h2.smul contDiff_const

/-- The perturbed height is jointly smooth in the time and the parameter. -/
theorem contDiff_pertHeight (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2) (S D : ℕ)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => pertHeight S D p F q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hF
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => timeCut q.1 := contDiff_timeCut.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => pertField S D p (F q.1 0 q.2) 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      ((contDiff_pertField_right S D p).comp hF)
  exact h1.add (h2.mul h3)

/-- The perturbed height is periodic in the parameter. -/
theorem periodic_pertHeight (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1) (S D : ℕ)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    Function.Periodic (pertHeight S D p F u) (2 * Real.pi) := by
  intro s
  unfold pertHeight
  rw [(F u).periodic 0 s]

/-- **The bridge to the jets of perturbed plane curves.**  The heights of the jets of the
vertical plane curves of the family, perturbed by the field damped in the time, are the
derivatives of the perturbed height. -/
theorem hgtL_jets_pertCurve (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2) (S D : ℕ)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) {k : ℕ} (κ : Fin k → Fin 1)
    (x : ℝ × (Fin k → ℝ)) (l : Fin k) (m : Fin 4) :
    hgtL (jets (pertCurve S D (fun u _ _ => timeCut u) (fun u i t => F u i t)
      (fun u i t => vert (F u i t 2)) p) κ x l m) =
      iteratedDeriv m (pertHeight S D p F x.1) (x.2 l) := by
  have hκ : κ l = 0 := Subsingleton.elim _ _
  have hc : ContDiff ℝ ∞ (pertCurve S D (fun u _ _ => timeCut u) (fun u i t => F u i t)
      (fun u i t => vert (F u i t 2)) p x.1 (κ l)) := by
    unfold pertCurve
    exact (contDiff_of_contDiff_uncurry (f := fun u t => vert (F u (κ l) t 2))
      (contDiff_vert_knotFamily hF (κ l)) x.1).add (contDiff_const.fun_smul
        (contDiff_pertField_comp S D (F := fun u i t => F u i t) (contDiff_knotFamily hF)
          p x.1 (κ l)))
  unfold jets
  rw [← iteratedDeriv_hgtL_comp m hc (x.2 l)]
  congr 1
  funext t
  simp [pertHeight, pertCurve, vert, hgtL_apply, hκ]

/-- Pairwise different points of the circle at a time strictly between `0` and `1` are good for
the perturbation. -/
theorem goodPts_of_mem_Ioo (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {k : ℕ}
    (κ : Fin k → Fin 1) (τ : Fin k → ℝ)
    (hne : ∀ l l', l ≠ l' → ¬ ∃ n : ℤ, τ l - τ l' = n * (2 * Real.pi)) :
    GoodPts (fun u (_ : Fin 1) (_ : ℝ) => timeCut u) (fun u i t => F u i t) κ (u, τ) := by
  refine ⟨fun _ => timeCut_ne_zero hu, fun l => (F u).deriv_ne_zero (κ l) (τ l), ?_⟩
  intro l l' hll h
  exact hne l l' hll ((F u).injective h).2

end Invariance

end Kontsevich

end
