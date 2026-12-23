/-
A smooth family of links in which a strand is moved across a crossing.
-/
import Canon.Lemmas.Knot.Cobordism.Trace
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Diagram.WitnessTriangle
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Diagram.Projection

/-!
# A strand moved across a crossing

The links `Knot.triLink κ` of `ℝ³` have three components, at three different levels: the first
lies over the unit circle with centre the origin, the second over the unit circle with centre
`(6/5, 0)`, and the third over a closed curve whose flat lower part, on the line of height `3/5`,
crosses both circles; the middle of this flat part is raised by `κ` times a bump.  Seen from
above, the link of `κ = 0` is the plane diagram `Diagram.Witness.triDiagram false (Equiv.refl _)`,
in which the third curve passes below the common point `(3/5, 4/5)` of the two circles, and the
link of `κ = 1` is `Diagram.Witness.triDiagram true (Equiv.refl _)`, in which it passes above that
point.  For `0 ≤ κ ≤ 1` the links differ from the first one only over the closed disc of the plane
in which the strand is moved.

Letting `κ` go from `0` to `1` along a smooth step gives the family of links `Knot.triFamily`,
whose trace `Knot.triTrace` is a link cobordism: the third Reidemeister move as a cobordism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

open Diagram Diagram.Witness

/-! ### The height of the moving strand -/

/-- The height of the third plane curve, with its bump scaled by `κ`, as a function of the cosine
`c` of the parameter. -/
def triMixY (κ c : ℝ) : ℝ :=
  3 / 5 + κ * (9 / 25 * Real.smoothTransition (200 * c - 195)) +
    (3 / 5 - c) * Real.smoothTransition (3 - 5 * c)

/-- For `κ = 0` there is no bump. -/
theorem triMixY_zero (c : ℝ) : triMixY 0 c = triY false c := by
  simp [triMixY, triY]

/-- For `κ = 1` the bump is the whole bump. -/
theorem triMixY_one (c : ℝ) : triMixY 1 c = triY true c := by
  simp [triMixY, triY]

/-- Where `c ≤ 39/40` the height does not depend on `κ`. -/
theorem triMixY_of_le (κ : ℝ) {c : ℝ} (h : c ≤ 39 / 40) : triMixY κ c = triMixY 0 c := by
  have h1 : Real.smoothTransition (200 * c - 195) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [triMixY, h1]

/-- For `0 ≤ κ ≤ 1` and `3/5 ≤ c` the height lies between `3/5` and `24/25`. -/
theorem triMixY_mem {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {c : ℝ} (h : 3 / 5 ≤ c) :
    3 / 5 ≤ triMixY κ c ∧ triMixY κ c ≤ 24 / 25 := by
  have hs0 := Real.smoothTransition.nonneg (200 * c - 195)
  have hs1 := Real.smoothTransition.le_one (200 * c - 195)
  have h2 : Real.smoothTransition (3 - 5 * c) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h3 : 0 ≤ κ * Real.smoothTransition (200 * c - 195) := mul_nonneg h0 hs0
  have h4 : κ * Real.smoothTransition (200 * c - 195) ≤ 1 := mul_le_one₀ h1 hs0 hs1
  have e : triMixY κ c = 3 / 5 + 9 / 25 * (κ * Real.smoothTransition (200 * c - 195)) := by
    rw [triMixY, h2]
    ring
  rw [e]
  constructor <;> linarith

/-- The height is smooth in whatever `κ` and `c` are smooth functions of. -/
theorem contDiff_triMixY_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => triMixY (f x) (g x) := by
  have h1 : ContDiff ℝ ∞ fun x => Real.smoothTransition (200 * g x - 195) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hg).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun x => Real.smoothTransition (3 - 5 * g x) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hg))
  exact (contDiff_const.add (hf.mul (contDiff_const.mul h1))).add
    ((contDiff_const.sub hg).mul h2)

/-! ### Curves at a level -/

/-- The point `(a + b cos s + c sin s, y, h + cos s)` of `ℝ³`. -/
def triLevelPoint (a b c h y s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a + b * Real.cos s + c * Real.sin s, y, h + Real.cos s]

/-- The first coordinate of the point. -/
theorem triLevelPoint_apply_zero (a b c h y s : ℝ) :
    triLevelPoint a b c h y s 0 = a + b * Real.cos s + c * Real.sin s := by
  simp [triLevelPoint]

/-- The third coordinate of the point. -/
theorem triLevelPoint_apply_two (a b c h y s : ℝ) :
    triLevelPoint a b c h y s 2 = h + Real.cos s := by
  simp [triLevelPoint]

/-- Seen from above, the point is `(a + b cos s + c sin s, y)`. -/
theorem vertProj_triLevelPoint (a b c h y s : ℝ) :
    vertProj (triLevelPoint a b c h y s) = !₂[a + b * Real.cos s + c * Real.sin s, y] := by
  ext k
  fin_cases k <;> simp [vertProj, triLevelPoint]

/-- The point is smooth in whatever `y` and `s` are smooth functions of. -/
theorem contDiff_triLevelPoint_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c h : ℝ) {y g : E → ℝ} (hy : ContDiff ℝ ∞ y) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => triLevelPoint a b c h (y x) (g x) := by
  have hc : ContDiff ℝ ∞ fun x => Real.cos (g x) := Real.contDiff_cos.comp hg
  have hs : ContDiff ℝ ∞ fun x => Real.sin (g x) := Real.contDiff_sin.comp hg
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [triLevelPoint] using
      (contDiff_const.add (contDiff_const.mul hc)).add (contDiff_const.mul hs)
  · simpa [triLevelPoint] using hy
  · simpa [triLevelPoint] using contDiff_const.add hc

/-- If `c ≠ 0`, the velocity of a curve `s ↦ (a + b cos s + c sin s, Y s, h + cos s)` vanishes
nowhere. -/
theorem deriv_triLevelPoint_ne_zero (a b : ℝ) {c : ℝ} (hc : c ≠ 0) (h : ℝ) {Y : ℝ → ℝ}
    (hY : ContDiff ℝ ∞ Y) (s : ℝ) :
    deriv (fun x => triLevelPoint a b c h (Y x) x) s ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ (fun x => triLevelPoint a b c h (Y x) x) s :=
    (contDiff_triLevelPoint_comp a b c h hY contDiff_id).differentiable (by simp) s
  have e0 := deriv_euclidean_apply hd 0
  have e2 := deriv_euclidean_apply hd 2
  have f0 : (fun x => triLevelPoint a b c h (Y x) x 0) =
      fun x => a + b * Real.cos x + c * Real.sin x :=
    funext fun x => triLevelPoint_apply_zero a b c h (Y x) x
  have f2 : (fun x => triLevelPoint a b c h (Y x) x 2) = fun x => h + Real.cos x :=
    funext fun x => triLevelPoint_apply_two a b c h (Y x) x
  have d0 : HasDerivAt (fun x => a + b * Real.cos x + c * Real.sin x)
      (b * (-Real.sin s) + c * Real.cos s) s :=
    (((Real.hasDerivAt_cos s).const_mul b).const_add a).add ((Real.hasDerivAt_sin s).const_mul c)
  have d2 : HasDerivAt (fun x => h + Real.cos x) (-Real.sin s) s :=
    (Real.hasDerivAt_cos s).const_add h
  rw [h0, f0, d0.deriv] at e0
  rw [h0, f2, d2.deriv] at e2
  have hsin : Real.sin s = 0 := by simpa using e2.symm
  have hcos : Real.cos s = 0 := by
    rw [hsin] at e0
    have h' : c * Real.cos s = 0 := by simpa using e0.symm
    exact (mul_eq_zero.1 h').resolve_left hc
  have hsq := Real.sin_sq_add_cos_sq s
  rw [hsin, hcos] at hsq
  norm_num at hsq

/-- If `c ≠ 0`, two equal points `(a + b cos s + c sin s, y, h + cos s)` have parameters with the
same sine and the same cosine. -/
theorem sin_cos_eq_of_triLevelPoint_eq {a b c h : ℝ} (hc : c ≠ 0) {y y' s t : ℝ}
    (e : triLevelPoint a b c h y s = triLevelPoint a b c h y' t) :
    Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := by
  have h2 : triLevelPoint a b c h y s 2 = triLevelPoint a b c h y' t 2 := by rw [e]
  have h0 : triLevelPoint a b c h y s 0 = triLevelPoint a b c h y' t 0 := by rw [e]
  rw [triLevelPoint_apply_two, triLevelPoint_apply_two] at h2
  rw [triLevelPoint_apply_zero, triLevelPoint_apply_zero] at h0
  have hcos : Real.cos s = Real.cos t := by linarith
  rw [hcos] at h0
  have h' : c * Real.sin s = c * Real.sin t := by linarith
  exact ⟨mul_left_cancel₀ hc h', hcos⟩

/-! ### The three curves -/

/-- The three closed curves of `ℝ³`: over the unit circle with centre the origin at the levels
`cos s`, over the unit circle with centre `(6/5, 0)` at the levels `3 + cos s`, and over the third
plane curve, with its bump scaled by `κ`, at the levels `6 + cos s`. -/
def triSpaceCurve (κ : ℝ) : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun s => triLevelPoint 0 (3 / 5) (-4 / 5) 0 (4 / 5 * Real.cos s + 3 / 5 * Real.sin s) s,
    fun s => triLevelPoint (6 / 5) (-3 / 5) (-4 / 5) 3
      (4 / 5 * Real.cos s - 3 / 5 * Real.sin s) s,
    fun s => triLevelPoint (3 / 5) 0 2 6 (triMixY κ (Real.cos s)) s]

/-- The level of a point of the `i`-th curve. -/
theorem triSpaceCurve_apply_two (κ : ℝ) (i : Fin 3) (s : ℝ) :
    triSpaceCurve κ i s 2 = 3 * ((i : ℕ) : ℝ) + Real.cos s := by
  fin_cases i <;> simp [triSpaceCurve, triLevelPoint]
  norm_num

/-- The curves are smooth in whatever `κ` and `s` are smooth functions of. -/
theorem contDiff_triSpaceCurve_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    ContDiff ℝ ∞ fun x => triSpaceCurve (f x) i (g x) := by
  have hc : ContDiff ℝ ∞ fun x => Real.cos (g x) := Real.contDiff_cos.comp hg
  have hs : ContDiff ℝ ∞ fun x => Real.sin (g x) := Real.contDiff_sin.comp hg
  fin_cases i
  · exact contDiff_triLevelPoint_comp _ _ _ _
      ((contDiff_const.mul hc).add (contDiff_const.mul hs)) hg
  · exact contDiff_triLevelPoint_comp _ _ _ _
      ((contDiff_const.mul hc).sub (contDiff_const.mul hs)) hg
  · exact contDiff_triLevelPoint_comp _ _ _ _ (contDiff_triMixY_comp hf hc) hg

/-- Each curve is smooth. -/
theorem contDiff_triSpaceCurve_right (κ : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (triSpaceCurve κ i) :=
  contDiff_triSpaceCurve_comp contDiff_const contDiff_id i

/-- Each curve has period `2π`. -/
theorem periodic_triSpaceCurve (κ : ℝ) (i : Fin 3) :
    Function.Periodic (triSpaceCurve κ i) (2 * Real.pi) := by
  intro s
  fin_cases i <;> simp [triSpaceCurve, triLevelPoint]

/-- The velocity of each curve vanishes nowhere. -/
theorem deriv_triSpaceCurve_ne_zero (κ : ℝ) (i : Fin 3) (s : ℝ) :
    deriv (triSpaceCurve κ i) s ≠ 0 := by
  have hc : ContDiff ℝ ∞ Real.cos := Real.contDiff_cos
  have hs : ContDiff ℝ ∞ Real.sin := Real.contDiff_sin
  fin_cases i
  · exact deriv_triLevelPoint_ne_zero _ _ (by norm_num) _
      ((contDiff_const.mul hc).add (contDiff_const.mul hs)) s
  · exact deriv_triLevelPoint_ne_zero _ _ (by norm_num) _
      ((contDiff_const.mul hc).sub (contDiff_const.mul hs)) s
  · exact deriv_triLevelPoint_ne_zero _ _ (by norm_num) _
      (contDiff_triMixY_comp contDiff_const hc) s

/-- Two equal points of the curves lie on the same curve, at parameters that differ by a multiple
of `2π`. -/
theorem triSpaceCurve_injective (κ : ℝ) {i j : Fin 3} {s t : ℝ}
    (h : triSpaceCurve κ i s = triSpaceCurve κ j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h3 : 3 * ((i : ℕ) : ℝ) + Real.cos s = 3 * ((j : ℕ) : ℝ) + Real.cos t := by
    rw [← triSpaceCurve_apply_two κ, ← triSpaceCurve_apply_two κ, h]
  have hs1 := Real.neg_one_le_cos s
  have hs2 := Real.cos_le_one s
  have ht1 := Real.neg_one_le_cos t
  have ht2 := Real.cos_le_one t
  have hij : i = j := by
    have h1 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) + 1 := by linarith
    have h2 : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) + 1 := by linarith
    have h1' : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h1
    have h2' : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h2
    exact Fin.ext (by omega)
  subst hij
  refine ⟨rfl, ?_⟩
  have hsc : Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := by
    fin_cases i
    · exact sin_cos_eq_of_triLevelPoint_eq (by norm_num) h
    · exact sin_cos_eq_of_triLevelPoint_eq (by norm_num) h
    · exact sin_cos_eq_of_triLevelPoint_eq (by norm_num) h
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hsc.2 hsc.1

/-! ### The links -/

/-- The link of `ℝ³` with the three components `triSpaceCurve κ`. -/
def triLink (κ : ℝ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Link.ofContDiff (triSpaceCurve κ) (contDiff_triSpaceCurve_right κ) (periodic_triSpaceCurve κ)
    (deriv_triSpaceCurve_ne_zero κ) (fun _ _ _ _ h => triSpaceCurve_injective κ h)

/-- Seen from above, the link is the plane diagram with or without the bump, if `triMixY κ` is
its height function. -/
theorem triDiagram_eq_vertProj_triLink (e : Bool) {κ : ℝ} (hκ : ∀ c, triMixY κ c = triY e c)
    (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (s : ℝ) :
    triDiagram e σ i s = vertProj (triLink κ i s) := by
  fin_cases i
  · show triA s = vertProj (triLevelPoint 0 (3 / 5) (-4 / 5) 0 _ s)
    rw [vertProj_triLevelPoint, triA_apply]
    congr 2
    ring
  · show triB s = vertProj (triLevelPoint (6 / 5) (-3 / 5) (-4 / 5) 3 _ s)
    rw [vertProj_triLevelPoint, triB_apply]
    congr 2
    ring
  · show triC e s = vertProj (triLevelPoint (3 / 5) 0 2 6 (triMixY κ (Real.cos s)) s)
    rw [vertProj_triLevelPoint, triC_apply, hκ]
    congr 2
    ring

/-- If `triMixY κ` is the height function of the plane diagram with or without the bump, that
diagram, with its curves stacked in the order of their indices, is the vertical projection of the
link `triLink κ`. -/
theorem isProjectionOf_triLink (e : Bool) {κ : ℝ} (hκ : ∀ c, triMixY κ c = triY e c) :
    (triDiagram e (Equiv.refl _)).IsProjectionOf (triLink κ) := by
  refine ⟨fun i s => triDiagram_eq_vertProj_triLink e hκ _ i s, fun i j s t h ne => ?_⟩
  have hij : i ≠ j := triCurve_ne_of_crossing h ne
  rw [triDiagram_isOver_iff_of_eq e _ h hij]
  show j < i ↔ triSpaceCurve κ j t 2 < triSpaceCurve κ i s 2
  rw [triSpaceCurve_apply_two, triSpaceCurve_apply_two]
  have hs1 := Real.neg_one_le_cos s
  have hs2 := Real.cos_le_one s
  have ht1 := Real.neg_one_le_cos t
  have ht2 := Real.cos_le_one t
  constructor
  · intro hlt
    have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.1 hlt)
    linarith
  · intro hlt
    by_contra hcon
    have hle : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.1 (not_lt.1 hcon)
    have hne' : (i : ℕ) ≠ (j : ℕ) := fun h' => hij (Fin.ext h')
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
      exact_mod_cast (show (i : ℕ) + 1 ≤ (j : ℕ) by omega)
    linarith

/-- For `0 ≤ κ ≤ 1` the link `triLink κ` is the link `triLink 0` outside the vertical cylinder
over the closed disc in which the strand is moved, and inside that cylinder where `triLink 0` is
inside it. -/
theorem triLink_disc {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (i : Fin 3) (s : ℝ) :
    (vertProj (triLink 0 i s) ∉ Metric.closedBall triCentre (Real.sqrt (2 / 5)) →
        triLink κ i s = triLink 0 i s) ∧
      (vertProj (triLink 0 i s) ∈ Metric.closedBall triCentre (Real.sqrt (2 / 5)) →
        vertProj (triLink κ i s) ∈ Metric.closedBall triCentre (Real.sqrt (2 / 5))) := by
  fin_cases i
  · exact ⟨fun _ => rfl, fun h => h⟩
  · exact ⟨fun _ => rfl, fun h => h⟩
  · show (vertProj (triLevelPoint (3 / 5) 0 2 6 (triMixY 0 (Real.cos s)) s) ∉ _ →
        triLevelPoint (3 / 5) 0 2 6 (triMixY κ (Real.cos s)) s =
          triLevelPoint (3 / 5) 0 2 6 (triMixY 0 (Real.cos s)) s) ∧
      (vertProj (triLevelPoint (3 / 5) 0 2 6 (triMixY 0 (Real.cos s)) s) ∈ _ →
        vertProj (triLevelPoint (3 / 5) 0 2 6 (triMixY κ (Real.cos s)) s) ∈ _)
    rw [vertProj_triLevelPoint, vertProj_triLevelPoint, triCentre,
      mk_mem_closedBall_iff (Real.sqrt_nonneg _), mk_mem_closedBall_iff (Real.sqrt_nonneg _),
      sq_sqrt_two_fifths]
    have hsc := Real.sin_sq_add_cos_sq s
    have key := (triC_disc_real false hsc).1
    have e1 : (3 / 5 + 0 * Real.cos s + 2 * Real.sin s - 3 / 5) =
        (3 / 5 + 2 * Real.sin s - 3 / 5) := by ring
    rw [triMixY_zero, e1, key]
    constructor
    · intro hnot
      have hc : Real.cos s ≤ 39 / 40 := by
        by_contra hlt
        rw [not_le] at hlt
        refine hnot ⟨by linarith, abs_le_of_sq_le_sq ?_ (by norm_num)⟩
        nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < Real.cos s + 39 / 40)]
      rw [triMixY_of_le κ hc, triMixY_zero]
    · rintro ⟨hc0, hS⟩
      obtain ⟨hS1, hS2⟩ := abs_le.1 hS
      have hS3 : Real.sin s ^ 2 ≤ 9 / 100 := by nlinarith
      have hc35 : 3 / 5 ≤ Real.cos s := by
        by_contra hcon
        rw [not_le] at hcon
        nlinarith [mul_self_lt_mul_self hc0 hcon]
      obtain ⟨m1, m2⟩ := triMixY_mem h0 h1 hc35
      nlinarith [mul_nonneg (sub_nonneg.2 m1)
        (by linarith : (0 : ℝ) ≤ 1 - triMixY κ (Real.cos s))]

/-! ### The family and its trace -/

/-- The family of links in which the strand is moved across the crossing: the link `triLink κ`,
with `κ` the smooth step of the time that is `0` up to the time `1/3` and `1` from the time `2/3`
on. -/
def triFamily (t : ℝ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3 :=
  triLink (smoothStep (1 / 3) (2 / 3) t)

/-- The family is smooth in the time and the parameter together. -/
theorem contDiff_triFamily (i : Fin 3) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => triFamily p.1 i p.2 :=
  contDiff_triSpaceCurve_comp ((contDiff_smoothStep _ _).comp contDiff_fst) contDiff_snd i

/-- Up to the time `1/3` the family is the first link. -/
theorem triFamily_of_le {t : ℝ} (ht : t ≤ 1 / 3) : triFamily t = triLink 0 := by
  rw [triFamily, smoothStep_of_le (by norm_num) ht]

/-- From the time `2/3` on the family is the last link. -/
theorem triFamily_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : triFamily t = triLink 1 := by
  rw [triFamily, smoothStep_of_ge (by norm_num) ht]

/-- The trace of the family of links in which the strand is moved across the crossing: a link
cobordism whose level at the time `t` is the link `triFamily t`. -/
def triTrace : LinkCobordism (triFamily 0) (triFamily 1) :=
  LinkCobordism.ofFamily triFamily contDiff_triFamily (ε := 1 / 3) (by norm_num)
    (fun t ht => by rw [triFamily_of_le ht.le, triFamily_of_le (by norm_num)])
    (fun t ht => by
      rw [triFamily_of_ge (by linarith : (2 : ℝ) / 3 ≤ t), triFamily_of_ge (by norm_num)])

end Knot
