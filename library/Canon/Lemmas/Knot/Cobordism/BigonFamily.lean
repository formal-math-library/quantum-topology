/-
A smooth family of links from two circles side by side to a circle with a finger of the other
circle pushed over it.
-/
import Canon.Lemmas.Knot.Cobordism.Trace
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Diagram.WitnessBigon
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Diagram.Projection

/-!
# The finger that is pushed over a circle

For `κ ≥ 0` the two closed curves `s ↦ (cos s, sin s, 0)` and
`t ↦ (8/3 + cos t - (5/3) κ · fingerStep t, sin t, 1)` of `ℝ³` form a link with two components:
the unit circle of the plane, and above it, at the height `1`, the circle with centre `(8/3, 0)`
whose left part is pushed to the left by `(5/3) κ`.  Seen from above, the link of `κ = 0` is the
diagram of two circles side by side, `Diagram.Witness.bigonDiagram false true true`, and the link
of `κ = 1` is the diagram in which a finger of the second circle passes over the first circle,
`Diagram.Witness.bigonDiagram true true true`.  For `0 ≤ κ ≤ 1` the links differ from the first
one only over the closed disc of the plane in which the finger is pushed.

Letting `κ` go from `0` to `1` along a smooth step gives the family of links `Knot.bigonFamily`,
whose trace `Knot.bigonTrace` is a link cobordism: the second Reidemeister move as a cobordism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

open Diagram Diagram.Witness

/-! ### The first coordinate of the finger -/

/-- The first coordinate of the second curve: the circle with centre `(8/3, 0)` with its left
part pushed to the left by `(5/3) κ`. -/
def bigonMix (κ t : ℝ) : ℝ := 8 / 3 + Real.cos t - 5 / 3 * κ * fingerStep t

/-- For `κ = 0` the second curve is the circle with centre `(8/3, 0)`. -/
theorem bigonMix_zero (t : ℝ) : bigonMix 0 t = fingerX false t := by
  simp [bigonMix, fingerX]

/-- For `κ = 1` the second curve is the circle with the finger. -/
theorem bigonMix_one (t : ℝ) : bigonMix 1 t = fingerX true t := by
  simp [bigonMix, fingerX]

/-- Where `cos t ≥ -1/8` nothing is pushed. -/
theorem bigonMix_of_ge (κ : ℝ) {t : ℝ} (h : -1 / 8 ≤ Real.cos t) :
    bigonMix κ t = 8 / 3 + Real.cos t := by
  rw [bigonMix, fingerStep_of_ge h]
  ring

/-- For `κ ≥ 0` the finger is pushed to the left. -/
theorem bigonMix_le {κ : ℝ} (h0 : 0 ≤ κ) (t : ℝ) : bigonMix κ t ≤ 8 / 3 + Real.cos t := by
  have h := mul_nonneg h0 (fingerStep_nonneg t)
  unfold bigonMix
  linarith

/-- For `κ ≤ 1` the finger is pushed by at most `5/3`. -/
theorem le_bigonMix {κ : ℝ} (h1 : κ ≤ 1) (t : ℝ) : 1 + Real.cos t ≤ bigonMix κ t := by
  have h := mul_le_one₀ h1 (fingerStep_nonneg t) (fingerStep_le_one t)
  unfold bigonMix
  linarith

/-- Where `cos t > -1/8` the first coordinate of the second curve has the derivative `-sin t` of
the cosine. -/
theorem hasDerivAt_bigonMix (κ : ℝ) {t : ℝ} (h : -1 / 8 < Real.cos t) :
    HasDerivAt (bigonMix κ) (-Real.sin t) t := by
  have hd : HasDerivAt (fun u => 8 / 3 + Real.cos u) (-Real.sin t) t :=
    (Real.hasDerivAt_cos t).const_add (8 / 3)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Real.continuous_cos.continuousAt.eventually (lt_mem_nhds h)] with u hu
  exact bigonMix_of_ge κ hu.le

/-- For `κ ≥ 0` two parameters with the same sine at which the first coordinate of the second
curve agrees have the same cosine. -/
theorem cos_eq_of_bigonMix_eq {κ : ℝ} (h0 : 0 ≤ κ) {s t : ℝ} (hx : bigonMix κ s = bigonMix κ t)
    (hy : Real.sin s = Real.sin t) : Real.cos s = Real.cos t := by
  have hsq : Real.cos s ^ 2 = Real.cos t ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq s
    have h2 := Real.sin_sq_add_cos_sq t
    rw [hy] at h1
    linarith
  have hcc : (Real.cos s - Real.cos t) * (Real.cos s + Real.cos t) = 0 := by nlinarith
  rcases mul_eq_zero.1 hcc with h | h
  · linarith
  · -- opposite cosines: the point with positive cosine lies to the right of the other one
    rcases lt_trichotomy (Real.cos s) 0 with hs | hs | hs
    · have h1 := bigonMix_le h0 s
      have h2 := bigonMix_of_ge κ (t := t) (by linarith)
      linarith
    · linarith
    · have h1 := bigonMix_le h0 t
      have h2 := bigonMix_of_ge κ (t := s) (by linarith)
      linarith

/-- For `0 ≤ κ ≤ 1` the second curve, seen from above, meets the closed disc of the move exactly
in its closed left half. -/
theorem bigonMix_mem_closedBall_iff {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (u : ℝ) :
    (!₂[bigonMix κ u, Real.sin u] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.closedBall bigonCentre (5 / 3) ↔ Real.cos u ≤ 0 := by
  rw [bigonCentre, mk_mem_closedBall_iff (by norm_num)]
  have h := Real.sin_sq_add_cos_sq u
  rcases le_or_gt (-1 / 8) (Real.cos u) with hc | hc
  · rw [bigonMix_of_ge κ hc]
    constructor <;> intro h' <;> nlinarith
  · have h2 := bigonMix_le h0 u
    have h3 := le_bigonMix h1 u
    have h4 := Real.neg_one_le_cos u
    refine iff_of_true ?_ (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hc.le),
      mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hc.le),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4),
      mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4)]

/-! ### The two curves in space -/

/-- The unit circle of the plane, at the height `0`. -/
def bigonCircle (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos s, Real.sin s, 0]

/-- The circle with centre `(8/3, 0)` with its left part pushed to the left by `(5/3) κ`, at the
height `1`. -/
def bigonFinger (κ t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[bigonMix κ t, Real.sin t, 1]

/-- The two closed curves of `ℝ³`: the unit circle at the height `0` and the second circle, with
its finger, at the height `1`. -/
def bigonSpaceCurve (κ : ℝ) : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![bigonCircle, bigonFinger κ]

/-- The curves `bigonSpaceCurve κ i s` are smooth in whatever `κ` and `s` are smooth functions
of. -/
theorem contDiff_bigonSpaceCurve_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∀ i, ContDiff ℝ ∞ fun x => bigonSpaceCurve (f x) i (g x) := by
  have hc : ContDiff ℝ ∞ fun x => Real.cos (g x) := Real.contDiff_cos.comp hg
  have hs : ContDiff ℝ ∞ fun x => Real.sin (g x) := Real.contDiff_sin.comp hg
  have hm : ContDiff ℝ ∞ fun x => 8 / 3 + Real.cos (g x) - 5 / 3 * f x * fingerStep (g x) :=
    (contDiff_const.add hc).sub ((contDiff_const.mul hf).mul (contDiff_fingerStep.comp hg))
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · show ContDiff ℝ ∞ fun x => bigonCircle (g x)
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · simpa [bigonCircle] using hc
    · simpa [bigonCircle] using hs
    · simpa [bigonCircle] using (contDiff_const : ContDiff ℝ ∞ fun _ : E => (0 : ℝ))
  · show ContDiff ℝ ∞ fun x => bigonFinger (f x) (g x)
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · simpa [bigonFinger, bigonMix] using hm
    · simpa [bigonFinger] using hs
    · simpa [bigonFinger] using (contDiff_const : ContDiff ℝ ∞ fun _ : E => (1 : ℝ))

/-- Each curve is smooth. -/
theorem contDiff_bigonSpaceCurve_right (κ : ℝ) : ∀ i, ContDiff ℝ ∞ (bigonSpaceCurve κ i) :=
  contDiff_bigonSpaceCurve_comp contDiff_const contDiff_id

/-- Each curve has period `2π`. -/
theorem periodic_bigonSpaceCurve (κ : ℝ) :
    ∀ i, Function.Periodic (bigonSpaceCurve κ i) (2 * Real.pi) := by
  refine Fin.forall_fin_two.2 ⟨fun s => ?_, fun t => ?_⟩
  · show bigonCircle (s + 2 * Real.pi) = bigonCircle s
    simp [bigonCircle]
  · show bigonFinger κ (t + 2 * Real.pi) = bigonFinger κ t
    simp [bigonFinger, bigonMix, fingerStep]

/-- The velocity of each curve vanishes nowhere. -/
theorem deriv_bigonSpaceCurve_ne_zero (κ : ℝ) : ∀ i t, deriv (bigonSpaceCurve κ i) t ≠ 0 := by
  refine Fin.forall_fin_two.2 ⟨fun s h0 => ?_, fun t h0 => ?_⟩
  · have h0' : deriv bigonCircle s = 0 := h0
    have hd : DifferentiableAt ℝ bigonCircle s :=
      (contDiff_bigonSpaceCurve_right κ 0).differentiable (by simp) s
    have e0 := deriv_euclidean_apply hd 0
    have e1 := deriv_euclidean_apply hd 1
    have f0 : (fun x => bigonCircle x 0) = Real.cos := by
      funext x
      simp [bigonCircle]
    have f1 : (fun x => bigonCircle x 1) = Real.sin := by
      funext x
      simp [bigonCircle]
    rw [h0', f0, Real.deriv_cos] at e0
    rw [h0', f1, Real.deriv_sin] at e1
    have hsq := Real.sin_sq_add_cos_sq s
    have h1 : Real.sin s = 0 := by simpa using e0.symm
    have h2 : Real.cos s = 0 := by simpa using e1.symm
    rw [h1, h2] at hsq
    norm_num at hsq
  · have h0' : deriv (bigonFinger κ) t = 0 := h0
    have hd : DifferentiableAt ℝ (bigonFinger κ) t :=
      (contDiff_bigonSpaceCurve_right κ 1).differentiable (by simp) t
    have e0 := deriv_euclidean_apply hd 0
    have e1 := deriv_euclidean_apply hd 1
    have f0 : (fun x => bigonFinger κ x 0) = bigonMix κ := by
      funext x
      simp [bigonFinger]
    have f1 : (fun x => bigonFinger κ x 1) = Real.sin := by
      funext x
      simp [bigonFinger]
    rw [h0', f1, Real.deriv_sin] at e1
    have h2 : Real.cos t = 0 := by simpa using e1.symm
    rw [h0', f0, (hasDerivAt_bigonMix κ (by rw [h2]; norm_num)).deriv] at e0
    have h1 : Real.sin t = 0 := by simpa using e0.symm
    have hsq := Real.sin_sq_add_cos_sq t
    rw [h1, h2] at hsq
    norm_num at hsq

/-- For `κ ≥ 0` the two curves are disjoint and each of them is injective on the circle. -/
theorem bigonSpaceCurve_injective {κ : ℝ} (h0 : 0 ≤ κ) : ∀ i j s t,
    bigonSpaceCurve κ i s = bigonSpaceCurve κ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun s t h => ?_, fun s t h => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun s t h => ?_, fun s t h => ?_⟩⟩
  · have h' : bigonCircle s = bigonCircle t := h
    have hc : Real.cos s = Real.cos t := by
      simpa [bigonCircle] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
    have hs : Real.sin s = Real.sin t := by
      simpa [bigonCircle] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
    exact ⟨rfl, exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs⟩
  · have h' : bigonCircle s = bigonFinger κ t := h
    have h2 : (0 : ℝ) = 1 := by
      simpa [bigonCircle, bigonFinger] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
    exact absurd h2 (by norm_num)
  · have h' : bigonFinger κ s = bigonCircle t := h
    have h2 : (1 : ℝ) = 0 := by
      simpa [bigonCircle, bigonFinger] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
    exact absurd h2 (by norm_num)
  · have h' : bigonFinger κ s = bigonFinger κ t := h
    have hx : bigonMix κ s = bigonMix κ t := by
      simpa [bigonFinger] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
    have hs : Real.sin s = Real.sin t := by
      simpa [bigonFinger] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
    exact ⟨rfl, exists_int_sub_eq_of_cos_eq_of_sin_eq (cos_eq_of_bigonMix_eq h0 hx hs) hs⟩

/-! ### The links -/

/-- The link of `ℝ³` with two components made of the unit circle at the height `0` and of the
circle with centre `(8/3, 0)`, its left part pushed to the left by `(5/3) κ`, at the height `1`;
here `κ ≥ 0`. -/
def bigonLink (κ : ℝ) (h0 : 0 ≤ κ) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff (bigonSpaceCurve κ) (contDiff_bigonSpaceCurve_right κ)
    (periodic_bigonSpaceCurve κ) (deriv_bigonSpaceCurve_ne_zero κ) (bigonSpaceCurve_injective h0)

/-- The points of the link. -/
theorem bigonLink_apply (κ : ℝ) (h0 : 0 ≤ κ) (i : Fin 2) (s : ℝ) :
    bigonLink κ h0 i s = bigonSpaceCurve κ i s := rfl

/-- The link depends on `κ` only. -/
theorem bigonLink_congr {κ κ' : ℝ} (h : κ = κ') (h0 : 0 ≤ κ) (h0' : 0 ≤ κ') :
    bigonLink κ h0 = bigonLink κ' h0' := by
  subst h
  rfl

/-- The first component of the link of `κ = 0` is the unit circle at the height `0`. -/
theorem bigonLink_zero_apply_zero (s : ℝ) :
    bigonLink 0 le_rfl 0 s = !₂[Real.cos s, Real.sin s, 0] := rfl

/-- The second component of the link of `κ = 0` is the circle with centre `(8/3, 0)` at the
height `1`. -/
theorem bigonLink_zero_apply_one (t : ℝ) :
    bigonLink 0 le_rfl 1 t = !₂[8 / 3 + Real.cos t, Real.sin t, 1] := by
  show bigonFinger 0 t = _
  rw [bigonFinger, bigonMix_zero, fingerX_false]

/-- Seen from above, the two curves are the curves of the plane diagrams. -/
theorem vertProj_bigonSpaceCurve (e : Bool) {κ : ℝ} (hκ : ∀ t, bigonMix κ t = fingerX e t) :
    ∀ i t, vertProj (bigonSpaceCurve κ i t) = bigonCurve e i t := by
  refine Fin.forall_fin_two.2 ⟨fun s => ?_, fun t => ?_⟩
  · rw [bigonCurve_zero]
    ext k
    fin_cases k <;> simp [vertProj, bigonSpaceCurve, bigonCircle]
  · rw [bigonCurve_one, ← hκ]
    ext k
    fin_cases k <;> simp [vertProj, bigonSpaceCurve, bigonFinger]

/-- The heights of the two curves are those of the diagram in which the second curve passes over
the first one at both crossings. -/
theorem bigonSpaceCurve_apply_two (κ : ℝ) :
    ∀ i t, bigonSpaceCurve κ i t 2 = bigonHeight true true i t := by
  refine Fin.forall_fin_two.2 ⟨fun s => ?_, fun t => ?_⟩
  · rw [bigonHeight_zero]
    simp [bigonSpaceCurve, bigonCircle]
  · rw [bigonHeight_one]
    simp [bigonSpaceCurve, bigonFinger, boolSign]

/-- If `bigonMix κ` is the first coordinate of the second circle, or of the circle with the
finger, that plane diagram is the vertical projection of the link `bigonLink κ`. -/
theorem isProjectionOf_bigonLink (e : Bool) {κ : ℝ} (h0 : 0 ≤ κ)
    (hκ : ∀ t, bigonMix κ t = fingerX e t) :
    (bigonDiagram e true true).IsProjectionOf (bigonLink κ h0) := by
  refine ⟨fun i t => ?_, fun i j s t he ne => ?_⟩
  · rw [bigonLink_apply, vertProj_bigonSpaceCurve e hκ]
    rfl
  · have h1 : (bigonDiagram e true true).IsOver i s ↔
        bigonHeight true true j t < bigonHeight true true i s := by
      unfold bigonDiagram at he ⊢
      exact ofHeight_isOver_iff_lt _ _ _ _ _ _ _ _ _ he ne
    rw [h1, bigonLink_apply, bigonLink_apply, bigonSpaceCurve_apply_two,
      bigonSpaceCurve_apply_two]

/-- For `0 ≤ κ ≤ 1` the link `bigonLink κ` is the link `bigonLink 0` outside the vertical cylinder
over the closed disc of the move, and inside that cylinder where `bigonLink 0` is inside it. -/
theorem bigonLink_disc {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) : ∀ (i : Fin 2) (s : ℝ),
    (vertProj (bigonLink 0 le_rfl i s) ∉ Metric.closedBall bigonCentre (5 / 3) →
        bigonLink κ h0 i s = bigonLink 0 le_rfl i s) ∧
      (vertProj (bigonLink 0 le_rfl i s) ∈ Metric.closedBall bigonCentre (5 / 3) →
        vertProj (bigonLink κ h0 i s) ∈ Metric.closedBall bigonCentre (5 / 3)) := by
  have hv : ∀ (κ' : ℝ) (s : ℝ), vertProj (bigonFinger κ' s) = !₂[bigonMix κ' s, Real.sin s] := by
    intro κ' s
    ext k
    fin_cases k <;> simp [vertProj, bigonFinger]
  refine Fin.forall_fin_two.2 ⟨fun s => ⟨fun _ => rfl, fun h => h⟩, fun s => ?_⟩
  show (vertProj (bigonFinger 0 s) ∉ _ → bigonFinger κ s = bigonFinger 0 s) ∧
    (vertProj (bigonFinger 0 s) ∈ _ → vertProj (bigonFinger κ s) ∈ _)
  rw [hv, hv, bigonMix_mem_closedBall_iff le_rfl zero_le_one, bigonMix_mem_closedBall_iff h0 h1]
  refine ⟨fun hout => ?_, fun hin => hin⟩
  rw [bigonFinger, bigonFinger, bigonMix_of_ge κ (by linarith), bigonMix_of_ge 0 (by linarith)]

/-! ### The family and its trace -/

/-- The family of links in which a finger of the second circle is pushed over the first circle:
the link `bigonLink κ`, with `κ` the smooth step of the time that is `0` up to the time `1/3`
and `1` from the time `2/3` on. -/
def bigonFamily (t : ℝ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  bigonLink (smoothStep (1 / 3) (2 / 3) t) (smoothStep_nonneg _ _ _)

/-- The family is smooth in the time and the parameter together. -/
theorem contDiff_bigonFamily (i : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => bigonFamily p.1 i p.2 :=
  contDiff_bigonSpaceCurve_comp ((contDiff_smoothStep _ _).comp contDiff_fst) contDiff_snd i

/-- Up to the time `1/3` the family is the first link. -/
theorem bigonFamily_of_le {t : ℝ} (ht : t ≤ 1 / 3) : bigonFamily t = bigonLink 0 le_rfl :=
  bigonLink_congr (smoothStep_of_le (by norm_num) ht) _ _

/-- From the time `2/3` on the family is the last link. -/
theorem bigonFamily_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : bigonFamily t = bigonLink 1 zero_le_one :=
  bigonLink_congr (smoothStep_of_ge (by norm_num) ht) _ _

/-- The trace of the family of links in which a finger of the second circle is pushed over the
first circle: a link cobordism whose level at the time `t` is the link `bigonFamily t`. -/
def bigonTrace : LinkCobordism (bigonFamily 0) (bigonFamily 1) :=
  LinkCobordism.ofFamily bigonFamily contDiff_bigonFamily (ε := 1 / 3) (by norm_num)
    (fun t ht => by rw [bigonFamily_of_le ht.le, bigonFamily_of_le (by norm_num)])
    (fun t ht => by
      rw [bigonFamily_of_ge (by linarith : (2 : ℝ) / 3 ≤ t), bigonFamily_of_ge (by norm_num)])

end Knot
