/-
The forms of the chords between a knot and a disjoint copy of it are integrable.
-/
import Canon.Lemmas.Kontsevich.Pushoff.Defs
import Canon.Lemmas.Kontsevich.Invariance.EdgeForms
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The forms of the chords between a knot and its push-off

Two disjoint knots with the same edges have a positive distance, so the form of a chord between them
is bounded by a constant times the slopes of its two edges. The slope of an edge is integrable over
the heights of the edge: the integral of its length is the length of the projection of the edge to
the plane. Hence the integrand of every word of chords between the two knots is integrable.

## Main results

* `Picture.PresentsBy.integrableOn_deriv_pos`: the slope of an edge is integrable.
* `Kontsevich.Pushoff.integrable_mixedIntegrand`: so is the integrand of a word of chords between
  two disjoint knots.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Invariance

namespace Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- The derivative of the complex coordinate along the arc of an edge is the derivative of the
height times the slope of the edge. -/
theorem deriv_planar_eq (hP : M.PresentsBy K s) {e : Fin M.c} {x : ℝ}
    (hx : x ∈ Ioo (s e.castSucc) (s e.succ)) :
    deriv (integral.planar K 0) x = deriv (K.height 0) x • deriv (M.pos e) (K.height 0 x) := by
  have ha := hP.alive_height hx
  have hpos : DifferentiableAt ℝ (M.pos e) (K.height 0 x) :=
    ((hP.contDiffOn_pos e).contDiffAt (Ioo_mem_nhds ha.1 ha.2)).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (K.height 0) x :=
    ((K.contDiff_height 0).differentiable (by simp)).differentiableAt
  have he : integral.planar K 0 =ᶠ[nhds x] M.pos e ∘ K.height 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hP.pos e y hy).symm
  rw [he.deriv_eq, deriv.scomp _ hpos hh]

/-- The heights of an edge are the heights of the points of its open arc. -/
theorem image_height (hP : M.PresentsBy K s) (e : Fin M.c) :
    K.height 0 '' Ioo (s e.castSucc) (s e.succ) = Ioo (M.lo e) (M.hi e) := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hP.alive_height hx
  · intro ht
    exact hP.exists_mem_Ioo_height_eq ht

/-- The slope of an edge is integrable over the heights of the edge. -/
theorem integrableOn_deriv_pos (hP : M.PresentsBy K s) (e : Fin M.c) :
    IntegrableOn (deriv (M.pos e)) (Ioo (M.lo e) (M.hi e)) := by
  have hd : ∀ x ∈ Ioo (s e.castSucc) (s e.succ),
      HasDerivWithinAt (K.height 0) (deriv (K.height 0) x) (Ioo (s e.castSucc) (s e.succ)) x :=
    fun x _ => (((K.contDiff_height 0).differentiable (by simp)).differentiableAt).hasDerivAt
      |>.hasDerivWithinAt
  rw [← hP.image_height e, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd
    (hP.injOn_height e)]
  have hc : IntegrableOn (deriv (integral.planar K 0)) (Ioo (s e.castSucc) (s e.succ)) :=
    (((contDiff_planar_knot K).continuous_deriv (by simp)).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  cases he : M.up e
  · refine hc.neg.congr_fun (fun x hx => ?_) measurableSet_Ioo
    rw [Pi.neg_apply, hP.deriv_planar_eq hx, abs_of_neg (hP.deriv_height_neg he hx), neg_smul]
  · refine hc.congr_fun (fun x hx => ?_) measurableSet_Ioo
    rw [hP.deriv_planar_eq hx, abs_of_pos (hP.deriv_height_pos he hx)]

end Picture.PresentsBy

end Invariance

namespace Pushoff

open Invariance

variable {m : ℕ} {K K' : Knot3} {M : Picture} {ζ : Fin M.c → ℝ → ℂ} {s : Fin (M.c + 1) → ℝ}

/-- Points of equal height have the distance of their complex coordinates. -/
theorem norm_planar_sub {x y : ℝ} (h : K.height 0 x = K'.height 0 y) :
    ‖integral.planar K 0 x - integral.planar K' 0 y‖ = ‖K 0 x - K' 0 y‖ := by
  have h2 : K 0 x 2 = K' 0 y 2 := h
  rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_three]
  congr 1
  have h3 : (K 0 x - K' 0 y) 2 = 0 := by rw [PiLp.sub_apply, h2, sub_self]
  rw [h3]
  simp only [integral.planar, Complex.sub_re, Complex.sub_im, PiLp.sub_apply, Real.norm_eq_abs,
    sq_abs]
  ring

/-- The positions of an edge of a knot and of an edge of a knot at the distance at least `δ` from
it, at a common height, have at least this distance. -/
theorem le_norm_pos_sub (hP : M.PresentsBy K s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) {δ : ℝ}
    (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) {e f : Fin M.c} {t : ℝ} (he : M.Alive e t)
    (hf : M.Alive f t) : δ ≤ ‖M.pos e t - ζ f t‖ := by
  have h1 := hP.height_edgeParam he
  have h2 := hP'.height_edgeParam (e := f) (t := t) hf
  have h3 := hP.pos e _ (hP.edgeParam_mem he)
  have h4 := hP'.pos f _ (hP'.edgeParam_mem (e := f) (t := t) hf)
  rw [h1] at h3
  rw [h2] at h4
  change ζ f t = _ at h4
  rw [h3, h4, norm_planar_sub (h1.trans h2.symm)]
  exact hd _ _

/-- The form of a pair of edges is integrable over the common heights of the two edges. -/
theorem integrable_mixedForm (hP : M.PresentsBy K s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) (q : Fin M.c × Fin M.c) :
    IntegrableOn (mixedForm M ζ q) {t | M.Alive q.1 t ∧ M.Alive q.2 t} := by
  have hsub₁ : {t | M.Alive q.1 t ∧ M.Alive q.2 t} ⊆ Ioo (M.lo q.1) (M.hi q.1) := fun t ht => ht.1
  have hsub₂ : {t | M.Alive q.1 t ∧ M.Alive q.2 t} ⊆ Ioo (M.lo q.2) (M.hi q.2) := fun t ht => ht.2
  have hm : MeasurableSet {t | M.Alive q.1 t ∧ M.Alive q.2 t} :=
    (M.isOpen_alive q.1 q.2).measurableSet
  have hi₁ : IntegrableOn (deriv (M.pos q.1)) {t | M.Alive q.1 t ∧ M.Alive q.2 t} :=
    (hP.integrableOn_deriv_pos q.1).mono_set hsub₁
  have hi₂ : IntegrableOn (deriv (ζ q.2)) {t | M.Alive q.1 t ∧ M.Alive q.2 t} :=
    (hP'.integrableOn_deriv_pos q.2).mono_set hsub₂
  have hne : ∀ t ∈ {t | M.Alive q.1 t ∧ M.Alive q.2 t}, M.pos q.1 t - ζ q.2 t ≠ 0 := fun t ht =>
    norm_pos_iff.1 (hδ.trans_le (le_norm_pos_sub hP hP' hd ht.1 ht.2))
  have hc : ContinuousOn (fun t => (M.pos q.1 t - ζ q.2 t)⁻¹)
      {t | M.Alive q.1 t ∧ M.Alive q.2 t} :=
    (((hP.contDiffOn_pos q.1).continuousOn.mono hsub₁).sub
      ((hP'.contDiffOn_pos q.2).continuousOn.mono hsub₂)).inv₀ hne
  have h := (hi₁.sub hi₂).mul_bdd (c := δ⁻¹) (hc.aestronglyMeasurable hm)
    ((ae_restrict_iff' hm).2 (Filter.Eventually.of_forall fun t ht => by
      rw [norm_inv]
      exact inv_anti₀ hδ (le_norm_pos_sub hP hP' hd ht.1 ht.2)))
  exact h.congr (Filter.Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm)

/-- **The integrand of a word of chords between two disjoint knots is integrable.** -/
theorem integrable_mixedIntegrand (hP : M.PresentsBy K s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x y, δ ≤ ‖K 0 x - K' 0 y‖) (w : Fin m → Fin M.c × Fin M.c) :
    Integrable (mixedIntegrand M ζ w) := by
  classical
  refine Integrable.fintype_prod (μ := fun _ => (volume : Measure ℝ)) (f := fun j t =>
    if M.Alive (w j).1 t ∧ M.Alive (w j).2 t then mixedForm M ζ (w j) t else 0) fun j => ?_
  have h := (integrable_mixedForm hP hP' hδ hd (w j)).integrable_indicator
    (M.isOpen_alive (w j).1 (w j).2).measurableSet
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [indicator, mem_ofPred_eq]
  congr

end Pushoff

end Kontsevich

end
