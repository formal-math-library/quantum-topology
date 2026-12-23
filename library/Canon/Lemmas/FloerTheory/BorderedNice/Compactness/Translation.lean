/-
Disc models under translations of the strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.OrbitSpace
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.TautologicalLimit
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# Translations of models

A translation of the strip takes disc models to disc models, keeps their behaviour at the corners
and goes with the translation of the maps they read.

## Main results

* `FloerTheory.BorderedNice.IsDiscModel.sub_mul_I`, `FloerTheory.BorderedNice.IsEndAt.sub_mul_I`,
  `FloerTheory.BorderedNice.IsReadBy.translate`: the translated model.
* `FloerTheory.BorderedNice.differentiableOn_of_almost_zero`: no dilatation.
-/

open Set Filter Topology Metric Complex SymmetricProductSpace HeegaardFloer BorderedFloer
open scoped ContDiff

noncomputable section

namespace FloerTheory.BorderedNice

variable {F : Set ℂ} {g : ℂ → ℝ}

/-- A model without dilatation is holomorphic inside. -/
theorem differentiableOn_of_almost_zero {f : ℂ → ℂ} (h : IsDiscModel F g 0 f) :
    DifferentiableOn ℂ f (ball 0 1) := fun z hz => by
  have hd : DifferentiableAt ℝ f z :=
    (h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt two_ne_zero
  refine (differentiableAt_complex_iff_differentiableAt_real.2 ⟨hd, ?_⟩).differentiableWithinAt
  have := h.almost z hz
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  simpa [smul_eq_mul] using this

/-- The translated model. -/
theorem IsDiscModel.sub_mul_I {k : ℝ} {f : ℂ → ℂ} (h : IsDiscModel F g k f) (τ : ℝ) :
    IsDiscModel F g k fun z => f z - τ * I where
  contDiffOn := h.contDiffOn.sub contDiffOn_const
  continuousOn := h.continuousOn.sub continuousOn_const
  almost z hz := by
    rw [fderiv_sub_const]
    exact h.almost z hz
  re_mem z hz := by simpa using h.re_mem z hz
  re_edge z hz := by simpa using h.re_edge z hz

/-- It goes to the same ends. -/
theorem IsEndAt.sub_mul_I {f : ℂ → ℂ} {t : ℝ} {p : ℂ} (h : IsEndAt f t p) (τ : ℝ) :
    IsEndAt (fun z => f z - τ * I) t p := fun ε hε M => by
  filter_upwards [h ε hε (M + t * τ)] with z hz hmid
  have := hz (by simpa using hmid)
  simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  linarith

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {com : Set H.Surface} {Φ : ℂ → H.Surface}

/-- It reads the translated map. -/
theorem IsReadBy.translate {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {f : ℂ → ℂ} (h : IsReadBy com Φ w f) (hre : ∀ z ∈ ball (0 : ℂ) 1, (f z).re ∈ Ioo (0 : ℝ) 1)
    (τ : ℝ) : IsReadBy com Φ (FloerAnalysis.translate τ w) fun z => f z - τ * I := by
  intro z hz a
  have hz' : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 hz
  set c := stripInv (z : ℂ)
  have hc : c.re ∈ Ioo (0 : ℝ) 1 :=
    ⟨re_stripInv_pos hz', re_stripInv_lt_one hz'⟩
  have hcτ : (c + τ * I).re ∈ Ioo (0 : ℝ) 1 := by simpa using hc
  have hmem := FloerAnalysis.StripDisc.stripMap_mem_ball hcτ
  set z' : closedBall (0 : ℂ) 1 := ⟨stripMap (c + τ * I), ball_subset_closedBall hmem⟩
  have hval : FloerAnalysis.translate τ w z = w z' := by
    have h1 := Strips.stripForm_translate_eq τ w (Ioo_subset_Icc_self hc) c.im
    simp only [FloerAnalysis.stripForm] at h1
    rw [show ((c.re : ℂ) + c.im * I) = c from re_add_im c, stripMap_stripInv hz',
      show ((c.re : ℂ) + ((c.im + τ : ℝ) : ℂ) * I) = c + τ * I by
        push_cast; linear_combination re_add_im c,
      FloerAnalysis.StripDisc.diskExtension_apply z.2,
      FloerAnalysis.StripDisc.diskExtension_apply (ball_subset_closedBall hmem)] at h1
    exact h1
  rw [hval, h z' hmem a]
  refine or_congr_right (exists_congr fun ζ => and_congr_right fun hζ => and_congr_left fun _ => ?_)
  constructor
  · intro e
    have h2 := congrArg stripInv e
    rw [FloerAnalysis.stripInv_stripMap (Ioo_subset_Icc_self (hre ζ hζ)),
      FloerAnalysis.stripInv_stripMap (Ioo_subset_Icc_self hcτ)] at h2
    show stripMap (f ζ - τ * I) = (z : ℂ)
    rw [h2, add_sub_cancel_right, stripMap_stripInv hz']
  · intro e
    replace e : stripMap (f ζ - τ * I) = (z : ℂ) := e
    have h2 : f ζ - τ * I = c := by
      rw [← FloerAnalysis.stripInv_stripMap (w := f ζ - τ * I)
        (by simpa using Ioo_subset_Icc_self (hre ζ hζ)), e]
    show stripMap (f ζ) = stripMap (c + τ * I)
    rw [← h2, sub_add_cancel]

end FloerTheory.BorderedNice
