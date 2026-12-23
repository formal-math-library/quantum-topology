/-
A twist is uniformly continuous over the strip.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.StripSections
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Twist

/-!
# Twists are uniformly continuous

A twist does not change far up and far down, so as a map of the strip times the surface it is
uniformly continuous, for every injective map of the surface to a metric space.

## Main results

* `BorderedFloer.Isotopy.Twist.exists_uniform`.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The height up to which a twist may change, nearest to a given one. -/
private def clamp (T : Twist H) (t : ℝ) : ℝ :=
  projIcc (-|T.height|) |T.height| (neg_le_self (abs_nonneg _)) t

/-- A twist is at each point what it is at a point of a compact rectangle. -/
private theorem apply_clamp (T : Twist H) (z : ℂ) : T (z.re + clamp T z.im * Complex.I) = T z := by
  have hh := le_abs_self T.height
  have h0 := abs_nonneg T.height
  rw [clamp]
  rcases le_or_gt z.im (-|T.height|) with h1 | h1
  · rw [projIcc_of_le_left _ h1]
    exact T.apply_eq_of_re_eq (by simp) (.inr ⟨by simpa using hh, by linarith⟩)
  rcases le_or_gt |T.height| z.im with h2 | h2
  · rw [projIcc_of_right_le _ h2]
    exact T.apply_eq_of_re_eq (by simp) (.inl ⟨by simpa using hh, by linarith⟩)
  · rw [projIcc_of_mem _ ⟨h1.le, h2.le⟩, Complex.re_add_im]

/-- **A twist is uniformly continuous** over the strip. -/
theorem Twist.exists_uniform (T : Twist H) {G : Type*} [MetricSpace G] {e : H.Surface → G}
    (he : Continuous e) (hinj : Function.Injective e) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ z ∈ planeStrip, ∀ z' ∈ planeStrip, dist z z' < η → ∀ a b,
      dist (e a) (e b) < η → dist (e (T z a)) (e (T z' b)) < ε := by
  set h := |T.height|
  set Q : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (-h) h
  have hQ : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  have hT : Continuous fun q : ℂ × H.Surface => e (T q.1 q.2) :=
    he.comp T.contMDiff_toFun.continuous
  set C : Set ((ℂ × H.Surface) × ℂ × H.Surface) := (Q ×ˢ univ) ×ˢ (Q ×ˢ univ) ∩
    {q | ε ≤ dist (e (T q.1.1 q.1.2)) (e (T q.2.1 q.2.2))}
  have hC : IsCompact C := ((hQ.prod isCompact_univ).prod (hQ.prod isCompact_univ)).inter_right
    (isClosed_le continuous_const ((hT.comp continuous_fst).dist (hT.comp continuous_snd)))
  set f : (ℂ × H.Surface) × ℂ × H.Surface → ℝ := fun q =>
    max (dist q.1.1 q.2.1) (dist (e q.1.2) (e q.2.2))
  have hf : Continuous f := ((continuous_fst.comp continuous_fst).dist
    (continuous_fst.comp continuous_snd)).max ((he.comp (continuous_snd.comp continuous_fst)).dist
      (he.comp (continuous_snd.comp continuous_snd)))
  obtain ⟨η, hη, hηC⟩ : ∃ η > 0, ∀ q ∈ C, η ≤ f q := by
    rcases C.eq_empty_or_nonempty with hC0 | hne
    · exact ⟨1, one_pos, by simp [hC0]⟩
    obtain ⟨q, hq, hmin⟩ := hC.exists_isMinOn hne hf.continuousOn
    refine ⟨f q, lt_of_not_ge fun h0 => ?_, hmin⟩
    have h1 : dist q.1.1 q.2.1 = 0 := le_antisymm ((le_max_left _ _).trans h0) dist_nonneg
    have h2 : dist (e q.1.2) (e q.2.2) = 0 := le_antisymm ((le_max_right _ _).trans h0) dist_nonneg
    have h3 := hq.2
    rw [mem_ofPred_eq, dist_eq_zero.1 h1, hinj (dist_eq_zero.1 h2), dist_self] at h3
    exact hε.not_ge h3
  refine ⟨η / 2, half_pos hη, fun z hz z' hz' hzz a b hab => ?_⟩
  set c : ℂ → ℂ := fun z => z.re + clamp T z.im * Complex.I
  have hcQ : ∀ z ∈ planeStrip, c z ∈ Q := fun z hz => by
    have hre : (c z).re = z.re := by simp [c]
    have him : (c z).im = clamp T z.im := by simp [c]
    refine Complex.mem_reProdIm.2 ⟨hre ▸ hz, ?_⟩
    rw [him]
    exact (projIcc (-|T.height|) |T.height| (neg_le_self (abs_nonneg _)) z.im).2
  have hcc : dist (c z) (c z') ≤ 2 * dist z z' := by
    have h1 : |clamp T z.im - clamp T z'.im| ≤ |z.im - z'.im| := abs_projIcc_sub_projIcc _
    rw [dist_eq_norm, dist_eq_norm]
    have h2 := Complex.abs_re_le_norm (z - z')
    have h3 := Complex.abs_im_le_norm (z - z')
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [c, Complex.sub_re, Complex.sub_im] at h2 h3 ⊢
    simp
    linarith
  by_contra! hlt
  have h1 := hηC ((c z, a), c z', b) ⟨⟨⟨hcQ z hz, mem_univ _⟩, hcQ z' hz', mem_univ _⟩, by
    rwa [mem_ofPred_eq, apply_clamp, apply_clamp]⟩
  exact (max_lt (hcc.trans_lt (by linarith)) (by linarith)).not_ge h1

end BorderedFloer.Isotopy
