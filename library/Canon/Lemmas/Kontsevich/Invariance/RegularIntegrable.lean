/-
The integrands of the words of a picture of a regular family are integrable.
-/
import Canon.Lemmas.Kontsevich.Invariance.Variation
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable

/-!
# Integrability along a regular family

In a picture of a regular family the positions of the edges are smooth up to the ends of their
intervals of heights and distinct edges stay apart up to the ends, so the forms of the pairs of
edges are bounded on the common heights and the integrand of every word is integrable.

## Main results

* `PictureFamily.IsRegularOn.continuousOn_form`, `PictureFamily.IsRegularOn.exists_norm_form_le`:
  the forms are continuous and bounded on the closed common heights.
* `PictureFamily.IsRegularOn.integrableOn_wordIntegrand`: the integrand of a word is integrable.
-/

open scoped ContDiff

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Invariance

namespace PictureFamily

variable {Q : PictureFamily} {U : Set ℝ}

/-- At a parameter of a regular family the position of an edge is a smooth function of the
height on an open set which contains the interval of heights of the edge with its two ends. -/
theorem IsRegularOn.exists_contDiffOn_pos (h : Q.IsRegularOn U) {ξ : ℝ} (hξ : ξ ∈ U)
    (e : Fin Q.c) :
    ∃ S : Set ℝ, IsOpen S ∧ Icc (Q.lo e ξ) (Q.hi e ξ) ⊆ S ∧
      ContDiffOn ℝ ∞ (Q.pos e ξ) S := by
  obtain ⟨V, hV, hsub, hsm⟩ := h.smooth e
  have hmk : ContDiff ℝ ∞ fun t : ℝ => (ξ, t) := contDiff_const.prodMk contDiff_id
  refine ⟨(fun t : ℝ => (ξ, t)) ⁻¹' V, hV.preimage hmk.continuous,
    fun t ht => hsub ⟨hξ, ht.1, ht.2⟩, ?_⟩
  exact hsm.comp hmk.contDiffOn fun t ht => ht

/-- At a parameter of a regular family the form of a pair of different edges is continuous on
the common heights of the two edges, the ends included. -/
theorem IsRegularOn.continuousOn_form (h : Q.IsRegularOn U) {ξ : ℝ} (hξ : ξ ∈ U)
    {e f : Fin Q.c} (hef : e ≠ f) :
    ContinuousOn ((Q.pic ξ).form (e, f))
      (Icc (Q.lo e ξ) (Q.hi e ξ) ∩ Icc (Q.lo f ξ) (Q.hi f ξ)) := by
  obtain ⟨Se, hSe, hsube, hsme⟩ := h.exists_contDiffOn_pos hξ e
  obtain ⟨Sf, hSf, hsubf, hsmf⟩ := h.exists_contDiffOn_pos hξ f
  have hde : ContinuousOn (deriv (Q.pos e ξ)) (Icc (Q.lo e ξ) (Q.hi e ξ)) :=
    (hsme.continuousOn_deriv_of_isOpen hSe (by simp)).mono hsube
  have hdf : ContinuousOn (deriv (Q.pos f ξ)) (Icc (Q.lo f ξ) (Q.hi f ξ)) :=
    (hsmf.continuousOn_deriv_of_isOpen hSf (by simp)).mono hsubf
  have hpe : ContinuousOn (Q.pos e ξ) (Icc (Q.lo e ξ) (Q.hi e ξ)) := hsme.continuousOn.mono hsube
  have hpf : ContinuousOn (Q.pos f ξ) (Icc (Q.lo f ξ) (Q.hi f ξ)) := hsmf.continuousOn.mono hsubf
  exact ((hde.mono inter_subset_left).sub (hdf.mono inter_subset_right)).div
    ((hpe.mono inter_subset_left).sub (hpf.mono inter_subset_right))
    fun t ht => sub_ne_zero.2 (h.pos_ne ξ hξ e f t hef ht.1 ht.2)

/-- The form of a pair made of one edge twice vanishes. -/
theorem _root_.Kontsevich.Invariance.Picture.form_self (M : Picture) (e : Fin M.c) (t : ℝ) :
    M.form (e, e) t = 0 := by
  unfold Picture.form
  rw [sub_self, zero_div]

/-- At a parameter of a regular family the form of every pair of edges is bounded on the common
heights of the two edges. -/
theorem IsRegularOn.exists_norm_form_le (h : Q.IsRegularOn U) {ξ : ℝ} (hξ : ξ ∈ U)
    (q : Fin Q.c × Fin Q.c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, (Q.pic ξ).Alive q.1 t → (Q.pic ξ).Alive q.2 t →
      ‖(Q.pic ξ).form q t‖ ≤ C := by
  obtain ⟨e, f⟩ := q
  by_cases hef : e = f
  · subst hef
    exact ⟨0, le_rfl, fun t _ _ => (norm_eq_zero.2 ((Q.pic ξ).form_self e t)).le⟩
  · obtain ⟨C, hC⟩ := (isCompact_Icc.inter_right isClosed_Icc).exists_bound_of_continuousOn
      (h.continuousOn_form hξ hef)
    exact ⟨max C 0, le_max_right _ _, fun t h1 h2 =>
      (hC t ⟨⟨h1.1.le, h1.2.le⟩, h2.1.le, h2.2.le⟩).trans (le_max_left _ _)⟩

/-- The integrand of every word of a picture of a regular family is integrable. -/
theorem IsRegularOn.integrableOn_wordIntegrand (h : Q.IsRegularOn U) {ξ : ℝ} (hξ : ξ ∈ U)
    {m : ℕ} (w : Fin m → Fin Q.c × Fin Q.c) :
    IntegrableOn ((Q.pic ξ).wordIntegrand w) {τ | StrictAnti τ} := by
  classical
  have hmeas : Measurable ((Q.pic ξ).wordIntegrand w) := by
    refine Picture.measurable_wordIntegrand (M := Q.pic ξ) w fun j => ?_
    by_cases hj : (w j).1 = (w j).2
    · have h0 : (Q.pic ξ).form (w j) = fun _ => 0 := by
        funext t
        have hw : w j = ((w j).1, (w j).1) := Prod.ext rfl hj.symm
        rw [hw]
        exact (Q.pic ξ).form_self _ t
      rw [h0]
      exact continuousOn_const
    · exact (h.continuousOn_form hξ hj).mono fun t ht =>
        ⟨⟨ht.1.1.le, ht.1.2.le⟩, ht.2.1.le, ht.2.2.le⟩
  choose C hC0 hC using fun j => h.exists_norm_form_le hξ (w j)
  set B : Set (Fin m → ℝ) := Set.pi univ fun j => Icc (Q.lo (w j).1 ξ) (Q.hi (w j).1 ξ)
    with hB
  have hBc : IsCompact B := isCompact_univ_pi fun j => isCompact_Icc
  have hbound : ∀ τ, ‖(Q.pic ξ).wordIntegrand w τ‖ ≤ ∏ j, C j := by
    intro τ
    unfold Picture.wordIntegrand
    rw [norm_prod]
    refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_
    split_ifs with hj
    · exact hC j (τ j) hj.1 hj.2
    · rw [norm_zero]
      exact hC0 j
  have hsupp : Function.support ((Q.pic ξ).wordIntegrand w) ⊆ B := by
    intro τ hτ
    by_contra hτB
    apply hτ
    obtain ⟨j, hj⟩ : ∃ j, τ j ∉ Icc (Q.lo (w j).1 ξ) (Q.hi (w j).1 ξ) := by
      by_contra hall
      exact hτB fun j _ => not_not.1 (not_exists.1 hall j)
    unfold Picture.wordIntegrand
    refine Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun hal => hj ?_)
    exact ⟨hal.1.1.le, hal.1.2.le⟩
  have hon : IntegrableOn ((Q.pic ξ).wordIntegrand w) B :=
    Measure.integrableOn_of_bounded hBc.measure_lt_top.ne hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  exact ((integrableOn_iff_integrable_of_support_subset hsupp).1 hon).integrableOn

end PictureFamily

end Invariance

end Kontsevich

end
