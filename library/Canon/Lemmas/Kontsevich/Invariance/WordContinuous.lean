/-
Along a regular family of pictures the integral of a word is continuous in the parameter.
-/
import Canon.Lemmas.Kontsevich.Invariance.RegularIntegrable
import Canon.Lemmas.Kontsevich.Invariance.WordBound
import Canon.Lemmas.Analysis.PartialDeriv

/-!
# Continuity of the integral of a word along a regular family

Along a regular family of pictures the forms of the pairs of edges are jointly continuous in the
parameter and the height up to the ends of the common heights, hence bounded near every
parameter, uniformly in the parameter; and at every height that is not an end level the form of
a pair, extended by zero outside the common heights, is continuous in the parameter.  By
dominated convergence the iterated integral of every word is continuous in the parameter.

## Main results

* `PictureFamily.IsRegularOn.continuousAt_form`: joint continuity of the forms.
* `PictureFamily.IsRegularOn.exists_form_bound_nhds`: the uniform bound near a parameter.
* `PictureFamily.IsRegularOn.continuousOn_wordIntegral`: the integral of a word is continuous in
  the parameter.
-/

open scoped ContDiff Topology

open MeasureTheory Set Filter

noncomputable section

namespace Kontsevich

namespace Invariance

namespace PictureFamily

variable {Q : PictureFamily} {U : Set ℝ}

/-- The form of a pair of different edges of a regular family is jointly continuous in the
parameter and the height at every common height of the two edges, the ends included. -/
theorem IsRegularOn.continuousAt_form (h : Q.IsRegularOn U) {e f : Fin Q.c} (hef : e ≠ f)
    {ξ t : ℝ} (hξ : ξ ∈ U) (hte : t ∈ Icc (Q.lo e ξ) (Q.hi e ξ))
    (htf : t ∈ Icc (Q.lo f ξ) (Q.hi f ξ)) :
    ContinuousAt (fun p : ℝ × ℝ => (Q.pic p.1).form (e, f) p.2) (ξ, t) := by
  obtain ⟨Ve, hVe, hsube, hsme⟩ := h.smooth e
  obtain ⟨Vf, hVf, hsubf, hsmf⟩ := h.smooth f
  have hme : (ξ, t) ∈ Ve := hsube ⟨hξ, hte.1, hte.2⟩
  have hmf : (ξ, t) ∈ Vf := hsubf ⟨hξ, htf.1, htf.2⟩
  have hpe : ContinuousAt (fun p : ℝ × ℝ => Q.pos e p.1 p.2) (ξ, t) :=
    hsme.continuousOn.continuousAt (hVe.mem_nhds hme)
  have hpf : ContinuousAt (fun p : ℝ × ℝ => Q.pos f p.1 p.2) (ξ, t) :=
    hsmf.continuousOn.continuousAt (hVf.mem_nhds hmf)
  have hde : ContinuousAt (fun p : ℝ × ℝ => deriv (fun y => Q.pos e p.1 y) p.2) (ξ, t) :=
    (Analysis.contDiffOn_deriv_snd (f := Q.pos e) hVe hsme).continuousOn.continuousAt
      (hVe.mem_nhds hme)
  have hdf : ContinuousAt (fun p : ℝ × ℝ => deriv (fun y => Q.pos f p.1 y) p.2) (ξ, t) :=
    (Analysis.contDiffOn_deriv_snd (f := Q.pos f) hVf hsmf).continuousOn.continuousAt
      (hVf.mem_nhds hmf)
  show ContinuousAt (fun p : ℝ × ℝ => (deriv (fun y => Q.pos e p.1 y) p.2 -
    deriv (fun y => Q.pos f p.1 y) p.2) / (Q.pos e p.1 p.2 - Q.pos f p.1 p.2)) (ξ, t)
  exact (hde.sub hdf).div (hpe.sub hpf) (sub_ne_zero.2 (h.pos_ne ξ hξ e f t hef hte htf))

/-- Near a parameter of a regular family over an open set the form of each pair of edges is
bounded on the common heights of its two edges, uniformly in the parameter, and the heights of
the edges are bounded. -/
theorem IsRegularOn.exists_form_bound_nhds (hU : IsOpen U) (h : Q.IsRegularOn U) {ξ₀ : ℝ}
    (hξ₀ : ξ₀ ∈ U) :
    ∃ r > 0, ∃ (R : ℝ) (C : Fin Q.c × Fin Q.c → ℝ), (∀ q, 0 ≤ C q) ∧
      Icc (ξ₀ - r) (ξ₀ + r) ⊆ U ∧
      ∀ ξ ∈ Icc (ξ₀ - r) (ξ₀ + r), ∀ q t, (Q.pic ξ).Alive q.1 t → (Q.pic ξ).Alive q.2 t →
        ‖(Q.pic ξ).form q t‖ ≤ C q ∧ |t| ≤ R := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU ξ₀ hξ₀
  set r : ℝ := ε / 2 with hr
  have hr0 : 0 < r := half_pos hε
  set J : Set ℝ := Icc (ξ₀ - r) (ξ₀ + r) with hJ
  have hJU : J ⊆ U := fun x hx => hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : |x - ξ₀| ≤ r := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith)
  have hJc : IsCompact J := isCompact_Icc
  -- the ends of the intervals of heights are bounded
  have hlo : ∀ e, ∃ B, ∀ ξ ∈ J, ‖Q.lo e ξ‖ ≤ B := fun e =>
    hJc.exists_bound_of_continuousOn ((h.smooth_lo e).continuousOn.mono hJU)
  have hhi : ∀ e, ∃ B, ∀ ξ ∈ J, ‖Q.hi e ξ‖ ≤ B := fun e =>
    hJc.exists_bound_of_continuousOn ((h.smooth_hi e).continuousOn.mono hJU)
  choose Blo hBlo using hlo
  choose Bhi hBhi using hhi
  set R : ℝ := ∑ e, (|Blo e| + |Bhi e|) with hR
  have hRt : ∀ ξ ∈ J, ∀ e t, (Q.pic ξ).Alive e t → |t| ≤ R := by
    intro ξ hξ e t ht
    have h1 : |Blo e| + |Bhi e| ≤ R :=
      Finset.single_le_sum (f := fun e => |Blo e| + |Bhi e|) (fun e _ => by positivity)
        (Finset.mem_univ e)
    have h2 := hBlo e ξ hξ
    have h3 := hBhi e ξ hξ
    rw [Real.norm_eq_abs] at h2 h3
    have h4 : Q.lo e ξ < t := ht.1
    have h5 : t < Q.hi e ξ := ht.2
    rw [abs_le]
    constructor
    · have h6 := neg_abs_le (Q.lo e ξ)
      have h7 := le_abs_self (Blo e)
      have h8 := abs_nonneg (Bhi e)
      linarith
    · have h6 := le_abs_self (Q.hi e ξ)
      have h7 := le_abs_self (Bhi e)
      have h8 := abs_nonneg (Blo e)
      linarith
  -- the form of each pair is bounded on the compact band of the common heights
  have hC : ∀ q : Fin Q.c × Fin Q.c, ∃ C, 0 ≤ C ∧ ∀ ξ ∈ J, ∀ t,
      (Q.pic ξ).Alive q.1 t → (Q.pic ξ).Alive q.2 t → ‖(Q.pic ξ).form q t‖ ≤ C := by
    rintro ⟨e, f⟩
    by_cases hef : e = f
    · subst hef
      exact ⟨0, le_rfl, fun ξ _ t _ _ => (norm_eq_zero.2 ((Q.pic ξ).form_self e t)).le⟩
    · set S : Set (ℝ × ℝ) := J ×ˢ Icc (-R) R with hS
      have hSc : IsCompact S := hJc.prod isCompact_Icc
      have hfst : ∀ g : ℝ → ℝ, ContinuousOn g J → ContinuousOn (fun p : ℝ × ℝ => g p.1) S :=
        fun g hg => hg.comp continuousOn_fst fun p hp => hp.1
      have hsnd : ContinuousOn (fun p : ℝ × ℝ => p.2) S := continuousOn_snd
      set K : Set (ℝ × ℝ) :=
        ({p | p ∈ S ∧ Q.lo e p.1 ≤ p.2} ∩ {p | p ∈ S ∧ p.2 ≤ Q.hi e p.1}) ∩
          ({p | p ∈ S ∧ Q.lo f p.1 ≤ p.2} ∩ {p | p ∈ S ∧ p.2 ≤ Q.hi f p.1}) with hK
      have hKcl : IsClosed K :=
        ((hSc.isClosed.isClosed_le (hfst _ ((h.smooth_lo e).continuousOn.mono hJU)) hsnd).inter
          (hSc.isClosed.isClosed_le hsnd (hfst _ ((h.smooth_hi e).continuousOn.mono hJU)))).inter
        ((hSc.isClosed.isClosed_le (hfst _ ((h.smooth_lo f).continuousOn.mono hJU)) hsnd).inter
          (hSc.isClosed.isClosed_le hsnd (hfst _ ((h.smooth_hi f).continuousOn.mono hJU))))
      have hKc : IsCompact K := hSc.of_isClosed_subset hKcl fun p hp => hp.1.1.1
      have hcont : ContinuousOn (fun p : ℝ × ℝ => (Q.pic p.1).form (e, f) p.2) K := by
        rintro ⟨ξ, t⟩ hp
        exact (h.continuousAt_form hef (hJU hp.1.1.1.1) ⟨hp.1.1.2, hp.1.2.2⟩
          ⟨hp.2.1.2, hp.2.2.2⟩).continuousWithinAt
      obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont
      refine ⟨max C 0, le_max_right _ _, fun ξ hξ t h1 h2 =>
        (hC (ξ, t) ?_).trans (le_max_left _ _)⟩
      have hmem : (ξ, t) ∈ S := ⟨hξ, abs_le.1 (hRt ξ hξ e t h1)⟩
      exact ⟨⟨⟨hmem, h1.1.le⟩, hmem, h1.2.le⟩, ⟨hmem, h2.1.le⟩, hmem, h2.2.le⟩
  choose C hC0 hC using hC
  exact ⟨r, hr0, R, C, hC0, hJU, fun ξ hξ q t h1 h2 =>
    ⟨hC q ξ hξ t h1 h2, hRt ξ hξ q.1 t h1⟩⟩

/-- At a height that is not an end level of the picture at a parameter of a regular family, the
form of a pair of edges, extended by zero outside the common heights of its two edges, is
continuous in the parameter at this parameter. -/
theorem IsRegularOn.continuousAt_indicator_form (hU : IsOpen U) (h : Q.IsRegularOn U) {ξ₀ : ℝ}
    (hξ₀ : ξ₀ ∈ U) (q : Fin Q.c × Fin Q.c) {t : ℝ} (hlo : ∀ e, t ≠ Q.lo e ξ₀)
    (hhi : ∀ e, t ≠ Q.hi e ξ₀) :
    ContinuousAt (fun ξ => indicator {s | (Q.pic ξ).Alive q.1 s ∧ (Q.pic ξ).Alive q.2 s}
      ((Q.pic ξ).form q) t) ξ₀ := by
  obtain ⟨e, f⟩ := q
  have hclo : ∀ g, ContinuousAt (Q.lo g) ξ₀ := fun g =>
    (h.smooth_lo g).continuousOn.continuousAt (hU.mem_nhds hξ₀)
  have hchi : ∀ g, ContinuousAt (Q.hi g) ξ₀ := fun g =>
    (h.smooth_hi g).continuousOn.continuousAt (hU.mem_nhds hξ₀)
  -- an edge that does not live at the height `t` at `ξ₀` does not live there nearby
  have hdead : ∀ g, ¬ (Q.pic ξ₀).Alive g t → ∀ᶠ ξ in 𝓝 ξ₀, ¬ (Q.pic ξ).Alive g t := by
    intro g hg
    by_cases h1 : Q.lo g ξ₀ < t
    · have h2 : Q.hi g ξ₀ < t := lt_of_le_of_ne (not_lt.1 fun h3 => hg ⟨h1, h3⟩) (hhi g).symm
      filter_upwards [(hchi g).eventually (gt_mem_nhds h2)] with ξ hξ hal
      exact absurd hal.2 (not_lt.2 (le_of_lt hξ))
    · have h2 : t < Q.lo g ξ₀ := lt_of_le_of_ne (not_lt.1 h1) (hlo g)
      filter_upwards [(hclo g).eventually (lt_mem_nhds h2)] with ξ hξ hal
      exact absurd hal.1 (not_lt.2 (le_of_lt hξ))
  -- an edge that lives at the height `t` at `ξ₀` lives there nearby
  have halive : ∀ g, (Q.pic ξ₀).Alive g t → ∀ᶠ ξ in 𝓝 ξ₀, (Q.pic ξ).Alive g t := by
    intro g hg
    filter_upwards [(hclo g).eventually (gt_mem_nhds hg.1),
      (hchi g).eventually (lt_mem_nhds hg.2)] with ξ h1 h2
    exact ⟨h1, h2⟩
  by_cases hal : (Q.pic ξ₀).Alive e t ∧ (Q.pic ξ₀).Alive f t
  · have hev : (fun ξ => indicator {s | (Q.pic ξ).Alive e s ∧ (Q.pic ξ).Alive f s}
        ((Q.pic ξ).form (e, f)) t) =ᶠ[𝓝 ξ₀] fun ξ => (Q.pic ξ).form (e, f) t := by
      filter_upwards [halive e hal.1, halive f hal.2] with ξ h1 h2
      exact indicator_of_mem (show t ∈ {s | (Q.pic ξ).Alive e s ∧ (Q.pic ξ).Alive f s} from
        ⟨h1, h2⟩) _
    refine ContinuousAt.congr ?_ hev.symm
    by_cases hef : e = f
    · subst hef
      have h0 : (fun ξ => (Q.pic ξ).form (e, e) t) = fun _ => 0 :=
        funext fun ξ => (Q.pic ξ).form_self e t
      rw [h0]
      exact continuousAt_const
    · have hc := h.continuousAt_form hef hξ₀ ⟨hal.1.1.le, hal.1.2.le⟩ ⟨hal.2.1.le, hal.2.2.le⟩
      exact ContinuousAt.comp (f := fun ξ : ℝ => (ξ, t))
        (g := fun p : ℝ × ℝ => (Q.pic p.1).form (e, f) p.2) hc
        (continuousAt_id.prodMk continuousAt_const)
  · have hev : (fun ξ => indicator {s | (Q.pic ξ).Alive e s ∧ (Q.pic ξ).Alive f s}
        ((Q.pic ξ).form (e, f)) t) =ᶠ[𝓝 ξ₀] fun _ => 0 := by
      rcases not_and_or.1 hal with h1 | h1
      · filter_upwards [hdead e h1] with ξ hξ
        exact indicator_of_notMem (fun hm => hξ hm.1) _
      · filter_upwards [hdead f h1] with ξ hξ
        exact indicator_of_notMem (fun hm => hξ hm.2) _
    exact continuousAt_const.congr hev.symm

/-- Along a regular family the integral of a word is continuous in the parameter (no
condition on the order of the end levels). -/
theorem IsRegularOn.continuousOn_wordIntegral (hU : IsOpen U) (h : Q.IsRegularOn U) {m : ℕ}
    (w : Fin m → Fin Q.c × Fin Q.c) :
    ContinuousOn (fun ξ => (Q.pic ξ).wordIntegral w) U := by
  intro ξ₀ hξ₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨r, hr, R, C, hC0, -, hb⟩ := h.exists_form_bound_nhds hU hξ₀
  have hJ : Icc (ξ₀ - r) (ξ₀ + r) ∈ 𝓝 ξ₀ := Icc_mem_nhds (by linarith) (by linarith)
  set box : Set (Fin m → ℝ) := Set.pi univ fun _ => Icc (-R) R with hbox
  show ContinuousAt (fun ξ => ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
    (Q.pic ξ).wordIntegrand w τ) ξ₀
  refine continuousAt_of_dominated (bound := indicator box fun _ => ∏ j, C (w j)) ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hξ₀] with ξ hξ
    exact (h.integrableOn_wordIntegrand hξ w).aestronglyMeasurable
  · filter_upwards [hJ] with ξ hξ
    refine Eventually.of_forall fun τ => ?_
    have hn := Picture.norm_wordIntegrand (Q.pic ξ) w τ
    rw [hn]
    by_cases hal : ∀ j, (Q.pic ξ).Alive (w j).1 (τ j) ∧ (Q.pic ξ).Alive (w j).2 (τ j)
    · have hτ : τ ∈ box := fun j _ => abs_le.1 (hb ξ hξ (w j) (τ j) (hal j).1 (hal j).2).2
      rw [indicator_of_mem hτ]
      refine Finset.prod_le_prod (fun j _ => indicator_nonneg (fun _ _ => norm_nonneg _) _)
        fun j _ => ?_
      rw [indicator_of_mem (show τ j ∈ {t | (Q.pic ξ).Alive (w j).1 t ∧
        (Q.pic ξ).Alive (w j).2 t} from hal j)]
      exact (hb ξ hξ (w j) (τ j) (hal j).1 (hal j).2).1
    · obtain ⟨j, hj⟩ := not_forall.1 hal
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem
        (show τ j ∉ {t | (Q.pic ξ).Alive (w j).1 t ∧ (Q.pic ξ).Alive (w j).2 t} from hj) _)]
      exact indicator_nonneg (fun _ _ => Finset.prod_nonneg fun j _ => hC0 _) _
  · have hboxc : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
    have hboxm : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    exact ((integrableOn_const hboxc.measure_lt_top.ne).integrable_indicator hboxm).restrict
  · refine ae_restrict_of_ae ?_
    have hne : ∀ (j : Fin m) (c : ℝ), ∀ᵐ τ : Fin m → ℝ, τ j ≠ c := by
      intro j c
      have h0 : (volume : Measure (Fin m → ℝ)) {τ | τ j = c} = 0 := by
        rw [volume_pi]
        exact Measure.pi_hyperplane (fun _ : Fin m => (volume : Measure ℝ)) j c
      exact measure_eq_zero_iff_ae_notMem.1 h0
    have hall : ∀ᵐ τ : Fin m → ℝ, ∀ j e, τ j ≠ Q.lo e ξ₀ ∧ τ j ≠ Q.hi e ξ₀ := by
      refine ae_all_iff.2 fun j => ae_all_iff.2 fun e => ?_
      filter_upwards [hne j (Q.lo e ξ₀), hne j (Q.hi e ξ₀)] with τ h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [hall] with τ hτ
    have he : (fun ξ => (Q.pic ξ).wordIntegrand w τ) = fun ξ => ∏ j,
        indicator {t | (Q.pic ξ).Alive (w j).1 t ∧ (Q.pic ξ).Alive (w j).2 t}
          ((Q.pic ξ).form (w j)) (τ j) :=
      funext fun ξ => Picture.wordIntegrand_eq_prod_indicator (Q.pic ξ) w τ
    rw [he]
    exact tendsto_finsetProd _ fun j _ =>
      h.continuousAt_indicator_form hU hξ₀ (w j) (fun e => (hτ j e).1) fun e => (hτ j e).2

end PictureFamily

end Invariance

end Kontsevich

end
