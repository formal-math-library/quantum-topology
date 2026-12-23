/-
Isotopies of two circles in the plane do not nest them.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diagram.SphereDiagrams
import Canon.Lemmas.Topology.CircleWinding

/-!
# Nested circles in the plane

In the plane, the sphere without `∞`, two disjoint circles that lie side by side are not carried to
two nested ones by an isotopy: the winding number of one circle about a point of the other does not
change.  A handleslide of one over the other nests them.

## Main results

* `FloerTheory.CircleMoves.not_isSmoothCircleIsotopy_nested`.
-/

open scoped Manifold ContDiff
open Set FloerAnalysis
open Canon.Models.RiemannSphereOnePoint PlaneCircles SphereDiagrams

noncomputable section

namespace FloerTheory.CircleMoves

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- No homotopy of a loop and a point off it leads from a loop beside the point to a round circle
around it. -/
theorem false_of_homotopy_nested {f g : ℝ × Circle → ℂ} (hf : ContinuousOn f (Icc 0 1 ×ˢ univ))
    (hg : ContinuousOn g (Icc 0 1 ×ˢ univ)) (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v, f (t, u) ≠ g (t, v))
    {ε : ℝ} (h0 : ∀ u v, 0 < ε * (f (0, u) - g (0, v)).re)
    (hinj : Function.Injective fun u => f (1, u)) {R ρ : ℝ} (hρ : ρ < R)
    (hR : (range fun u => f (1, u)) = {ζ : ℂ | ‖ζ‖ = R}) (hg1 : ∀ v, ‖g (1, v)‖ = ρ) : False := by
  have hρ0 : 0 ≤ ρ := hg1 1 ▸ norm_nonneg _
  have hε : ε ≠ 0 := fun e => by simpa [e] using h0 1 1
  have hn : ∀ u, ‖f (1, u)‖ = R := fun u => hR.subset ⟨u, rfl⟩
  have : PathConnectedSpace (Icc (0 : ℝ) 2) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 2).isPathConnected ⟨0, by simp⟩)
  have hm : ∀ t : Icc (0 : ℝ) 2, min (t : ℝ) 1 ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_min t.2.1 zero_le_one, min_le_right _ _⟩
  -- first the homotopy, then the point moves to the centre
  refine Circle.false_of_homotopy_punctured (X := Icc (0 : ℝ) 2) (a := ⟨0, by simp⟩)
    (b := ⟨2, by simp⟩) (R := |ε| * R)
    (G := fun p => (ε : ℂ) * (f (min (p.1 : ℝ) 1, p.2) -
      ((1 - max ((p.1 : ℝ) - 1) 0 : ℝ) : ℂ) * g (min (p.1 : ℝ) 1, 1))) ?_ ?_ ?_ ?_ ?_ ?_
  · refine continuous_const.mul (Continuous.sub ?_ (Continuous.mul (by fun_prop) ?_))
    · exact hf.comp_continuous (by fun_prop) fun p => ⟨hm _, trivial⟩
    · exact hg.comp_continuous (by fun_prop) fun p => ⟨hm _, trivial⟩
  · rintro ⟨t, u⟩
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 hε) (sub_ne_zero.2 ?_)
    rcases le_total (t : ℝ) 1 with ht | ht
    · rw [max_eq_right (by linarith), min_eq_left ht]
      simpa using h t ⟨t.2.1, ht⟩ u 1
    · rw [min_eq_right ht, max_eq_left (by linarith)]
      intro e
      have h2 := congrArg norm e
      rw [hn, norm_mul, hg1, Complex.norm_real, Real.norm_eq_abs] at h2
      have h3 : |1 - ((t : ℝ) - 1)| ≤ 1 := abs_le.2 ⟨by linarith [t.2.2], by linarith⟩
      nlinarith
  · intro u
    have : min (0 : ℝ) 1 = 0 := by norm_num
    have h2 : max ((0 : ℝ) - 1) 0 = 0 := by norm_num
    simpa [this, h2] using h0 u 1
  · exact mul_pos (abs_pos.2 hε) (hρ0.trans_lt hρ)
  · intro u v e
    have : min (2 : ℝ) 1 = 1 := by norm_num
    simpa [this, hε, hinj.eq_iff] using e
  · have h1 : min (2 : ℝ) 1 = 1 := by norm_num
    have h2 : (1 : ℝ) - max ((2 : ℝ) - 1) 0 = 0 := by norm_num
    simp only [h1, h2, Complex.ofReal_zero, zero_mul, sub_zero]
    ext ζ
    constructor
    · rintro ⟨u, rfl⟩
      show ‖(ε : ℂ) * f (1, u)‖ = _
      rw [norm_mul, hn, Complex.norm_real, Real.norm_eq_abs]
    · intro hζ
      have hζ' : ‖ζ‖ = |ε| * R := hζ
      obtain ⟨u, hu⟩ := hR.superset (show ζ / ε ∈ {ζ : ℂ | ‖ζ‖ = R} by
        rw [mem_ofPred_eq, norm_div, hζ', Complex.norm_real, Real.norm_eq_abs,
          mul_div_cancel_left₀ _ (abs_pos.2 hε).ne'])
      exact ⟨u, by
        show (ε : ℂ) * f (1, u) = ζ
        rw [show f (1, u) = ζ / ε from hu, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hε)]⟩

/-- **Circles side by side are not isotopic to nested ones** in the plane. -/
theorem not_isSmoothCircleIsotopy_nested :
    ¬ IsSmoothCircleIsotopy {(OnePoint.infty : OnePoint ℂ)} slideLower
      ![planeCircle 0 (1 / 4), planeCircle 0 1] := by
  rintro ⟨F, hF, h0, h1, ht⟩
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  -- the circles in the plane
  let f : Fin 2 → ℝ × Circle → ℂ := fun i p => chartZero (F i p)
  have hfin : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, F i (t, u) ≠ OnePoint.infty := fun i t h u e =>
    disjoint_left.1 ((ht t h).1 i).2 ⟨u, rfl⟩ e
  have hsrc : ∀ {p : OnePoint ℂ}, p ≠ OnePoint.infty → p ∈ chartZero.source := fun hp => by
    rw [chartZero_source]
    exact OnePoint.ne_infty_iff_exists.1 hp
  have hfF : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, ((f i (t, u) : ℂ) : OnePoint ℂ) = F i (t, u) :=
    fun i t h u => by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hfin i t h u)
      show ((chartZero (F i (t, u)) : ℂ) : OnePoint ℂ) = _
      rw [← hz, chartZero_coe]
  have hfc : ∀ i, ContinuousOn (f i) (Icc 0 1 ×ˢ univ) := fun i =>
    chartZero.continuousOn.comp (hF i).continuous.continuousOn fun p hp =>
      hsrc (hfin i p.1 hp.1 p.2)
  have hdis : ∀ {i j}, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v, f i (t, u) ≠ f j (t, v) :=
    fun hij t h u v e => disjoint_left.1 ((ht t h).2 hij) ⟨u, rfl⟩
      ⟨v, (hfF _ t h v).symm.trans ((congrArg _ e.symm).trans (hfF _ t h u))⟩
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- the larger circle at the end, and the other one
  obtain ⟨j, hj⟩ := h1.superset ⟨1, rfl⟩
  have hR : (range fun u => f j (1, u)) = {ζ : ℂ | ‖ζ‖ = 1} := by
    ext ζ
    refine Iff.trans ⟨?_, ?_⟩ ((Set.ext_iff.1 hj ζ).trans
      ((coe_mem_range_planeCircle one_pos).trans (by rw [sub_zero]; rfl)))
    · rintro ⟨u, hu⟩
      exact ⟨u, (hfF j 1 I1 u).symm.trans (congrArg _ hu)⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, OnePoint.coe_injective ((hfF j 1 I1 u).trans hu)⟩
  obtain ⟨i, hij⟩ : ∃ i : Fin 2, i ≠ j := exists_ne j
  -- the centres and radii at the two ends
  have hnorm : ∀ (k : Fin 2) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ (c : ℂ) (r : ℝ), 0 < r →
      (range fun u => F k (t, u)) = range (planeCircle c r) → ∀ u, ‖f k (t, u) - c‖ = r :=
    fun k t h c r hr e u => (coe_mem_range_planeCircle hr).1 (hfF k t h u ▸ e.subset ⟨u, rfl⟩)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (range fun u => F i (t, u)) ≠ range fun u => F j (t, u) :=
    fun t h e => by
      have hd : Disjoint (range fun u => F i (t, u)) (range fun u => F j (t, u)) := (ht t h).2 hij
      rw [e, disjoint_self] at hd
      exact (range_nonempty _).ne_empty hd
  have hi1 : ∀ v, ‖f i (1, v)‖ = 1 / 4 := by
    obtain ⟨k, hk⟩ := h1.subset ⟨i, rfl⟩
    fin_cases k
    · simpa using hnorm i 1 I1 0 _ h4 hk.symm
    · exact absurd (hk.symm.trans hj.symm) (hne 1 I1)
  obtain ⟨k, hk⟩ := h0.subset ⟨i, rfl⟩
  obtain ⟨l, hl⟩ := h0.subset ⟨j, rfl⟩
  have hre : ∀ {w c : ℂ}, ‖w - c‖ = 1 / 4 → |w.re - c.re| ≤ 1 / 4 := fun {w c} h => by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h.le
  have key : ∀ ε : ℝ, (∀ u v, 0 < ε * (f j (0, u) - f i (0, v)).re) → False := fun ε h =>
    false_of_homotopy_nested (hfc j) (hfc i) (hdis hij.symm) h (fun u v e =>
      ((ht 1 I1).1 j).1.isEmbedding.injective ((hfF j 1 I1 u).symm.trans ((congrArg _ e).trans
        (hfF j 1 I1 v)))) (by norm_num : (1 / 4 : ℝ) < 1) hR hi1
  fin_cases k <;> fin_cases l
  · exact hne 0 I0 (hk.symm.trans hl)
  · refine key 1 fun u v => ?_
    have a := abs_le.1 (hre (hnorm j 0 I0 1 _ h4 hl.symm u))
    have b := abs_le.1 (hre (hnorm i 0 I0 0 _ h4 hk.symm v))
    simp only [Complex.one_re, Complex.zero_re, Complex.sub_re] at a b ⊢
    linarith
  · refine key (-1) fun u v => ?_
    have a := abs_le.1 (hre (hnorm j 0 I0 0 _ h4 hl.symm u))
    have b := abs_le.1 (hre (hnorm i 0 I0 1 _ h4 hk.symm v))
    simp only [Complex.one_re, Complex.zero_re, Complex.sub_re] at a b ⊢
    linarith
  · exact hne 0 I0 (hk.symm.trans hl)

end FloerTheory.CircleMoves

end
