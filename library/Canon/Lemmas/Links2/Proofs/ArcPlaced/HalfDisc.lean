import Canon.Lemmas.FloerAnalysis.MOV.NormalChart
import Canon.Lemmas.Manifold3.PushedArc

/-!
# The half disc of a normal chart

A normal chart of an arc in a side of a surface reads the side as the lower half space and the arc
as a fixed profile below a segment.  The region between the segment and the profile is an embedded
half disc, so the arc is an arc of the surface pushed into the side.
-/

open Set FloerAnalysis.MOV
open scoped Manifold ContDiff

namespace Published2.Links.ArcPlaced

/-- The factor by which the chord of the half disc at height `b` is stretched to the chord of the
region above the profile at depth `5 * b`. -/
noncomputable def chordFactor (b : ℝ) : ℝ :=
  3 / 5 * capStretch (4 - 5 * max b (4 / 5)) *
    √(5 * (5 * max b (4 / 5) - 3) / (1 + max b (4 / 5))) / √(1 - min b (4 / 5) ^ 2)

theorem capStretch_zero : capStretch 0 = 1 := by
  have h : Real.smoothTransition (9 / 5 - 16 / 5 * (0 : ℝ) ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  rw [capStretch, h]
  norm_num

theorem chordFactor_of_le {b : ℝ} (hb : b ≤ 4 / 5) : chordFactor b = 1 / √(1 - b ^ 2) := by
  have h : √(5 * (5 * (4 / 5 : ℝ) - 3) / (1 + 4 / 5)) = 5 / 3 := by
    rw [show (5 * (5 * (4 / 5 : ℝ) - 3) / (1 + 4 / 5)) = (5 / 3) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [chordFactor, max_eq_right hb, min_eq_left hb, h,
    show (4 : ℝ) - 5 * (4 / 5) = 0 by norm_num, capStretch_zero]
  norm_num

theorem chordFactor_of_ge {b : ℝ} (hb : 4 / 5 ≤ b) :
    chordFactor b = capStretch (4 - 5 * b) * √(5 * (5 * b - 3) / (1 + b)) := by
  have h : √(1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show 1 - (4 / 5 : ℝ) ^ 2 = (3 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [chordFactor, max_eq_left hb, min_eq_right hb, h]
  ring

theorem chordFactor_pos {b : ℝ} (hb : 0 ≤ b) : 0 < chordFactor b := by
  rcases le_total b (4 / 5) with h | h
  · rw [chordFactor_of_le h]
    exact one_div_pos.2 (Real.sqrt_pos.2 (by nlinarith))
  · rw [chordFactor_of_ge h]
    exact mul_pos (capStretch_pos _) (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith)))

theorem continuousOn_chordFactor : ContinuousOn chordFactor {b | 0 ≤ b} := by
  have h1 : Continuous fun b : ℝ => max b (4 / 5) := by fun_prop
  refine ContinuousOn.div (Continuous.continuousOn ?_) (Continuous.continuousOn (by fun_prop))
    fun b hb => (Real.sqrt_pos.2 ?_).ne'
  · refine (continuous_const.mul (continuous_capStretch.comp (by fun_prop))).mul
      (Continuous.sqrt (Continuous.div (by fun_prop) (by fun_prop) fun b => ?_))
    have := le_max_right b (4 / 5)
    linarith
  · have h2 : 0 ≤ min b (4 / 5) := le_min hb (by norm_num)
    have h3 := min_le_right b (4 / 5)
    nlinarith

/-- The point of the region above the profile that corresponds to a point of the half disc. -/
noncomputable def regionPoint (u : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u.re * chordFactor u.im, 0, -5 * u.im]

/-- The round side of the half disc goes to the profile. -/
theorem image_regionPoint : regionPoint '' {u | ‖u‖ = 1 ∧ 0 ≤ u.im} = arcProfile := by
  have hsq {b : ℝ} (h : 4 / 5 ≤ b) : √(5 * (5 * b - 3) / (1 + b)) ^ 2 = 5 * (5 * b - 3) / (1 + b) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  apply Subset.antisymm
  · rintro _ ⟨u, ⟨hu, hb⟩, rfl⟩
    have hu := (Manifold3.norm_eq_one_iff_sq u).1 hu
    rcases le_total u.im (4 / 5) with h | h
    · refine ⟨rfl, .inl ⟨?_, ?_⟩⟩
      · have ha : u.re ≠ 0 := fun ha => by rw [ha] at hu; nlinarith
        change |u.re * chordFactor u.im| = 1
        rw [chordFactor_of_le h, show 1 - u.im ^ 2 = u.re ^ 2 by linarith, Real.sqrt_sq_eq_abs,
          abs_mul, abs_div, abs_abs, abs_one, mul_one_div_cancel (abs_pos.2 ha).ne']
      · change -5 * u.im ∈ Icc (-4 : ℝ) 0
        constructor <;> linarith
    · refine ⟨rfl, .inr ⟨?_, ?_⟩⟩
      · change -5 * u.im ≤ -4
        linarith
      · change (u.re * chordFactor u.im / capStretch (-5 * u.im + 4)) ^ 2 + (-5 * u.im + 4) ^ 2 = 1
        have hc := (capStretch_pos (4 - 5 * u.im)).ne'
        have h1 : 1 + u.im ≠ 0 := by linarith
        rw [chordFactor_of_ge h, show -5 * u.im + 4 = 4 - 5 * u.im by ring, div_pow, mul_pow,
          mul_pow, hsq h, show u.re ^ 2 = (1 - u.im) * (1 + u.im) by linarith]
        generalize capStretch (4 - 5 * u.im) = c at hc ⊢
        field_simp
        ring
  · rintro q ⟨h1, ⟨h0, h2⟩ | ⟨h2, h3⟩⟩
    · have hb : 0 ≤ -q 2 / 5 := by linarith [h2.2]
      have hb' : -q 2 / 5 ≤ 4 / 5 := by linarith [h2.1]
      have hs : 0 < √(1 - (-q 2 / 5) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
      refine ⟨⟨q 0 * √(1 - (-q 2 / 5) ^ 2), -q 2 / 5⟩, ⟨?_, hb⟩, ?_⟩
      · rw [Manifold3.norm_eq_one_iff_sq, mul_pow, Real.sq_sqrt (by nlinarith), ← sq_abs, h0]
        ring
      · ext i
        fin_cases i
        · change q 0 * √(1 - (-q 2 / 5) ^ 2) * chordFactor (-q 2 / 5) = q 0
          rw [chordFactor_of_le hb', mul_assoc, mul_one_div_cancel hs.ne', mul_one]
        · exact h1.symm
        · change -5 * (-q 2 / 5) = q 2
          ring
    · have hb : 4 / 5 ≤ -q 2 / 5 := by linarith
      have hp := chordFactor_pos (b := -q 2 / 5) (by linarith)
      refine ⟨⟨q 0 / chordFactor (-q 2 / 5), -q 2 / 5⟩, ⟨?_, by linarith⟩, ?_⟩
      · rw [Manifold3.norm_eq_one_iff_sq]
        change (q 0 / chordFactor (-q 2 / 5)) ^ 2 + (-q 2 / 5) ^ 2 = 1
        obtain ⟨b, hqb⟩ : ∃ b, b = -q 2 / 5 := ⟨_, rfl⟩
        rw [← hqb] at hb hp ⊢
        have hc := (capStretch_pos (4 - 5 * b)).ne'
        rw [show q 2 = -5 * b by rw [hqb]; ring, show -5 * b + 4 = 4 - 5 * b by ring, div_pow] at h3
        rw [chordFactor_of_ge hb, div_pow, mul_pow, hsq hb]
        generalize capStretch (4 - 5 * b) = c at h3 hc ⊢
        have h4 : q 0 ^ 2 = c ^ 2 * (1 - (4 - 5 * b) ^ 2) := by
          rw [← h3]
          field_simp
          ring
        have h5 : 1 + b ≠ 0 := by linarith
        have h6 : 5 * b - 3 ≠ 0 := by linarith
        rw [h4]
        field_simp
        ring
      · ext i
        fin_cases i
        · exact div_mul_cancel₀ _ hp.ne'
        · exact h1.symm
        · change -5 * (-q 2 / 5) = q 2
          ring

/-- The straight side of the half disc goes to the segment. -/
theorem regionPoint_of_im_eq_zero {u : ℂ} (hu : u.im = 0) : regionPoint u = !₂[u.re, 0, 0] := by
  have h : chordFactor 0 = 1 := by
    rw [chordFactor_of_le (by norm_num)]
    norm_num
  rw [regionPoint, hu, h]
  norm_num

theorem continuousOn_regionPoint : ContinuousOn regionPoint {u | 0 ≤ u.im} := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.continuousOn.mul
      (continuousOn_chordFactor.comp Complex.continuous_im.continuousOn fun u hu => hu)
  · exact continuousOn_const
  · exact (continuous_const.mul Complex.continuous_im).continuousOn

theorem injOn_regionPoint : InjOn regionPoint {u | 0 ≤ u.im} := by
  intro u hu v hv h
  have h2 : -5 * u.im = -5 * v.im := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
  have h0 : u.re * chordFactor u.im = v.re * chordFactor v.im :=
    congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have him : u.im = v.im := by linarith
  rw [him] at h0
  exact Complex.ext (mul_right_cancel₀ (chordFactor_pos hv).ne' h0) him

/-- In a normal chart the points not in the interior of the side are the upper half space. -/
theorem notMem_interior_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type*} {c : S × ℝ → M} {A : Set M}
    {σ : EuclideanSpace ℝ (Fin 2) → S} {η : ℝ} {a : Set M} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsNormalChart c A σ η a ψ) (q : EuclideanSpace ℝ (Fin 3)) :
    ψ q ∈ (interior A)ᶜ ↔ 0 ≤ q 2 := by
  refine ⟨fun hq => not_lt.1 fun hlt => hq (h.mem_interior hlt), fun hq hm => ?_⟩
  have hc : Continuous fun t : ℝ => ψ (q + t • EuclideanSpace.single 2 1) :=
    h.contMDiff.continuous.comp (by fun_prop)
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), ψ (q + t • EuclideanSpace.single 2 1) ∈ A :=
    nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.1 hm))
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have := (h.mem_iff _).1 ht
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
    mul_one] at this
  linarith [show 0 < t from ht0]

/-- **The half disc of a normal chart**: an arc with a normal chart in a side of a surface is an arc
of the surface, the shadow of the chart, pushed into the side within the chart. -/
theorem isPushedArc_of_isNormalChart {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type*} {c : S × ℝ → M} {A C : Set M}
    {σ : EuclideanSpace ℝ (Fin 2) → S} {η : ℝ} {a : Set M} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsNormalChart c A σ η a ψ) (hC : ∀ x ∈ Icc (-1 : ℝ) 1, c (σ !₂[x, 0], 0) ∉ C) :
    Manifold3.IsPushedArc (A ∩ range ψ) (interior A)ᶜ C (c (σ !₂[-1, 0], 0)) (c (σ !₂[1, 0], 0))
      a := by
  have hseg {u : ℂ} (hu : u.im = 0) (h1 : |u.re| ≤ 1) :
      ψ (regionPoint u) = c (σ !₂[u.re, 0], 0) := by
    rw [regionPoint_of_im_eq_zero hu]
    exact h.eq_box _ (lt_of_le_of_lt h1 (by linarith [h.eta_pos])) (by simpa using h.eta_pos)
      (by simpa using h.eta_pos)
  obtain ⟨g, hg, -⟩ := h.exists_leftInverse
  refine ⟨ψ ∘ regionPoint, ?_, ?_, ?_, fun u hu => ?_, ?_, ?_, ?_, fun u hu h0 => ?_⟩
  · exact h.contMDiff.continuous.comp_continuousOn (continuousOn_regionPoint.mono fun u hu => hu.2)
  · exact (Function.LeftInverse.injective hg).comp_injOn (injOn_regionPoint.mono fun u hu => hu.2)
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨(h.mem_iff _).2 ?_, mem_range_self _⟩
    change -5 * u.im ≤ 0
    linarith [hu.2]
  · refine (notMem_interior_iff h _).trans ?_
    change 0 ≤ -5 * u.im ↔ _
    exact ⟨fun h => le_antisymm (by linarith) hu.2, fun h => by rw [h]; norm_num⟩
  · simpa using hseg (u := -1) (by simp) (by simp)
  · simpa using hseg (u := 1) (by simp) (by simp)
  · rw [image_comp, image_regionPoint, h.image_eq]
  · have h1 := (Complex.abs_re_le_norm u).trans hu.1
    rw [Function.comp_apply, hseg h0 h1]
    exact hC _ (abs_le.1 h1)

end Published2.Links.ArcPlaced
