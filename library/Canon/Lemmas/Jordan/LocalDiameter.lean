/-
A Jordan curve can be made straight near one of its points.
-/
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.PuncturedSphere
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Jordan curves that are straight in a small disc

A homeomorphism of the plane that moves only points of a given open set makes a Jordan curve that
meets the open set a diameter of some small disc.

## Main results

* `Jordan.IsJordanCurve.exists_homeomorph_diameter`: the homeomorphism.
-/

open Set Metric Filter Topology

namespace Jordan

/-- Walking along an arc from a point off a closed disc into the disc, one meets the disc for the
first time in a point of the bounding circle. -/
theorem IsArc.exists_first_mem_sphere {A : Set ℂ} {p q c : ℂ} {r : ℝ} (hA : IsArc A p q)
    (hp : p ∉ closedBall c r) (hq : q ∈ closedBall c r) :
    ∃ d ∈ sphere c r, ∃ A' ⊆ A, IsArc A' p d ∧ A' ∩ closedBall c r = {d} := by
  obtain ⟨d, hd, h | ⟨A', hA'A, hA', hint⟩⟩ :=
    hA.exists_first_mem (F := closedBall c r) isClosed_closedBall ⟨q, hA.right_mem, hq⟩
  · exact absurd (h ▸ hd.2) hp
  · refine ⟨d, le_antisymm hd.2 (not_lt.1 fun hlt => ?_), A', hA'A, hA', hint⟩
    obtain ⟨z, hz, hzA, hzd⟩ := mem_closure_iff.1 hA'.right_mem_closure_diff (ball c r) isOpen_ball
      (mem_ball.2 hlt)
    have : z ∈ A' ∩ closedBall c r := ⟨hzA, ball_subset_closedBall hz⟩
    rw [hint] at this
    exact hzd (Or.inr this)

/-- A segment between two points of a circle is a diameter of a small disc about its middle: the
disc lies in the given one, and in the coordinate `w` of the small disc the segment is the real
line. -/
theorem exists_diameter_of_mem_sphere {c d₁ d₂ : ℂ} {r : ℝ} (h₁ : d₁ ∈ sphere c r)
    (h₂ : d₂ ∈ sphere c r) (hne : d₁ ≠ d₂) :
    ∃ m a : ℂ, a ≠ 0 ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
      m + a * w ∈ ball c r ∧ (m + a * w ∈ segment ℝ d₁ d₂ ↔ w.im = 0) := by
  have hm : (1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂ ∈ ball c r :=
    combo_mem_ball_of_ne (mem_closedBall.2 h₁.le) (mem_closedBall.2 h₂.le) hne (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball _ hm
  set m := (1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂ with hmdef
  have hd : 0 < ‖d₂ - d₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  set s : ℝ := min (1 / 2) (ε / 2 / ‖d₂ - d₁‖) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s * ‖d₂ - d₁‖ ≤ ε / 2 := by
    have := min_le_right (1 / 2) (ε / 2 / ‖d₂ - d₁‖)
    rw [← hs] at this
    exact (le_div_iff₀ hd).1 this
  have hne' : (s : ℂ) * (d₂ - d₁) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hs0.ne') (sub_ne_zero.2 hne.symm)
  refine ⟨m, s * (d₂ - d₁), hne', fun w hw => ⟨hsub ?_, ?_⟩⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs0.le]
    calc s * ‖d₂ - d₁‖ * ‖w‖ ≤ ε / 2 * 1 :=
          mul_le_mul hs2 hw (norm_nonneg _) (by positivity)
      _ < ε := by linarith
  · have hmm : m = d₁ + (1 / 2 : ℂ) * (d₂ - d₁) := by
      rw [hmdef, Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    simp only [segment_eq_image', mem_image, Complex.real_smul]
    constructor
    · rintro ⟨t, -, ht⟩
      have h : (d₂ - d₁) * ((s : ℂ) * w) = (d₂ - d₁) * ((t - 1 / 2 : ℝ) : ℂ) := by
        rw [hmm] at ht
        push_cast
        linear_combination -ht
      have h' := congrArg Complex.im (mul_left_cancel₀ (sub_ne_zero.2 hne.symm) h)
      rw [Complex.im_ofReal_mul, Complex.ofReal_im] at h'
      exact (mul_eq_zero.1 h').resolve_left hs0.ne'
    · intro hw0
      have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hw0)
      have hwabs : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw
      refine ⟨1 / 2 + s * w.re, ⟨?_, ?_⟩, ?_⟩
      · nlinarith [abs_le.1 hwabs]
      · nlinarith [abs_le.1 hwabs]
      · rw [hmm]
        conv_rhs => rw [hwr]
        push_cast
        ring

/-- If a Jordan curve is a diameter of a disc, the two open halves of the disc lie on different
sides of it. -/
theorem IsJordanCurve.sides_of_diameter {J : Set ℂ} (hJ : IsJordanCurve J) {m a : ℂ} (ha : a ≠ 0)
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → (m + a * w ∈ J ↔ w.im = 0)) :
    ∃ b : ℂ, (b = a ∨ b = -a) ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
      (0 < w.im → m + b * w ∈ inside J) ∧ (w.im < 0 → m + b * w ∈ outside J) := by
  have hc : Continuous fun w : ℂ => m + a * w := by fun_prop
  -- each half is connected and misses the curve
  have hup : IsPreconnected ((fun w : ℂ => m + a * w) '' {w : ℂ | ‖w‖ ≤ 1 ∧ 0 < w.im}) := by
    refine (Convex.isPreconnected ?_).image _ hc.continuousOn
    have : {w : ℂ | ‖w‖ ≤ 1 ∧ 0 < w.im} = closedBall 0 1 ∩ {w | 0 < w.im} := by ext; simp
    rw [this]
    exact (convex_closedBall _ _).inter (convex_halfSpace_im_gt 0)
  have hlo : IsPreconnected ((fun w : ℂ => m + a * w) '' {w : ℂ | ‖w‖ ≤ 1 ∧ w.im < 0}) := by
    refine (Convex.isPreconnected ?_).image _ hc.continuousOn
    have : {w : ℂ | ‖w‖ ≤ 1 ∧ w.im < 0} = closedBall 0 1 ∩ {w | w.im < 0} := by ext; simp
    rw [this]
    exact (convex_closedBall _ _).inter (convex_halfSpace_im_lt 0)
  have hupd : Disjoint ((fun w : ℂ => m + a * w) '' {w : ℂ | ‖w‖ ≤ 1 ∧ 0 < w.im}) J := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hwJ
    exact hw.2.ne' ((h w hw.1).1 hwJ)
  have hlod : Disjoint ((fun w : ℂ => m + a * w) '' {w : ℂ | ‖w‖ ≤ 1 ∧ w.im < 0}) J := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hwJ
    exact hw.2.ne ((h w hw.1).1 hwJ)
  -- the two points on the axis
  have hI : ‖Complex.I‖ ≤ 1 := by simp
  have hI' : ‖-Complex.I‖ ≤ 1 := by simp
  have hIup : Complex.I ∈ {w : ℂ | ‖w‖ ≤ 1 ∧ 0 < w.im} := ⟨hI, by simp⟩
  have hIlo : -Complex.I ∈ {w : ℂ | ‖w‖ ≤ 1 ∧ w.im < 0} := ⟨hI', by simp⟩
  -- both sides of the curve come near its point `m`
  have hmJ : m ∈ J := by simpa using (h 0 (by simp)).2 rfl
  have hopen : IsOpen ((fun w : ℂ => m + a * w) '' ball 0 1) := by
    have : (fun w : ℂ => m + a * w) = ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addLeft m)) :=
      rfl
    rw [this]
    exact (Homeomorph.isOpenMap _) _ isOpen_ball
  have hm0 : m ∈ (fun w : ℂ => m + a * w) '' ball 0 1 := ⟨0, by simp, by simp⟩
  obtain ⟨_, ⟨w₁, hw₁, rfl⟩, hin⟩ := mem_closure_iff.1
    (frontier_subset_closure (hJ.frontier_inside.symm ▸ hmJ)) _ hopen hm0
  obtain ⟨_, ⟨w₂, hw₂, rfl⟩, hout⟩ := mem_closure_iff.1
    (frontier_subset_closure (hJ.frontier_outside.symm ▸ hmJ)) _ hopen hm0
  have hw₁' : ‖w₁‖ ≤ 1 := (mem_ball_zero_iff.1 hw₁).le
  have hw₂' : ‖w₂‖ ≤ 1 := (mem_ball_zero_iff.1 hw₂).le
  have h₁ : w₁.im ≠ 0 := fun h0 => hin.1 ((h w₁ hw₁').2 h0)
  have h₂ : w₂.im ≠ 0 := fun h0 => hout.1 ((h w₂ hw₂').2 h0)
  have hdisj := disjoint_left.1 (disjoint_inside_outside J)
  rcases lt_or_gt_of_ne h₁ with h₁ | h₁ <;> rcases lt_or_gt_of_ne h₂ with h₂ | h₂
  · have := subset_inside_of_isPreconnected hlo hlod ⟨w₁, ⟨hw₁', h₁⟩, rfl⟩ hin
    exact absurd hout (hdisj (this ⟨w₂, ⟨hw₂', h₂⟩, rfl⟩))
  · refine ⟨-a, Or.inr rfl, fun w hw => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · exact subset_inside_of_isPreconnected hlo hlod ⟨w₁, ⟨hw₁', h₁⟩, rfl⟩ hin
        ⟨-w, ⟨by simpa using hw, by simpa using h0⟩, by ring⟩
    · exact subset_outside_of_isPreconnected hup hupd ⟨w₂, ⟨hw₂', h₂⟩, rfl⟩ hout
        ⟨-w, ⟨by simpa using hw, by simpa using h0⟩, by ring⟩
  · refine ⟨a, Or.inl rfl, fun w hw => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · exact subset_inside_of_isPreconnected hup hupd ⟨w₁, ⟨hw₁', h₁⟩, rfl⟩ hin ⟨w, ⟨hw, h0⟩, rfl⟩
    · exact subset_outside_of_isPreconnected hlo hlod ⟨w₂, ⟨hw₂', h₂⟩, rfl⟩ hout ⟨w, ⟨hw, h0⟩, rfl⟩
  · have := subset_inside_of_isPreconnected hup hupd ⟨w₁, ⟨hw₁', h₁⟩, rfl⟩ hin
    exact absurd hout (hdisj (this ⟨w₂, ⟨hw₂', h₂⟩, rfl⟩))

/-- The real diameter of the closed unit disc. -/
theorem mem_segment_neg_one_one (w : ℂ) : w ∈ segment ℝ (-1 : ℂ) 1 ↔ w.im = 0 ∧ ‖w‖ ≤ 1 := by
  simp only [segment_eq_image', mem_image, Complex.real_smul]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h : (-1 : ℂ) + (t : ℂ) * (1 - -1) = ((2 * t - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.ofReal_im, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨rfl, by linarith [ht.1], by linarith [ht.2]⟩
  · rintro ⟨h0, h1⟩
    have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h0)
    have hwabs := abs_le.1 ((Complex.abs_re_le_norm w).trans h1)
    refine ⟨(w.re + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    conv_rhs => rw [hwr]
    push_cast
    ring

/-- **A Jordan curve can be made straight near one of its points.** If a Jordan curve `J` meets an
open set `V`, a homeomorphism `Ω` of the plane that moves only points of `V` carries it to a curve
that is a diameter of a disc in `V`: in the coordinate `w` of this disc the curve is the real line,
the upper half lies inside the curve and the lower half outside. -/
theorem IsJordanCurve.exists_homeomorph_diameter {J V : Set ℂ} (hJ : IsJordanCurve J)
    (hV : IsOpen V) (hJV : (J ∩ V).Nonempty) :
    ∃ (Ω : ℂ ≃ₜ ℂ) (m a : ℂ), a ≠ 0 ∧ (∀ z ∉ V, Ω z = z) ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
      m + a * w ∈ V ∧ (m + a * w ∈ Ω '' J ↔ w.im = 0) ∧
        (0 < w.im → m + a * w ∈ inside (Ω '' J)) ∧ (w.im < 0 → m + a * w ∈ outside (Ω '' J)) := by
  obtain ⟨z, hzJ, hzV⟩ := hJV
  obtain ⟨φ, hφ, hφ0, hφV, hφJ⟩ := hJ.exists_product_chart hzJ hV hzV
  -- the chart as a map of the plane
  set f : ℂ → ℂ := fun w => φ (w.re, w.im) with hf
  have hfo : IsOpenEmbedding f := hφ.comp Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding
  have hfc : Continuous f := hfo.continuous
  have hfi : Function.Injective f := hfo.injective
  have hf0 : f 0 = z := hφ0
  have hfV : ∀ w, f w ∈ V := fun w => hφV (mem_range_self _)
  have hfJ : ∀ w, f w ∈ J ↔ w.im = 0 := fun w => hφJ _
  -- the curve about the point, and the part of `J` that cuts it
  set C : Set ℂ := f '' sphere 0 1 with hC
  have hCJ : IsJordanCurve C := by
    refine ⟨fun ζ : Circle => f ζ, hfc.comp continuous_subtype_val,
      fun ζ ζ' h => Circle.coe_injective (hfi h), ?_⟩
    rw [hC, ← range_coe_circle, ← range_comp]
    rfl
  have hCin : inside C = f '' ball 0 1 := inside_image_sphere hfc.continuousOn hfi.injOn
  have hCV : inside C ⊆ V := by
    rw [hCin]
    rintro _ ⟨w, -, rfl⟩
    exact hfV w
  have hseg := mem_segment_neg_one_one
  have hhalf : ∀ w : ℂ, w ∈ segment ℝ (-1 : ℂ) 0 → w ∈ segment ℝ (1 : ℂ) 0 → w = 0 := by
    intro w h h'
    simp only [segment_eq_image', mem_image, Complex.real_smul] at h h'
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨t', ht', h⟩ := h'
    have h1 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.neg_re, Complex.sub_re, Complex.zero_re, zero_mul, sub_zero] at h1
    have : t = 1 := by linarith [ht.2, ht'.2]
    simp [this]
  have hab : f (-1) ≠ f 1 := fun h => by
    have := congrArg Complex.re (hfi h)
    norm_num at this
  have hmono : ∀ {x : ℂ}, x ∈ segment ℝ (-1 : ℂ) 1 → segment ℝ x 0 ⊆ segment ℝ (-1 : ℂ) 1 :=
    fun hx => (convex_segment _ _).segment_subset hx ((hseg 0).2 (by simp))
  have hα : IsArc (f '' segment ℝ (-1) 1) (f (-1)) (f 1) :=
    (isArc_segment fun h => hab (congrArg f h)).image hfc.continuousOn hfi.injOn
  have hαsub : f '' segment ℝ (-1) 1 ⊆ inside C ∪ {f (-1), f 1} := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨h0, h1⟩ := (hseg w).1 hw
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl (hCin ▸ mem_image_of_mem f (mem_ball_zero_iff.2 h1))
    · have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h0)
      rw [hwr, Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at h1
      rcases h1 with h1 | h1
      · exact Or.inr (Or.inr (by rw [hwr, h1]; simp))
      · exact Or.inr (Or.inl (by rw [hwr, h1]; simp))
  obtain ⟨C₁, C₂, hC₁, hC₂, hun, hint⟩ := hCJ.exists_arcs (p := f (-1)) (q := f 1)
    (mem_image_of_mem f (by simp)) (mem_image_of_mem f (by simp)) hab
  have hcut : IsCut C C₁ C₂ (f '' segment ℝ (-1) 1) (f (-1)) (f 1) :=
    ⟨hCJ, hC₁, hC₂, hun, hint, hα, hαsub⟩
  -- a disc about the point, and the first points of the two halves of the arc on it
  have hzC : z ∈ inside C := hCin ▸ ⟨0, by simp, hf0⟩
  obtain ⟨r, hr, hrC⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hCJ.isOpen_inside.mem_nhds hzC)
  have hend : ∀ x : ℂ, ‖x‖ = 1 → f x ∉ closedBall z r := fun x hx h => by
    have := hrC h
    rw [hCin] at this
    obtain ⟨w, hw, hwx⟩ := this
    rw [hfi hwx, mem_ball_zero_iff, hx] at hw
    exact lt_irrefl _ hw
  have hzr : f 0 ∈ closedBall z r := hf0.symm ▸ mem_closedBall_self hr.le
  have hfar : ∀ x : ℂ, ‖x‖ = 1 → IsArc (f '' segment ℝ x 0) (f x) (f 0) := fun x hx =>
    (isArc_segment fun h => by simp [h] at hx).image hfc.continuousOn hfi.injOn
  obtain ⟨d₁, hd₁, A₁, hA₁s, hA₁, hA₁d⟩ :=
    (hfar (-1) (by simp)).exists_first_mem_sphere (hend (-1) (by simp)) hzr
  obtain ⟨d₂, hd₂, A₂, hA₂s, hA₂, hA₂d⟩ :=
    (hfar 1 (by simp)).exists_first_mem_sphere (hend 1 (by simp)) hzr
  have hA₁₂ : Disjoint A₁ A₂ := by
    rw [disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨w, hw, rfl⟩ := hA₁s hy₁
    obtain ⟨w', hw', h⟩ := hA₂s hy₂
    obtain rfl := hfi h
    obtain rfl := hhalf _ hw hw'
    have : f 0 ∈ A₁ ∩ closedBall z r := ⟨hy₁, hzr⟩
    rw [hA₁d, mem_singleton_iff, hf0] at this
    rw [← this, mem_sphere, dist_self] at hd₁
    exact hr.ne hd₁
  have hd₁₂ : d₁ ≠ d₂ := fun h => disjoint_left.1 hA₁₂ hA₁.right_mem (h ▸ hA₂.right_mem)
  have hsegr : segment ℝ d₁ d₂ ⊆ closedBall z r :=
    (convex_closedBall z r).segment_subset (sphere_subset_closedBall hd₁)
      (sphere_subset_closedBall hd₂)
  -- the new arc, which is straight in the disc
  have hβ : IsArc (A₁ ∪ (segment ℝ d₁ d₂ ∪ A₂)) (f (-1)) (f 1) := by
    refine hA₁.union ((isArc_segment hd₁₂).union hA₂.symm ?_) ?_
    · refine Subset.antisymm (fun y hy => ?_)
        (singleton_subset_iff.2 ⟨right_mem_segment ℝ _ _, hA₂.right_mem⟩)
      rw [← hA₂d]
      exact ⟨hy.2, hsegr hy.1⟩
    · refine Subset.antisymm (fun y hy => ?_)
        (singleton_subset_iff.2 ⟨hA₁.right_mem, Or.inl (left_mem_segment ℝ _ _)⟩)
      rw [← hA₁d]
      exact ⟨hy.1, hy.2.elim (fun h => hsegr h) fun h => absurd h (disjoint_left.1 hA₁₂ hy.1)⟩
  have hβsub : A₁ ∪ (segment ℝ d₁ d₂ ∪ A₂) ⊆ inside C ∪ {f (-1), f 1} := by
    refine union_subset ?_ (union_subset (fun y hy => Or.inl (hrC (hsegr hy))) ?_)
    · exact hA₁s.trans ((image_mono (hmono ((hseg _).2 (by simp)))).trans hαsub)
    · exact hA₂s.trans ((image_mono (hmono ((hseg _).2 (by simp)))).trans hαsub)
  obtain ⟨g, hg, hgα⟩ := hcut.exists_homeomorph_fix
    (⟨hCJ, hC₁, hC₂, hun, hint, hβ, hβsub⟩ : IsCut C C₁ C₂ _ _ _)
  -- the image of `J` in the disc is the segment
  have hmem : ∀ x ∈ ball z r, x ∈ g '' J ↔ x ∈ segment ℝ d₁ d₂ := by
    intro x hx
    constructor
    · rintro ⟨y, hyJ, rfl⟩
      have hyC : y ∈ inside C := by
        by_contra hn
        rw [hg y hn] at hx
        exact hn (hrC (ball_subset_closedBall hx))
      rw [hCin] at hyC
      obtain ⟨w, hw, rfl⟩ := hyC
      have : g (f w) ∈ g '' (f '' segment ℝ (-1) 1) := mem_image_of_mem g (mem_image_of_mem f
        ((hseg w).2 ⟨(hfJ w).1 hyJ, (mem_ball_zero_iff.1 hw).le⟩))
      rw [hgα] at this
      have hsph : ∀ {d : ℂ}, d ∈ sphere z r → g (f w) ≠ d := fun hd h => by
        rw [← h, mem_sphere] at hd
        exact (mem_ball.1 hx).ne hd
      rcases this with h | h | h
      · have : g (f w) ∈ A₁ ∩ closedBall z r := ⟨h, ball_subset_closedBall hx⟩
        rw [hA₁d] at this
        exact absurd this (hsph hd₁)
      · exact h
      · have : g (f w) ∈ A₂ ∩ closedBall z r := ⟨h, ball_subset_closedBall hx⟩
        rw [hA₂d] at this
        exact absurd this (hsph hd₂)
    · intro h
      have : x ∈ g '' (f '' segment ℝ (-1) 1) := hgα ▸ Or.inr (Or.inl h)
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := this
      exact mem_image_of_mem g ((hfJ w).2 ((hseg w).1 hw).1)
  obtain ⟨m, a, ha, hma⟩ := exists_diameter_of_mem_sphere hd₁ hd₂ hd₁₂
  have hma' : ∀ w : ℂ, ‖w‖ ≤ 1 → (m + a * w ∈ g '' J ↔ w.im = 0) := fun w hw =>
    (hmem _ (hma w hw).1).trans (hma w hw).2
  obtain ⟨b, hb, hside⟩ := (hJ.image g).sides_of_diameter ha hma'
  refine ⟨g, m, b, ?_, fun y hy => hg y fun h => hy (hCV h), fun w hw => ⟨?_, ?_, hside w hw⟩⟩
  · rcases hb with rfl | rfl
    exacts [ha, neg_ne_zero.2 ha]
  · rcases hb with rfl | rfl
    · exact hCV (hrC (ball_subset_closedBall (hma w hw).1))
    · have := hCV (hrC (ball_subset_closedBall (hma (-w) (by simpa using hw)).1))
      rwa [mul_neg, ← neg_mul] at this
  · rcases hb with rfl | rfl
    · exact hma' w hw
    · have := hma' (-w) (by simpa using hw)
      rwa [mul_neg, ← neg_mul, Complex.neg_im, neg_eq_zero] at this

end Jordan
