/-
Models of isotopies of foams.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.FoamCategories.SpaceFoam.Rows
import Canon.Lemmas.FoamCategories.SpaceFoam.Transport
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Models of isotopies of foams

A family of pictures over the strip `0 ≤ im ≤ 1` becomes an isotopy of foams over the square, which
are vertical below and above it, when its height is changed by a smooth step.  On the sides of the
square, where there are no seams, the time is stopped.

## Main results

* `FoamCat.SpaceFoam.IsModel.areIsotopic`: the two pictures read from a model are isotopic.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

open Real (smoothTransition)

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {N : ℕ} {O : Finset ℕ}

/-! ### Rows -/

/-- A row in another scale. -/
theorem IsRow.two_mul {x : List ℕ} {h : ℕ → ℝ → ℝ} (hx : IsRow N O x h) :
    IsRow N O x fun k a => h k (2 * a) where
  colour := hx.colour
  outer k hk a := hx.outer k hk _
  exists_rowProd := by
    obtain ⟨xs, h₀, h₁, h₂, h₃⟩ := hx.exists_rowProd
    refine ⟨xs.map (· / 2), by simpa using h₀, ?_, fun a ha => ?_, fun k hk hk' => ?_⟩
    · rw [List.pairwise_map]
      exact h₁.imp fun h => div_lt_div_of_pos_right h two_pos
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      have := h₂ y hy
      rw [abs_div, abs_two]
      linarith
    · obtain ⟨e, he, he', h₄⟩ := h₃ k hk hk'
      obtain ⟨c, hc, h₅⟩ := exists_rowProd_affine two_pos 0 xs x k
      simp only [add_zero, sub_zero] at h₅
      refine ⟨fun a => e (2 * a) * c, (he.comp (contDiff_const.mul contDiff_id)).mul contDiff_const,
        fun a => mul_pos (he' _) hc, fun a => ?_⟩
      rw [h₄, h₅]
      split_ifs <;> ring

/-! ### The tube of a model -/

/-- The height in the strip of a height in the square. -/
noncomputable def height (t : ℝ) : ℝ := smoothTransition ((t + 1) / 2)

/-- A function which stops the time near the sides of the square. -/
noncomputable def stop (x : ℝ) : ℝ := 1 - smoothTransition ((4 * x ^ 2 - 1) / 3)

/-- The tube of a model. -/
noncomputable def tube (F : ℝ → SpaceFoam ι) (s : ℝ) : SpaceFoam ι where
  gap k z := (F (smoothTransition s * stop z.re)).gap k ⟨2 * z.re, height z.im⟩
  dot i := ⟨((F (smoothTransition s)).dot i).re / 2, 0⟩

theorem height_mem (t : ℝ) : height t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem height_of_le {t : ℝ} (ht : t ≤ -1) : height t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem height_of_ge {t : ℝ} (ht : 1 ≤ t) : height t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem contDiff_height : ContDiff ℝ ∞ height :=
  smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

theorem hasDerivAt_height {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∃ c, 0 < c ∧ HasDerivAt height c t := by
  have h₁ : HasDerivAt (fun t : ℝ => (t + 1) / 2) (1 / 2) t :=
    ((hasDerivAt_id t).add_const 1).div_const 2
  refine ⟨_, ?_, ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    |>.differentiableAt.hasDerivAt).comp t h₁⟩
  exact mul_pos (Real.deriv_smoothTransition_pos (by linarith [ht.1]) (by linarith [ht.2]))
    (by norm_num)

theorem strictMonoOn_height : StrictMonoOn height (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_height.continuous.continuousOn
    fun t ht => ?_
  rw [interior_Icc] at ht
  obtain ⟨c, hc, h⟩ := hasDerivAt_height ht
  rwa [h.deriv]

theorem height_mem_Ioo {t : ℝ} (ht : |t| < 1) : height t ∈ Ioo (0 : ℝ) 1 := by
  rw [abs_lt] at ht
  exact ⟨smoothTransition.pos_of_pos (by linarith), smoothTransition.lt_one_of_lt_one (by linarith)⟩

theorem height_zero : height 0 = 1 / 2 := by
  have h := expNegInvGlue.pos_of_pos (x := 1 / 2) (by norm_num)
  have h' : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [height, zero_add, smoothTransition, h']
  field_simp
  norm_num

theorem stop_mem (x : ℝ) : stop x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩

theorem stop_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : stop x = 1 := by
  have : x ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
  rw [stop, smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem stop_of_le_abs {x : ℝ} (hx : 1 ≤ |x|) : stop x = 0 := by
  have : 1 ^ 2 ≤ x ^ 2 := sq_le_sq.2 (by rwa [abs_one])
  rw [stop, smoothTransition.one_of_one_le (by linarith), sub_self]

theorem contDiff_stop : ContDiff ℝ ∞ stop :=
  contDiff_const.sub (smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).div_const 3))

theorem smoothTransition_mul_stop_mem (s x : ℝ) : smoothTransition s * stop x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (stop_mem x).1,
    mul_le_one₀ (smoothTransition.le_one _) (stop_mem x).1 (stop_mem x).2⟩

namespace IsModel

variable {x y : List ℕ} {F : ℝ → SpaceFoam ι} (h : IsModel κ N O x y F)

include h

theorem contDiff_tube (k : ℕ) : ContDiff ℝ ∞ fun q : ℝ × ℂ => (tube F q.1).gap k q.2 := by
  have h₁ : ContDiff ℝ ∞ fun q : ℝ × ℂ => smoothTransition q.1 * stop q.2.re :=
    (smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_stop.comp (Complex.reCLM.contDiff.comp contDiff_snd))
  have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℂ => (⟨2 * q.2.re, height q.2.im⟩ : ℂ) :=
    contDiff_mk (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd))
      (contDiff_height.comp (Complex.imCLM.contDiff.comp contDiff_snd))
  exact (h.gap k).comp (h₁.prodMk h₂)

/-- Over the middle of the square the tube looks like the model. -/
theorem isTransport (s : ℝ) :
    IsTransport κ κ (F (smoothTransition s)) (tube F s) 2 0 (-1) 1 height {x | |x| < 1 / 2} id where
  smooth k := (h.gap k).comp (contDiff_const.prodMk contDiff_id)
  smooth' k := (h.contDiff_tube k).comp (contDiff_const.prodMk contDiff_id)
  pos := two_pos
  continuousOn := contDiff_height.continuous.continuousOn
  strictMonoOn := strictMonoOn_height
  hasDerivAt t ht := hasDerivAt_height ht
  isOpen := isOpen_lt continuous_abs continuous_const
  gap k z _ hz := by
    change (F (smoothTransition s * stop z.re)).gap k _ = _
    rw [stop_of_abs_le (le_of_lt hz), mul_one, add_zero]
  gap_ne k z _ hz := by
    have hz₁ : 1 / 2 ≤ |z.re| := not_lt.1 hz
    have hz' : 1 ≤ |2 * z.re| := by
      rw [abs_mul, abs_two]
      linarith
    have hs := fun s hs => h.side s hs k ⟨2 * z.re, height z.im⟩ (height_mem _).1 (height_mem _).2 hz'
    rw [add_zero]
    exact ⟨hs _ (smoothTransition_mul_stop_mem s z.re), hs _ ⟨smoothTransition.nonneg s,
      smoothTransition.le_one s⟩⟩
  dot i := by
    have h₁ := (h.dot _ ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩ i _ _ _ rfl).2.2.2.1
    refine ⟨⟨neg_nonpos.2 zero_le_one, zero_le_one⟩, Complex.ext ?_ ?_, rfl⟩
    · change _ = 2 * (((F (smoothTransition s)).dot i).re / 2) + 0
      ring
    · rw [h₁]
      exact height_zero.symm
  exists_dot i _ := ⟨i, rfl⟩

/-- Below the square the tube is vertical. -/
theorem tube_of_le {s : ℝ} {k : ℕ} {z : ℂ} (hz : z.im ≤ -1) :
    (tube F s).gap k z = (F 0).gap k (2 * z.re : ℝ) := by
  change (F _).gap k ⟨2 * z.re, height z.im⟩ = _
  rw [height_of_le hz]
  exact h.bottom.2 _ (smoothTransition_mul_stop_mem s z.re) k _

/-- Above the square the tube is vertical. -/
theorem tube_of_ge {s : ℝ} {k : ℕ} {z : ℂ} (hz : 1 ≤ z.im) :
    (tube F s).gap k z = (F 0).gap k ⟨2 * z.re, 1⟩ := by
  change (F _).gap k ⟨2 * z.re, height z.im⟩ = _
  rw [height_of_ge hz]
  exact h.top.2 _ (smoothTransition_mul_stop_mem s z.re) k _

/-- The slices below and above the square. -/
theorem exists_isSlice {s t : ℝ} (ht : 1 ≤ |t|) : ∃ w, (tube F s).IsSlice univ t w := by
  have hd : ∀ i, ((tube F s).dot i).im ≠ t := fun i hi => by
    change (0 : ℝ) = t at hi
    rw [← hi, abs_zero] at ht
    linarith
  have hs := fun k => ((h.contDiff_tube k).comp (contDiff_const (c := s).prodMk contDiff_id)
    |>.differentiable (by simp))
  rcases le_abs'.1 ht with ht | ht
  · exact ⟨x, h.bottom.1.two_mul.isSlice hs (fun k a => h.tube_of_le (z := ⟨a, t⟩) ht) hd⟩
  · exact ⟨y, h.top.1.two_mul.isSlice hs (fun k a => h.tube_of_ge (z := ⟨a, t⟩) ht) hd⟩

/-- Where a gap of the tube vanishes inside the square, it looks like the model. -/
theorem abs_re_lt {s : ℝ} {k : ℕ} {z : ℂ} (hz : (tube F s).gap k z = 0) : |z.re| < 1 / 2 := by
  by_contra hz'
  refine h.side _ (smoothTransition_mul_stop_mem s z.re) k ⟨2 * z.re, height z.im⟩ (height_mem _).1
    (height_mem _).2 ?_ hz
  rw [abs_mul, abs_two]
  linarith [not_lt.1 hz']

theorem isLeftDirected (s : ℝ) : (tube F s).IsLeftDirected κ N := by
  have ht := h.isTransport s
  have hs : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  -- a point over which a gap vanishes lies inside the square or on a slice
  have hin : ∀ {k z}, (tube F s).gap k z = 0 → z.im ∈ Icc (-1 : ℝ) 1 →
      (F (smoothTransition s)).gap k ⟨2 * z.re + 0, height z.im⟩ = 0 := fun hz hz' =>
    (ht.gap_eq_zero_iff hz').1 hz
  have hio : ∀ z : ℂ, (z.im ∈ Ioo (-1 : ℝ) 1 ∧ height z.im ∈ Ioo (0 : ℝ) 1) ∨ 1 ≤ |z.im| := fun z =>
    (lt_or_ge |z.im| 1).imp_left fun h => ⟨abs_lt.1 h, height_mem_Ioo h⟩
  refine ⟨ht.smooth', fun k hk z => h.outer _ k hk _, fun k z hz hz' => ?_,
    fun t ht => h.exists_isSlice ht, fun k z hz => ?_, fun k l z hkl hk hl => ?_,
    fun k l m z hkl hlm hk hl hm => ?_, fun i b a j hi => ?_⟩
  · have := h.abs_re_lt hz'
    linarith
  · rw [Ne, fderiv_eq_zero_iff, not_and_or]
    rcases hio z with ⟨hz', hz''⟩ | hz'
    · obtain ⟨c, hc, hdt⟩ := ht.exists_dt_eq hz'
      refine (h.seam _ hs k ⟨2 * z.re + 0, height z.im⟩ hz''.1 hz''.2
        (hin hz (Ioo_subset_Icc_self hz'))).imp (fun h' => ?_) fun h' => ?_
      · exact (ht.dx_eq (Ioo_subset_Icc_self hz') (h.abs_re_lt hz)).trans_ne
          (mul_ne_zero two_ne_zero h')
      · exact (hdt k _ (h.abs_re_lt hz)).trans_ne (mul_ne_zero hc.ne' h')
    · obtain ⟨w, hw⟩ := h.exists_isSlice (s := s) hz'
      exact .inl (hw.dx_ne_zero _ (mem_univ _) k hz)
  · rcases hio z with ⟨hz', hz''⟩ | hz'
    · obtain ⟨c, hc, hdt⟩ := ht.exists_dt_eq hz'
      have hz₀ := Ioo_subset_Icc_self hz'
      rcases h.vertex _ hs k l ⟨2 * z.re + 0, height z.im⟩ hz''.1 hz''.2 hkl (hin hk hz₀)
        (hin hl hz₀) with ⟨m, h₁, h₂, h₃⟩ | h'
      · exact .inl ⟨m, h₁, h₂, by rwa [ht.gap m z hz₀ (h.abs_re_lt hk)]⟩
      · right
        have hx := fun k => ht.dx_eq (k := k) hz₀ (h.abs_re_lt hk)
        have hy := fun k => hdt k _ (h.abs_re_lt hk)
        change dx ((tube F s).gap k) ⟨z.re, z.im⟩ * dt ((tube F s).gap l) ⟨z.re, z.im⟩ ≠
          dt ((tube F s).gap k) ⟨z.re, z.im⟩ * dx ((tube F s).gap l) ⟨z.re, z.im⟩
        rw [hx, hx, hy, hy, mul_mul_mul_comm, mul_mul_mul_comm c, mul_comm c 2]
        exact fun he => h' (mul_left_cancel₀ (by positivity) he)
    · obtain ⟨w, hw⟩ := h.exists_isSlice (s := s) hz'
      exact absurd (hw.eq_of_gap_eq_zero (mem_univ _) hk hl) hkl.ne
  · rcases hio z with ⟨hz', hz''⟩ | hz'
    · have hz₀ := Ioo_subset_Icc_self hz'
      obtain ⟨i, h₁, h₂, h₃⟩ := h.corner _ hs k l m ⟨2 * z.re + 0, height z.im⟩ hz''.1 hz''.2 hkl hlm
        (hin hk hz₀) (hin hl hz₀) (hin hm hz₀)
      exact ⟨i, h₁, h₂, by rwa [ht.gap i z hz₀ (h.abs_re_lt hk)]⟩
    · obtain ⟨w, hw⟩ := h.exists_isSlice (s := s) hz'
      exact absurd (hw.eq_of_gap_eq_zero (mem_univ _) hk hl) hkl.ne
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h.dot _ hs i b a j hi
    have hd : |((tube F s).dot i).re| < 1 / 2 := by
      change |((F (smoothTransition s)).dot i).re / 2| < _
      rw [abs_div, abs_two]
      linarith
    have hg : ∀ k, (tube F s).gap k ((tube F s).dot i) =
        (F (smoothTransition s)).gap k ((F (smoothTransition s)).dot i) := fun k =>
      (ht.gap k _ (ht.dot i).1 hd).trans (congrArg _ (ht.dot i).2.1.symm)
    simp only [hg]
    exact ⟨h₁, h₂, hd.trans (by norm_num), by simp [tube], h₅, h₆, h₇⟩

theorem isIsotopy : IsIsotopy κ N (tube F) where
  isLeftDirected := h.isLeftDirected
  gap := h.contDiff_tube
  dot i := contDiff_mk ((Complex.reCLM.contDiff.comp
    ((h.contDiff_dot i).comp smoothTransition.contDiff)).div_const 2) contDiff_const
  fixed s k z hz := by
    rcases hz with hz | hz
    · change (F _).gap k _ = (F _).gap k _
      rw [stop_of_le_abs hz, mul_zero, mul_zero]
    · rcases le_abs'.1 hz with hz | hz
      · rw [h.tube_of_le hz, h.tube_of_le hz]
      · rw [h.tube_of_ge hz, h.tube_of_ge hz]

/-- **The two pictures of a model are isotopic.** -/
theorem areIsotopic [Finite ι] {A B : List Layer} (h₀ : (F 0).Reads κ 0 x A 1 y)
    (h₁ : (F 1).Reads κ 0 x B 1 y) : AreIsotopic N O x y A B := by
  refine ⟨ι, inferInstance, κ, tube F, _, _,
    { toIsIsotopy := h.isIsotopy
      below := fun s k z hz => h.tube_of_le hz
      above := fun s k z hz => h.tube_of_ge hz }, h.bottom.1.two_mul, h.top.1.two_mul, ?_, ?_⟩
  · have := h.isTransport 0
    rw [smoothTransition.zero] at this
    exact this.reads (by simp) (by simp) (by rwa [height_of_le le_rfl, height_of_ge le_rfl])
  · have := h.isTransport 1
    rw [smoothTransition.one] at this
    exact this.reads (by simp) (by simp) (by rwa [height_of_le le_rfl, height_of_ge le_rfl])

end IsModel

end FoamCat.SpaceFoam
