/-
Subdivision of the cell of a Jordan curve into small cells.
-/
import Canon.Lemmas.Jordan.Subdivision
import Canon.Lemmas.Jordan.Strip

/-!
# Every Jordan cell can be cut into small cells

The cell of a Jordan curve `J` in the plane can be cut by successive crosscuts into cells of
diameter less than any given `ε` (`Jordan.divisible_dist_lt`).

The crosscuts are vertical chords: a vertical line meets the inside of a Jordan curve `K` in open
segments with end points on `K`, and each of them is a crosscut of `K`.  Fix finitely many vertical
lines at distance `ε / 8` from each other.  Cells are cut along chords of length at least `δ` on
these lines, as long as there are any; each such chord contains a point of a fixed finite grid,
which lies inside the cell but inside neither of the two halves, so this stops.  All cells that
arise have the property that their vertical chords are chords of `J`
(`Jordan.IsChordClosed`).  In a cell with only short chords on the lines, every chord is a chord
of `J` whose end points bound a short arc of `J`
(`Jordan.IsJordanCurve.exists_forall_exists_isArc_subset_ball`), so one of its two sides inside
`J` is small, and then the cell cannot reach far on both sides of any of the lines
(`Jordan.not_straddle_of_small_sides`): its real parts differ by less than `ε`
(`Jordan.divisible_re_lt`).  The same for imaginary parts follows by a rotation, since
subdivisions are carried along by homeomorphisms of the plane (`Jordan.inside_image`,
`Jordan.Divisible.image`), and both together bound the diameter.
-/

open Set Metric

namespace Jordan

/-! ### Vertical lines -/

/-- The point of the plane with real part `a` and imaginary part `t`, as a point of the vertical
line with real part `a`. -/
noncomputable def vertical (a t : ℝ) : ℂ := (a : ℂ) + (t : ℂ) * Complex.I

/-- The real part of a point of a vertical line. -/
@[simp] theorem vertical_re (a t : ℝ) : (vertical a t).re = a := by simp [vertical]

/-- The imaginary part of a point of a vertical line is its height. -/
@[simp] theorem vertical_im (a t : ℝ) : (vertical a t).im = t := by simp [vertical]

/-- Every point is the point of its vertical line at its height. -/
theorem vertical_re_im (z : ℂ) : vertical z.re z.im = z := by
  apply Complex.ext <;> simp

/-- A vertical line is continuous in its height. -/
theorem continuous_vertical (a : ℝ) : Continuous (vertical a) := by
  unfold vertical
  fun_prop

/-- Different heights give different points of a vertical line. -/
theorem vertical_injective (a : ℝ) : Function.Injective (vertical a) := fun s t h => by
  simpa using congrArg Complex.im h

/-- The distance of two points of a vertical line is the difference of their heights. -/
theorem dist_vertical (a s t : ℝ) : dist (vertical a s) (vertical a t) = |s - t| := by
  have h : vertical a s - vertical a t = ((s - t : ℝ) : ℂ) * Complex.I := by
    simp only [vertical, Complex.ofReal_sub]
    ring
  rw [dist_eq_norm, h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- A segment of a vertical line is an arc. -/
theorem isArc_vertical_Icc (a : ℝ) {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    IsArc (vertical a '' Icc t₁ t₂) (vertical a t₁) (vertical a t₂) :=
  IsArc.of_Icc h (continuous_vertical a).continuousOn (vertical_injective a).injOn

/-- A closed segment of a vertical line without its end points is the open segment. -/
theorem image_vertical_Icc_diff (a t₁ t₂ : ℝ) :
    vertical a '' Icc t₁ t₂ \ {vertical a t₁, vertical a t₂} = vertical a '' Ioo t₁ t₂ := by
  ext z
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hne⟩
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun h1 => hne (Or.inl (by rw [h1])),
      lt_of_le_of_ne hu.2 fun h2 => hne (Or.inr (by rw [h2]; rfl))⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩, ?_⟩
    rintro (h1 | h1)
    · exact hu.1.ne' (vertical_injective a h1)
    · exact hu.2.ne (vertical_injective a h1)

/-- The inside of a set lies in every closed disc that contains the set. -/
theorem inside_subset_closedBall {K : Set ℂ} {c : ℂ} {R : ℝ} (hK : K ⊆ closedBall c R) :
    inside K ⊆ closedBall c R := by
  intro z hz
  by_contra hcon
  exact (disjoint_inside_outside K).le_bot ⟨hz, compl_closedBall_subset_outside hK hcon⟩

/-! ### Chords -/

/-- The open segment of the vertical line with real part `a` between the heights `t₁ < t₂` is a
*chord* of `K`: it lies inside `K` and its end points lie on `K`. -/
def IsVerticalChord (K : Set ℂ) (a t₁ t₂ : ℝ) : Prop :=
  t₁ < t₂ ∧ vertical a '' Ioo t₁ t₂ ⊆ inside K ∧ vertical a t₁ ∈ K ∧ vertical a t₂ ∈ K

/-- A curve that starts inside a closed set `K` and is not inside `K` at a later time has a first
time at which it is not inside `K`, and it is then on `K`. -/
theorem exists_first_notMem_inside {K : Set ℂ} (hK : IsClosed K) {c : ℝ → ℂ} (hc : Continuous c)
    {t s : ℝ} (hts : t ≤ s) (ht : c t ∈ inside K) (hs : c s ∉ inside K) :
    ∃ t₂, t < t₂ ∧ t₂ ≤ s ∧ (∀ u ∈ Ico t t₂, c u ∈ inside K) ∧ c t₂ ∈ K := by
  have hSclosed : IsClosed (Icc t s ∩ (c ⁻¹' inside K)ᶜ) :=
    isClosed_Icc.inter ((isOpen_inside hK).preimage hc).isClosed_compl
  have hSne : (Icc t s ∩ (c ⁻¹' inside K)ᶜ).Nonempty := ⟨s, ⟨hts, le_rfl⟩, hs⟩
  have hSbdd : BddBelow (Icc t s ∩ (c ⁻¹' inside K)ᶜ) := ⟨t, fun u hu => hu.1.1⟩
  have hmem := hSclosed.csInf_mem hSne hSbdd
  have ht₂ : t < sInf (Icc t s ∩ (c ⁻¹' inside K)ᶜ) :=
    lt_of_le_of_ne hmem.1.1 fun h => hmem.2 (h ▸ ht)
  have hin : ∀ u ∈ Ico t (sInf (Icc t s ∩ (c ⁻¹' inside K)ᶜ)), c u ∈ inside K := by
    intro u hu
    by_contra hcu
    have := csInf_le hSbdd (⟨⟨hu.1, hu.2.le.trans hmem.1.2⟩, hcu⟩ :
      u ∈ Icc t s ∩ (c ⁻¹' inside K)ᶜ)
    exact absurd hu.2 (not_lt.2 this)
  refine ⟨_, ht₂, hmem.1.2, hin, ?_⟩
  have hcl : c (sInf (Icc t s ∩ (c ⁻¹' inside K)ᶜ)) ∈ closure (inside K) := by
    have h1 : sInf (Icc t s ∩ (c ⁻¹' inside K)ᶜ) ∈
        closure (Ico t (sInf (Icc t s ∩ (c ⁻¹' inside K)ᶜ))) := by
      rw [closure_Ico ht₂.ne]
      exact right_mem_Icc.2 ht₂.le
    have h2 := image_closure_subset_closure_image hc (mem_image_of_mem c h1)
    refine closure_mono ?_ h2
    rintro _ ⟨u, hu, rfl⟩
    exact hin u hu
  exact frontier_inside_subset hK ⟨hcl, by rw [(isOpen_inside hK).interior_eq]; exact hmem.2⟩

/-- Every point of a vertical line inside a compact set `K` lies on a chord of `K`. -/
theorem exists_isVerticalChord {K : Set ℂ} (hK : IsCompact K) {a t : ℝ}
    (ht : vertical a t ∈ inside K) :
    ∃ t₁ t₂, t₁ < t ∧ t < t₂ ∧ IsVerticalChord K a t₁ t₂ := by
  obtain ⟨R, hR⟩ := (isBounded_inside hK).subset_closedBall (0 : ℂ)
  have hout : ∀ s : ℝ, R < |s| → vertical a s ∉ inside K := by
    intro s hs hmem
    have h1 : ‖vertical a s‖ ≤ R := by simpa using hR hmem
    have h2 : |s| ≤ ‖vertical a s‖ := by simpa using Complex.abs_im_le_norm (vertical a s)
    linarith
  have hbig : R < |(|t| + |R| + 1)| := by
    rw [abs_of_nonneg (by positivity)]
    linarith [le_abs_self R, abs_nonneg t]
  obtain ⟨t₂, ht₂, -, hin₂, hK₂⟩ := exists_first_notMem_inside hK.isClosed (continuous_vertical a)
    (by linarith [le_abs_self t, abs_nonneg R] : t ≤ |t| + |R| + 1) ht (hout _ hbig)
  obtain ⟨u₂, hu₂, -, hin₁, hK₁⟩ := exists_first_notMem_inside hK.isClosed
    (c := fun u => vertical a (-u)) ((continuous_vertical a).comp continuous_neg)
    (by linarith [neg_abs_le t, abs_nonneg R] : -t ≤ |t| + |R| + 1) (by simpa using ht)
    (hout _ (by rw [abs_neg]; exact hbig))
  refine ⟨-u₂, t₂, by linarith, ht₂, by linarith, ?_, hK₁, hK₂⟩
  rintro _ ⟨u, hu, rfl⟩
  rcases le_or_gt t u with h | h
  · exact hin₂ u ⟨h, hu.2⟩
  · have := hin₁ (-u) ⟨by linarith, by linarith [hu.1]⟩
    simpa using this

namespace IsVerticalChord

variable {K : Set ℂ} {a t₁ t₂ : ℝ}

/-- The end points of a chord are distinct. -/
theorem ne (h : IsVerticalChord K a t₁ t₂) : vertical a t₁ ≠ vertical a t₂ := fun heq =>
  h.1.ne (vertical_injective a heq)

/-- The closed chord lies inside `K` except for its end points. -/
theorem subset (h : IsVerticalChord K a t₁ t₂) :
    vertical a '' Icc t₁ t₂ ⊆ inside K ∪ {vertical a t₁, vertical a t₂} := by
  rintro _ ⟨u, hu, rfl⟩
  rcases eq_or_lt_of_le hu.1 with h1 | h1
  · exact Or.inr (Or.inl (by rw [h1]))
  rcases eq_or_lt_of_le hu.2 with h2 | h2
  · exact Or.inr (Or.inr (by rw [h2]; rfl))
  · exact Or.inl (h.2.1 (mem_image_of_mem _ ⟨h1, h2⟩))

/-- A chord of a Jordan curve is a crosscut. -/
theorem exists_isCut (h : IsVerticalChord K a t₁ t₂) (hK : IsJordanCurve K) :
    ∃ K₁ K₂, IsCut K K₁ K₂ (vertical a '' Icc t₁ t₂) (vertical a t₁) (vertical a t₂) := by
  obtain ⟨K₁, K₂, h₁, h₂, hun, hint⟩ := hK.exists_arcs h.2.2.1 h.2.2.2 h.ne
  exact ⟨K₁, K₂, hK, h₁, h₂, hun, hint, isArc_vertical_Icc a h.1, h.subset⟩

end IsVerticalChord

/-! ### Short arcs -/

/-- **Nearby points of a Jordan curve bound a short arc of the curve.** For every `ε` there is a
`δ` such that two distinct points `p`, `q` of the curve at distance less than `δ` divide the curve
into two arcs of which the first lies within `ε` of `p`. -/
theorem IsJordanCurve.exists_forall_exists_isArc_subset_ball {J : Set ℂ} (hJ : IsJordanCurve J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ J, ∀ q ∈ J, p ≠ q → dist p q < δ →
      ∃ J₁ J₂ : Set ℂ, IsArc J₁ p q ∧ IsArc J₂ p q ∧ J₁ ∪ J₂ = J ∧ J₁ ∩ J₂ = {p, q} ∧
        J₁ ⊆ ball p ε := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  have hg : Continuous fun t : ℝ => γ (Circle.exp t) := hγ.comp Circle.exp.continuous
  have hper : ∀ t : ℝ, γ (Circle.exp (t + 2 * Real.pi)) = γ (Circle.exp t) := fun t => by
    rw [Circle.periodic_exp t]
  have hpi := Real.pi_pos
  -- uniform continuity on `[0, 4π]`
  obtain ⟨w₀, hw₀, huc⟩ : ∃ w > 0, ∀ s ∈ Icc (0 : ℝ) (4 * Real.pi),
      ∀ s' ∈ Icc (0 : ℝ) (4 * Real.pi), dist s s' < w →
        dist (γ (Circle.exp s)) (γ (Circle.exp s')) < ε := by
    have h := (isCompact_Icc (a := (0 : ℝ)) (b := 4 * Real.pi)).uniformContinuousOn_of_continuous
      hg.continuousOn
    rw [Metric.uniformContinuousOn_iff] at h
    obtain ⟨w, hw, h⟩ := h ε hε
    exact ⟨w, hw, fun s hs s' hs' hss' => h s hs s' hs' hss'⟩
  have hwpos : 0 < min w₀ Real.pi := lt_min hw₀ hpi
  have hwle : min w₀ Real.pi ≤ Real.pi := min_le_right _ _
  have hww₀ : min w₀ Real.pi ≤ w₀ := min_le_left _ _
  -- the least distance of two points of the curve whose parameters are far apart
  have hcomp : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ
      Icc (min w₀ Real.pi) (2 * Real.pi - min w₀ Real.pi)) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) (2 * Real.pi) ×ˢ
      Icc (min w₀ Real.pi) (2 * Real.pi - min w₀ Real.pi)).Nonempty :=
    ⟨(0, min w₀ Real.pi), ⟨le_rfl, by positivity⟩, le_rfl, by linarith⟩
  have hdc : Continuous fun x : ℝ × ℝ =>
      dist (γ (Circle.exp x.1)) (γ (Circle.exp (x.1 + x.2))) :=
    (hg.comp continuous_fst).dist (hg.comp (continuous_fst.add continuous_snd))
  obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne hdc.continuousOn
  have hpos : ∀ s α : ℝ, α ∈ Icc (min w₀ Real.pi) (2 * Real.pi - min w₀ Real.pi) →
      0 < dist (γ (Circle.exp s)) (γ (Circle.exp (s + α))) := by
    intro s α hα
    rw [dist_pos]
    intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj h)
    have h1 : (0 : ℝ) < -m := by nlinarith [hα.1]
    have h2 : (-m : ℝ) < 1 := by nlinarith [hα.2]
    have h3 : (0 : ℤ) < -m := by exact_mod_cast h1
    have h4 : (-m : ℤ) < 1 := by exact_mod_cast h2
    exact h3.not_ge (Int.le_of_lt_add_one (lt_add_of_nonneg_of_lt (by norm_num) h4))
  refine ⟨dist (γ (Circle.exp x₀.1)) (γ (Circle.exp (x₀.1 + x₀.2))), hpos _ _ hx₀.2, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hpq hdist
  obtain ⟨θ₁, hθ₁, rfl⟩ : ∃ θ₁ ∈ Icc (0 : ℝ) (0 + 2 * Real.pi), Circle.exp θ₁ = x := by
    have h : x ∈ Circle.exp '' Icc (0 : ℝ) (0 + 2 * Real.pi) := by
      rw [Circle.periodic_exp.image_Icc Real.two_pi_pos]
      exact Circle.exp_surjective x
    exact h
  rw [zero_add] at hθ₁
  obtain ⟨θ₂, hθ₂, rfl⟩ : ∃ θ₂ ∈ Icc θ₁ (θ₁ + 2 * Real.pi), Circle.exp θ₂ = y := by
    have h : y ∈ Circle.exp '' Icc θ₁ (θ₁ + 2 * Real.pi) := by
      rw [Circle.periodic_exp.image_Icc Real.two_pi_pos]
      exact Circle.exp_surjective y
    exact h
  have hα0 : θ₁ < θ₂ := lt_of_le_of_ne hθ₂.1 fun h => hpq (by rw [h])
  have hα2 : θ₂ < θ₁ + 2 * Real.pi := lt_of_le_of_ne hθ₂.2 fun h => hpq (by rw [h, hper])
  have hcase : θ₂ - θ₁ < min w₀ Real.pi ∨ 2 * Real.pi - min w₀ Real.pi < θ₂ - θ₁ := by
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    have h1 : dist (γ (Circle.exp x₀.1)) (γ (Circle.exp (x₀.1 + x₀.2))) ≤
        dist (γ (Circle.exp θ₁)) (γ (Circle.exp (θ₁ + (θ₂ - θ₁)))) :=
      hmin (a := (θ₁, θ₂ - θ₁)) ⟨hθ₁, hcon.1, hcon.2⟩
    rw [add_sub_cancel] at h1
    exact absurd hdist (not_lt.2 h1)
  have hA := IsArc.of_Icc hα0 hg.continuousOn
    (hinj.comp_injOn (Circle.exp_injOn_Icc (by linarith)))
  have hB := IsArc.of_Icc hα2 hg.continuousOn
    (hinj.comp_injOn (Circle.exp_injOn_Icc (by linarith)))
  simp only [hper] at hB
  have hAB : (fun t : ℝ => γ (Circle.exp t)) '' Icc θ₁ θ₂ ∪
      (fun t : ℝ => γ (Circle.exp t)) '' Icc θ₂ (θ₁ + 2 * Real.pi) = range γ := by
    rw [← image_union, Icc_union_Icc_eq_Icc hθ₂.1 hθ₂.2,
      ← image_image γ Circle.exp, Circle.periodic_exp.image_Icc Real.two_pi_pos,
      Circle.exp_surjective.range_eq, image_univ]
  have hint : (fun t : ℝ => γ (Circle.exp t)) '' Icc θ₁ θ₂ ∩
      (fun t : ℝ => γ (Circle.exp t)) '' Icc θ₂ (θ₁ + 2 * Real.pi) =
        {γ (Circle.exp θ₁), γ (Circle.exp θ₂)} := by
    ext z
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, ⟨s', hs', hss'⟩⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj hss')
      have h1 : (0 : ℝ) ≤ m := by nlinarith [hs.2, hs'.1]
      have h2 : (m : ℝ) ≤ 1 := by nlinarith [hs.1, hs'.2]
      have h3 : (0 : ℤ) ≤ m := by exact_mod_cast h1
      have h4 : (m : ℤ) ≤ 1 := by exact_mod_cast h2
      have h5 : m = 0 ∨ m = 1 := by omega
      rcases h5 with rfl | rfl
      · have h6 : s = θ₂ := by
          have : s' = s := by simpa using hm
          linarith [hs.2, hs'.1]
        exact Or.inr (by rw [h6]; rfl)
      · have h6 : s = θ₁ := by
          have : s' = s + 2 * Real.pi := by simpa using hm
          linarith [hs.1, hs'.2]
        exact Or.inl (by rw [h6])
    · rintro (rfl | rfl)
      · exact ⟨⟨θ₁, left_mem_Icc.2 hα0.le, rfl⟩,
          ⟨θ₁ + 2 * Real.pi, right_mem_Icc.2 hα2.le, hper θ₁⟩⟩
      · exact ⟨⟨θ₂, right_mem_Icc.2 hα0.le, rfl⟩, ⟨θ₂, left_mem_Icc.2 hα2.le, rfl⟩⟩
  rcases hcase with hc | hc
  · refine ⟨_, _, hA, hB.symm, hAB, hint, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_ball]
    refine huc s ⟨hθ₁.1.trans hs.1, by linarith [hs.2, hθ₁.2]⟩ θ₁ ⟨hθ₁.1, by linarith [hθ₁.2]⟩ ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  · refine ⟨_, _, hB.symm, hA, by rw [union_comm]; exact hAB, by rw [inter_comm]; exact hint, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_ball, ← hper θ₁]
    refine huc s ⟨hθ₁.1.trans (hθ₂.1.trans hs.1), by linarith [hs.2, hθ₁.2]⟩ (θ₁ + 2 * Real.pi)
      ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩ ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]

/-! ### Strips -/

/-- The vertical chords of `K` are chords of `J`: a point inside `J` that is a limit of points
inside `K` on one vertical line is inside `K`. -/
def IsChordClosed (J K : Set ℂ) : Prop :=
  ∀ a : ℝ, closure (inside K ∩ {z : ℂ | z.re = a}) ∩ inside J ⊆ inside K

/-- The vertical chords of `J` are chords of `J`. -/
theorem isChordClosed_self (J : Set ℂ) : IsChordClosed J J := fun _ _ hx => hx.2

section ChordClosed

variable {J K : Set ℂ}

/-- The end points of a chord of `K` lie on `J`, if the vertical chords of `K` are chords of
`J`. -/
theorem IsChordClosed.mem_of_isVerticalChord (hinv : IsChordClosed J K) (hKJ : cell K ⊆ cell J)
    {a t₁ t₂ : ℝ} (hch : IsVerticalChord K a t₁ t₂) : vertical a t₁ ∈ J ∧ vertical a t₂ ∈ J := by
  have hcl : ∀ t ∈ Icc t₁ t₂, vertical a t ∈ closure (inside K ∩ {z : ℂ | z.re = a}) := by
    intro t ht
    have h1 : t ∈ closure (Ioo t₁ t₂) := by
      rw [closure_Ioo hch.1.ne]
      exact ht
    have h2 := image_closure_subset_closure_image (continuous_vertical a) (mem_image_of_mem _ h1)
    refine closure_mono ?_ h2
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hch.2.1 (mem_image_of_mem _ hu), vertical_re a u⟩
  have key : ∀ t ∈ Icc t₁ t₂, vertical a t ∈ K → vertical a t ∈ J := by
    intro t ht htK
    rcases hKJ (subset_cell K htK) with h | h
    · exact absurd htK (hinv a ⟨hcl t ht, h⟩).1
    · exact h
  exact ⟨key t₁ (left_mem_Icc.2 hch.1.le) hch.2.2.1, key t₂ (right_mem_Icc.2 hch.1.le) hch.2.2.2⟩

/-- Cutting along a vertical chord keeps the property that vertical chords are chords of `J`. -/
theorem IsChordClosed.of_isCut_left (hinv : IsChordClosed J K) {b t₁ t₂ : ℝ} {K₁ K₂ : Set ℂ}
    (hcut : IsCut K K₁ K₂ (vertical b '' Icc t₁ t₂) (vertical b t₁) (vertical b t₂)) :
    IsChordClosed J (K₁ ∪ vertical b '' Icc t₁ t₂) := by
  intro a x hx
  have hxV : x ∈ inside K :=
    hinv a ⟨closure_mono (inter_subset_inter_left _ hcut.inside_left_subset) hx.1, hx.2⟩
  rw [hcut.inside_eq] at hxV
  rcases hxV with (h | h) | h
  · exact h
  · exfalso
    have hx1 : x ∈ closure (inside (K₁ ∪ vertical b '' Icc t₁ t₂)) :=
      closure_mono inter_subset_left hx.1
    exact (hcut.disjoint_inside.closure_left hcut.isJordanCurve_right.isOpen_inside).le_bot
      ⟨hx1, h⟩
  · exfalso
    rw [image_vertical_Icc_diff] at h
    obtain ⟨s, hs, rfl⟩ := h
    have hxa : vertical b s ∈ {z : ℂ | z.re = a} :=
      (isClosed_eq Complex.continuous_re continuous_const).closure_subset_iff.2
        inter_subset_right hx.1
    have hba : b = a := by simpa using hxa
    subst hba
    have hN : IsOpen {z : ℂ | t₁ < z.im ∧ z.im < t₂} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    obtain ⟨y, hyN, hyV, hyb⟩ := mem_closure_iff.1 hx.1 _ hN (by simpa using hs)
    have hyL : y ∈ vertical b '' Icc t₁ t₂ :=
      ⟨y.im, ⟨hyN.1.le, hyN.2.le⟩, by
        have : y.re = b := hyb
        rw [← this, vertical_re_im]⟩
    exact hyV.1 (Or.inr hyL)

/-- **A cell with only short chords on a vertical line does not straddle the line.** Let the
vertical chords of `K` be chords of `J`, let points of `J` closer than `δ` bound an arc of `J`
within `ε'` of them, and let all chords of `K` on the line with real part `a` be shorter than
`δ ≤ ε'`.  Then the inside of `K` does not reach beyond `2 ε'` on both sides of the line. -/
theorem not_straddle_of_isVerticalChord_lt (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (hKJ : cell K ⊆ cell J) (hinv : IsChordClosed J K) {ε' δ : ℝ} (hε' : 0 < ε') (hδ : δ ≤ ε')
    (harc : ∀ p ∈ J, ∀ q ∈ J, p ≠ q → dist p q < δ →
      ∃ J₁ J₂ : Set ℂ, IsArc J₁ p q ∧ IsArc J₂ p q ∧ J₁ ∪ J₂ = J ∧ J₁ ∩ J₂ = {p, q} ∧
        J₁ ⊆ ball p ε')
    {a : ℝ} (hshort : ∀ t₁ t₂, IsVerticalChord K a t₁ t₂ → t₂ - t₁ < δ) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ inside K) (hz₂ : z₂ ∈ inside K) (h1 : z₁.re < a - 2 * ε')
    (h2 : a + 2 * ε' < z₂.re) : False := by
  have hVU : inside K ⊆ inside J :=
    hJ.subset_inside_of_isOpen hK.isOpen_inside ((inside_subset_cell K).trans hKJ)
  refine not_straddle_of_small_sides hK.isOpen_inside hK.isConnected_inside.isPreconnected
    (a := a) (ε := 2 * ε') (by positivity) ?_ hz₁ hz₂ h1 h2
  intro z hz hza
  have hz' : vertical a z.im ∈ inside K := by
    rw [← hza, vertical_re_im]
    exact hz
  obtain ⟨t₁, t₂, ht₁, ht₂, hch⟩ := exists_isVerticalChord hK.isCompact hz'
  obtain ⟨hpJ, hqJ⟩ := hinv.mem_of_isVerticalChord hKJ hch
  have hdist : dist (vertical a t₁) (vertical a t₂) < δ := by
    rw [dist_vertical, abs_sub_comm, abs_of_pos (sub_pos.2 hch.1)]
    exact hshort t₁ t₂ hch
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hun, hint, hsmall⟩ := harc _ hpJ _ hqJ hch.ne hdist
  have hcut : IsCut J J₁ J₂ (vertical a '' Icc t₁ t₂) (vertical a t₁) (vertical a t₂) :=
    ⟨hJ, hJ₁, hJ₂, hun, hint, isArc_vertical_Icc a hch.1,
      hch.subset.trans (union_subset_union_left _ hVU)⟩
  have hLball : J₁ ∪ vertical a '' Icc t₁ t₂ ⊆ closedBall (vertical a t₁) ε' := by
    rintro w (hw | ⟨u, hu, rfl⟩)
    · exact ball_subset_closedBall (hsmall hw)
    · rw [mem_closedBall, dist_vertical, abs_of_nonneg (sub_nonneg.2 hu.1)]
      have := hshort t₁ t₂ hch
      linarith [hu.2]
  have hline : ∀ w : ℂ, w.re = a → t₁ ≤ w.im → w.im ≤ t₂ → w ∈ vertical a '' Icc t₁ t₂ :=
    fun w hw h1 h2 => ⟨w.im, ⟨h1, h2⟩, by rw [← hw, vertical_re_im]⟩
  refine ⟨t₁, t₂, inside (J₁ ∪ vertical a '' Icc t₁ t₂), inside (J₂ ∪ vertical a '' Icc t₁ t₂),
    ht₁, ht₂, ?_, ?_, hcut.isJordanCurve_left.isOpen_inside,
    hcut.isJordanCurve_right.isOpen_inside, hcut.disjoint_inside, ?_, ?_⟩
  · intro w hw hw1 hw2
    have hwL : w ∈ vertical a '' Icc t₁ t₂ := hline w hw hw1.le hw2.le
    refine ⟨hch.2.1 ⟨w.im, ⟨hw1, hw2⟩, by rw [← hw, vertical_re_im]⟩, ?_,
      fun h => h.1 (Or.inr hwL), fun h => h.1 (Or.inr hwL)⟩
    have hfr : w ∈ frontier (inside (J₁ ∪ vertical a '' Icc t₁ t₂)) := by
      rw [hcut.isJordanCurve_left.frontier_inside]
      exact Or.inr hwL
    exact frontier_subset_closure hfr
  · intro w hw hw1 hwV
    have hwK : w ∈ K := by
      rcases hw1 with h | h
      · have : w = vertical a t₁ := by rw [← hw, ← h, vertical_re_im]
        rw [this]
        exact hch.2.2.1
      · have : w = vertical a t₂ := by rw [← hw, ← h, vertical_re_im]
        rw [this]
        exact hch.2.2.2
    exact hwV.1 hwK
  · intro w hwV hnot
    have hwU := hVU hwV
    rw [hcut.inside_eq] at hwU
    rcases hwU with (h | h) | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨u, hu, rfl⟩ := h.1
      exact absurd ⟨vertical_re a u, by simpa using hu.1, by simpa using hu.2⟩ hnot
  · intro w hw
    have h1 : dist w (vertical a t₁) ≤ ε' :=
      mem_closedBall.1 (inside_subset_closedBall hLball hw)
    have h2 : |w.re - a| ≤ dist w (vertical a t₁) := by
      have := Complex.abs_re_le_norm (w - vertical a t₁)
      simpa [dist_eq_norm] using this
    linarith

end ChordClosed

/-- An integer of absolute value at most `r` lies between minus and plus the ceiling of `r`. -/
theorem mem_Icc_ceil_of_abs_le {k : ℤ} {r : ℝ} (h : |(k : ℝ)| ≤ r) :
    k ∈ Finset.Icc (-⌈r⌉) ⌈r⌉ := by
  rw [Finset.mem_Icc]
  have hc := Int.le_ceil r
  rw [abs_le] at h
  constructor
  · have h1 : ((-⌈r⌉ : ℤ) : ℝ) ≤ k := by
      push_cast
      linarith
    exact_mod_cast h1
  · exact_mod_cast h.2.trans hc

/-- **The strip lemma.** The cell of a Jordan curve can be cut by successive crosscuts, all of
them vertical chords, into cells in which real parts differ by less than `ε`. -/
theorem divisible_re_lt {J : Set ℂ} (hJ : IsJordanCurve J) {ε : ℝ} (hε : 0 < ε) :
    Divisible (fun K => ∀ x ∈ cell K, ∀ y ∈ cell K, |x.re - y.re| < ε) J := by
  obtain ⟨ε', hε', hεε'⟩ : ∃ ε' > 0, ε = 8 * ε' := ⟨ε / 8, by positivity, by ring⟩
  -- points of `J` closer than `δ` bound an arc of `J` within `ε'` of them
  obtain ⟨δ, hδ, hδle, harc⟩ : ∃ δ > 0, δ ≤ ε' ∧ ∀ p ∈ J, ∀ q ∈ J, p ≠ q → dist p q < δ →
      ∃ J₁ J₂ : Set ℂ, IsArc J₁ p q ∧ IsArc J₂ p q ∧ J₁ ∪ J₂ = J ∧ J₁ ∩ J₂ = {p, q} ∧
        J₁ ⊆ ball p ε' := by
    obtain ⟨δ₁, hδ₁, harc₁⟩ := hJ.exists_forall_exists_isArc_subset_ball hε'
    exact ⟨min δ₁ ε', lt_min hδ₁ hε', min_le_right _ _, fun p hp q hq hpq hd =>
      harc₁ p hp q hq hpq (hd.trans_le (min_le_left _ _))⟩
  have hδ2 : 0 < δ / 2 := half_pos hδ
  -- the grid points `k ε' + j (δ / 2) i`, of which finitely many lie inside `J`
  obtain ⟨I, hI⟩ : ∃ I : Finset (ℤ × ℤ), ∀ k j : ℤ,
      vertical (k * ε') (j * (δ / 2)) ∈ inside J → (k, j) ∈ I := by
    obtain ⟨R, hR⟩ := hJ.isCompact_cell.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨Finset.Icc (-⌈R / ε'⌉) ⌈R / ε'⌉ ×ˢ Finset.Icc (-⌈R / (δ / 2)⌉) ⌈R / (δ / 2)⌉,
      fun k j hkj => ?_⟩
    have hnorm : ‖vertical (k * ε') (j * (δ / 2))‖ ≤ R := by
      simpa using hR (inside_subset_cell J hkj)
    have hre : |(k : ℝ) * ε'| ≤ R := by
      have := Complex.abs_re_le_norm (vertical (k * ε') (j * (δ / 2)))
      rw [vertical_re] at this
      exact this.trans hnorm
    have him : |(j : ℝ) * (δ / 2)| ≤ R := by
      have := Complex.abs_im_le_norm (vertical (k * ε') (j * (δ / 2)))
      rw [vertical_im] at this
      exact this.trans hnorm
    rw [abs_mul, abs_of_pos hε'] at hre
    rw [abs_mul, abs_of_pos hδ2] at him
    exact Finset.mem_product.2 ⟨mem_Icc_ceil_of_abs_le ((le_div_iff₀ hε').2 hre),
      mem_Icc_ceil_of_abs_le ((le_div_iff₀ hδ2).2 him)⟩
  -- induction on the number of grid points inside the curve
  have key : ∀ n : ℕ, ∀ K : Set ℂ, IsJordanCurve K → cell K ⊆ cell J → IsChordClosed J K →
      {kj : ℤ × ℤ | kj ∈ I ∧ vertical (kj.1 * ε') (kj.2 * (δ / 2)) ∈ inside K}.ncard < n →
      Divisible (fun K => ∀ x ∈ cell K, ∀ y ∈ cell K, |x.re - y.re| < ε) K := by
    intro n
    induction n with
    | zero => exact fun K _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro K hK hKJ hinv hN
      have hVU : inside K ⊆ inside J :=
        hJ.subset_inside_of_isOpen hK.isOpen_inside ((inside_subset_cell K).trans hKJ)
      by_cases hlong : ∃ (k : ℤ) (t₁ t₂ : ℝ), IsVerticalChord K (k * ε') t₁ t₂ ∧ δ ≤ t₂ - t₁
      · -- cut along a long chord; it contains a grid point
        obtain ⟨k, t₁, t₂, hch, hlen⟩ := hlong
        obtain ⟨K₁, K₂, hcut⟩ := hch.exists_isCut hK
        obtain ⟨j, hj1, hj2⟩ : ∃ j : ℤ, t₁ < j * (δ / 2) ∧ (j : ℝ) * (δ / 2) < t₂ := by
          refine ⟨⌊t₁ / (δ / 2)⌋ + 1, ?_, ?_⟩
          · have := Int.lt_floor_add_one (t₁ / (δ / 2))
            rw [div_lt_iff₀ hδ2] at this
            push_cast
            linarith
          · have := Int.floor_le (t₁ / (δ / 2))
            rw [le_div_iff₀ hδ2] at this
            push_cast
            linarith
        have hgL : vertical (k * ε') (j * (δ / 2)) ∈ vertical (k * ε') '' Ioo t₁ t₂ :=
          ⟨_, ⟨hj1, hj2⟩, rfl⟩
        have hgK := hch.2.1 hgL
        have hgI := hI k j (hVU hgK)
        have hgL' := image_mono Ioo_subset_Icc_self hgL
        have hcount : ∀ K' : Set ℂ, inside K' ⊆ inside K →
            vertical (k * ε') '' Icc t₁ t₂ ⊆ K' →
            {kj : ℤ × ℤ | kj ∈ I ∧
              vertical (kj.1 * ε') (kj.2 * (δ / 2)) ∈ inside K'}.ncard < n := by
          intro K' hsub hLK'
          have hfin : {kj : ℤ × ℤ | kj ∈ I ∧
              vertical (kj.1 * ε') (kj.2 * (δ / 2)) ∈ inside K}.Finite :=
            I.finite_toSet.subset fun kj h => h.1
          have hsub' : {kj : ℤ × ℤ | kj ∈ I ∧
              vertical (kj.1 * ε') (kj.2 * (δ / 2)) ∈ inside K'} ⊆ {kj : ℤ × ℤ | kj ∈ I ∧
              vertical (kj.1 * ε') (kj.2 * (δ / 2)) ∈ inside K} := fun kj h => ⟨h.1, hsub h.2⟩
          have hnot : ¬ {kj : ℤ × ℤ | kj ∈ I ∧
              vertical (kj.1 * ε') (kj.2 * (δ / 2)) ∈ inside K} ⊆ {kj : ℤ × ℤ | kj ∈ I ∧
              vertical (kj.1 * ε') (kj.2 * (δ / 2)) ∈ inside K'} := fun h =>
            (h (show (k, j) ∈ {kj : ℤ × ℤ | kj ∈ I ∧
              vertical (kj.1 * ε') (kj.2 * (δ / 2)) ∈ inside K} from ⟨hgI, hgK⟩)).2.1
              (hLK' hgL')
          have hlt := Set.ncard_lt_ncard ⟨hsub', hnot⟩ hfin
          exact hlt.trans_le (Nat.le_of_lt_succ hN)
        exact Divisible.cut hcut
          (ih _ hcut.isJordanCurve_left (hcut.cell_left_subset.trans hKJ)
            (hinv.of_isCut_left hcut) (hcount _ hcut.inside_left_subset subset_union_right))
          (ih _ hcut.isJordanCurve_right (hcut.cell_right_subset.trans hKJ)
            (hinv.of_isCut_left hcut.symm)
            (hcount _ hcut.inside_right_subset subset_union_right))
      · -- only short chords are left on the grid lines: the cell is thin
        have hshort : ∀ (k : ℤ) (t₁ t₂ : ℝ), IsVerticalChord K (k * ε') t₁ t₂ → t₂ - t₁ < δ := by
          intro k t₁ t₂ hch
          by_contra hcon
          exact hlong ⟨k, t₁, t₂, hch, not_lt.1 hcon⟩
        refine Divisible.leaf hK ?_
        have hext : ∀ x ∈ cell K, ∀ y ∈ cell K, x.re + ε ≤ y.re → False := by
          intro x hx y hy hxy
          rw [hK.cell_eq_closure] at hx hy
          obtain ⟨z₁, hz₁, hz₁x⟩ := Metric.mem_closure_iff.1 hx ε' hε'
          obtain ⟨z₂, hz₂, hz₂y⟩ := Metric.mem_closure_iff.1 hy ε' hε'
          have hr1 : |x.re - z₁.re| < ε' := by
            have := Complex.abs_re_le_norm (x - z₁)
            rw [Complex.sub_re, ← dist_eq_norm] at this
            exact this.trans_lt hz₁x
          have hr2 : |y.re - z₂.re| < ε' := by
            have := Complex.abs_re_le_norm (y - z₂)
            rw [Complex.sub_re, ← dist_eq_norm] at this
            exact this.trans_lt hz₂y
          rw [abs_lt] at hr1 hr2
          have hk1 := Int.le_ceil ((x.re + 3 * ε') / ε')
          have hk2 := Int.ceil_lt_add_one ((x.re + 3 * ε') / ε')
          rw [div_le_iff₀ hε'] at hk1
          rw [← sub_lt_iff_lt_add, lt_div_iff₀ hε'] at hk2
          exact not_straddle_of_isVerticalChord_lt hJ hK hKJ hinv hε' hδle harc
            (a := (⌈(x.re + 3 * ε') / ε'⌉ : ℤ) * ε')
            (fun t₁ t₂ h => hshort _ t₁ t₂ h) hz₁ hz₂ (by linarith) (by linarith)
        intro x hx y hy
        by_contra hcon
        rw [not_lt, le_abs] at hcon
        rcases hcon with h | h
        · exact hext y hy x hx (by linarith)
        · exact hext x hx y hy (by linarith)
  exact key _ J hJ Subset.rfl (isChordClosed_self J) (Nat.lt_succ_self _)

/-! ### Homeomorphisms of the plane, and the subdivision into small cells -/

section Homeomorph

variable {J J₁ J₂ L : Set ℂ} {p q : ℂ}

/-- A homeomorphism of the plane carries bounded sets to bounded sets. -/
theorem isBounded_image_homeomorph (e : ℂ ≃ₜ ℂ) {S : Set ℂ} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (e '' S) :=
  (hS.isCompact_closure.image e.continuous).isBounded.subset (image_mono subset_closure)

/-- A homeomorphism of the plane carries the inside of a set to the inside of its image. -/
theorem inside_image (e : ℂ ≃ₜ ℂ) (K : Set ℂ) : inside (e '' K) = e '' inside K := by
  have hcomp : ∀ w : ℂ, w ∉ K →
      connectedComponentIn (e '' K)ᶜ (e w) = e '' connectedComponentIn Kᶜ w := by
    intro w hw
    rw [← image_compl_eq e.bijective]
    exact (e.image_connectedComponentIn (show w ∈ Kᶜ from hw)).symm
  have hmem : ∀ w : ℂ, e w ∈ e '' K ↔ w ∈ K := fun w => e.injective.mem_set_image
  ext z
  obtain ⟨w, rfl⟩ := e.surjective z
  constructor
  · rintro ⟨hzK, hb⟩
    have hwK : w ∉ K := fun hw => hzK ((hmem w).2 hw)
    refine ⟨w, ⟨hwK, ?_⟩, rfl⟩
    rw [hcomp w hwK] at hb
    have h := isBounded_image_homeomorph e.symm hb
    rwa [image_image, funext e.symm_apply_apply, image_id'] at h
  · rintro ⟨w', ⟨hw'K, hb⟩, hw'⟩
    obtain rfl := e.injective hw'
    refine ⟨fun h => hw'K ((hmem w').1 h), ?_⟩
    rw [hcomp w' hw'K]
    exact isBounded_image_homeomorph e hb

/-- A homeomorphism of the plane carries the cell of a set to the cell of its image. -/
theorem cell_image (e : ℂ ≃ₜ ℂ) (K : Set ℂ) : cell (e '' K) = e '' cell K := by
  rw [cell, cell, inside_image, image_union]

/-- The image of a Jordan curve under a homeomorphism of the plane is a Jordan curve. -/
theorem IsJordanCurve.image (hJ : IsJordanCurve J) (e : ℂ ≃ₜ ℂ) : IsJordanCurve (e '' J) := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  exact ⟨e ∘ γ, e.continuous.comp hγ, e.injective.comp hinj, range_comp e γ⟩

/-- The image of a crosscut under a homeomorphism of the plane is a crosscut of the image. -/
theorem IsCut.image (h : IsCut J J₁ J₂ L p q) (e : ℂ ≃ₜ ℂ) :
    IsCut (e '' J) (e '' J₁) (e '' J₂) (e '' L) (e p) (e q) :=
  ⟨h.isJordanCurve.image e, h.left.image e.continuous.continuousOn e.injective.injOn,
    h.right.image e.continuous.continuousOn e.injective.injOn,
    by rw [← image_union, h.union_eq],
    by rw [← image_inter e.injective, h.inter_eq, image_pair],
    h.arc.image e.continuous.continuousOn e.injective.injOn,
    by
      rw [inside_image, ← image_pair, ← image_union]
      exact image_mono h.subset⟩

/-- A subdivision of a cell by crosscuts is carried by a homeomorphism of the plane to a
subdivision of the image of the cell. -/
theorem Divisible.image {Φ : Set ℂ → Prop} (h : Divisible Φ J) (e : ℂ ≃ₜ ℂ) :
    Divisible (fun K => Φ (e.symm '' K)) (e '' J) := by
  induction h with
  | leaf hJ hΦ =>
    refine Divisible.leaf (hJ.image e) ?_
    rw [image_image, funext e.symm_apply_apply, image_id']
    exact hΦ
  | cut hc _ _ ih₁ ih₂ =>
    rw [image_union] at ih₁ ih₂
    exact Divisible.cut (hc.image e) ih₁ ih₂

end Homeomorph

/-- The cell of a Jordan curve can be cut by successive crosscuts into cells in which imaginary
parts differ by less than `ε`. -/
theorem divisible_im_lt {J : Set ℂ} (hJ : IsJordanCurve J) {ε : ℝ} (hε : 0 < ε) :
    Divisible (fun K => ∀ x ∈ cell K, ∀ y ∈ cell K, |x.im - y.im| < ε) J := by
  obtain ⟨e, he⟩ : ∃ e : ℂ ≃ₜ ℂ, ∀ z : ℂ, e.symm z = Complex.I * z :=
    ⟨(Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero).symm, fun z => rfl⟩
  have h := (divisible_re_lt (hJ.image e.symm) hε).image e
  rw [image_image, funext e.apply_symm_apply, image_id'] at h
  refine h.mono fun K _ _ hK x hx y hy => ?_
  have hx' : e.symm x ∈ cell (e.symm '' K) := by
    rw [cell_image]
    exact mem_image_of_mem _ hx
  have hy' : e.symm y ∈ cell (e.symm '' K) := by
    rw [cell_image]
    exact mem_image_of_mem _ hy
  have h1 := hK _ hx' _ hy'
  rw [he, he] at h1
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h1
  rw [abs_sub_comm]
  have h2 : -x.im - -y.im = y.im - x.im := by ring
  rwa [h2] at h1

/-- **Every Jordan cell can be cut into small cells.** The cell of a Jordan curve can be cut by
successive crosscuts into cells of diameter less than `ε`. -/
theorem divisible_dist_lt {J : Set ℂ} (hJ : IsJordanCurve J) {ε : ℝ} (hε : 0 < ε) :
    Divisible (fun K => ∀ x ∈ cell K, ∀ y ∈ cell K, dist x y < ε) J := by
  refine (divisible_re_lt hJ (half_pos hε)).bind fun K hK _ hre => ?_
  refine (divisible_im_lt hK (half_pos hε)).mono fun K' _ hK'K him x hx y hy => ?_
  have h1 := hre x (hK'K hx) y (hK'K hy)
  have h2 := him x hx y hy
  calc dist x y = ‖x - y‖ := dist_eq_norm x y
    _ ≤ |(x - y).re| + |(x - y).im| := Complex.norm_le_abs_re_add_abs_im (x - y)
    _ < ε := by
      rw [Complex.sub_re, Complex.sub_im]
      linarith

end Jordan
