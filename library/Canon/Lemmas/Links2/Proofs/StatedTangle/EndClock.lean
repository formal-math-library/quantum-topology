/-
A clock near the ends of the arcs of a tangle, which other systems of bands read as well.
-/
import Canon.Bridge.Proofs.Skein.Marked.GoodPush
import Canon.Bridge.Proofs.Skein.Marked.Lift
import Canon.Lemmas.Skein.Wall.EndAffine

/-!
# The clock at the ends of arcs

The points of the core lines of arcs which are near an end carry a time: the distance of their
parameter from that of the end, cut off at `δ`.  A system of bands which runs along these arcs near
their ends reads this clock smoothly along its own arcs, and all other points read zero.  The clock
stands still near the ends in a given closed set.

## Main definitions and results

* `Published2.Links.StatedTangle.endClock`: the clock.
* `Published2.Links.StatedTangle.eventually_endClock_eq`: the clock along the bands of a system
  which runs along the given one.
* `Published2.Links.StatedTangle.eventually_push_notMem`: short pushes of the points near the ends
  miss a closed set.
-/

noncomputable section

open Set Filter Function Manifold Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

/-! ### The cut off distance from an end -/

/-- The distance `t` from an end, cut off between `δ / 2` and `δ`. -/
def clockBump (δ t : ℝ) : ℝ := t * Real.smoothTransition (2 - 2 * (t / δ))

theorem contDiff_clockBump (δ : ℝ) : ContDiff ℝ ∞ (clockBump δ) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const δ))))

theorem clockBump_zero (δ : ℝ) : clockBump δ 0 = 0 := zero_mul _

theorem clockBump_of_le {δ t : ℝ} (hδ : 0 < δ) (h : δ ≤ t) : clockBump δ t = 0 := by
  rw [clockBump, Real.smoothTransition.zero_of_nonpos, mul_zero]
  linarith [(one_le_div hδ).2 h]

theorem clockBump_nonneg {δ t : ℝ} (ht : 0 ≤ t) : 0 ≤ clockBump δ t :=
  mul_nonneg ht (Real.smoothTransition.nonneg _)

theorem clockBump_le {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) : clockBump δ t ≤ δ := by
  rcases le_total δ t with h | h
  · rw [clockBump_of_le hδ h]
    exact hδ.le
  · exact (mul_le_of_le_one_right ht (Real.smoothTransition.le_one _)).trans h

theorem hasDerivAt_clockBump {δ : ℝ} (hδ : 0 < δ) : HasDerivAt (clockBump δ) 1 0 := by
  refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (half_pos hδ)] with t ht
  rw [clockBump, Real.smoothTransition.one_of_one_le, mul_one]
  · rfl
  · have : t / δ < 1 / 2 := by
      rw [div_lt_iff₀ hδ]
      linarith [show t < δ / 2 from ht]
    linarith

/-- The time along an arc: the distances from its two ends, at the speeds `v`, cut off at `δ`. -/
def arcClock (δ : ℝ) (v : Bool → ℝ) (t : ℝ) : ℝ :=
  clockBump δ (v false * t) + clockBump δ (v true * (1 - t))

theorem contDiff_arcClock (δ : ℝ) (v : Bool → ℝ) : ContDiff ℝ ∞ (arcClock δ v) :=
  ((contDiff_clockBump δ).comp (contDiff_const.mul contDiff_id)).add
    ((contDiff_clockBump δ).comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem arcClock_nonneg {δ : ℝ} {v : Bool → ℝ} (hv : ∀ b, 0 ≤ v b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ arcClock δ v t :=
  add_nonneg (clockBump_nonneg (mul_nonneg (hv _) ht.1))
    (clockBump_nonneg (mul_nonneg (hv _) (sub_nonneg.2 ht.2)))

/-- The time vanishes at the two ends and leaves them at the speeds `v`. -/
theorem arcClock_end {δ : ℝ} {v : Bool → ℝ} (hδ : 0 < δ) (hv : ∀ b, v b = 0 ∨ δ < v b) (b : Bool) :
    arcClock δ v (endTime b) = 0 ∧ (1 - 2 * endTime b) * deriv (arcClock δ v) (endTime b) = v b := by
  -- the bump at the other end is zero near this end
  have hfar : ∀ b, ∀ᶠ s in 𝓝 (1 : ℝ), clockBump δ (v b * s) = 0 := fun b => by
    rcases hv b with h | h
    · exact .of_forall fun s => by rw [h, zero_mul, clockBump_zero]
    · have hc : Continuous fun s : ℝ => v b * s := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (by simpa using h))] with s hs
      exact clockBump_of_le hδ hs.le
  have hd : ∀ {g : ℝ → ℝ} {g' t : ℝ} (k : ℝ), HasDerivAt g g' t → g t = 0 →
      deriv (fun s => clockBump δ (k * g s)) t = k * g' := fun k hg h0 =>
    ((HasDerivAt.comp_of_eq _ (hasDerivAt_clockBump hδ) (hg.const_mul k)
      (by rw [h0, mul_zero])).congr_deriv (one_mul _)).deriv
  cases b
  · have hc : Continuous fun t : ℝ => 1 - t := by fun_prop
    have e : arcClock δ v =ᶠ[𝓝 0] fun t => clockBump δ (v false * t) := by
      filter_upwards [(hc.tendsto' 0 1 (sub_zero 1)).eventually (hfar true)] with t ht
      rw [arcClock, ht, add_zero]
    refine ⟨e.self_of_nhds.trans (by simp [clockBump_zero]), ?_⟩
    show (1 - 2 * 0) * deriv (arcClock δ v) 0 = v false
    rw [e.deriv_eq, hd _ (hasDerivAt_id' (0 : ℝ)) rfl]
    ring
  · have e : arcClock δ v =ᶠ[𝓝 1] fun t => clockBump δ (v true * (1 - t)) := by
      filter_upwards [hfar false] with t ht
      rw [arcClock, ht, zero_add]
    refine ⟨e.self_of_nhds.trans (by simp [clockBump_zero]), ?_⟩
    show (1 - 2 * 1) * deriv (arcClock δ v) 1 = v true
    rw [e.deriv_eq, hd _ ((hasDerivAt_id' (1 : ℝ)).const_sub 1) (sub_self _)]
    ring

/-! ### The clock -/

variable {F : Type*} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ} {C : Set (F × ℝ)}

/-- The speed of the clock at an end: zero in the set `C` and one outside. -/
def endSpeed (C : Set (F × ℝ)) (z : F × ℝ) : ℝ := Cᶜ.indicator 1 z

theorem endSpeed_of_mem {z : F × ℝ} (h : z ∈ C) : endSpeed C z = 0 :=
  indicator_of_notMem (notMem_compl_iff.2 h) _

theorem endSpeed_of_notMem {z : F × ℝ} (h : z ∉ C) : endSpeed C z = 1 :=
  indicator_of_mem (show z ∈ Cᶜ from h) _

theorem clockBump_endSpeed_mul {δ t : ℝ} (hδ : 0 < δ) (h : δ ≤ t) (z : F × ℝ) :
    clockBump δ (endSpeed C z * t) = 0 := by
  by_cases hz : z ∈ C
  · rw [endSpeed_of_mem hz, zero_mul, clockBump_zero]
  · rw [endSpeed_of_notMem hz, one_mul, clockBump_of_le hδ h]

open Classical in
/-- The time at a point: near an end of an arc the distance from that end, in the parameter of the
arc, cut off at `δ`; zero at all other points, and near the ends in the set `C`. -/
def endClock (C : Set (F × ℝ)) (a : Fin m → ℝ × ℝ → F × ℝ) (δ : ℝ) (z : F × ℝ) : ℝ :=
  if h : ∃ p : Fin m × ℝ, p.2 ∈ Icc (0 : ℝ) 1 ∧ a p.1 (p.2, 0) = z then
    arcClock δ (fun b => endSpeed C (a h.choose.1 (endTime b, 0))) h.choose.2
  else 0

/-- The time at a point is at most the distance at which it is cut off. -/
theorem endClock_mem_Icc (C : Set (F × ℝ)) (a : Fin m → ℝ × ℝ → F × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (z : F × ℝ) : endClock C a δ z ∈ Icc 0 δ := by
  have hs : ∀ z, endSpeed C z ∈ Icc (0 : ℝ) 1 := fun z => by
    by_cases hz : z ∈ C
    · simp [endSpeed_of_mem hz]
    · simp [endSpeed_of_notMem hz]
  have hb : ∀ z, ∀ {t : ℝ}, 0 ≤ t → clockBump δ (endSpeed C z * t) ∈ Icc 0 δ := fun z t ht =>
    ⟨clockBump_nonneg (mul_nonneg (hs z).1 ht), clockBump_le hδ (mul_nonneg (hs z).1 ht)⟩
  rw [endClock]
  split_ifs with h
  · obtain ⟨ht, -⟩ := h.choose_spec
    set t := h.choose.2
    rw [arcClock]
    rcases le_total t (1 / 2) with h2 | h2
    · rw [clockBump_endSpeed_mul hδ (by linarith : δ ≤ 1 - t), add_zero]
      exact hb _ ht.1
    · rw [clockBump_endSpeed_mul hδ (hδ2.trans h2), zero_add]
      exact hb _ (sub_nonneg.2 ht.2)
  · exact ⟨le_rfl, hδ.le⟩

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The time along an arc. -/
theorem endClock_arc (h : IsBandSystem thickeningModel c a) (δ : ℝ) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : endClock C a δ (a j (t, 0)) =
      arcClock δ (fun b => endSpeed C (a j (endTime b, 0))) t := by
  have hex : ∃ p : Fin m × ℝ, p.2 ∈ Icc (0 : ℝ) 1 ∧ a p.1 (p.2, 0) = a j (t, 0) := ⟨(j, t), ht, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  obtain ⟨e₁, e₂⟩ := h.2.2.2.1 _ _ _ ⟨hex.choose_spec.1, h0⟩ _ ⟨ht, h0⟩ hex.choose_spec.2
  rw [endClock, dif_pos hex, e₁, show hex.choose.2 = t from congrArg Prod.fst e₂]

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A point with a time is near an end of an arc which is not in `C`. -/
theorem exists_of_endClock_ne_zero {δ : ℝ} (hδ : 0 < δ) {z : F × ℝ} (hz : endClock C a δ z ≠ 0) :
    ∃ (j : Fin m) (b : Bool) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧ |t - endTime b| < δ ∧
      a j (endTime b, 0) ∉ C ∧ a j (t, 0) = z := by
  have hex : ∃ p : Fin m × ℝ, p.2 ∈ Icc (0 : ℝ) 1 ∧ a p.1 (p.2, 0) = z := by
    by_contra h
    exact hz (dif_neg h)
  obtain ⟨h1, h2⟩ := hex.choose_spec
  rw [endClock, dif_pos hex] at hz
  set j := hex.choose.1
  set t := hex.choose.2
  have key : ∀ b, clockBump δ (endSpeed C (a j (endTime b, 0)) * |t - endTime b|) ≠ 0 →
      ∃ (j : Fin m) (b : Bool) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧ |t - endTime b| < δ ∧
        a j (endTime b, 0) ∉ C ∧ a j (t, 0) = z := fun b hb =>
    ⟨j, b, t, h1, lt_of_not_ge fun hle => hb (clockBump_endSpeed_mul hδ hle _), fun hC => hb (by
      rw [endSpeed_of_mem hC, zero_mul, clockBump_zero]), h2⟩
  by_cases ht : clockBump δ (endSpeed C (a j (endTime false, 0)) * |t - endTime false|) = 0
  · refine key true fun h => hz ?_
    simp only [endTime, cond_false, cond_true, sub_zero, abs_of_nonneg h1.1, abs_sub_comm t 1,
      abs_of_nonneg (sub_nonneg.2 h1.2)] at ht h
    rw [arcClock]
    simp only [endTime, cond_false, cond_true, ht, h, add_zero]
  · exact key false ht

/-- A property of the parameters near an end holds up to a small distance. -/
theorem eventually_forall_near_end {ι : Type*} [Finite ι] {P : ι → Bool → ℝ → ℝ → Prop}
    (h : ∀ j b, ∀ᶠ q : ℝ × ℝ in 𝓝[Ici 0 ×ˢ Icc 0 1] (0, endTime b), P j b q.1 q.2) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j b, ∀ τ ∈ Icc 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime b| < δ →
      P j b τ t := by
  refine eventually_all.2 fun j => eventually_all.2 fun b => ?_
  obtain ⟨ε, hε, hP⟩ := Metric.mem_nhdsWithin_iff.1 (h j b)
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ τ hτ t ht htb
  refine @hP (τ, t) ⟨?_, hτ.1, ht⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg hτ.1]
  exact ⟨hτ.2.trans_lt hδ.2, htb.trans hδ.2⟩

/-- **Short pushes near the ends** miss a closed set which contains no ends outside `C`. -/
theorem eventually_push_notMem (h : IsBandSystem thickeningModel c a)
    {Ψ : EuclideanHalfSpace 1 × F → F} (hΨ : Continuous Ψ) (hΨ0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    {K : Set (F × ℝ)} (hK : IsClosed K) (hKC : ∀ j b, a j (endTime b, 0) ∉ K \ C) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z, endClock C a δ z ≠ 0 → ∀ τ ∈ Icc 0 δ,
      (Ψ (halfLineMk τ, z.1), z.2) ∉ K := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have key := eventually_forall_near_end (P := fun j b τ t => a j (endTime b, 0) ∉ C →
      (Ψ (halfLineMk τ, (a j (t, 0)).1), (a j (t, 0)).2) ∉ K) fun j b => by
    by_cases hC : a j (endTime b, 0) ∈ C
    · exact .of_forall fun _ hn => absurd hC hn
    have hc : ContinuousOn (fun q : ℝ × ℝ => a j (q.2, 0)) (Ici 0 ×ˢ Icc 0 1) :=
      (h.2.1 j).continuousOn.comp (f := fun q : ℝ × ℝ => (q.2, (0 : ℝ))) (by fun_prop)
        fun q hq => ⟨hq.2, h0⟩
    have hc' : ContinuousOn (fun q : ℝ × ℝ =>
        (Ψ (halfLineMk q.1, (a j (q.2, 0)).1), (a j (q.2, 0)).2)) (Ici 0 ×ˢ Icc 0 1) :=
      (hΨ.comp_continuousOn ((continuous_halfLineMk.comp continuous_fst).continuousOn.prodMk
        (continuous_fst.comp_continuousOn hc))).prodMk (continuous_snd.comp_continuousOn hc)
    refine ((hc' (0, endTime b) ⟨self_mem_Ici, endTime_mem_Icc b⟩).eventually
      (hK.isOpen_compl.mem_nhds fun hm => ?_)).mono fun _ hq _ => hq
    replace hm : (Ψ (halfLineMk 0, (a j (endTime b, 0)).1), (a j (endTime b, 0)).2) ∈ K := hm
    rw [hΨ0] at hm
    exact hKC j b ⟨hm, hC⟩
  filter_upwards [key, self_mem_nhdsWithin] with δ hδ hδ0 z hz τ hτ
  obtain ⟨j, b, t, ht, htb, hC, rfl⟩ := exists_of_endClock_ne_zero hδ0 hz
  exact hδ j b τ hτ t ht htb hC

variable [T2Space F]

/-- **The clock along the bands of another system.**  Let a system of bands run along the arcs
outside a compact set `K` in the interior.  Then it reads the clock, cut off at a small distance,
near the ends of its arcs outside the closed set `C` with a constant speed, and zero everywhere
else. -/
theorem eventually_endClock_eq (h : IsBandSystem thickeningModel c a)
    (h' : IsBandSystem thickeningModel c' a') {K : Set (F × ℝ)} (hK : IsCompact K)
    (hKb : ∀ p ∈ K, p.1 ∉ (𝓡∂ 2).boundary F) (hC : IsClosed C)
    (hrun : ∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∉ K →
      (core c' a' x s).1 ∉ (𝓡∂ 2).boundary F → RunsAlongAt c' a' c a x s) :
    ∃ v : Fin m' → Bool → ℝ, (∀ j b, 0 < v j b) ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ z ∈ K ∪ C, endClock C a δ z = 0) ∧ (∀ i s, endClock C a δ (c' i (s, 0)) = 0) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, endClock C a δ (a' j (t, 0)) =
        arcClock δ (fun b => endSpeed C (a' j (endTime b, 0)) * v j b) t := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  choose j₀ e v η hv hη hη1 hvη hall using
    exists_end_affine_of_runsAlongAt h h' hK.isClosed hKb hrun
  -- shorter windows
  let θ : Fin m' → Bool → ℝ := fun j b => min (η j b) (min (1 / 2) (1 / (2 * v j b)))
  have hθ : ∀ j b, 0 < θ j b := fun j b =>
    lt_min (hη j b) (lt_min (by norm_num) (by have := hv j b; positivity))
  have hθ2 : ∀ j b, θ j b ≤ 1 / 2 := fun j b => (min_le_right _ _).trans (min_le_left _ _)
  have hvθ : ∀ j b, v j b * θ j b ≤ 1 / 2 := fun j b => by
    have h1 : θ j b ≤ 1 / (2 * v j b) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := hv j b
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- the compact set in the interior on which the clock is zero
  set M : Set (F × ℝ) := (K ∪ ⋃ i, (fun s => c' i (s, 0)) '' Icc (0 : ℝ) 1) ∪
    ⋃ j, (fun t => a' j (t, 0)) '' Icc (θ j false) (1 - θ j true) with hM
  have hsub : ∀ j, Icc (θ j false) (1 - θ j true) ⊆ Icc (0 : ℝ) 1 := fun j =>
    Icc_subset_Icc (hθ j false).le (by linarith [hθ j true])
  have hMc : IsCompact M := by
    refine (hK.union (isCompact_iUnion fun i => isCompact_Icc.image ?_)).union
      (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn ?_)
    · exact (h'.1.1 i).continuous.comp (by fun_prop)
    · exact (h'.2.1 j).continuousOn.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop)
        fun t ht => ⟨hsub j ht, h0⟩
  have hMb : ∀ z ∈ M, z ∉ thickeningModel.boundary (F × ℝ) := by
    rintro z ((hz | hz) | hz) hb
    · rw [ModelWithCorners.boundary_of_boundaryless_right] at hb
      exact hKb z hz hb.1
    · obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hz
      exact (thickeningModel.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (h'.1.2.2.2.2 i s 0 (by norm_num)) hb
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hz
      rcases (h'.2.2.2.2.1 j (t, 0) ⟨hsub j ht, h0⟩).1 hb with rfl | rfl
      · exact (hθ j false).not_ge ht.1
      · linarith [ht.2, hθ j true]
  have hnear : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (j : Fin m) (b : Bool), ∀ τ ∈ Icc 0 δ,
      ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime b| < δ → a j (endTime b, 0) ∉ C → a j (t, 0) ∉ M ∪ C :=
    eventually_forall_near_end (P := fun j b _ t => a j (endTime b, 0) ∉ C → a j (t, 0) ∉ M ∪ C)
      fun j b => by
        by_cases hjC : a j (endTime b, 0) ∈ C
        · exact .of_forall fun _ hn => absurd hjC hn
        have hc : ContinuousOn (fun q : ℝ × ℝ => a j (q.2, 0)) (Ici 0 ×ˢ Icc 0 1) :=
          (h.2.1 j).continuousOn.comp (f := fun q : ℝ × ℝ => (q.2, (0 : ℝ))) (by fun_prop)
            fun q hq => ⟨hq.2, h0⟩
        refine ((hc (0, endTime b) ⟨self_mem_Ici, endTime_mem_Icc b⟩).eventually
          ((hMc.isClosed.union hC).isOpen_compl.mem_nhds ?_)).mono fun _ hq _ => hq
        rintro (hm | hm)
        · exact hMb _ hm ((h.2.2.2.2.1 j (endTime b, 0) ⟨endTime_mem_Icc b, h0⟩).2
            (by cases b <;> simp [endTime]))
        · exact hjC hm
  refine ⟨v, hv, ?_⟩
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 / 2 ∧ ∀ j b, δ ≤ v j b * θ j b :=
    nhdsWithin_le_nhds ((eventually_le_nhds (by norm_num)).and (eventually_all.2 fun j =>
      eventually_all.2 fun b => eventually_le_nhds (mul_pos (hv j b) (hθ j b))))
  filter_upwards [hnear, hsmall, self_mem_nhdsWithin] with δ hδM hδ hδ0
  replace hδ0 : 0 < δ := hδ0
  have hzero : ∀ z ∈ M ∪ C, endClock C a δ z = 0 := fun z hz => by
    by_contra hne
    obtain ⟨j, b, t, ht, htb, hjC, rfl⟩ := exists_of_endClock_ne_zero hδ0 hne
    exact hδM j b 0 ⟨le_rfl, hδ0.le⟩ t ht htb hjC hz
  refine ⟨fun z hz => hzero z (hz.imp_left fun h => .inl (.inl h)), fun i s => ?_,
    fun j t ht => ?_⟩
  · have hper : Periodic (fun s => c' i (s, 0)) 1 := fun s => h'.1.2.1 i s 0
    obtain ⟨s', hs', e'⟩ := hper.exists_mem_Ico₀ one_pos s
    exact (congrArg (endClock C a δ) e').trans
      (hzero _ (.inl (.inl (.inr (mem_iUnion.2 ⟨i, s', Ico_subset_Icc_self hs', rfl⟩)))))
  · obtain ⟨hδ2, hδv⟩ := hδ
    rw [arcClock]
    -- near an end
    have hend : ∀ b, ∀ τ ∈ Icc 0 (θ j b), endClock C a δ (a' j (cond b (1 - τ) τ, 0)) =
        clockBump δ (endSpeed C (a' j (endTime b, 0)) * v j b * τ) := by
      intro b τ hτ
      have hvτ : v j b * τ ∈ Icc (0 : ℝ) (1 / 2) := ⟨mul_nonneg (hv j b).le hτ.1,
        (mul_le_mul_of_nonneg_left hτ.2 (hv j b).le).trans (hvθ j b)⟩
      have hb : a' j (endTime b, 0) = a (j₀ j b) (endTime (e j b), 0) := by
        have := hall j b 0 ⟨le_rfl, (hη j b).le⟩ 0 h0
        rw [mul_zero, sub_zero] at this
        cases b <;> cases h1 : e j _ <;> rw [h1] at this <;> exact this
      rw [hall j b τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩ 0 h0, hb, mul_assoc]
      cases e j b
      · rw [cond_false, endClock_arc h δ _ ⟨hvτ.1, by linarith [hvτ.2]⟩, arcClock,
          clockBump_endSpeed_mul hδ0 (by linarith [hvτ.2] : δ ≤ 1 - v j b * τ), add_zero]
      · rw [cond_true, endClock_arc h δ _ ⟨by linarith [hvτ.2], by linarith [hvτ.1]⟩, arcClock,
          sub_sub_cancel, clockBump_endSpeed_mul hδ0 (by linarith [hvτ.2] : δ ≤ 1 - v j b * τ),
          zero_add]
    have hfar : ∀ b τ, θ j b ≤ τ →
        clockBump δ (endSpeed C (a' j (endTime b, 0)) * v j b * τ) = 0 := fun b τ hτ => by
      rw [mul_assoc]
      exact clockBump_endSpeed_mul hδ0
        ((hδv j b).trans (mul_le_mul_of_nonneg_left hτ (hv j b).le)) _
    by_cases h1 : t ≤ θ j false
    · rw [hfar true (1 - t) (by linarith [hθ2 j false, hθ2 j true]), add_zero]
      exact hend false t ⟨ht.1, h1⟩
    by_cases h2 : 1 - t ≤ θ j true
    · rw [hfar false t (not_le.1 h1).le, zero_add]
      simpa using hend true (1 - t) ⟨sub_nonneg.2 ht.2, h2⟩
    · rw [hfar false t (not_le.1 h1).le, hfar true _ (not_le.1 h2).le, add_zero]
      exact hzero _ (.inl (.inr (mem_iUnion.2 ⟨j, t, ⟨(not_le.1 h1).le, by linarith⟩, rfl⟩)))

end Published2.Links.StatedTangle
