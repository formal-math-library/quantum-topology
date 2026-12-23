/-
The part of a page off a tube about the binding.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.Knot.TubeTopology

/-!
# Pages without a collar

A page without the points of a thin closed tube about the binding is pushed into itself along the
rays of the tube.  So it stays connected without arcs that are straight in the tube, if these do not
disconnect the page.

## Main definitions

* `FurtherProofs.ContactClass.thickLink T r`: the closed tube of radius `r`.
* `FurtherProofs.ContactClass.tubePage T π r`: the page of angle `π` off the closed tube.

## Main results

* `FurtherProofs.ContactClass.isPreconnected_tubePage_diff`: the page off the tube and arcs.
* `FurtherProofs.ContactClass.exists_forall_thickLink`: thin tubes meet strips in their ends.
-/

open Set Function Filter Topology Metric FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (π : M → ℂ) (r : ℝ)

/-- The closed tube of radius `r` about the link. -/
def thickLink : Set M := ⋃ i, T i '' {p | ‖p.2‖ ≤ r}

/-- The page of angle `π` without the closed tube of radius `r`. -/
def tubePage : Set M := {q | π q = -1} \ thickLink T r

variable {T π r}

/-- The points of the tube of radius `r`. -/
theorem apply_mem_thickLink {i : Fin n} {t : ℝ} {w : ℂ} : T i (t, w) ∈ thickLink T r ↔ ‖w‖ ≤ r := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, _, h, rfl⟩⟩
  obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 h
  rw [← (T.injective (s := p.1) (w := p.2) he).2.1]
  exact hp

/-- The tubes about the link are nested. -/
theorem monotone_thickLink : Monotone (thickLink T) := fun _ _ h =>
  iUnion_mono fun _ => image_mono fun _ hp => le_trans hp h

/-- The closed tubes are closed. -/
theorem isClosed_thickLink [T2Space M] : IsClosed (thickLink T r) := by
  refine isClosed_iUnion_of_finite fun i => ?_
  have h : T i '' {p | ‖p.2‖ ≤ r} = T i '' (Icc 0 (2 * Real.pi) ×ˢ closedBall 0 r) := by
    refine Subset.antisymm ?_ (image_mono fun p hp => mem_closedBall_zero_iff.1 hp.2)
    rintro _ ⟨⟨t, w⟩, hp, rfl⟩
    obtain ⟨s, hs, he⟩ := (show Periodic (fun s => T i (s, w)) (2 * Real.pi) from fun s =>
      T.periodic i s w).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(s, w), ⟨Ico_subset_Icc_self hs, mem_closedBall_zero_iff.2 hp⟩, he.symm⟩
  rw [h]
  exact ((isCompact_Icc.prod (isCompact_closedBall 0 r)).image (T.continuous i)).isClosed

/-- A compact set off the link misses a thin tube. -/
theorem exists_disjoint_thickLink [T2Space M] {K : Set M} (hK : IsCompact K)
    (hKL : Disjoint K (⋃ i, range (L i))) : ∃ r > 0, Disjoint K (thickLink T r) := by
  have hcov : K ⊆ ⋃ r : {r : ℝ // 0 < r}, (thickLink T r)ᶜ := by
    intro x hx
    by_cases hT : ∃ i p, T i p = x
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := hT
      have hw : w ≠ 0 := by
        rintro rfl
        rw [T.core] at hx
        exact disjoint_left.1 hKL hx (mem_iUnion.2 ⟨i, mem_range_self t⟩)
      refine mem_iUnion.2 ⟨⟨‖w‖ / 2, half_pos (norm_pos_iff.2 hw)⟩, fun h => ?_⟩
      have := apply_mem_thickLink.1 h
      linarith [norm_pos_iff.2 hw]
    · refine mem_iUnion.2 ⟨⟨1, one_pos⟩, fun h => hT ?_⟩
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
      exact ⟨i, p, hp⟩
  have : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, one_pos⟩⟩
  obtain ⟨⟨r, hr⟩, h⟩ := hK.elim_directed_cover _ (fun r => isClosed_thickLink.isOpen_compl) hcov
    (directed_of_isDirected_ge fun r s h => compl_subset_compl.2 (monotone_thickLink h))
  exact ⟨r, hr, disjoint_left.2 h⟩

/-- The points of the thinner open tube are not in the closure of the page off the tube. -/
theorem notMem_closure_tubePage {i : Fin n} {t : ℝ} {w : ℂ} (hw : ‖w‖ < r) :
    T i (t, w) ∉ closure (tubePage T π r) := by
  have hO : IsOpen (T i '' {p | ‖p.2‖ < r}) :=
    T.isOpenMap i _ (isOpen_lt continuous_snd.norm continuous_const)
  refine fun h => ?_
  obtain ⟨_, ⟨⟨t, w⟩, (hp : ‖w‖ < r), rfl⟩, hx⟩ := mem_closure_iff.1 h _ hO ⟨(t, w), hw, rfl⟩
  exact hx.2 (apply_mem_thickLink.2 hp.le)

/-- A point of the plane moved away from the origin, off the disc of radius `r`; the points of norm
at least `2 r` stay. -/
def pushOut (r : ℝ) (w : ℂ) : ℂ := (max (r / ‖w‖ + 1 / 2) 1 : ℝ) * w

/-- The push is continuous off the origin. -/
theorem continuousAt_pushOut {w : ℂ} (hw : w ≠ 0) : ContinuousAt (pushOut r) w := by
  have h := norm_ne_zero_iff.2 hw
  unfold pushOut
  fun_prop (disch := assumption)

/-- The norm after the push. -/
theorem norm_pushOut {w : ℂ} (hw : w ≠ 0) : ‖pushOut r w‖ = max (r + ‖w‖ / 2) ‖w‖ := by
  have h := norm_pos_iff.2 hw
  rw [pushOut, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_max_of_lt_right one_pos), max_mul_of_nonneg _ _ h.le, one_mul, add_mul,
    div_mul_cancel₀ _ h.ne', one_div_mul_eq_div]

open Classical in
/-- The push along the rays of the tube, off the closed tube of radius `r`. -/
def pushIn (T : Knot.Tube L) (r : ℝ) (x : M) : M :=
  if h : ∃ (i : Fin n) (p : ℝ × ℂ), T i p = x then
    T h.choose (h.choose_spec.choose.1, pushOut r h.choose_spec.choose.2) else x

/-- The push in the tube. -/
theorem pushIn_apply (i : Fin n) (t : ℝ) (w : ℂ) :
    pushIn T r (T i (t, w)) = T i (t, pushOut r w) := by
  have h : ∃ (j : Fin n) (p : ℝ × ℂ), T j p = T i (t, w) := ⟨i, _, rfl⟩
  rw [pushIn, dif_pos h]
  obtain ⟨h1, h2, h3⟩ := T.injective h.choose_spec.choose_spec
  exact T.apply_eq_iff.2 ⟨h1, congrArg _ h2, h3⟩

/-- Off the tube of radius `2 r` nothing is pushed. -/
theorem pushIn_eq_self (hr : 0 < r) {x : M} (hx : x ∉ thickLink T (2 * r)) : pushIn T r x = x := by
  by_cases h : ∃ (i : Fin n) (p : ℝ × ℂ), T i p = x
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
    rw [apply_mem_thickLink, not_le] at hx
    rw [pushIn_apply, pushOut, max_eq_right, Complex.ofReal_one, one_mul]
    have : r / ‖w‖ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]
      linarith
    linarith
  · rw [pushIn, dif_neg h]

/-- The push is continuous off the link. -/
theorem continuousAt_pushIn [T2Space M] (hr : 0 < r) {x : M} (hx : x ∉ ⋃ i, range (L i)) :
    ContinuousAt (pushIn T r) x := by
  by_cases h : x ∈ thickLink T (2 * r)
  · obtain ⟨i, ⟨t, w⟩, -, rfl⟩ := mem_iUnion.1 h
    have hw : w ≠ 0 := by
      rintro rfl
      exact hx (mem_iUnion.2 ⟨i, t, (T.core i t).symm⟩)
    refine Tendsto.mono_left ?_ ((T.isOpenMap i).nhds_le (t, w))
    rw [tendsto_map'_iff, pushIn_apply]
    have h1 : ContinuousAt (fun p : ℝ × ℂ => T i (p.1, pushOut r p.2)) (t, w) :=
      (T.continuous i).continuousAt.comp
        (continuousAt_fst.prodMk (ContinuousAt.comp (continuousAt_pushOut hw) continuousAt_snd))
    exact Tendsto.congr (fun p => (pushIn_apply i p.1 p.2).symm) h1
  · refine continuousAt_id.congr ?_
    filter_upwards [isClosed_thickLink.isOpen_compl.mem_nhds h] with y hy
    exact (pushIn_eq_self hr hy).symm

/-- On the page the second coordinate of the tube is negative. -/
theorem eq_neg_norm (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {i : Fin n} {t : ℝ}
    {w : ℂ} (hw : w ≠ 0) : π (T i (t, w)) = -1 ↔ w = -(‖w‖ : ℂ) := by
  rw [hπ i t w hw, div_eq_iff (by exact_mod_cast (norm_pos_iff.2 hw).ne'), neg_one_mul]

/-- The other points of the page are in the thinner open tube. -/
theorem exists_eq_of_notMem_closure (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hr : 0 < r) {x : M} (hx : π x = -1) (hx' : x ∉ closure (tubePage T π r)) :
    ∃ i t, ∃ w : ℂ, ‖w‖ < r ∧ T i (t, w) = x := by
  have h : x ∈ thickLink T r := by_contra fun h => hx' (subset_closure ⟨hx, h⟩)
  obtain ⟨i, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 h
  refine ⟨i, t, w, lt_of_le_of_ne hw fun hwr => hx' ?_, rfl⟩
  have hwe := (eq_neg_norm hπ (norm_pos_iff.1 (hr.trans_eq hwr.symm))).1 hx
  have hc : ContinuousWithinAt (fun s : ℝ => T i (t, ((-s : ℝ) : ℂ))) (Ioi r) r :=
    ((T.continuous i).comp (by fun_prop)).continuousWithinAt
  have h1 := hc.mem_closure_image (by rw [closure_Ioi]; exact self_mem_Ici)
  rw [hwe, hwr, ← Complex.ofReal_neg]
  refine closure_mono (image_subset_iff.2 fun s hs => ?_) h1
  have hs0 : 0 < s := hr.trans hs
  have hn : ‖((-s : ℝ) : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hs0]
  refine ⟨?_, fun h => ?_⟩
  · rw [mem_ofPred_eq, eq_neg_norm hπ (norm_pos_iff.1 (hs0.trans_eq hn.symm)), hn]
    push_cast
    rfl
  · rw [apply_mem_thickLink, hn] at h
    exact h.not_gt hs

/-- **The page off the tube and arcs.**  A set that consists of rays in the tube and does not
disconnect the page does not disconnect its part off a thinner tube. -/
theorem isPreconnected_tubePage_diff [T2Space M]
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (hr : 0 < r) {A : Set M}
    (hA : ∀ i t, ∀ x ∈ Ioc 0 (2 * r), ∀ y ∈ Ioc 0 (2 * r), T i (t, ((-x : ℝ) : ℂ)) ∈ A →
      T i (t, ((-y : ℝ) : ℂ)) ∈ A)
    (hconn : IsPreconnected (({q | π q = -1} \ ⋃ i, range (L i)) \ A)) :
    IsPreconnected (tubePage T π r \ A) := by
  have hLr : ⋃ i, range (L i) ⊆ thickLink T r := by
    refine iUnion_subset fun i => ?_
    rintro _ ⟨t, rfl⟩
    rw [← T.core, apply_mem_thickLink, norm_zero]
    exact hr.le
  convert hconn.image (pushIn T r) fun x hx => (continuousAt_pushIn hr hx.1.2).continuousWithinAt
    using 1
  refine Subset.antisymm (fun y hy => ?_) ?_
  · by_cases h : y ∈ thickLink T (2 * r)
    · obtain ⟨i, ⟨t, w⟩, hw2, rfl⟩ := mem_iUnion.1 h
      have hwr : r < ‖w‖ := not_le.1 fun h => hy.1.2 (apply_mem_thickLink.2 h)
      have hw : w ≠ 0 := norm_pos_iff.1 (hr.trans hwr)
      have hwe := (eq_neg_norm hπ hw).1 hy.1.1
      have hw2 : ‖w‖ ≤ 2 * r := hw2
      set ρ := ‖w‖
      have hx : 0 < 2 * (ρ - r) := by linarith
      have hne : (((-(2 * (ρ - r)) : ℝ)) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        linarith
      have hnorm : ‖(((-(2 * (ρ - r)) : ℝ)) : ℂ)‖ = 2 * (ρ - r) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hx]
      refine ⟨T i (t, ((-(2 * (ρ - r)) : ℝ) : ℂ)), ⟨⟨?_, fun h => ?_⟩, fun h => hy.2 ?_⟩, ?_⟩
      · rw [mem_ofPred_eq, eq_neg_norm hπ hne, hnorm]
        push_cast
        ring
      · obtain ⟨l, s, hs⟩ := mem_iUnion.1 h
        rw [← T.core] at hs
        exact hne (T.injective hs).2.1.symm
      · rw [hwe, ← Complex.ofReal_neg]
        exact hA i t _ ⟨hx, by linarith⟩ ρ ⟨by linarith, hw2⟩ h
      · rw [pushIn_apply, pushOut, hnorm, max_eq_left, hwe]
        · congr 2
          rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]
          congr 1
          have : ρ - r ≠ 0 := by linarith
          field_simp
          ring
        · have : 1 / 2 ≤ r / (2 * (ρ - r)) := by
            rw [div_le_div_iff₀ two_pos hx]
            linarith
          linarith
    · exact ⟨y, ⟨⟨hy.1.1, fun h => hy.1.2 (hLr h)⟩, hy.2⟩, pushIn_eq_self hr h⟩
  · rintro _ ⟨x, ⟨⟨hx, hxL⟩, hxA⟩, rfl⟩
    by_cases h : x ∈ thickLink T (2 * r)
    · obtain ⟨i, ⟨t, w⟩, hw2, rfl⟩ := mem_iUnion.1 h
      have hw : w ≠ 0 := by
        rintro rfl
        exact hxL (mem_iUnion.2 ⟨i, t, (T.core i t).symm⟩)
      have hwe := (eq_neg_norm hπ hw).1 hx
      have hw2 : ‖w‖ ≤ 2 * r := hw2
      have hw0 := norm_pos_iff.2 hw
      have hn := norm_pushOut (r := r) hw
      rw [max_eq_left (by linarith)] at hn
      have hne : pushOut r w ≠ 0 := norm_pos_iff.1 (by rw [hn]; positivity)
      have hpe : pushOut r w = -(‖pushOut r w‖ : ℂ) := by
        rw [hn, pushOut, max_eq_left]
        · conv_lhs => rw [hwe, norm_neg, Complex.norm_real, norm_norm]
          rw [mul_neg, ← Complex.ofReal_mul]
          congr 2
          have := hw0.ne'
          field_simp
        · have : 1 / 2 ≤ r / ‖w‖ := by
            rw [div_le_div_iff₀ two_pos hw0]
            linarith
          linarith
      rw [pushIn_apply]
      refine ⟨⟨(eq_neg_norm hπ hne).2 hpe, fun h => ?_⟩, fun h => hxA ?_⟩
      · rw [apply_mem_thickLink, hn] at h
        linarith
      · rw [hpe, hn, ← Complex.ofReal_neg] at h
        rw [hwe, ← Complex.ofReal_neg]
        exact hA i t _ ⟨by positivity, by linarith⟩ ‖w‖ ⟨hw0, hw2⟩ h
    · rw [pushIn_eq_self hr h]
      exact ⟨⟨hx, fun h' => h (monotone_thickLink (by linarith) h')⟩, hxA⟩

/-- **Thin tubes meet strips in their ends.** -/
theorem exists_forall_thickLink [T2Space M] {κ : Type*} [Finite κ] {δ : ℝ} {F : κ → ℝ × ℝ → M}
    (hF : IsStripSystem π T δ F) : ∃ r₀ > 0, ∃ k₀ k₁ : κ → ℝ,
      (∀ i, r₀ < k₀ i * δ ∧ r₀ < k₁ i * δ) ∧
      (∀ r ≤ r₀, ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        F i p ∈ thickLink T r ↔ k₀ i * p.1 ≤ r ∨ k₁ i * (1 - p.1) ≤ r) ∧
      ∀ i, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ j t, ∀ x ∈ Ioc 0 r₀, ∀ y ∈ Ioc 0 r₀,
        T j (t, ((-x : ℝ) : ℂ)) ∈ (fun s => F i (s, u)) '' Icc 0 1 →
          T j (t, ((-y : ℝ) : ℂ)) ∈ (fun s => F i (s, u)) '' Icc 0 1 := by
  have hδ := hF.pos
  have hδ4 := hF.le_quarter
  choose j₁ t₁ c₁ k₁ hc₁ hk₁ _ h₁ using hF.exists_end_one
  choose j₀ t₀ c₀ k₀ hc₀ hk₀ _ h₀ using hF.exists_end_zero
  have hK : IsCompact (⋃ i, F i '' (Icc δ (1 - δ) ×ˢ Icc (-1) 1)) :=
    isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((hF.continuousOn i).mono (prod_mono_left (Icc_subset_Icc hδ.le (by linarith))))
  obtain ⟨r₁, hr₁, hd⟩ := exists_disjoint_thickLink (T := T) hK (by
    refine disjoint_left.2 fun x hx => ?_
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact (hF.mem_page i p ⟨⟨hδ.trans_le hp.1.1, hp.1.2.trans_lt (by linarith)⟩, hp.2⟩).2)
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r < k₀ i * δ ∧ r < k₁ i * δ :=
    eventually_all.2 fun i => (nhdsWithin_le_nhds
      ((gt_mem_nhds (mul_pos (hk₀ i) hδ)).and (gt_mem_nhds (mul_pos (hk₁ i) hδ))))
  obtain ⟨r₀, hr0k, hr₀, hr01⟩ := (hsmall.and (Ioo_mem_nhdsGT hr₁)).exists
  have hiff : ∀ r ≤ r₀, ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      F i p ∈ thickLink T r ↔ k₀ i * p.1 ≤ r ∨ k₁ i * (1 - p.1) ≤ r := by
    rintro r hr i ⟨s, u⟩ ⟨hs, hu⟩
    have e0 : δ < s → r < k₀ i * s := fun h =>
      hr.trans_lt ((hr0k i).1.trans (mul_lt_mul_of_pos_left h (hk₀ i)))
    have e1 : s < 1 - δ → r < k₁ i * (1 - s) := fun h =>
      hr.trans_lt ((hr0k i).2.trans (mul_lt_mul_of_pos_left (by linarith) (hk₁ i)))
    rcases le_or_gt s δ with h | h
    · rw [h₀ i s ⟨hs.1, h⟩ u hu, apply_mem_thickLink, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg (hk₀ i).le hs.1)]
      exact (or_iff_left (e1 (by linarith)).not_ge).symm
    · rw [or_iff_right (e0 h).not_ge]
      rcases le_or_gt (1 - δ) s with h' | h'
      · rw [h₁ i s ⟨h', hs.2⟩ u hu, apply_mem_thickLink, Complex.norm_real, Real.norm_eq_abs,
          abs_neg, abs_of_nonneg (mul_nonneg (hk₁ i).le (by linarith [hs.2]))]
      · refine iff_of_false (fun h2 => disjoint_left.1 hd (mem_iUnion.2 ⟨i, (s, u),
          ⟨⟨h.le, h'.le⟩, hu⟩, rfl⟩) (monotone_thickLink (hr.trans hr01.le) h2)) (e1 h').not_ge
  refine ⟨r₀, hr₀, k₀, k₁, hr0k, hiff, fun i u hu j t x hx y hy => ?_⟩
  rintro ⟨s, hs, he⟩
  have he' : F i (s, u) = T j (t, ((-x : ℝ) : ℂ)) := he
  have hmem : F i (s, u) ∈ thickLink T r₀ := by
    rw [he', apply_mem_thickLink, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hx.1]
    exact hx.2
  rcases (hiff r₀ le_rfl i (s, u) ⟨hs, hu⟩).1 hmem with h | h
  · have hsδ : s ≤ δ := (lt_of_mul_lt_mul_left (h.trans_lt (hr0k i).1) (hk₀ i).le).le
    rw [h₀ i s ⟨hs.1, hsδ⟩ u hu, T.apply_eq_iff] at he'
    have hyδ : y / k₀ i ≤ δ := (div_le_iff₀' (hk₀ i)).2 (hy.2.trans (hr0k i).1.le)
    have hy0 : 0 ≤ y / k₀ i := div_nonneg hy.1.le (hk₀ i).le
    refine ⟨y / k₀ i, ⟨hy0, by linarith⟩, (h₀ i _ ⟨hy0, hyδ⟩ u hu).trans ?_⟩
    rw [mul_div_cancel₀ _ (hk₀ i).ne']
    exact T.apply_eq_iff.2 ⟨he'.1, rfl, he'.2.2⟩
  · have hsδ : 1 - s ≤ δ := (lt_of_mul_lt_mul_left (h.trans_lt (hr0k i).2) (hk₁ i).le).le
    rw [h₁ i s ⟨by linarith, hs.2⟩ u hu, T.apply_eq_iff] at he'
    have hyδ : y / k₁ i ≤ δ := (div_le_iff₀' (hk₁ i)).2 (hy.2.trans (hr0k i).2.le)
    have hy0 : 0 ≤ y / k₁ i := div_nonneg hy.1.le (hk₁ i).le
    refine ⟨1 - y / k₁ i, ⟨by linarith, by linarith⟩,
      (h₁ i _ ⟨by linarith, by linarith⟩ u hu).trans ?_⟩
    rw [sub_sub_cancel, mul_div_cancel₀ _ (hk₁ i).ne']
    exact T.apply_eq_iff.2 ⟨he'.1, rfl, he'.2.2⟩

end FurtherProofs.ContactClass
