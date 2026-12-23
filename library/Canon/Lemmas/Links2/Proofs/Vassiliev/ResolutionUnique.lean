/-
The resolutions of a singular link with arcs are determined by the signs.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Separation

/-!
# Resolutions of singular links are unique

Two families of links that leave a singular link and separate its branches at each double point to
the same side consist of isotopic links.  Both are joined to one family that pushes one branch at
each double point along a fixed vector.

## Main result

* `Published2.Links.Vassiliev.isResolution_unique`.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Filter Function Module Canon

namespace Published2.Links.Vassiliev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {c a : ℕ} {S : SingularProperLink J M c a}

/-- The time and the place in a family of links that belong to a point of the square of times. -/
def slideTime (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ := ((1 - z.1.1) * z.1.2, z.2)

theorem contDiff_slideTime : ContDiff ℝ ∞ slideTime := by
  unfold slideTime
  fun_prop

open scoped Classical in
/-- A family of links slowed down by the factor `1 - r`, and pushed within the windows, in the
chart at the double point, along a vector with speed `r`. -/
def slide (Q : S.doublePoints → Fin c ⊕ Fin a → Set ℝ)
    (β : S.doublePoints → Fin c ⊕ Fin a → ℝ → ℝ) (v : S.doublePoints → E)
    (F : Fin c ⊕ Fin a → ℝ × ℝ → M) (k : Fin c ⊕ Fin a) (z : (ℝ × ℝ) × ℝ) : M :=
  if h : ∃ x, z.2 ∈ Q x k then
    (extChartAt J (h.choose : M)).symm (extChartAt J (h.choose : M) (F k (slideTime z)) +
      (z.1.1 * z.1.2 * β h.choose k z.2) • v h.choose)
  else F k (slideTime z)

variable {p q : S.doublePoints → ComponentParam c a} {Q : S.doublePoints → Fin c ⊕ Fin a → Set ℝ}
  {β : S.doublePoints → Fin c ⊕ Fin a → ℝ → ℝ} (h : S.IsWindows p q Q β) (v : S.doublePoints → E)
  {F : Fin c ⊕ Fin a → ℝ × ℝ → M}

include h in
/-- The push in the window of a double point. -/
theorem slide_of_mem {x : S.doublePoints} {k : Fin c ⊕ Fin a} (l : ℝ × ℝ) {t : ℝ}
    (ht : t ∈ componentDomain k) (hx : t ∈ Q x k) :
    slide Q β v F k (l, t) = (extChartAt J (x : M)).symm
      (extChartAt J (x : M) (F k (slideTime (l, t))) + (l.1 * l.2 * β x k t) • v x) := by
  have he : ∃ x, (l, t).2 ∈ Q x k := ⟨x, hx⟩
  have e : he.choose = x := (h.window x k t ht hx).2.2 _ (Or.inl he.choose_spec)
  rw [slide, dif_pos he, e]

/-- Outside the windows nothing is pushed. -/
theorem slide_of_forall_notMem {k : Fin c ⊕ Fin a} (l : ℝ × ℝ) {t : ℝ} (ht : ∀ x, t ∉ Q x k) :
    slide Q β v F k (l, t) = F k (slideTime (l, t)) := by
  rw [slide, dif_neg fun ⟨x, hx⟩ => ht x hx]

/-- The parameters at which the family is defined and stays in the interior of the charts. -/
def slideDomain (Q : S.doublePoints → Fin c ⊕ Fin a → Set ℝ)
    (β : S.doublePoints → Fin c ⊕ Fin a → ℝ → ℝ) (v : S.doublePoints → E)
    (U : Fin c ⊕ Fin a → Set (ℝ × ℝ)) (F : Fin c ⊕ Fin a → ℝ × ℝ → M) (k : Fin c ⊕ Fin a) :
    Set ((ℝ × ℝ) × ℝ) :=
  {z | slideTime z ∈ U k ∧ (z.2 ∈ componentDomain k → ∀ x, z.2 ∈ Q x k →
    F k (slideTime z) ∈ (extChartAt J (x : M)).source ∧
      extChartAt J (x : M) (F k (slideTime z)) + (z.1.1 * z.1.2 * β x k z.2) • v x ∈
        interior (extChartAt J (x : M)).target)}

variable [IsManifold J ∞ M] {U : Fin c ⊕ Fin a → Set (ℝ × ℝ)} {P : Set ℝ}
  (hF : IsImmersionDeformation J S.circle S.arc U P 0 F)

omit [IsManifold J ∞ M] in
include hF in
/-- The slowed down family is smooth. -/
theorem contMDiffWithinAt_slideTime {k : Fin c ⊕ Fin a} {z : (ℝ × ℝ) × ℝ} (hz : slideTime z ∈ U k)
    (ht : z.2 ∈ componentDomain k) :
    ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) J ∞ (fun y => F k (slideTime y))
      (univ ×ˢ componentDomain k) z := by
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J ∞ (F k) (univ ×ˢ componentDomain k) (slideTime z) :=
    ((hF.smooth k) _ ⟨hz, mem_univ _, ht⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds ((hF.isOpen k).mem_nhds hz)) self_mem_nhdsWithin)
  exact h1.comp z contDiff_slideTime.contMDiff.contMDiffAt.contMDiffWithinAt
    fun y hy => ⟨mem_univ _, hy.2⟩

include h hF in
/-- The family in a chart, pushed, is smooth. -/
theorem contMDiffWithinAt_pushed {x : S.doublePoints} {k : Fin c ⊕ Fin a} {z : (ℝ × ℝ) × ℝ}
    (hz : slideTime z ∈ U k) (ht : z.2 ∈ componentDomain k)
    (hsrc : F k (slideTime z) ∈ (extChartAt J (x : M)).source) :
    ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, E) ∞
      (fun y => extChartAt J (x : M) (F k (slideTime y)) + (y.1.1 * y.1.2 * β x k y.2) • v x)
      (univ ×ˢ componentDomain k) z := by
  have hsrc' : F k (slideTime z) ∈ (chartAt H (x : M)).source := by
    simpa only [extChartAt_source] using hsrc
  have h1 := (contMDiffAt_extChartAt' (I := J) (n := ∞) (x := (x : M)) hsrc'
    ).comp_contMDiffWithinAt z (contMDiffWithinAt_slideTime hF hz ht)
  have h2 : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ => (y.1.1 * y.1.2 * β x k y.2) • v x :=
    (((contDiff_fst.comp contDiff_fst).mul (contDiff_snd.comp contDiff_fst)).mul
      ((h.contDiff x k).comp contDiff_snd)).smul contDiff_const
  exact h1.add h2.contMDiff.contMDiffAt.contMDiffWithinAt

include h hF in
/-- The domain of the pushed family is open. -/
theorem isOpen_slideDomain (k : Fin c ⊕ Fin a) : IsOpen (slideDomain (J := J) Q β v U F k) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have h0 : ∀ᶠ y in 𝓝 z, slideTime y ∈ U k :=
    contDiff_slideTime.continuous.continuousAt.eventually_mem ((hF.isOpen k).mem_nhds hz.1)
  by_cases hzd : z.2 ∈ componentDomain k
  swap
  · filter_upwards [h0, continuous_snd.continuousAt.eventually_mem
      ((isClosed_componentDomain k).isOpen_compl.mem_nhds hzd)] with y hy0 hy
    exact ⟨hy0, fun h' => absurd h' hy⟩
  have h1 : ∀ x : S.doublePoints, ∀ᶠ y : (ℝ × ℝ) × ℝ in 𝓝 z, y.2 ∈ componentDomain k →
      y.2 ∈ Q x k → F k (slideTime y) ∈ (extChartAt J (x : M)).source ∧
        extChartAt J (x : M) (F k (slideTime y)) + (y.1.1 * y.1.2 * β x k y.2) • v x ∈
          interior (extChartAt J (x : M)).target := by
    intro x
    by_cases hx : z.2 ∈ Q x k
    · obtain ⟨hs, hi⟩ := hz.2 hzd x hx
      have hc := (contMDiffWithinAt_pushed h v hF hz.1 hzd hs).continuousWithinAt.eventually
        (isOpen_interior.mem_nhds hi)
      have hc' := (contMDiffWithinAt_slideTime hF hz.1 hzd).continuousWithinAt.eventually
        ((isOpen_extChartAt_source (I := J) (x : M)).mem_nhds hs)
      filter_upwards [eventually_nhdsWithin_iff.1 hc, eventually_nhdsWithin_iff.1 hc']
        with y hy hy' hd _ using ⟨hy' ⟨mem_univ _, hd⟩, hy ⟨mem_univ _, hd⟩⟩
    · filter_upwards [continuous_snd.continuousAt.eventually_mem
        ((h.isClosed x k).isOpen_compl.mem_nhds hx)] with y hy _ h'
      exact absurd h' hy
  filter_upwards [h0, eventually_all.2 h1] with y hy0 hy
  exact ⟨hy0, fun hd x hx => hy x hd hx⟩

include h hF in
/-- The pushed family is smooth on its domain. -/
theorem contMDiffOn_slide (k : Fin c ⊕ Fin a) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) J ∞ (slide Q β v F k)
      (slideDomain (J := J) Q β v U F k ∩ univ ×ˢ componentDomain k) := by
  rintro ⟨l, t⟩ ⟨hz, -, ht⟩
  have hγ := (contMDiffWithinAt_slideTime hF (z := (l, t)) hz.1 ht).mono
    (inter_subset_right : slideDomain (J := J) Q β v U F k ∩ univ ×ˢ componentDomain k ⊆ _)
  have hout : ∀ y : S.doublePoints, t ∉ Q y k →
      ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 (l, t), z.2 ∉ Q y k := fun y hy =>
    continuous_snd.continuousAt.eventually_mem
      ((h.isClosed y k).isOpen_compl.mem_nhds (show (l, t).2 ∈ (Q y k)ᶜ from hy))
  by_cases hx : ∃ x, t ∈ Q x k
  · obtain ⟨x, hx⟩ := hx
    obtain ⟨hsrc, hi⟩ := hz.2 ht x hx
    have hm := (contMDiffWithinAt_pushed h v hF (z := (l, t)) hz.1 ht hsrc).mono
      (inter_subset_right : slideDomain (J := J) Q β v U F k ∩ univ ×ˢ componentDomain k ⊆ _)
    have hpre := (hm.continuousWithinAt.eventually (isOpen_interior.mem_nhds hi)).mono
      fun y hy => interior_subset hy
    refine ((ContMDiffWithinAt.comp' (l, t) ((contMDiffOn_extChartAt_symm (n := ∞) (x : M)) _
      (interior_subset hi)) hm).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin hpre)).congr_of_eventuallyEq ?_ (slide_of_mem h v l ht hx)
    have hev : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 (l, t), ∀ y, y ≠ x → z.2 ∉ Q y k :=
      eventually_all.2 fun y => by
        by_cases hy : y = x
        · exact Eventually.of_forall fun _ h' => absurd hy h'
        · exact (hout y fun h' => hy ((h.window x k t ht hx).2.2 y (Or.inl h'))).mono
            fun _ h' _ => h'
    filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds,
      hγ.continuousWithinAt.eventually ((isOpen_extChartAt_source (I := J) (x : M)).mem_nhds hsrc)]
      with z hzm hzq hzs
    by_cases hzx : z.2 ∈ Q x k
    · exact slide_of_mem h v z.1 hzm.2.2 hzx
    · rw [show z = (z.1, z.2) from rfl, slide_of_forall_notMem v z.1 fun y => by
        by_cases hy : y = x
        · exact hy ▸ hzx
        · exact hzq y hy]
      simp only [comp_apply, h.eq_zero x k z.2 hzx, mul_zero, zero_smul, add_zero]
      exact ((extChartAt J (x : M)).left_inv hzs).symm
  · refine hγ.congr_of_eventuallyEq ?_ (slide_of_forall_notMem v l fun x h' => hx ⟨x, h'⟩)
    filter_upwards [(eventually_all.2 fun y => hout y fun h' => hx ⟨y, h'⟩).filter_mono
      nhdsWithin_le_nhds] with z hz
    exact slide_of_forall_notMem v z.1 hz

include h hF in
/-- For small times the pushed family is a deformation of the singular link. -/
theorem exists_isDeformation_slide {δ : ℝ} (hδ : 0 < δ) (hP : P = Icc 0 δ) :
    ∃ η > 0, ∀ r : ℝ, IsImmersionDeformation J S.circle S.arc
      (slideDomain (J := J) Q β v U F) (Icc 0 1 ×ˢ Icc 0 η) (r, 0) (slide Q β v F) := by
  subst hP
  have hS := S.isProperImmersionFamily
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hopen := isOpen_slideDomain h v hF
  have hzero : ∀ r t : ℝ, slideTime ((r, 0), t) = (0, t) := fun r t => by simp [slideTime]
  have hcentre : ∀ k, ∀ t ∈ componentDomain k, F k (0, t) = Sum.elim S.circle S.arc k t :=
    fun k t ht => hF.eqOn_centre k ht
  have hmem : ∀ r : ℝ, ∀ k, ∀ t ∈ componentDomain k,
      ((r, (0 : ℝ)), t) ∈ slideDomain (J := J) Q β v U F k := by
    intro r k t ht
    refine ⟨by rw [hzero]; exact hF.mem k t ht, fun _ x hx => ?_⟩
    obtain ⟨hi, hsrc, -⟩ := h.window x k t ht hx
    rw [hzero, hcentre k t ht]
    refine ⟨hsrc, ?_⟩
    rw [J.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H (x : M))
      (by simpa only [extChartAt_source] using hsrc)] at hi
    simpa [extChartAt] using hi
  have h1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ k, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      y.2 ∈ componentDomain k → ((y.1, ρ), y.2) ∈ slideDomain (J := J) Q β v U F k :=
    eventually_all.2 fun k =>
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun y _ => by
      obtain ⟨r, t⟩ := y
      have hc : Continuous fun z : ℝ × ℝ × ℝ => ((z.2.1, z.1), z.2.2) := by fun_prop
      by_cases ht : t ∈ componentDomain k
      · filter_upwards [hc.continuousAt.eventually_mem ((hopen k).mem_nhds (hmem r k t ht))]
          with z hz _ using hz
      · filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually_mem
          ((isClosed_componentDomain k).isOpen_compl.mem_nhds
            (show ((0 : ℝ), r, t).2.2 ∈ (componentDomain k)ᶜ from ht))] with z hz h'
        exact absurd h' hz
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 h1
  have hper : ∀ x i (n : ℤ) (t : ℝ), (t - n ∈ Q x (Sum.inl i) ↔ t ∈ Q x (Sum.inl i)) ∧
      β x (Sum.inl i) (t - n) = β x (Sum.inl i) t := by
    intro x i n t
    have e1 : Periodic (fun t => t ∈ Q x (Sum.inl i)) 1 := fun t =>
      propext (h.periodic x i t).1
    have e2 : Periodic (β x (Sum.inl i)) 1 := fun t => (h.periodic x i t).2
    refine ⟨Iff.of_eq ?_, ?_⟩
    · simpa using e1.sub_int_mul_eq n (x := t)
    · simpa using e2.sub_int_mul_eq n (x := t)
  set η' := min (η / 2) δ
  have htime : ∀ l ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) η', ∀ t, (slideTime (l, t)).1 ∈ Icc 0 δ := by
    rintro ⟨r, ρ⟩ ⟨⟨hr0, hr1⟩, hρ0, hρ1⟩ t
    simp only at hr0 hr1 hρ0 hρ1
    refine ⟨mul_nonneg (by linarith) hρ0, ?_⟩
    calc (1 - r) * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ0
      _ ≤ δ := by rw [one_mul]; exact hρ1.trans (min_le_right _ _)
  have hFper : ∀ l ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) η', ∀ i t (n : ℤ),
      F (Sum.inl i) (slideTime (l, t - n)) = F (Sum.inl i) (slideTime (l, t)) := by
    intro l hl i t n
    have e := (hF.periodic i _ (htime l hl t)).sub_int_mul_eq n (x := t)
    rwa [mul_one] at e
  have hsub : ∀ k, ∀ l ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) η', ∀ t ∈ componentDomain k,
      (l, t) ∈ slideDomain (J := J) Q β v U F k := by
    rintro k l hl t ht
    refine ⟨hF.subset k _ (htime l hl t) t ht, fun _ x hx => ?_⟩
    have hd : dist l.2 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hl.2.1]
      exact lt_of_le_of_lt (hl.2.2.trans (min_le_left _ _)) (half_lt_self hη)
    rcases k with i | i
    · have h' := (hη' hd (Sum.inl i) (l.1, t - ⌊t⌋)
        ⟨hl.1, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ (mem_univ _)).2 (mem_univ _) x
        ((hper x i ⌊t⌋ t).1.2 hx)
      simp only [(hper x i ⌊t⌋ t).2, Prod.mk.eta, hFper l hl i t ⌊t⌋] at h'
      exact h'
    · exact (hη' hd (Sum.inr i) (l.1, t) ⟨hl.1, ht⟩ ht).2 ht x hx
  refine ⟨η', lt_min (half_pos hη) hδ, fun r => ⟨hopen, hmem r, hsub, contMDiffOn_slide h v hF,
    fun i l hl t => ?_, fun s hs => ?_, fun l hl s hs => ?_, fun l hl i t ht => ?_⟩⟩
  · show slide Q β v F (Sum.inl i) (l, t + 1) = slide Q β v F (Sum.inl i) (l, t)
    have e := hFper l hl i (t + 1) 1
    rw [Int.cast_one, add_sub_cancel_right] at e
    by_cases hx : ∃ x, t ∈ Q x (Sum.inl i)
    · obtain ⟨x, hx⟩ := hx
      rw [slide_of_mem h v l (mem_univ _) ((h.periodic x i t).1.2 hx),
        slide_of_mem h v l (mem_univ _) hx, (h.periodic x i t).2, e]
    · rw [slide_of_forall_notMem v l fun x h' => hx ⟨x, (h.periodic x i t).1.1 h'⟩,
        slide_of_forall_notMem v l fun x h' => hx ⟨x, h'⟩, e]
  · have ht := ComponentParam.isValid_iff.1 hs
    by_cases hx : ∃ x, s.2 ∈ Q x s.1
    · obtain ⟨x, hx⟩ := hx
      rw [slide_of_mem h v _ ht hx, hzero, hcentre _ _ ht]
      simp only [mul_zero, zero_mul, zero_smul, add_zero]
      exact (extChartAt J (x : M)).left_inv (h.window x _ _ ht hx).2.1
    · rw [slide_of_forall_notMem v _ fun x h' => hx ⟨x, h'⟩, hzero, hcentre _ _ ht]
      rfl
  · have ht := ComponentParam.isValid_iff.1 hs
    by_cases hx : ∃ x, s.2 ∈ Q x s.1
    · obtain ⟨x, hx⟩ := hx
      refine iff_of_false ?_ ((J.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (h.window x _ _ ht hx).1)
      rw [slide_of_mem h v l ht hx, ← J.isInteriorPoint_iff_not_isBoundaryPoint]
      have hi := ((hsub s.1 l hl s.2 ht).2 ht x hx).2
      have hmem' := (extChartAt J (x : M)).map_target (interior_subset hi)
      rw [J.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H (x : M))
        (by simpa only [extChartAt_source] using hmem')]
      show (extChartAt J (x : M)) ((extChartAt J (x : M)).symm _) ∈
        interior (extChartAt J (x : M)).target
      rw [(extChartAt J (x : M)).right_inv (interior_subset hi)]
      exact hi
    · rw [slide_of_forall_notMem v l fun x h' => hx ⟨x, h'⟩]
      exact hF.boundary _ (htime l hl s.2) s hs
  · have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    rw [slide_of_forall_notMem v l fun x hx =>
      (J.isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.window x (Sum.inr i) t hI hx).1
        ((hS.arc_boundary i t hI).2 ht)]
    exact hF.ends _ (htime l hl t) i t ht

omit [IsManifold J ∞ M] in
/-- Curves that agree near a time have one velocity. -/
theorem velocityWithin_congr_of_eventuallyEq {γ γ' : ℝ → M} (hγ : γ =ᶠ[𝓝 0] γ') :
    velocityWithin J γ univ 0 = velocityWithin J γ' univ 0 := by
  show (mfderivWithin 𝓘(ℝ) J γ univ 0 (1 : ℝ) : E) = (mfderivWithin 𝓘(ℝ) J γ' univ 0 (1 : ℝ) : E)
  rw [mfderivWithin_univ, mfderivWithin_univ, hγ.mfderiv_eq]
  rfl

omit [IsManifold J ∞ M] in
/-- The derivative of a curve in the chart at its point. -/
theorem hasDerivAt_extChartAt_of_eq {γ : ℝ → M} {x : M} (hx : γ 0 = x)
    (hγ : MDifferentiableAt 𝓘(ℝ) J γ 0) :
    HasDerivAt (extChartAt J x ∘ γ) (velocityWithin J γ univ 0) 0 := by
  subst hx
  exact hasDerivWithinAt_univ.1 (hasDerivWithinAt_extChartAt_self hγ.mdifferentiableWithinAt)

include h hF in
/-- The rate at which a branch leaves a double point in the pushed family: a combination of the
rate in the given family and of the vector. -/
theorem velocityWithin_slide (r : ℝ) {x : S.doublePoints} {s : ComponentParam c a}
    (hs : s.IsValid) (hsx : s.point S.circle S.arc = x) :
    velocityWithin J (fun u : ℝ => slide Q β v F s.1 ((r, u), s.2)) univ 0 =
      (1 - r) • velocityWithin J (fun u : ℝ => F s.1 (u, s.2)) univ 0 +
        (r * β x s.1 s.2) • v x := by
  have ht := ComponentParam.isValid_iff.1 hs
  set φ := extChartAt J (x : M) with hφ
  have hφx : (x : M) ∈ φ.source := mem_extChartAt_source (I := J) (x : M)
  set γ : ℝ → M := fun u => F s.1 (u, s.2) with hγdef
  set d := velocityWithin J γ univ 0
  have hγ0 : γ 0 = x := (hF.centre s hs).trans hsx
  have hγ : ContMDiffAt 𝓘(ℝ) J ∞ γ 0 := by
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J ∞ (F s.1) (univ ×ˢ componentDomain s.1) (0, s.2) :=
      ((hF.smooth s.1) _ ⟨hF.mem s.1 _ ht, mem_univ _, ht⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_nhdsWithin_of_mem_nhds ((hF.isOpen s.1).mem_nhds (hF.mem s.1 _ ht)))
          self_mem_nhdsWithin)
    have h2 : ContMDiffWithinAt 𝓘(ℝ) J ∞ γ univ 0 := h1.comp (t := univ ×ˢ componentDomain s.1)
      (0 : ℝ) (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt.contMDiffWithinAt
      fun y _ => ⟨mem_univ _, ht⟩
    exact contMDiffWithinAt_univ.1 h2
  have hγd : HasDerivAt (φ ∘ γ) d 0 :=
    hasDerivAt_extChartAt_of_eq hγ0 (hγ.mdifferentiableAt (by simp))
  have hint : φ (x : M) ∈ interior φ.target := by
    obtain ⟨a, b, ha, hb, hab, hax, hbx⟩ := S.exists_branches x
    have hi := S.interior_of_double _ _ ha hb (hax.trans hbx.symm) hab
    rw [hax, J.isInteriorPoint_iff_of_mem_atlas (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
      (chart_mem_atlas H (x : M)) (mem_chart_source H _)] at hi
    exact hi
  -- the curve in the chart
  obtain ⟨e, he⟩ : ∃ e : ℝ → E, ∀ u, e u = φ (γ ((1 - r) * u)) + (r * u * β x s.1 s.2) • v x :=
    ⟨_, fun _ => rfl⟩
  have he0 : e 0 = φ (x : M) := by simp [he, hγ0]
  have hed : HasDerivAt e ((1 - r) • d + (r * β x s.1 s.2) • v x) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => (1 - r) * u) (1 - r) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 - r)
    have h2 : HasDerivAt (fun u => (φ ∘ γ) ((1 - r) * u)) ((1 - r) • d) 0 :=
      HasDerivAt.scomp_of_eq (0 : ℝ) hγd h1 (by simp)
    have h3 : HasDerivAt (fun u : ℝ => (r * u * β x s.1 s.2) • v x)
        ((r * β x s.1 s.2) • v x) 0 := by
      have h4 : HasDerivAt (fun u : ℝ => r * u * β x s.1 s.2) (r * β x s.1 s.2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).mul_const (β x s.1 s.2)
      exact h4.smul_const (v x)
    exact (h2.add h3).congr_of_eventuallyEq (Eventually.of_forall he)
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), e u ∈ interior φ.target :=
    hed.continuousAt.eventually_mem (isOpen_interior.mem_nhds (by rw [he0]; exact hint))
  obtain ⟨g, hg⟩ : ∃ g : ℝ → M, ∀ u, g u = φ.symm (e u) := ⟨_, fun _ => rfl⟩
  have hg0 : g 0 = x := by rw [hg, he0, φ.left_inv hφx]
  have hm : MDifferentiableAt 𝓘(ℝ) J g 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) J ∞ φ.symm (e 0) :=
      (contMDiffOn_extChartAt_symm (n := ∞) (x : M)).contMDiffAt
        (mem_interior_iff_mem_nhds.1 (by rw [he0]; exact hint))
    exact ((h1.mdifferentiableAt (by simp)).comp (0 : ℝ)
      hed.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq (Eventually.of_forall hg)
  have heq : (fun u : ℝ => slide Q β v F s.1 ((r, u), s.2)) =ᶠ[𝓝 0] g := by
    by_cases hx : s.2 ∈ Q x s.1
    · refine Eventually.of_forall fun u => ?_
      show slide Q β v F s.1 ((r, u), s.2) = g u
      rw [slide_of_mem h v _ ht hx, hg, he]
      rfl
    · have hsrc : ∀ᶠ u in 𝓝 (0 : ℝ), γ ((1 - r) * u) ∈ φ.source := by
        have h1 : ContinuousAt (fun u : ℝ => γ ((1 - r) * u)) 0 :=
          hγ.continuousAt.comp_of_eq (by fun_prop) (mul_zero _)
        exact h1.eventually_mem ((isOpen_extChartAt_source (I := J) (x : M)).mem_nhds
          (by rw [mul_zero, hγ0]; exact hφx))
      filter_upwards [hsrc] with u hu
      rw [slide_of_forall_notMem v _ fun y hy =>
        hx (((h.window y s.1 s.2 ht hy).2.2 x (Or.inr hsx)).symm ▸ hy), hg, he,
        h.eq_zero x s.1 s.2 hx, mul_zero, zero_smul, add_zero, φ.left_inv hu]
      rfl
  rw [velocityWithin_congr_of_eventuallyEq heq]
  refine (hasDerivAt_extChartAt_of_eq hg0 hm).unique (hed.congr_of_eventuallyEq ?_)
  filter_upwards [hev] with u hu
  rw [comp_apply, hg, ← hφ, φ.right_inv (interior_subset hu)]

variable [FiniteDimensional ℝ E] [T2Space M] {o : ManifoldOrientation J M}
  {ε : S.doublePoints → ℤˣ} {δ : ℝ}

include h in
/-- The links of a resolving family are isotopic to those pushed apart along vectors that point to
the same sides. -/
theorem exists_link_slide (hG : S.IsResolvingGerm o ε δ U F)
    (hv : ∀ x : S.doublePoints, ∃ hd : finrank ℝ E = 3,
      IsPositiveFrame (if ε x = 1 then o.orient x else -o.orient x)
        (![(p x).velocity J S.circle S.arc, (q x).velocity J S.circle S.arc, v x] ∘
          Fin.cast hd)) :
    ∃ η > 0, ∀ ρ ∈ Ioc (0 : ℝ) η, ∃ L : ProperLink J M c a,
      (∀ i t, L.circle i t = slide Q β v F (Sum.inl i) ((1, ρ), t)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L.arc i t = slide Q β v F (Sum.inr i) ((1, ρ), t)) ∧
      ∀ u (hu : u ∈ Ioc 0 δ), (hG.link hu).type = L.type := by
  have hF := hG.isDeformation
  have hS := S.isProperImmersionFamily
  obtain ⟨η, hη, hdef⟩ := exists_isDeformation_slide h v hF hG.pos rfl
  have hline : ∀ r u : ℝ, ((r, 0) + u • (0, 1) : ℝ × ℝ) = (r, u) := fun r u => by simp
  -- near every place of the path all members at positive times are links
  have hlink : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, (r, ρ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 η → 0 < ρ →
      IsProperLinkFamily J (fun i t => slide Q β v F (Sum.inl i) ((r, ρ), t))
        fun i t => slide Q β v F (Sum.inr i) ((r, ρ), t) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    have h1 := (hdef r).eventually_isProperImmersionFamily hS
    have h2 := (hdef r).eventually_isSame_or_doublePoint (S := S)
      (fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ) (fun _ => (0, 1)) (fun _ => rfl) (fun _ => rfl)
      (fun x s s' hs hs' hsx hsx' _ => Eventually.of_forall fun w hw => by
        obtain ⟨r', ρ⟩ := w
        obtain rfl : ρ = 0 := hw
        exact ((hdef r').centre s hs).trans (hsx.trans (hsx'.symm.trans
          ((hdef r').centre s' hs').symm)))
      fun x s s' hs hs' hsx hsx' hne => by
        simp only [hline]
        rw [velocityWithin_slide h v hF r hs hsx, velocityWithin_slide h v hF r hs' hsx']
        obtain ⟨hd, hpos⟩ := hG.positive x s s' hs hs' hsx hsx' hne
        obtain ⟨_, hvx⟩ := hv x
        obtain ⟨hp, hq, hpq, hpx, hqx⟩ := h.branches x
        have hcls : ∀ r : ComponentParam c a, r.IsValid → r.point S.circle S.arc = x →
            (p x).IsSame r ∨ (q x).IsSame r := fun r hr erx => by
          rcases S.eq_or_eq (p x) (q x) r hp hq hr (hpx.trans hqx.symm) (hpx.trans erx.symm)
            with e | e | e
          · exact absurd e hpq
          · exact Or.inl e
          · exact Or.inr e
        have key : IsPositiveFrame (if ε x = 1 then o.orient x else -o.orient x)
            (![s.velocity J S.circle S.arc, s'.velocity J S.circle S.arc,
              (β x s.1 s.2 - β x s'.1 s'.2) • v x] ∘ Fin.cast hd) := by
          rcases hcls s hs hsx with e | e <;> rcases hcls s' hs' hsx' with e' | e'
          · exact absurd (e.symm.trans e') hne
          · rw [(h.eq_one x s hs e).2, h.eq_zero x _ _ (h.eq_empty x s' hs' e'), sub_zero,
              one_smul, ← e.velocity_eq hS.circle_smooth hS.circle_periodic,
              ← e'.velocity_eq hS.circle_smooth hS.circle_periodic]
            exact hvx
          · rw [(h.eq_one x s' hs' e').2, h.eq_zero x _ _ (h.eq_empty x s hs e), zero_sub,
              neg_one_smul, ← e.velocity_eq hS.circle_smooth hS.circle_periodic,
              ← e'.velocity_eq hS.circle_smooth hS.circle_periodic]
            exact hvx.swap_neg
          · exact absurd (e.symm.trans e') hne
        have := (hpos.combo hr key).linearIndependent_three
        refine (congrArg (fun z => LinearIndependent ℝ ![_, _, z]) ?_).mp this
        module
    have hswap : Tendsto (fun z : ℝ × ℝ => (z.2, z.1)) (𝓝 (0, r)) (𝓝 (r, 0)) :=
      continuous_swap.tendsto (0, r)
    filter_upwards [hswap.eventually (eventually_nhdsWithin_iff.1 (h1.and h2))] with z hz hzP hz0
    obtain ⟨hz1, hz2⟩ := hz hzP
    refine isProperLinkFamily_of_forall_isSame hz1 fun s s' hs hs' he => ?_
    simp only [ComponentParam.point, componentParam_curve_split] at he
    rcases hz2 s s' hs hs' he with hh | ⟨x, hx, -⟩
    · exact hh
    · exact absurd hx hz0.ne'
  obtain ⟨η₁, hη₁, hlink⟩ := Metric.eventually_nhds_iff.1 hlink
  set η' := min (min (η₁ / 2) η) δ
  have hη' : 0 < η' := lt_min (lt_min (half_pos hη₁) hη) hG.pos
  refine ⟨η', hη', fun ρ hρ => ?_⟩
  have hρη : ρ ≤ η := hρ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hfam : ∀ r ∈ Icc (0 : ℝ) 1, IsProperLinkFamily J
      (fun i t => slide Q β v F (Sum.inl i) ((r, ρ), t))
      fun i t => slide Q β v F (Sum.inr i) ((r, ρ), t) := fun r hr =>
    hlink (y := ρ) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hρ.1]
      exact lt_of_le_of_lt (hρ.2.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (half_lt_self hη₁)) r hr ⟨hr, hρ.1.le, hρη⟩ hρ.1
  refine ⟨⟨_, _, hfam 1 (by simp)⟩, fun _ _ => rfl, fun _ _ _ => rfl, fun u hu => ?_⟩
  have hρδ : ρ ∈ Ioc 0 δ := ⟨hρ.1, hρ.2.trans (min_le_right _ _)⟩
  rw [hG.type_link hu hρδ]
  have hP : ∀ r ∈ Icc (0 : ℝ) 1, (r, ρ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 η := fun r hr =>
    ⟨hr, hρ.1.le, hρη⟩
  -- at the start nothing is pushed
  have hstart : ∀ k, ∀ t ∈ componentDomain k, F k (ρ, t) = slide Q β v F k ((0, ρ), t) := by
    intro k t ht
    have e : slideTime ((0, ρ), t) = (ρ, t) := by simp [slideTime]
    by_cases hx : ∃ x, t ∈ Q x k
    · obtain ⟨x, hx⟩ := hx
      have hs := (((hdef 0).subset k _ (hP 0 (by simp)) t ht).2 ht x hx).1
      rw [slide_of_mem h v _ ht hx]
      simp only [zero_mul, zero_smul, add_zero]
      rw [(extChartAt J (x : M)).left_inv hs, e]
    · rw [slide_of_forall_notMem v _ fun x h' => hx ⟨x, h'⟩, e]
  refine ProperLink.type_eq_of_family
    (U := fun k => (fun z : ℝ × ℝ => ((z.1, ρ), z.2)) ⁻¹' slideDomain (J := J) Q β v U F k)
    (F := fun k z => slide Q β v F k ((z.1, ρ), z.2)) (fun k r hr t ht => ?_) (fun k => ?_)
    hfam (fun r hr i t ht => ?_) (fun i t => ?_) (fun i t ht => ?_) (fun i t => rfl)
    (fun i t _ => rfl)
  · exact (hdef 0).subset k _ (hP r hr) t ht
  · exact ((hdef 0).smooth k).comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn
      fun z hz => ⟨hz.1, mem_univ _, hz.2.2⟩
  · exact ((hdef 0).ends _ (hP r hr) i t ht).trans ((hdef 0).ends _ (hP 0 (by simp)) i t ht).symm
  · exact hstart (Sum.inl i) t (mem_univ _)
  · exact hstart (Sum.inr i) t ht

/-- **A singular link has at most one resolution with given signs**: any two resolving families
lead to isotopic links. -/
theorem isResolution_unique {K K' : ProperLinkType J M c a} (hK : S.IsResolution o ε K)
    (hK' : S.IsResolution o ε K') : K = K' := by
  obtain ⟨δ, U, F, hG, hKG⟩ := hK.exists_germ
  obtain ⟨δ', U', F', hG', hKG'⟩ := hK'.exists_germ
  obtain ⟨p, q, Q, β, h⟩ := S.exists_windows
  set v : S.doublePoints → E := fun x =>
    velocityWithin J (fun u : ℝ => F (p x).1 (u, (p x).2)) univ 0 -
      velocityWithin J (fun u : ℝ => F (q x).1 (u, (q x).2)) univ 0
  have hv : ∀ x : S.doublePoints, ∃ hd : finrank ℝ E = 3,
      IsPositiveFrame (if ε x = 1 then o.orient x else -o.orient x)
        (![(p x).velocity J S.circle S.arc, (q x).velocity J S.circle S.arc, v x] ∘
          Fin.cast hd) := fun x => by
    obtain ⟨hp, hq, hpq, hpx, hqx⟩ := h.branches x
    exact hG.positive x _ _ hp hq hpx hqx hpq
  obtain ⟨η, hη, hL⟩ := exists_link_slide h v hG hv
  obtain ⟨η', hη', hL'⟩ := exists_link_slide h v hG' hv
  have hρ : 0 < min η η' := lt_min hη hη'
  obtain ⟨L, hLc, hLa, hLt⟩ := hL _ ⟨hρ, min_le_left _ _⟩
  obtain ⟨L', hLc', hLa', hLt'⟩ := hL' _ ⟨hρ, min_le_right _ _⟩
  have hδ : δ ∈ Ioc 0 δ := right_mem_Ioc.2 hG.pos
  have hδ' : δ' ∈ Ioc 0 δ' := right_mem_Ioc.2 hG'.pos
  rw [← hKG δ hδ, ← hKG' δ' hδ', hLt δ hδ, hLt' δ' hδ']
  -- at the end only the singular link is pushed
  have hend : ∀ k, ∀ t ∈ componentDomain k,
      slide Q β v F k ((1, min η η'), t) = slide Q β v F' k ((1, min η η'), t) := by
    intro k t ht
    have e : slideTime ((1, min η η'), t) = (0, t) := by simp [slideTime]
    have e' : F k (0, t) = F' k (0, t) :=
      (hG.isDeformation.eqOn_centre k ht).trans (hG'.isDeformation.eqOn_centre k ht).symm
    by_cases hx : ∃ x, t ∈ Q x k
    · obtain ⟨x, hx⟩ := hx
      rw [slide_of_mem h v _ ht hx, slide_of_mem h v _ ht hx, e, e']
    · rw [slide_of_forall_notMem v _ fun x h' => hx ⟨x, h'⟩,
        slide_of_forall_notMem v _ fun x h' => hx ⟨x, h'⟩, e, e']
  exact ProperLink.type_congr
    (fun i t => (hLc i t).trans ((hend (Sum.inl i) t (mem_univ _)).trans (hLc' i t).symm))
    fun i t ht => (hLa i t ht).trans ((hend (Sum.inr i) t ht).trans (hLa' i t ht).symm)

end Published2.Links.Vassiliev
