/-
The inner pages of an open book with strips.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.InnerPage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.TubePage

/-!
# Inner pages of an open book with strips

The part of a page off a thin closed tube about the binding is an inner page for the contact strips
of every height.

## Main results

* `FurtherProofs.ContactClass.exists_isStripChange`: changes of the first coordinate exist.
* `FurtherProofs.ContactClass.exists_isInnerPage`: the page off a thin tube is an inner page.
-/

open Set Function Filter Topology Metric FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open HeegaardFloer.IsContactDiagram (arc)

/-- There is a change of the first coordinate with any given ends about the middle. -/
theorem exists_isStripChange {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) (1 / 2)) (hb : b ∈ Ioc (1 / 2 : ℝ) 1) :
    ∃ σ, IsStripChange σ ∧ σ 0 = a ∧ σ 1 = b := by
  have h1 : 0 < 1 - 2 * a := by linarith [ha.2]
  have h2 : 0 < 2 * b - 1 := by linarith [hb.1]
  let σ : ℝ → ℝ := fun s =>
    1 / 2 + (1 - 2 * a) * min (s - 1 / 2) 0 + (2 * b - 1) * max (s - 1 / 2) 0
  have hσ : ∀ s, s ≤ 1 / 2 → σ s = 1 / 2 + (1 - 2 * a) * (s - 1 / 2) := fun s hs => by
    simp only [σ, min_eq_left (sub_nonpos.2 hs), max_eq_right (sub_nonpos.2 hs)]
    ring
  have hσ' : ∀ s, 1 / 2 ≤ s → σ s = 1 / 2 + (2 * b - 1) * (s - 1 / 2) := fun s hs => by
    simp only [σ, min_eq_right (sub_nonneg.2 hs), max_eq_left (sub_nonneg.2 hs)]
    ring
  have h0 : σ 0 = a := by
    rw [hσ 0 (by norm_num)]
    ring
  have h3 : σ 1 = b := by
    rw [hσ' 1 (by norm_num)]
    ring
  have hmono : StrictMono σ := fun s t h => by
    rcases le_total t (1 / 2) with ht | ht
    · rw [hσ s (h.le.trans ht), hσ t ht]
      have := mul_lt_mul_of_pos_left h h1
      linarith
    · rw [hσ' t ht]
      rcases le_total s (1 / 2) with hs | hs
      · rw [hσ s hs]
        have h4 := mul_nonneg h1.le (sub_nonneg.2 hs)
        have h5 := mul_nonneg h2.le (sub_nonneg.2 ht)
        rcases hs.lt_or_eq with hs | rfl
        · have := mul_pos h1 (sub_pos.2 hs)
          linarith
        · have := mul_pos h2 (sub_pos.2 h)
          linarith
      · rw [hσ' s hs]
        have := mul_lt_mul_of_pos_left h h2
        linarith
  refine ⟨σ, ⟨?_, hmono.strictMonoOn _, fun s hs => ⟨?_, ?_⟩, ?_⟩, h0, h3⟩
  · simp only [σ]
    fun_prop
  · exact ha.1.trans (h0.symm.le.trans (hmono.monotone hs.1))
  · exact (hmono.monotone hs.2).trans (h3.le.trans hb.2)
  · rw [hσ _ le_rfl]
    ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {π : M → ℂ}

/-- The crossing lies in the middle half of the strip. -/
theorem crossTime_mem {c : ℝ} (hc : |c| < 1 / 4) : crossTime c ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  have h := abs_lt.1 (abs_shift_lt hc)
  constructor <;>
  · rw [crossTime]
    linarith [h.1, h.2]

/-- **The page off a thin tube is an inner page** for the contact strips of every height at which
the level arcs do not disconnect the page.  The ends of the strips in it stay away from the
binding. -/
theorem exists_isInnerPage [T2Space M] (hc : ∀ x ∉ ⋃ i, range (L i), ContinuousAt π x)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {δ : ℝ} {F : Fin d → ℝ × ℝ → M}
    (hF : IsStripSystem π T δ F) : ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∃ β > 0, ∀ c : ℝ, |c| < 1 / 4 →
      IsPreconnected (({q | π q = -1} \ ⋃ i, range (L i)) \ ⋃ i, levelArc (F i) c) →
      ∃ σ : Fin d → ℝ → ℝ,
        IsInnerPage L π (fun i => contactStrip c (F i)) id σ (tubePage T π r) ∧
        ∀ i, β ≤ crossShift c (σ i 0) ∧ crossShift c (σ i 1) ≤ 1 - β := by
  obtain ⟨r₀, hr₀, k₀, k₁, hk, hiff, hray⟩ := exists_forall_thickLink hF
  have hk0 : ∀ i, 0 < k₀ i ∧ 0 < k₁ i := fun i =>
    ⟨pos_of_mul_pos_left (hr₀.trans (hk i).1) hF.pos.le,
      pos_of_mul_pos_left (hr₀.trans (hk i).2) hF.pos.le⟩
  refine ⟨r₀ / 2, half_pos hr₀, fun r hr => ?_⟩
  obtain ⟨β, hβi, hβ⟩ : ∃ β, (∀ i, β < r / k₀ i ∧ β < r / k₁ i) ∧ 0 < β :=
    ((eventually_all.2 fun i => nhdsWithin_le_nhds ((gt_mem_nhds (div_pos hr.1 (hk0 i).1)).and
      (gt_mem_nhds (div_pos hr.1 (hk0 i).2)))).and self_mem_nhdsWithin : ∀ᶠ β in 𝓝[>] (0 : ℝ),
        (∀ i, β < r / k₀ i ∧ β < r / k₁ i) ∧ β ∈ Ioi 0).exists
  refine ⟨β, hβ, fun c hcc hconn => ?_⟩
  have hδ := hF.le_quarter
  have hr2 : 2 * r < r₀ := by linarith [hr.2]
  have hrr : r ≤ r₀ := by linarith [hr.1]
  obtain ⟨hmono, himage, hopen⟩ := crossShift_spec hcc
  have hhalf := crossTime_mem hcc
  -- the ends of the strips in the inner page
  have hσ : ∀ i, ∃ σ, IsStripChange σ ∧ crossShift c (σ 0) = r / k₀ i ∧
      crossShift c (σ 1) = 1 - r / k₁ i := by
    intro i
    have e0 : r / k₀ i < 1 / 4 := ((div_lt_iff₀' (hk0 i).1).2 (hrr.trans_lt (hk i).1)).trans_le hδ
    have e1 : r / k₁ i < 1 / 4 := ((div_lt_iff₀' (hk0 i).2).2 (hrr.trans_lt (hk i).2)).trans_le hδ
    have e2 : 0 < r / k₀ i := div_pos hr.1 (hk0 i).1
    have e3 : 0 < r / k₁ i := div_pos hr.1 (hk0 i).2
    obtain ⟨a, ha, ha'⟩ := himage.ge (show r / k₀ i ∈ Icc (0 : ℝ) 1 from ⟨e2.le, e0.le.trans
        (by norm_num)⟩)
    obtain ⟨b, hb, hb'⟩ := himage.ge (show 1 - r / k₁ i ∈ Icc (0 : ℝ) 1 from
      ⟨sub_nonneg.2 (e1.le.trans (by norm_num)), sub_le_self _ e3.le⟩)
    have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have ha2 : a < 1 / 2 := (hmono.lt_iff_lt ha hm).1 (by
      rw [ha', crossShift_half]
      exact e0.le.trans_lt hhalf.1)
    have hb2 : 1 / 2 < b := (hmono.lt_iff_lt hm hb).1 (by
      rw [hb', crossShift_half]
      linarith [hhalf.2])
    obtain ⟨σ, h, h', h''⟩ := exists_isStripChange ⟨ha.1, ha2⟩ ⟨hb2, hb.2⟩
    exact ⟨σ, h, by rw [h', ha'], by rw [h'', hb']⟩
  choose σ hσ hσ0 hσ1 using hσ
  have hbox : ∀ {p : ℝ × ℝ}, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      (crossShift c p.1, climb (crossShift c ((1 + p.2) / 2))) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun hp => prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num))
      (contactStrip_coord_mem hcc hp)
  have hσm : ∀ i, σ i 0 ∈ Icc (0 : ℝ) 1 ∧ σ i 1 ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨(hσ i).mapsTo (by simp), (hσ i).mapsTo (by simp)⟩
  have hlt0 : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, s < σ i 0 ↔ k₀ i * crossShift c s < r := fun i s hs => by
    rw [← hmono.lt_iff_lt hs (hσm i).1, hσ0, lt_div_iff₀' (hk0 i).1]
  have hle0 : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, s ≤ σ i 0 ↔ k₀ i * crossShift c s ≤ r := fun i s hs => by
    rw [← hmono.le_iff_le hs (hσm i).1, hσ0, le_div_iff₀' (hk0 i).1]
  have hlt1 : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, σ i 1 < s ↔ k₁ i * (1 - crossShift c s) < r :=
    fun i s hs => by
      rw [← hmono.lt_iff_lt (hσm i).2 hs, hσ1, sub_lt_comm, lt_div_iff₀' (hk0 i).2]
  have hle1 : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, σ i 1 ≤ s ↔ k₁ i * (1 - crossShift c s) ≤ r :=
    fun i s hs => by
      rw [← hmono.le_iff_le (hσm i).2 hs, hσ1, sub_le_comm, le_div_iff₀' (hk0 i).2]
  have hlink : ∀ x ∈ ⋃ i, range (L i), ∃ i t, T i (t, 0) = x := fun x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨i, t, T.core i t⟩
  have hlinkr : ⋃ i, range (L i) ⊆ thickLink T r := fun x hx => by
    obtain ⟨i, t, rfl⟩ := hlink x hx
    rw [apply_mem_thickLink, norm_zero]
    exact hr.1.le
  refine ⟨σ, ⟨⟨(thickLink T r)ᶜ, isClosed_thickLink.isOpen_compl, ?_⟩, fun x hx => ?_,
    injective_id, hσ, fun i p hp => ?_, fun i p hp h => ?_, fun i hi => (hi ⟨i, rfl⟩).elim, ?_,
    fun x hx => ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · ext x
    exact ⟨fun h => ⟨h.2, h.1, fun h' => h.2 (hlinkr h')⟩, fun h => ⟨h.2.1, h.1⟩⟩
  · have h2 : x ∉ ⋃ i, range (L i) := fun h => by
      obtain ⟨i, t, rfl⟩ := hlink x h
      exact notMem_closure_tubePage (by rw [norm_zero]; exact hr.1) hx
    refine ⟨?_, h2⟩
    have h3 := closure_minimal (show tubePage T π r ⊆ (⋃ i, range (L i)) ∪ {q | π q = -1} from
      fun y hy => Or.inr hy.1) (isClosed_closedPage hc (-1)) hx
    exact h3.resolve_left h2
  · have h1 := hiff r hrr i _ (hbox hp)
    rw [← hle0 i p.1 hp.1, ← hle1 i p.1 hp.1, ← not_iff_not, not_or, not_le, not_le] at h1
    refine ⟨fun h => h1.1 h.2, fun h => ⟨(hF.mem_page i _ ⟨?_, (hbox hp).2⟩).1, h1.2 h⟩⟩
    exact hopen (mem_image_of_mem _ ⟨(hσm i).1.1.trans_lt h.1, h.2.trans_le (hσm i).2.2⟩)
  · have key : ∀ ρ < r, contactStrip c (F i) p ∉ thickLink T ρ := fun ρ hρ h' => by
      obtain ⟨j, ⟨t, w⟩, hw, he⟩ := mem_iUnion.1 h'
      exact notMem_closure_tubePage (lt_of_le_of_lt hw hρ) (he ▸ h)
    constructor
    · by_contra! h'
      have h1 := (hlt0 i p.1 hp.1).1 h'
      exact key _ h1 ((hiff _ (h1.le.trans hrr) i _ (hbox hp)).2 (Or.inl le_rfl))
    · by_contra! h'
      have h1 := (hlt1 i p.1 hp.1).1 h'
      exact key _ h1 ((hiff _ (h1.le.trans hrr) i _ (hbox hp)).2 (Or.inr le_rfl))
  · simp only [id, arc_contactStrip hcc]
    refine isPreconnected_tubePage_diff hπ hr.1 (fun i t x hx y hy h => ?_) hconn
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    have hu := abs_le.1 ((abs_stripHeight_lt_half (hcc.trans (by norm_num))).le.trans
      (show (1 / 2 : ℝ) ≤ 1 by norm_num))
    exact mem_iUnion.2 ⟨k, hray k _ hu i t x ⟨hx.1, hx.2.trans hr2.le⟩ y ⟨hy.1, hy.2.trans hr2.le⟩
      hk⟩
  · obtain ⟨i, t, w, hw, rfl⟩ := exists_eq_of_notMem_closure hπ hr.1 hx.1 hx.2
    refine ⟨(fun s : ℝ => T i (t, s * w)) '' Icc 0 1, ?_, isPreconnected_Icc.image _
      ((T.continuous i).comp (by fun_prop)).continuousOn, ⟨1, by simp, by simp⟩,
      T i (t, 0), ⟨0, by simp, by simp⟩, mem_iUnion.2 ⟨i, t, (T.core i t).symm⟩⟩
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, notMem_closure_tubePage (lt_of_le_of_lt ?_ hw)⟩
    · by_cases h : (s : ℂ) * w = 0
      · refine Or.inl (mem_iUnion.2 ⟨i, t, ?_⟩)
        rw [← T.core]
        exact congrArg (fun z => T i (t, z)) h.symm
      · obtain ⟨hs0, hw0⟩ := mul_ne_zero_iff.1 h
        refine Or.inr ?_
        have h1 := (eq_neg_norm hπ hw0).1 hx.1
        rw [mem_ofPred_eq, eq_neg_norm hπ h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hs.1]
        conv_lhs => rw [h1]
        push_cast
        exact mul_neg _ _
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  · rw [hσ0]
    exact (hβi i).1.le
  · rw [hσ1]
    exact sub_le_sub (by norm_num) (hβi i).2.le

end FurtherProofs.ContactClass
