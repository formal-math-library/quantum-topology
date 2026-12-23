/-
Ribbons are free pages of the diagrams of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.NarrowStrips
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Ribbon
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.TwistedBook

/-!
# Ribbons and free pages

A thin ribbon in a page of an open book crosses a small square about the middle of each strip.  So
it is an inner page for narrow strips, and a free page of the diagrams of the book at small heights.

## Main results

* `FurtherProofs.ContactClass.IsRibbon.isInnerPage`: ribbons are inner pages.
* `FurtherProofs.ContactClass.exists_hasFreePage_of_isRibbon`: ribbons are free pages.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

/-- The arctangent is not larger than its argument. -/
theorem abs_arctan_le (y : ℝ) : |Real.arctan y| ≤ |y| := by
  have h : ∀ y : ℝ, 0 ≤ y → |Real.arctan y| ≤ |y| := fun y hy => by
    rw [abs_of_nonneg (Real.arctan_nonneg.2 hy), abs_of_nonneg hy]
    conv_rhs => rw [← Real.tan_arctan y]
    exact Real.le_tan (Real.arctan_nonneg.2 hy) (Real.arctan_lt_pi_div_two y)
  rcases le_total 0 y with hy | hy
  · exact h y hy
  · simpa [Real.arctan_neg] using h (-y) (neg_nonneg.2 hy)

/-- Near the middle the climbing arc is near the middle line. -/
theorem abs_climb_le (s : ℝ) : |climb s| ≤ |s - 1 / 2| := by
  have hp := Real.pi_pos
  have h1 : -Real.cos (Real.pi * s) / 2 = Real.sin (Real.pi * (s - 1 / 2)) / 2 := by
    rw [mul_sub, mul_one_div, Real.sin_sub_pi_div_two]
  have h2 : |Real.sin (Real.pi * (s - 1 / 2))| ≤ Real.pi * |s - 1 / 2| :=
    Real.abs_sin_le_abs.trans_eq (by rw [abs_mul, abs_of_pos hp])
  rw [climb, stripHeight, h1, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 2 / Real.pi * |Real.sin (Real.pi * (s - 1 / 2)) / 2| :=
        mul_le_mul_of_nonneg_left (abs_arctan_le _) (by positivity)
    _ ≤ 2 / Real.pi * (Real.pi * |s - 1 / 2| / 2) := by
        rw [abs_div, abs_two]
        gcongr
    _ = _ := by field_simp

variable {c r τ : ℝ}

/-- The change of the first coordinate is small. -/
theorem abs_crossShift_sub_lt {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hc : |4 * (Real.arcsin (2 * c) / Real.pi)| < 4 * τ) : |crossShift c s - s| < τ := by
  have h1 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have h2 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.2 hs.2)
  rw [crossShift, add_sub_cancel_left, abs_mul, abs_of_nonneg h2]
  nlinarith [abs_nonneg (4 * (Real.arcsin (2 * c) / Real.pi))]

/-- The coordinates of a narrow strip at the height `c` in the given strip. -/
def narrowCoord (c r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (crossShift c (narrow r p).1, climb (crossShift c ((1 + (narrow r p).2) / 2)))

/-- Near the middle the narrow strips are narrow. -/
theorem abs_narrowCoord_le (hr : 0 < r) (hr1 : r ≤ 1) (hτr : τ < r / 8)
    (hc : |4 * (Real.arcsin (2 * c) / Real.pi)| < 4 * τ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (h : |(narrowCoord c r p).1 - 1 / 2| < r / 8) :
    |(narrowCoord c r p).2| ≤ r := by
  have hm := mapsTo_narrow hr hr1 hp
  have h1 := abs_crossShift_sub_lt hm.1 hc
  have h2 : narrowing r p.1 ≤ r := by
    rcases le_total |p.1 - 1 / 2| (1 / 4) with h2 | h2
    · exact (narrowing_eq h2).le
    · have h3 : |narrowing r p.1 * (p.1 - 1 / 2)| ≤ r / 4 := by
        have h4 : narrowing r p.1 * (p.1 - 1 / 2) = (narrowCoord c r p).1 - 1 / 2 -
            (crossShift c (narrow r p).1 - (narrow r p).1) := by
          simp only [narrowCoord, narrow]
          ring
        rw [h4]
        exact (abs_sub _ _).trans (by linarith)
      rw [abs_mul, abs_of_nonneg (hr.le.trans (narrowing_mem hr1 hp.1).1)] at h3
      nlinarith [narrowing_mem hr1 hp.1]
  have h3 := half_mem (w := ⟨(narrow r p).1, (narrow r p).2⟩) ⟨hm.1, hm.2⟩
  have h4 := abs_crossShift_sub_lt h3 hc
  have h5 : |(1 + (narrow r p).2) / 2 - 1 / 2| ≤ r / 2 := by
    have h6 : (1 + (narrow r p).2) / 2 - 1 / 2 = narrowing r p.1 * p.2 / 2 := by
      simp only [narrow]
      ring
    have h7 : |p.2| ≤ 1 := abs_le.2 hp.2
    have h8 := hr.le.trans (narrowing_mem hr1 hp.1).1
    rw [h6, abs_div, abs_mul, abs_of_nonneg h8, abs_two]
    nlinarith [abs_nonneg p.2]
  calc _ ≤ _ := abs_climb_le _
    _ ≤ _ := abs_sub_le _ ((1 + (narrow r p).2) / 2) _
    _ ≤ r := by linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n d : ℕ} {κ : Type*} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {F : Fin d → ℝ × ℝ → M}
  {j : κ → Fin d} {σ : ℝ → ℝ} {Q : Set M}

/-- The first coordinate of the narrow strips in the given ones increases. -/
theorem strictMonoOn_narrowCoord (hc : |c| < 1 / 4) (hr : 0 < r) (hr1 : r ≤ 1) :
    StrictMonoOn (fun s => crossShift c (1 / 2 + narrowing r s * (s - 1 / 2))) (Icc 0 1) :=
  fun _ hs _ ht hst => (crossShift_spec hc).1 ((image_narrow hr hr1).le (mem_image_of_mem _ hs))
    ((image_narrow hr hr1).le (mem_image_of_mem _ ht)) (strictMono_narrow hr hr1 hst)

/-- **Ribbons are inner pages** for narrow strips. -/
theorem IsRibbon.isInnerPage (h : IsRibbon L ρ F j r τ Q) (hτ : 0 < τ) (hτr : τ < r / 8)
    (hr1 : r ≤ 1) (hc : |c| < 1 / 4) (hcτ : |4 * (Real.arcsin (2 * c) / Real.pi)| < 4 * τ)
    (hj : Injective j) (hσ : IsStripChange σ)
    (h0 : crossShift c (1 / 2 + narrowing r (σ 0) * (σ 0 - 1 / 2)) = 1 / 2 - τ)
    (h1 : crossShift c (1 / 2 + narrowing r (σ 1) * (σ 1 - 1 / 2)) = 1 / 2 + τ) :
    IsInnerPage L ρ (fun i p => contactStrip c (F i) (narrow r p)) j (fun _ => σ) Q := by
  have hr : 0 < r := by linarith
  have hmono := strictMonoOn_narrowCoord hc hr hr1
  have h01 : σ 0 ∈ Icc (0 : ℝ) 1 ∧ σ 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨hσ.mapsTo (by simp), hσ.mapsTo (by simp)⟩
  have hbox : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      narrowCoord c r p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) := fun p hp =>
    contactStrip_coord_mem hc (mapsTo_narrow hr hr1 hp)
  -- the first coordinates on the two sides
  have hlt : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 ∈ Ioo (σ 0) (σ 1) ↔
      |(narrowCoord c r p).1 - 1 / 2| < τ := fun p hp => by
    rw [abs_lt, neg_lt_sub_iff_lt_add, sub_lt_iff_lt_add, mem_Ioo, ← hmono.lt_iff_lt h01.1 hp.1,
      ← hmono.lt_iff_lt hp.1 h01.2]
    rw [h0, h1]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> simp only [narrowCoord, narrow] at * <;>
      linarith
  have hle : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 ∈ Icc (σ 0) (σ 1) ↔
      |(narrowCoord c r p).1 - 1 / 2| ≤ τ := fun p hp => by
    rw [abs_le, mem_Icc, ← hmono.le_iff_le h01.1 hp.1, ← hmono.le_iff_le hp.1 h01.2]
    rw [h0, h1]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> simp only [narrowCoord, narrow] at * <;>
      linarith
  have hsq : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, |(narrowCoord c r p).1 - 1 / 2| < r / 8 →
      narrowCoord c r p ∈ Icc (1 / 2 - r) (1 / 2 + r) ×ˢ Icc (-r) r := fun p hp h2 => by
    have h3 := abs_lt.1 h2
    exact ⟨⟨by linarith, by linarith⟩, abs_le.1 (abs_narrowCoord_le hr hr1 hτr hcτ hp h2)⟩
  refine ⟨h.exists_isOpen, h.closure_subset, hj, fun _ => hσ, fun k p hp => ?_, fun k p hp hx => ?_,
    fun i hi p hp => h.notMem_closure_other i hi _ (hbox p hp), ?_, fun x hx => ?_⟩
  · rw [hlt p hp]
    change F (j k) (narrowCoord c r p) ∈ Q ↔ _
    rcases lt_or_ge |(narrowCoord c r p).1 - 1 / 2| (r / 8) with h2 | h2
    · exact h.mem_iff k _ (hsq p hp h2)
    · exact iff_of_false (fun h3 => h.notMem_closure k _ (hbox p hp) h2 (subset_closure h3))
        ((hτr.le.trans h2).not_gt)
  · rw [hle p hp]
    rcases lt_or_ge |(narrowCoord c r p).1 - 1 / 2| (r / 8) with h2 | h2
    · exact h.le_of_mem_closure k _ (hsq p hp h2) hx
    · exact absurd hx (h.notMem_closure k _ (hbox p hp) h2)
  · have h2 := h.isPreconnected (stripHeight c) (abs_le.1 ?_)
    · convert h2 using 4 with k
      rw [arc_narrow hr hr1, arc_contactStrip hc]
      rfl
    · rw [← climb_crossTime hc, ← crossShift_half]
      exact (abs_climb_le _).trans
        ((abs_crossShift_sub_lt (by norm_num) hcτ).le.trans (by linarith))
  · by_cases hxL : x ∈ ⋃ i, range (L i)
    · exact ⟨{x}, singleton_subset_iff.2 ⟨Or.inl hxL, hx.2⟩, isPreconnected_singleton, rfl, x, rfl,
        hxL⟩
    · exact h.exists_isPreconnected x ⟨⟨hx.1, hxL⟩, hx.2⟩

/-- The ends of the strips in a ribbon. -/
theorem exists_isStripChange_narrow (hτ : 0 < τ) (hτr : τ < r / 8) (hr1 : r ≤ 1)
    (hc : |c| < 1 / 4) (hcτ : |4 * (Real.arcsin (2 * c) / Real.pi)| < 4 * τ) :
    ∃ σ, IsStripChange σ ∧ crossShift c (1 / 2 + narrowing r (σ 0) * (σ 0 - 1 / 2)) = 1 / 2 - τ ∧
      crossShift c (1 / 2 + narrowing r (σ 1) * (σ 1 - 1 / 2)) = 1 / 2 + τ := by
  have hr : 0 < r := by linarith
  have hmono := strictMonoOn_narrowCoord hc hr hr1
  have hcont : Continuous fun s => crossShift c (1 / 2 + narrowing r s * (s - 1 / 2)) := by
    have := continuous_narrowing (r := r)
    unfold crossShift
    fun_prop
  have h0 : crossShift c (1 / 2 + narrowing r 0 * (0 - 1 / 2)) = 0 := by
    rw [(narrow_ends r).1]
    simp [crossShift]
  have h1 : crossShift c (1 / 2 + narrowing r 1 * (1 - 1 / 2)) = 1 := by
    rw [(narrow_ends r).2]
    simp [crossShift]
  have h2 := abs_lt.1 (abs_crossShift_sub_lt (s := 1 / 2) (by norm_num) hcτ)
  have h3 : 1 / 2 + narrowing r (1 / 2) * (1 / 2 - 1 / 2) = 1 / 2 := by ring
  obtain ⟨a, ha, ha'⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := 1 / 2) (by norm_num)
    hcont.continuousOn (show 1 / 2 - τ ∈ Icc _ _ from
      ⟨by rw [h0]; linarith, by rw [h3]; linarith⟩)
  obtain ⟨b, hb, hb'⟩ := intermediate_value_Icc (a := (1 / 2 : ℝ)) (b := 1) (by norm_num)
    hcont.continuousOn (show 1 / 2 + τ ∈ Icc _ _ from
      ⟨by rw [h3]; exact sub_le_iff_le_add'.1 h2.2.le, by rw [h1]; linarith⟩)
  dsimp only at ha' hb'
  have ha2 : a ≠ 1 / 2 := fun h => by
    rw [h, h3] at ha'
    exact h2.1.not_ge (sub_le_iff_le_add'.2 ha'.le)
  have hb2 : b ≠ 1 / 2 := fun h => by
    rw [h, h3] at hb'
    linarith
  obtain ⟨σ, hσ, rfl, rfl⟩ := exists_isStripChange ⟨ha.1, ha.2.lt_of_ne ha2⟩
    ⟨hb.1.lt_of_ne' hb2, hb.2⟩
  exact ⟨σ, hσ, ha', hb'⟩

/-- **Ribbons are free pages** of the diagrams of an open book at small heights, with strips that
are read off from those of the book in the same way for all books. -/
theorem exists_hasFreePage_of_isRibbon {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {κ : Type} {r τ : ℝ} (hτ : 0 < τ) (hτr : τ < r / 8)
    (hr : r ≤ 1 / 4) : ∃ η > 0, ∀ c : ℝ, |c| < η → ∃ ν : ℂ → ℝ × ℝ,
      MapsTo ν closedStrip (Icc (1 / 2 - r) (1 / 2 + r) ×ˢ Icc (-r) r) ∧
      ν (1 / 2) = (crossTime c, stripHeight c) ∧
      ∀ {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L} {δ : ℝ}
        {F : Fin d → ℝ × ℝ → M} {j : κ → Fin d} {Q : Set M} {H : ℝ → M ≃ₜ M}
        {D : AnalyticDiagram (-o)} {x : D.Generator}, Injective j →
        Manifold3.IsSupportingOpenBook.IsOpenBook o L ρ → IsPageTurn L ρ H →
        IsBookGenerator T ρ δ F H c D x → IsRibbon L ρ F j r τ Q →
        D.inclusion D.basepoint ∈ Q → HasFreePage D Q fun k w => F (j k) (ν w) := by
  have hr1 : r ≤ 1 := hr.trans (by norm_num)
  have hr0 : 0 < r := by linarith
  -- small heights
  obtain ⟨η, hη, hηc⟩ : ∃ η > 0, ∀ c : ℝ, |c| < η →
      |4 * (Real.arcsin (2 * c) / Real.pi)| < 4 * τ ∧ |c| < 1 / 4 := by
    have h1 : Continuous fun c : ℝ => |4 * (Real.arcsin (2 * c) / Real.pi)| := by
      have := Real.continuous_arcsin
      fun_prop
    have h2 : ∀ᶠ c : ℝ in 𝓝 0, |4 * (Real.arcsin (2 * c) / Real.pi)| < 4 * τ ∧ |c| < 1 / 4 :=
      (h1.continuousAt.eventually_lt_const (by simpa using hτ)).and
        (continuous_abs.continuousAt.eventually_lt_const (by norm_num))
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨η, hη, fun c hc => h (by simpa using hc)⟩
  refine ⟨η, hη, fun c hcη => ?_⟩
  obtain ⟨hcτ, hc⟩ := hηc c hcη
  obtain ⟨σ, hσ, h0, h1⟩ := exists_isStripChange_narrow hτ hτr hr1 hc hcτ
  refine ⟨fun w => narrowCoord c r ((changeStrip σ w).re, (changeStrip σ w).im), fun w hw => ?_, ?_,
    fun {n d L ρ T δ F j Q H D x} hj hB hH hD hQ hw => ?_⟩
  · have h2 := hσ.mapsTo_changeStrip hw
    have h3 := hσ.strictMonoOn.monotoneOn
    have hm := (strictMonoOn_narrowCoord hc hr0 hr1).monotoneOn
    have h4 : |(narrowCoord c r ((changeStrip σ w).re, (changeStrip σ w).im)).1 - 1 / 2| ≤ τ := by
      rw [abs_le]
      have h5 := hm (hσ.mapsTo (by simp)) h2.1 (h3 (by simp) hw.1 hw.1.1)
      have h6 := hm h2.1 (hσ.mapsTo (by simp)) (h3 hw.1 (by simp) hw.1.2)
      dsimp only at h5 h6
      rw [h0] at h5
      rw [h1] at h6
      constructor <;> simp only [narrowCoord, narrow] <;> linarith
    have h5 := abs_le.1 h4
    exact ⟨⟨by linarith, by linarith⟩, abs_le.1 (abs_narrowCoord_le hr0 hr1 hτr hcτ
      (p := ((changeStrip σ w).re, (changeStrip σ w).im)) ⟨h2.1, h2.2⟩ (h4.trans_lt hτr))⟩
  · have h2 : narrow r (1 / 2, 0) = (1 / 2, 0) := by simp [narrow]
    have h3 : (((1 : ℂ) / 2).re, ((1 : ℂ) / 2).im) = ((1 / 2 : ℝ), (0 : ℝ)) := by norm_num
    dsimp only
    rw [hσ.changeStrip_half, h3, narrowCoord, h2, add_zero, crossShift_half, climb_crossTime hc]
  · obtain ⟨e, p, hD, -, -⟩ := hD
    have hI := (hQ.isInnerPage hτ hτr hr1 hc hcτ hj hσ h0 h1).comp_equiv e
    have := hI.hasFreePage hB hD.upperBody_eq hD.lowerBody_eq hH
      (IsArcBasis.narrow hr0 hr1 (isArcBasis_contactStrip hc hD.isStripSystem hD.nonempty_disc))
      (fun i => ?_) (fun i => ?_) ⟨hD.basepoint_mem.1, fun hw => hD.basepoint_mem.2 ?_⟩ hw
    · simp only [comp_apply, Equiv.apply_symm_apply] at this
      exact this
    · have h := arc_narrow hr0 hr1 (contactStrip c ((F ∘ e) i))
      rw [arc_contactStrip hc] at h
      exact (hD.range_upper i).trans (congrArg (fun A => A ∪ H Real.pi ⁻¹' A) h.symm)
    · have h := push_narrow hr0 hr1 (contactStrip c ((F ∘ e) i))
      rw [push_contactStrip hc] at h
      exact (hD.range_lower i).trans (congrArg (fun A => A ∪ H Real.pi '' A) h.symm)
    · obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hw
      exact mem_iUnion.2 ⟨i, _, contactStrip_coord_mem hc (mapsTo_narrow hr0 hr1 hq), he⟩

end FurtherProofs.ContactClass
