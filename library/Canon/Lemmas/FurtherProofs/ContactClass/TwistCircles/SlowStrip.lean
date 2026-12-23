/-
Contact strips about slowly climbing arcs.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.BookDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.TwistSurface

/-!
# Contact strips about slowly climbing arcs

In a strip of the page an arc that climbs slowly crosses the climbing arc once.  There are
coordinates of the strip in which the former is the middle line and the latter the diagonal.  So the
slowly climbing arcs are an arc basis, whose pushes are the climbing arcs.

## Main definitions

* `FurtherProofs.ContactClass.IsSlowHeight κ ε k`: the slope `ε` is small.
* `FurtherProofs.ContactClass.cosArc f η`: the arc at heights that are a function of the cosine.
* `FurtherProofs.ContactClass.slowArc`: the slowly climbing arc.
* `FurtherProofs.ContactClass.slowCoord`: these coordinates.

## Main results

* `FurtherProofs.ContactClass.isArcBasis_slowCoord`
-/

open Set Function Filter Topology FarFloer.Contact HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The heights near `κ` climb slowly. -/
structure IsSlowHeight (κ ε k : ℝ) : Prop where
  /-- The slope is not negative. -/
  nonneg : 0 ≤ ε
  /-- The heights are small. -/
  add_lt : |κ| + 2 * ε < 1 / 4
  /-- The heights pass `κ`. -/
  abs_le_one : |k| ≤ 1

/-- The arc of a strip at the heights that are the function `η` of the cosine. -/
def cosArc {M : Type*} (f : ℝ × ℝ → M) (η : ℝ → ℝ) : Set M :=
  (fun s => f (s, stripHeight (η (Real.cos (π * s))))) '' Icc 0 1

/-- The slowly climbing arc of a strip. -/
def slowArc {M : Type*} (f : ℝ × ℝ → M) (κ ε k : ℝ) : Set M :=
  cosArc f fun x => κ + ε * (k - x)

/-- The height at which the slowly climbing arc crosses the climbing arc. -/
def crossHeight (κ ε k : ℝ) : ℝ := slowHeight κ ε k (crossAngle κ ε k)

/-- The height of the climbing arc above the slowly climbing arc, on the line. -/
def slowGap (κ ε k s : ℝ) : ℝ := -Real.cos (π * s) / 2 - slowHeight κ ε k (π * s)

/-- The coordinates of a strip in which the slowly climbing arc is the middle line and the climbing
arc the diagonal. -/
def slowCoord (κ ε k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (crossShift (crossHeight κ ε k) p.1,
    stripHeight (slowHeight κ ε k (π * crossShift (crossHeight κ ε k) p.1) +
      slowGap κ ε k (crossShift (crossHeight κ ε k) ((1 + p.2) / 2))))

variable {κ ε k : ℝ}

namespace IsSlowHeight

variable (h : IsSlowHeight κ ε k)

include h

/-- The slowly climbing heights are small. -/
theorem abs_height_lt {x : ℝ} (hx : |x| ≤ 1) : |κ + ε * (k - x)| < 1 := by
  have h1 : |ε * (k - x)| ≤ ε * 2 := by
    rw [abs_mul, abs_of_nonneg h.nonneg]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) h.nonneg
    linarith [h.abs_le_one]
  refine (abs_add_le _ _).trans_lt ?_
  linarith [h.add_lt]

/-- The height at the crossing. -/
theorem crossHeight_eq : crossHeight κ ε k = (κ + ε * k) / (1 - 2 * ε) ∧
    |crossHeight κ ε k| < 1 / 4 := by
  have h1 := h.nonneg
  have h2 := h.add_lt
  have h0 := abs_nonneg κ
  have h5 : 0 < 1 - 2 * ε := by linarith
  obtain ⟨h7, h8⟩ := abs_le.1 (show |ε * k| ≤ ε by
    rw [abs_mul, abs_of_nonneg h1]
    exact mul_le_of_le_one_right h1 h.abs_le_one)
  have h9 := le_abs_self κ
  have h10 := neg_abs_le κ
  have h11 : crossHeight κ ε k = (κ + ε * k) / (1 - 2 * ε) := by
    rw [crossHeight, slowHeight, crossAngle, Real.cos_arccos]
    · rw [neg_div, sub_neg_eq_add, eq_div_iff h5.ne', add_mul, mul_assoc, add_mul,
        div_mul_cancel₀ _ h5.ne']
      ring
    · rw [le_div_iff₀ h5]
      linarith
    · rw [div_le_iff₀ h5]
      linarith
  refine ⟨h11, ?_⟩
  rw [h11, abs_lt]
  constructor
  · rw [lt_div_iff₀ h5]
    linarith
  · rw [div_lt_iff₀ h5]
    linarith

/-- The angle at the crossing. -/
theorem crossAngle_eq : crossAngle κ ε k = π * crossTime (crossHeight κ ε k) := by
  have hp := Real.pi_pos
  rw [crossTime, h.crossHeight_eq.1, crossAngle, neg_div, Real.arccos_neg, mul_div_assoc,
    Real.arccos, mul_add, mul_div_cancel₀ _ hp.ne']
  ring

/-- The climbing arc and the slowly climbing arc cross there. -/
theorem slowGap_crossTime : slowGap κ ε k (crossTime (crossHeight κ ε k)) = 0 := by
  have h1 := h.nonneg
  have h2 := h.add_lt
  have h0 := abs_nonneg κ
  obtain ⟨h3, h4⟩ := abs_lt.1 h.crossHeight_eq.2
  rw [slowGap, ← h.crossAngle_eq, ← crossHeight, h.crossAngle_eq, crossTime, mul_add,
    mul_div_cancel₀ _ Real.pi_pos.ne', mul_one_div, add_comm, Real.cos_add_pi_div_two,
    Real.sin_arcsin (by linarith) (by linarith)]
  ring

/-- The gap grows. -/
theorem strictMonoOn_slowGap : StrictMonoOn (slowGap κ ε k) (Icc 0 1) := fun s hs t ht hst => by
  have hp := Real.pi_pos
  have h1 := h.nonneg
  have h2 := h.add_lt
  have h0 := abs_nonneg κ
  have h3 := Real.strictAntiOn_cos (a := π * s) (b := π * t)
    ⟨mul_nonneg hp.le hs.1, mul_le_of_le_one_right hp.le hs.2⟩
    ⟨mul_nonneg hp.le ht.1, mul_le_of_le_one_right hp.le ht.2⟩ (mul_lt_mul_of_pos_left hst hp)
  simp only [slowGap, slowHeight]
  nlinarith

/-- The heights of the coordinates are small. -/
theorem abs_add_lt (s t : ℝ) : |slowHeight κ ε k (π * s) + slowGap κ ε k t| < 1 := by
  have h1 := h.nonneg
  have h2 := h.add_lt
  have h0 := abs_nonneg κ
  obtain ⟨h3, h4⟩ := abs_le.1 (Real.abs_cos_le_one (π * s))
  obtain ⟨h5, h6⟩ := abs_le.1 (Real.abs_cos_le_one (π * t))
  simp only [slowGap, slowHeight]
  rw [abs_lt]
  constructor <;> nlinarith

/-- The coordinates are in the middle half of the box. -/
theorem slowCoord_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    slowCoord κ ε k p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) := by
  refine ⟨(crossShift_spec h.crossHeight_eq.2).2.1.le (mem_image_of_mem _ hp.1), ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_stripHeight_lt_half (h.abs_add_lt
    (crossShift (crossHeight κ ε k) p.1) (crossShift (crossHeight κ ε k) ((1 + p.2) / 2))))
  exact ⟨by rw [slowCoord]; linarith, h2.le⟩

/-- The middle line of the coordinates is the slowly climbing arc. -/
theorem arc_comp {M : Type*} (f : ℝ × ℝ → M) :
    IsContactDiagram.arc (f ∘ slowCoord κ ε k) = slowArc f κ ε k := by
  rw [slowArc, cosArc, ← image_crossShift h.crossHeight_eq.2, IsContactDiagram.arc]
  simp only [comp_apply, slowCoord, add_zero, crossShift_half, h.slowGap_crossTime, slowHeight]

/-- The diagonal of the coordinates is the climbing arc. -/
theorem push_comp {M : Type*} (f : ℝ × ℝ → M) :
    IsContactDiagram.push (f ∘ slowCoord κ ε k) = climbingArc f := by
  rw [climbingArc, ← image_crossShift h.crossHeight_eq.2, IsContactDiagram.push]
  refine image_congr fun s _ => ?_
  rw [comp_apply, slowCoord, show (1 + (2 * s - 1)) / 2 = s by ring, slowGap, add_sub_cancel, climb]

end IsSlowHeight

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L} {δ : ℝ} {d : ℕ}
  {F : Fin d → ℝ × ℝ → M}

/-- **The slowly climbing arcs are an arc basis**, if they cut the page into a disc. -/
theorem isArcBasis_slowCoord (hs : IsSlowHeight κ ε k) (h : IsStripSystem ρ T δ F)
    (hdisc : Nonempty (↥(({q | ρ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, slowArc (F i) κ ε k) ≃ₜ
      Metric.ball (0 : ℂ) 1)) :
    IsContactDiagram.IsArcBasis L ({q | ρ q = -1} \ ⋃ i, range (L i))
      fun i => F i ∘ slowCoord κ ε k := by
  have hc := hs.crossHeight_eq.2
  obtain ⟨hmono, himage, hopen⟩ := crossShift_spec hc
  have hbox : Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num))
  have hcont : Continuous (crossShift (crossHeight κ ε k)) := by
    unfold crossShift
    fun_prop
  have hhalf : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → (1 + u) / 2 ∈ Icc (0 : ℝ) 1 := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hgap : StrictMonoOn (fun u => slowGap κ ε k (crossShift (crossHeight κ ε k) ((1 + u) / 2)))
      (Icc (-1) 1) := fun u hu v hv huv =>
    hs.strictMonoOn_slowGap (himage.le (mem_image_of_mem _ (hhalf hu)))
      (himage.le (mem_image_of_mem _ (hhalf hv))) (hmono (hhalf hu) (hhalf hv) (by linarith))
  have hheight : ∀ s, StrictMonoOn (fun u => (slowCoord κ ε k (s, u)).2) (Icc (-1) 1) :=
    fun s u hu v hv huv => strictMono_stripHeight (by
      have := hgap hu hv huv
      simp only at this ⊢
      linarith)
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      slowCoord κ ε k p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun hp => hbox (hs.slowCoord_mem hp)
  have h0 : crossShift (crossHeight κ ε k) 0 = 0 := by simp [crossShift]
  have h1 : crossShift (crossHeight κ ε k) 1 = 1 := by simp [crossShift]
  refine ⟨fun i => ⟨?_, ?_, ?_, ?_, ?_⟩, fun i j hij => (h.disjoint hij).mono ?_ ?_, ?_⟩
  · refine (h.continuousOn i).comp (Continuous.continuousOn ?_) fun p hp => hmem hp
    refine (hcont.comp continuous_fst).prodMk (contDiff_stripHeight.continuous.comp ?_)
    unfold slowHeight slowGap slowHeight
    fun_prop
  · intro p hp q hq e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (h.injOn i (hmem hp) (hmem hq) e)
    have e3 := hmono.injOn hp.1 hq.1 e1
    refine Prod.ext e3 ((hheight p.1).injOn hp.2 hq.2 ?_)
    refine e2.trans ?_
    rw [e3]
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
    exact h.mem_page i _ ⟨hopen (mem_image_of_mem _ hp.1), (hmem hp').2⟩
  · obtain ⟨j, t, c, m, hc, -, -, he⟩ := h.exists_end_one i
    refine ⟨j, fun u => t + c * (slowCoord κ ε k (1, u)).2, fun u hu v hv huv => ?_, fun u hu => ?_⟩
    · have := mul_lt_mul_of_pos_left (hheight 1 hu hv huv) hc
      simp only at this ⊢
      linarith
    · have := he 1 ⟨by linarith [h.pos], le_rfl⟩ (slowCoord κ ε k (1, u)).2
        (hmem (p := (1, u)) ⟨by simp, hu⟩).2
      rw [sub_self, mul_zero, neg_zero, Complex.ofReal_zero, T.core] at this
      rw [← this]
      exact congrArg (F i) (Prod.ext h1 rfl)
  · obtain ⟨j, t, c, m, hc, -, -, he⟩ := h.exists_end_zero i
    have hneg : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → -u ∈ Icc (-1 : ℝ) 1 := fun hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ⟨j, fun u => t - c * (slowCoord κ ε k (0, -u)).2, fun u hu v hv huv => ?_,
      fun u hu => ?_⟩
    · have := mul_lt_mul_of_pos_left (hheight 0 (hneg hv) (hneg hu) (neg_lt_neg huv)) hc
      simp only at this ⊢
      linarith
    · have := he 0 ⟨le_rfl, h.pos.le⟩ (slowCoord κ ε k (0, -u)).2
        (hmem (p := (0, -u)) ⟨by simp, hneg hu⟩).2
      rw [mul_zero, neg_zero, Complex.ofReal_zero, T.core] at this
      rw [← this]
      exact congrArg (F i) (Prod.ext h0 rfl)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hmem hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hmem hp, rfl⟩
  · rwa [iUnion_congr fun i => hs.arc_comp (F i)]

end FurtherProofs.ContactClass
