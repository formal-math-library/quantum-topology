/-
Diagrams built from an open book with strips about an arc basis, and their generators.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Band
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.GraphCut

/-!
# Diagrams of an open book

On the double of a page the upper circles are the arcs at one height of the strips with their
half turns, and the lower circles are arcs that climb through the strips with theirs.  Such a
diagram is a contact diagram of the structures that the book supports; the upper and the lower arc
of a strip cross once, at the point of the distinguished generator.

## Main definitions

* `FurtherProofs.ContactClass.IsBookDiagram`: the circles, bodies and basepoint are of this form.

## Main results

* `FurtherProofs.ContactClass.IsBookDiagram.exists_isContactDiagram`.
-/

open Set Function Filter Topology FarFloer.Contact HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The height of the climbing arc over the first coordinate of the strip. -/
def climb (s : ℝ) : ℝ := stripHeight (-Real.cos (π * s) / 2)

/-- The arc at the height `c` of the line. -/
def levelArc {M : Type*} (f : ℝ × ℝ → M) (c : ℝ) : Set M :=
  (fun s => f (s, stripHeight c)) '' Icc 0 1

/-- The climbing arc. -/
def climbingArc {M : Type*} (f : ℝ × ℝ → M) : Set M :=
  (fun s => f (s, climb s)) '' Icc 0 1

/-- The first coordinate at which the climbing arc has the height `c` of the line. -/
def crossTime (c : ℝ) : ℝ := 1 / 2 + Real.arcsin (2 * c) / π

/-- A change of the first coordinate that moves the middle to the crossing. -/
def crossShift (c s : ℝ) : ℝ := s + 4 * (Real.arcsin (2 * c) / π) * (s * (1 - s))

/-- The climbing arc climbs. -/
theorem strictMonoOn_climb : StrictMonoOn climb (Icc 0 1) := fun s hs t ht h => by
  have hp := Real.pi_pos
  refine strictMono_stripHeight ?_
  have := Real.strictAntiOn_cos (a := π * s) (b := π * t)
    ⟨mul_nonneg hp.le hs.1, mul_le_of_le_one_right hp.le hs.2⟩
    ⟨mul_nonneg hp.le ht.1, mul_le_of_le_one_right hp.le ht.2⟩ (mul_lt_mul_of_pos_left h hp)
  linarith

/-- The climbing arc is continuous. -/
theorem continuous_climb : Continuous climb :=
  contDiff_stripHeight.continuous.comp (by fun_prop)

/-- Small heights of the line give small heights of the strip. -/
theorem abs_stripHeight_lt_half {v : ℝ} (hv : |v| < 1) : |stripHeight v| < 1 / 2 := by
  have hp := Real.pi_pos
  have h1 : stripHeight 1 = 1 / 2 := by
    rw [stripHeight, Real.arctan_one]
    field_simp
    norm_num
  have h2 : stripHeight (-1) = -(1 / 2) := by
    rw [← h1, stripHeight, stripHeight, Real.arctan_neg, mul_neg]
  obtain ⟨h3, h4⟩ := abs_lt.1 hv
  rw [abs_lt, ← h1]
  exact ⟨by
    rw [h1, ← h2]
    exact strictMono_stripHeight h3, strictMono_stripHeight h4⟩

/-- The climbing arc stays in the middle half of the strip. -/
theorem abs_climb_lt (s : ℝ) : |climb s| < 1 / 2 := by
  refine abs_stripHeight_lt_half ?_
  rw [abs_div, abs_neg, abs_two]
  linarith [Real.abs_cos_le_one (π * s)]

variable {c : ℝ}

/-- At the crossing the climbing arc has the height `c` of the line. -/
theorem climb_crossTime (hc : |c| < 1 / 4) : climb (crossTime c) = stripHeight c := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hc
  rw [climb, crossTime, mul_add, mul_div_cancel₀ _ hp.ne', mul_one_div, add_comm,
    Real.cos_add_pi_div_two, Real.sin_arcsin (by linarith) (by linarith)]
  congr 1
  ring

/-- The shift is small. -/
theorem abs_shift_lt (hc : |c| < 1 / 4) : |4 * (Real.arcsin (2 * c) / π)| < 1 := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hc
  have h3 : (1 : ℝ) / 2 < Real.sin (π / 4) := by
    rw [Real.sin_pi_div_four]
    have : (1 : ℝ) < √2 := by rw [Real.lt_sqrt] <;> norm_num
    linarith
  have h4 : Real.arcsin (2 * c) < π / 4 :=
    (Real.arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩).2 (by linarith)
  have h5 : -(π / 4) < Real.arcsin (2 * c) :=
    (Real.lt_arcsin_iff_sin_lt' ⟨by linarith, by linarith⟩).2 (by rw [Real.sin_neg]; linarith)
  rw [← mul_div_assoc, abs_div, abs_of_pos hp, div_lt_one hp, abs_lt]
  constructor <;> linarith

/-- The change of the first coordinate increases, and maps the interval onto itself. -/
theorem crossShift_spec (hc : |c| < 1 / 4) : StrictMonoOn (crossShift c) (Icc 0 1) ∧
    crossShift c '' Icc 0 1 = Icc 0 1 ∧ crossShift c '' Ioo 0 1 ⊆ Ioo 0 1 := by
  have hm := abs_lt.1 (abs_shift_lt hc)
  set m := 4 * (Real.arcsin (2 * c) / π) with hmdef
  have he : ∀ s, crossShift c s = s + m * (s * (1 - s)) := fun s => rfl
  have hmono : StrictMonoOn (crossShift c) (Icc 0 1) := fun s hs t ht hst => by
    rw [he, he, ← sub_pos]
    have h1 : 0 < 1 + m * (1 - s - t) := by
      have := hs.1; have := hs.2; have := ht.1; have := ht.2
      rcases le_total 0 (1 - s - t) with h | h <;> nlinarith
    have := mul_pos (sub_pos.2 hst) h1
    linarith
  have h0 : crossShift c 0 = 0 := by simp [he]
  have h1 : crossShift c 1 = 1 := by simp [he]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨hmono, Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨h0 ▸ hmono.monotoneOn h01.1 hs hs.1, h1 ▸ hmono.monotoneOn hs h01.2 hs.2⟩
  · have hcont : Continuous (crossShift c) := by
      unfold crossShift
      fun_prop
    simpa only [h0, h1] using intermediate_value_Icc zero_le_one hcont.continuousOn
  · rintro _ ⟨s, hs, rfl⟩
    have hs' := Ioo_subset_Icc_self hs
    exact ⟨h0 ▸ hmono h01.1 hs' hs.1, h1 ▸ hmono hs' h01.2 hs.2⟩

/-- The middle goes to the crossing. -/
theorem crossShift_half (c : ℝ) : crossShift c (1 / 2) = crossTime c := by
  rw [crossShift, crossTime]
  ring

/-- Changing the first coordinate does not change an arc over the whole interval. -/
theorem image_crossShift {M : Type*} (hc : |c| < 1 / 4) (f : ℝ → M) :
    (fun s => f (crossShift c s)) '' Icc 0 1 = f '' Icc 0 1 := by
  rw [← image_image f, (crossShift_spec hc).2.1]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L} {δ : ℝ} {d : ℕ}
  {F : Fin d → ℝ × ℝ → M}

/-- The two halves of the book meet in the pages of angles `0` and `π`. -/
theorem halfBook_inter (hρ : ∀ q ∉ ⋃ i, range (L i), ‖ρ q‖ = 1) :
    {q | q ∈ ⋃ i, range (L i) ∨ (ρ q).im ≤ 0} ∩ {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im} =
      {q | q ∈ (⋃ i, range (L i)) ∨ ρ q = 1 ∨ ρ q = -1} := by
  ext q
  by_cases hq : q ∈ ⋃ i, range (L i)
  · exact iff_of_true ⟨Or.inl hq, Or.inl hq⟩ (Or.inl hq)
  · refine ⟨fun ⟨h1, h2⟩ => Or.inr ?_, ?_⟩
    · have h0 : ρ q = ((ρ q).re : ℂ) :=
        Complex.ext rfl (le_antisymm (h1.resolve_left hq) (h2.resolve_left hq))
      have h3 := hρ q hq
      rw [h0, Complex.norm_real, Real.norm_eq_abs] at h3
      rw [h0]
      exact (eq_or_eq_neg_of_abs_eq h3).imp (fun h => by simp [h]) fun h => by simp [h]
    · rintro (h | h | h)
      · exact absurd h hq
      all_goals exact ⟨Or.inr (by simp [h]), Or.inr (by simp [h])⟩

/-- The strip `f` in coordinates in which the level arc is the middle line and the climbing arc
the diagonal. -/
def contactStrip (c : ℝ) (f : ℝ × ℝ → M) (p : ℝ × ℝ) : M :=
  f (crossShift c p.1, climb (crossShift c ((1 + p.2) / 2)))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The middle line of the contact strip is the level arc. -/
theorem arc_contactStrip (hc : |c| < 1 / 4) (f : ℝ × ℝ → M) :
    IsContactDiagram.arc (contactStrip c f) = levelArc f c := by
  rw [levelArc, ← image_crossShift hc, IsContactDiagram.arc]
  simp only [contactStrip, add_zero, crossShift_half, climb_crossTime hc]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The diagonal of the contact strip is the climbing arc. -/
theorem push_contactStrip (hc : |c| < 1 / 4) (f : ℝ × ℝ → M) :
    IsContactDiagram.push (contactStrip c f) = climbingArc f := by
  rw [climbingArc, ← image_crossShift hc, IsContactDiagram.push]
  simp only [contactStrip, show ∀ s : ℝ, (1 + (2 * s - 1)) / 2 = s from fun s => by ring]

/-- The coordinates of the contact strip in the box. -/
theorem contactStrip_coord_mem (hc : |c| < 1 / 4) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    (crossShift c p.1, climb (crossShift c ((1 + p.2) / 2))) ∈
      Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) := by
  refine ⟨(crossShift_spec hc).2.1.le (mem_image_of_mem _ hp.1), ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_climb_lt (crossShift c ((1 + p.2) / 2)))
  exact ⟨by linarith, h2.le⟩

/-- **The contact strips of a strip system form an arc basis**, if the level arcs cut the page into
a disc. -/
theorem isArcBasis_contactStrip (hc : |c| < 1 / 4) (h : IsStripSystem ρ T δ F)
    (hdisc : Nonempty (↥(({q | ρ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, levelArc (F i) c) ≃ₜ
      Metric.ball (0 : ℂ) 1)) :
    IsContactDiagram.IsArcBasis L ({q | ρ q = -1} \ ⋃ i, range (L i))
      fun i => contactStrip c (F i) := by
  obtain ⟨hmono, himage, hopen⟩ := crossShift_spec hc
  have hbox : Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num))
  have hcont : Continuous (crossShift c) := by
    unfold crossShift
    fun_prop
  have hhalf : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → (1 + u) / 2 ∈ Icc (0 : ℝ) 1 := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hclimb : StrictMonoOn (fun u => climb (crossShift c ((1 + u) / 2))) (Icc (-1) 1) :=
    fun u hu v hv huv => strictMonoOn_climb (himage.le (mem_image_of_mem _ (hhalf hu)))
      (himage.le (mem_image_of_mem _ (hhalf hv))) (hmono (hhalf hu) (hhalf hv) (by linarith))
  have h0 : crossShift c 0 = 0 := by simp [crossShift]
  have h1 : crossShift c 1 = 1 := by simp [crossShift]
  have hu : ∀ s, climb s ∈ Icc (-1 : ℝ) 1 := fun s =>
    abs_le.1 ((abs_climb_lt s).le.trans (by norm_num))
  refine ⟨fun i => ⟨?_, ?_, ?_, ?_, ?_⟩, fun i j hij => (h.disjoint hij).mono ?_ ?_, ?_⟩
  · refine (h.continuousOn i).comp (Continuous.continuousOn ?_) fun p hp =>
      hbox (contactStrip_coord_mem hc hp)
    exact (hcont.comp continuous_fst).prodMk (continuous_climb.comp (hcont.comp (by fun_prop)))
  · intro p hp q hq e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (h.injOn i (hbox (contactStrip_coord_mem hc hp))
      (hbox (contactStrip_coord_mem hc hq)) e)
    exact Prod.ext (hmono.injOn hp.1 hq.1 e1) (hclimb.injOn hp.2 hq.2 e2)
  · rintro _ ⟨p, hp, rfl⟩
    exact h.mem_page i _ ⟨hopen (mem_image_of_mem _ hp.1), hu _⟩
  · obtain ⟨j, t, k, m, hk, -, -, he⟩ := h.exists_end_one i
    refine ⟨j, fun u => t + k * climb (crossShift c ((1 + u) / 2)), fun u hu v hv huv => ?_,
      fun u _ => ?_⟩
    · have := mul_lt_mul_of_pos_left (hclimb hu hv huv) hk
      linarith
    · show F i (crossShift c 1, _) = _
      rw [h1, he 1 ⟨by linarith [h.pos], le_rfl⟩ _ (hu _), ← T.core]
      simp
  · obtain ⟨j, t, k, m, hk, -, -, he⟩ := h.exists_end_zero i
    refine ⟨j, fun u => t - k * climb (crossShift c ((1 + -u) / 2)), fun u hu v hv huv => ?_,
      fun u _ => ?_⟩
    · have := mul_lt_mul_of_pos_left (hclimb (a := -v) (b := -u) ⟨by linarith [hv.2],
        by linarith [hv.1]⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith)) hk
      linarith
    · show F i (crossShift c 0, _) = _
      rw [h0, he 0 ⟨le_rfl, h.pos.le⟩ _ (hu _), ← T.core]
      simp
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hbox (contactStrip_coord_mem hc hp), rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hbox (contactStrip_coord_mem hc hp), rfl⟩
  · rwa [iUnion_congr fun i => arc_contactStrip hc (F i)]

/-- The bodies `H₁` and `H₂`, the lower circles `a`, the upper circles `b` and the basepoint `w`
are those of a *diagram of the open book* with binding `L` and angle `ρ`, for the half turn `K` of
the pages, the strips `F` and the height `c`. -/
structure IsBookDiagram (ρ : M → ℂ) (T : Knot.Tube L) (δ : ℝ) (K : M → M) (c : ℝ)
    (F : Fin d → ℝ × ℝ → M) (H₁ H₂ : Set M) (a b : Fin d → Circle → M) (w : M) : Prop where
  /-- The strips are disjoint, smooth and straight in the tubes. -/
  isStripSystem : IsStripSystem ρ T δ F
  /-- The level arcs cut the page into a disc. -/
  nonempty_disc : Nonempty (↥(({q | ρ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, levelArc (F i) c) ≃ₜ
    Metric.ball (0 : ℂ) 1)
  /-- The height is small. -/
  abs_lt : |c| < 1 / 4
  /-- The lower body is the lower half of the book. -/
  lowerBody_eq : H₁ = {q | q ∈ ⋃ i, range (L i) ∨ (ρ q).im ≤ 0}
  /-- The upper body is the upper half of the book. -/
  upperBody_eq : H₂ = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im}
  /-- A lower circle is a climbing arc with its half turn. -/
  range_lower : ∀ i, range (a i) = climbingArc (F i) ∪ K '' climbingArc (F i)
  /-- An upper circle is a level arc with its half turn back. -/
  range_upper : ∀ i, range (b i) = levelArc (F i) c ∪ K ⁻¹' levelArc (F i) c
  /-- The basepoint is on the page off the middle halves of the strips. -/
  basepoint_mem : w ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
    ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2))

variable [T2Space M] [IsManifold (𝓡 3) ∞ M]

/-- The points where the climbing arcs cross the level arcs form a generator. -/
theorem IsBookDiagram.exists_generator {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}
    {K : M → M} {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M} {w : M}
    (h : IsBookDiagram ρ T δ K c F D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) w) :
    ∃ (x : D.Generator) (p : Fin (D.genus + 1 - 1) → D.Surface),
      SymmetricProductSpace.mk p = x.1 ∧
      ∀ i, D.inclusion (p i) = F i (crossTime c, stripHeight c) := by
  have hct : crossTime c ∈ Icc (0 : ℝ) 1 := by
    rw [← crossShift_half]
    exact (crossShift_spec h.abs_lt).2.1.le (mem_image_of_mem _ (by norm_num))
  have hι : Injective D.inclusion := D.isDiagram.complexStructure.isEmbedding.injective
  have hup : ∀ i, ∃ p, p ∈ range (D.upper i) ∧
      D.inclusion p = F i (crossTime c, stripHeight c) := by
    intro i
    obtain ⟨u, hu⟩ := (h.range_upper i).ge (Or.inl ⟨crossTime c, hct, rfl⟩)
    exact ⟨_, mem_range_self u, hu⟩
  choose p hpu hp using hup
  have hlow : ∀ i, p i ∈ range (D.lower i) := by
    intro i
    obtain ⟨u, hu⟩ := (h.range_lower i).ge (Or.inl ⟨crossTime c, hct, rfl⟩)
    refine ⟨u, hι (hu.trans ?_)⟩
    show F i (crossTime c, climb (crossTime c)) = _
    rw [hp, climb_crossTime h.abs_lt]
  exact ⟨⟨SymmetricProductSpace.mk p, ⟨p, hlow, rfl⟩, ⟨p, hpu, rfl⟩⟩, p, rfl, hp⟩

/-- **The generator of a diagram of an open book.**  A diagram of an open book is a contact diagram
of every structure that the book supports; its distinguished generator consists of the points
where the climbing arcs cross the level arcs. -/
theorem IsBookDiagram.exists_isContactDiagram {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold3.IsSupportingOpenBook o α L ρ) {H : ℝ → M ≃ₜ M}
    (hH : IsContactDiagram.IsPageTurn L ρ H) {D : AnalyticDiagram (-o)}
    {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M}
    (h : IsBookDiagram ρ T δ (H π) c F D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint)) :
    ∃ (x : D.Generator) (p : Fin (D.genus + 1 - 1) → D.Surface), IsContactDiagram o α D x ∧
      SymmetricProductSpace.mk p = x.1 ∧
      ∀ i, D.inclusion (p i) = F i (crossTime c, stripHeight c) := by
  have hc := h.abs_lt
  obtain ⟨x, p, hx, hp⟩ := h.exists_generator
  refine ⟨x, p, ⟨n, L, ρ, hα, h.upperBody_eq, h.lowerBody_eq, H, fun i => contactStrip c (F i), p,
    hH, isArcBasis_contactStrip hc h.isStripSystem h.nonempty_disc, fun i => ?_, fun i => ?_,
    ⟨h.basepoint_mem.1, fun hw => h.basepoint_mem.2 ?_⟩, fun i => ?_, hx⟩, hx, hp⟩
  · rw [arc_contactStrip hc]
    exact h.range_upper i
  · rw [push_contactStrip hc]
    exact h.range_lower i
  · obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hw
    exact mem_iUnion.2 ⟨i, _, contactStrip_coord_mem hc hq, he⟩
  · rw [hp]
    show _ = F i (crossShift c (1 / 2), climb (crossShift c ((1 + 0) / 2)))
    rw [add_zero, crossShift_half, climb_crossTime hc]

end FurtherProofs.ContactClass
