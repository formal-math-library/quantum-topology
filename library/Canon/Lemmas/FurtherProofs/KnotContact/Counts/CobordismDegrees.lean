/-
The degrees of the cylinders at the ends of a generic cobordism.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Levels
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.OtherDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ScaledDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PositiveFraming

/-!
# Degrees of a cobordism

The letters of a generic cobordism have degrees, and the discs between letters are regular.  So the
top of such a disc has at least the degree of its other ends together, and a larger one if the disc
lies in one of the two ends and is no cylinder.  The cylinders that are no letters get degrees for
which this is true of all discs.

## Main definition

* `KnotContact.Cobordism.IsCountDegree`.

## Main result

* `KnotContact.Cobordism.IsGeneric.exists_isCountDegree`.
-/

open Set

noncomputable section

namespace KnotContact

open Compactness

/-- A chord of the link begins and ends at different points. -/
theorem LinkChord.fst_finish_ne {K : SpaceKnot} {p : Space} (c : LinkChord K p) :
    c.finish.1 ≠ c.start.1 := by
  intro h
  have h1 : c.length • c.start.2 = 0 := by simpa [LinkChord.finish, reebFlow] using h
  have h2 := c.norm_start
  rcases smul_eq_zero.1 h1 with h3 | h3
  · exact c.length_pos.ne' h3
  · simp [h3] at h2

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {X Y : Type} {M₁ : CountData K₁ p₁ X} {M₀ : CountData K₀ p₀ Y}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord} {f : Phase → ℝ} {κ R : ℝ}

/-- A disc whose finite ends are letters has a letter at infinity. -/
theorem IsGeneric.mem_range_of_isEndDisc (h : C.IsGeneric M₁ M₀ τ)
    (hS : IsFramedSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ)) (hκ : 0 < κ) {T : Target} {α : Type*}
    [Finite α] {b : α → ℝ} {c} {e : α → _} {w : ℂ → Phase}
    (hw : IsEndDisc T (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) b c e w)
    (hc : 0 < (cobordismCylinders C κ).action c)
    (he : ∀ i, e i ∈ range (Sum.map M₀.cylinder M₁.cylinder)) :
    c ∈ range (Sum.map M₀.cylinder M₁.cylinder) := by
  -- the top is the cylinder over a chord
  have h1 : (∃ c', c = .inl (.ofLinkChord c', false)) ∨
      ∃ c', c = .inr (.ofLinkChord c', false) := by
    obtain ⟨c, b⟩ | ⟨c, b⟩ := c
    · obtain ⟨c, rfl⟩ := Chord.linkEquiv.surjective c
      obtain rfl : b = false := snd_eq_false_of_action_pos hc
      exact .inl ⟨c, rfl⟩
    · obtain ⟨c, rfl⟩ := Chord.linkEquiv.surjective c
      obtain rfl : b = false := snd_eq_false_of_action_pos (pos_of_mul_pos_right hc hκ.le)
      exact .inr ⟨c, rfl⟩
  -- it is a letter if its chord is one
  suffices h2 : (∀ c', c = .inl (.ofLinkChord c', false) → c' ∈ range M₀.chord) ∧
      ∀ c', c = .inr (.ofLinkChord c', false) → c' ∈ range M₁.chord by
    obtain ⟨c', rfl⟩ | ⟨c', rfl⟩ := h1
    · obtain ⟨y, rfl⟩ := h2.1 _ rfl
      exact ⟨.inl y, rfl⟩
    · obtain ⟨x, rfl⟩ := h2.2 _ rfl
      exact ⟨.inr x, rfl⟩
  by_cases h0 : range M₀.chord = univ
  · rw [h0, h.range_eq_univ_iff.2 h0]
    exact ⟨fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩
  have h3 : range M₀.chord = {c | c.IsPure} := h.lower.range_eq.resolve_right fun h1 => h0 h1.1
  have h4 : range M₁.chord = {c | c.IsPure} :=
    h.upper.range_eq.resolve_right fun h1 => h0 (h.range_eq_univ_iff.1 h1.1)
  have hsymm (q : Space) : C.map.symm q = p₀ ↔ q = p₁ :=
    ⟨fun h5 => (C.map.apply_symm_apply q).symm.trans ((congrArg C.map h5).trans C.map_point),
      fun h5 => (congrArg C.map.symm (h5.trans C.map_point.symm)).trans (C.map.symm_apply_apply _)⟩
  have h5 := (hS.isFramedDisc hw).fst_curve_ne (fun i => ?_) fun h5 h6 => ?_
  · refine ⟨?_, ?_⟩
    · rintro c' rfl
      rw [(h.fst_curve.1 c').1, (h.fst_curve.1 c').2] at h5
      exact h3 ▸ LinkChord.isPure_of_fst_ne h5
    · rintro c' rfl
      rw [(h.fst_curve.2 c').1, (h.fst_curve.2 c').2, ne_eq, ne_eq, hsymm, hsymm] at h5
      exact h4 ▸ LinkChord.isPure_of_fst_ne h5
  · obtain ⟨y | x, h6⟩ := he i
    · have h7 := (h3.subset (mem_range_self y)).fst_ne M₀.coordinates.ne
      rw [← h6]
      exact (h.fst_curve.1 (M₀.chord y)).1 ▸ (h.fst_curve.1 (M₀.chord y)).2 ▸ h7
    · have h7 := (h4.subset (mem_range_self x)).fst_ne M₁.coordinates.ne
      rw [← h6]
      exact (h.fst_curve.2 (M₁.chord x)).1 ▸ (h.fst_curve.2 (M₁.chord x)).2 ▸
        ⟨(hsymm _).not.2 h7.1, (hsymm _).not.2 h7.2⟩
  · obtain ⟨c', rfl⟩ | ⟨c', rfl⟩ := h1
    · rw [(h.fst_curve.1 c').1] at h5
      rw [(h.fst_curve.1 c').2] at h6
      exact c'.fst_finish_ne (h6.trans h5.symm)
    · rw [(h.fst_curve.2 c').1] at h5
      rw [(h.fst_curve.2 c').2] at h6
      exact c'.fst_finish_ne (C.map.symm.injective (h6.trans h5.symm))

/-- The top of a disc between the levels has at least the degree of its other ends together. -/
theorem IsGeneric.sum_degree_le (h : C.IsGeneric M₁ M₀ τ) (hs : C.IsCountSetting M₁ M₀ τ f κ R)
    {T : Target} (hT : T ∈ cobordismTargets C f κ) {r : ℝ} (hr : 0 < r)
    (hTr : T.IsSame (Target.scale ⟨C.acs, f⟩ r)) {m : ℕ} {b : Fin m → ℝ} {a : X} {c : Fin m → Y}
    {w : ℂ → Phase} (hw : IsEndDisc T (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) b
      (.inr (M₁.cylinder a)) (fun i => .inl (M₀.cylinder (c i))) w) :
    ∑ i, M₀.degree (c i) ≤ M₁.degree a := by
  have hb : StrictMono (b ∘ Tuple.sort b) :=
    (Tuple.monotone_sort b).strictMono_of_injective (hw.1.comp (Tuple.sort b).injective)
  obtain ⟨D, rfl, h1, -⟩ := hs.isRealised.exists_disc_of_isSame hs.isFramedSetting.toIsSetting hT hr
    hTr hb (hw.comp_equiv (Tuple.sort b))
  have h2 := D.1.two_le_of_hasIndex h.isShort h.lower.isAdmissible.1 h.upper.isAdmissible.1
    h.lower.hasMorseLinkChords (h.isRegular D) (D.1.hasIndex h.isShort
      h.lower.isAdmissible.1 h.upper.isAdmissible.1 h.lower.hasMorseLinkChords
        h.upper.hasMorseLinkChords)
  have h3 := congrArg (fun t : Σ k, (Fin k → ℝ) × (Fin k → Y) => ∑ i, M₀.degree (t.2.2 i)) h1
  have h4 : ∑ i, (D.1.chord i).elim (fun b => -(b.degree : ℤ)) (fun a => a.degree) =
      -((∑ i, M₀.degree (D.2.1.2 i) : ℕ) : ℤ) := by
    push_cast
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [D.2.2.2 i]; rfl
  rw [h4] at h2
  replace h3 : ∑ i, M₀.degree (D.2.1.2 i) = ∑ i, M₀.degree (c i) :=
    h3.trans (Equiv.sum_comp (Tuple.sort b) fun i => M₀.degree (c i))
  have h5 : D.1.top.degree = M₁.degree ((C.countKind M₁ M₀ τ).top D) :=
    congrArg LinkChord.degree D.2.2.1
  omega

/-- Degrees of the cylinders at the two ends of a cobordism, those of the letters among them, for
which each disc with positive ends that is no cylinder is of one of two sorts.  It lies in one of
the two ends, and its top has a larger degree than its other ends together.  Or it has only its top
above, and then this has at least their degree. -/
structure IsCountDegree (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (M₁ : CountData K₁ p₁ X)
    (M₀ : CountData K₀ p₀ Y) (f : Phase → ℝ) (κ R : ℝ)
    (deg : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
      Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool → ℤ) : Prop where
  /-- The degrees of the lower letters. -/
  lower (b : Y) : deg (.inl (M₀.cylinder b)) = M₀.degree b
  /-- The degrees of the upper letters. -/
  upper (a : X) : deg (.inr (M₁.cylinder a)) = M₁.degree a
  /-- The two sorts of discs. -/
  levels : ∀ T ∈ cobordismTargets C f κ, ∀ (m : ℕ) (b : Fin m → ℝ) (c) (e : Fin m → _)
    (w : ℂ → Phase),
    IsEndDisc T (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) b c e w →
    0 < (cobordismCylinders C κ).action c → (∀ i, 0 < (cobordismCylinders C κ).action (e i)) →
    (m = 1 → ∑ i, (cobordismCylinders C κ).action (e i) < (cobordismCylinders C κ).action c) →
    ((∀ i, e i ∈ range Sum.inr ↔ c ∈ range Sum.inr) ∧ ∑ i, deg (e i) < deg c) ∧
        (c ∈ range Sum.inr → T.IsSame (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ)) ∨
      (c ∈ range Sum.inr ∧ (∀ i, e i ∉ range Sum.inr) ∧ ∑ i, deg (e i) ≤ deg c) ∧
        ∃ r > 0, T.IsSame (Target.scale ⟨C.acs, f⟩ r)

/-- **The degrees of a generic cobordism.** -/
theorem IsGeneric.exists_isCountDegree (h : C.IsGeneric M₁ M₀ τ)
    (hs : C.IsCountSetting M₁ M₀ τ f κ R) : ∃ deg, C.IsCountDegree M₁ M₀ f κ R deg := by
  have hκ := (one_pos.trans C.one_lt_ratio).trans hs.ratio_lt
  have hS := hs.isFramedSetting.toIsSetting
  obtain ⟨A₀, A₁, hf⟩ := hs.exists_isTwoEnded
  obtain ⟨deg₀, h₀, h₀'⟩ := h.lower.exists_degree hs.isSetting_lower
  obtain ⟨deg₁, h₁, h₁'⟩ := h.upper.exists_degree hs.isSetting_upper
  obtain ⟨deg, hdeg, hlt⟩ :=
    hS.exists_degree (range (Sum.map M₀.cylinder M₁.cylinder)) (Sum.elim deg₀ deg₁)
  refine ⟨deg, fun b => (hdeg ⟨.inl b, rfl⟩).trans (h₀ b),
    fun a => (hdeg ⟨.inr a, rfl⟩).trans (h₁ a), fun T hT m b c e w hw hc he hne => ?_⟩
  have hlev := hw.level hS hs.ratio_lt hf hT hc he
  by_cases hP : ∃ i, e i ∉ range (Sum.map M₀.cylinder M₁.cylinder)
  · have h3 := hlt T hT m b c e w hw he hne hP
    obtain ⟨-, ⟨a, rfl⟩, h5⟩ | ⟨hT', ⟨a, rfl⟩, h5⟩ | ⟨hT', ⟨a, rfl⟩, h5⟩ := hlev
    · exact .inl ⟨⟨fun i => by obtain ⟨a', h6⟩ := h5 i; simp [h6], h3⟩, by simp⟩
    · exact .inl ⟨⟨fun i => by obtain ⟨a', h6⟩ := h5 i; simp [h6], h3⟩, fun _ => hT'⟩
    · exact .inr ⟨⟨⟨_, rfl⟩, fun i => by obtain ⟨a', h6⟩ := h5 i; simp [h6], h3.le⟩, hT'⟩
  push Not at hP
  have hcP := h.mem_range_of_isEndDisc hs.isFramedSetting hκ hw hc hP
  rw [Finset.sum_congr rfl fun i _ => hdeg (hP i), hdeg hcP]
  obtain ⟨hT', ⟨a, rfl⟩, h5⟩ | ⟨hT', ⟨a, rfl⟩, h5⟩ | ⟨⟨r, hr, hT'⟩, ⟨a, ha⟩, h5⟩ := hlev
  · choose a' ha' using h5
    obtain rfl : e = fun i => .inl (a' i, false) := funext ha'
    have h6 := (isEndDisc_relabel_iff (V := chordCylinders _) (j := Sum.inl)
      fun i => ⟨rfl, rfl⟩).1 (hT'.isEndDisc hw)
    exact .inl ⟨⟨by simp, h₀' _ ⟨eqOn_refl _ _, eqOn_refl _ _⟩ _ _ _ _ _ h6 hc he hne⟩, by simp⟩
  · choose a' ha' using h5
    obtain rfl : e = fun i => .inr (a' i, false) := funext ha'
    have h6 := (isEndDisc_upper_iff C hκ hs.norm_map_le_iff).1 (hT'.isEndDisc hw)
    refine .inl ⟨⟨by simp, h₁' _ ⟨eqOn_refl _ _, eqOn_refl _ _⟩ _ _ _ _ _ h6
      (pos_of_mul_pos_right hc hκ.le) (fun i => pos_of_mul_pos_right (he i) hκ.le) fun hm => ?_⟩,
      fun _ => hT'⟩
    refine lt_of_mul_lt_mul_left ?_ hκ.le
    rw [Finset.mul_sum]
    exact hne hm
  · obtain ⟨y | x, rfl⟩ := hcP
    · cases ha
    have h6 (i) : ∃ y, e i = .inl (M₀.cylinder y) := by
      obtain ⟨a', h6⟩ := h5 i
      obtain ⟨y | x, h7⟩ := hP i
      · exact ⟨y, h7.symm⟩
      · cases h7.trans h6
    choose y hy using h6
    obtain rfl : e = fun i => .inl (M₀.cylinder (y i)) := funext hy
    refine .inr ⟨⟨⟨_, rfl⟩, by simp, ?_⟩, r, hr, hT'⟩
    have h7 := h.sum_degree_le hs hT hr hT' hw
    simp only [Sum.map_inr, Sum.elim_inl, Sum.elim_inr, h₀, h₁]
    exact_mod_cast h7

end Cobordism

end KnotContact

end
