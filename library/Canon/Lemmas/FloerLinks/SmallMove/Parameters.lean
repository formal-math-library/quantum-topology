/-
The segments of a diagram cut at their crossings, and reparametrisations of segments.
-/
import Canon.Lemmas.FloerLinks.SmallMove.Hat
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Segments cut at crossings

Every segment of a drawn diagram is cut once, a segment of a crossing at the crossing and a plain
one in the middle.  The halves form a segment system, and the cuts depend continuously on the ends
of the segments.

* `FloerLinks.SmallMove.splitParam`: where a segment is cut.
* `FloerLinks.SmallMove.isSegmentSystem_halves`: the system.
* `FloerLinks.SmallMove.kinkMap`: the map of an interval that is linear on two parts.
-/

noncomputable section

open Set AffineMap GlFoam

namespace FloerLinks.SmallMove

variable {D : DrawnDiagram}

/-- The parameter at which the line from `a` to `b` meets the one from `c` to `d`. -/
def crossParam (a b c d : ℝ × ℝ) : ℝ :=
  det2 (c - a) (d - c) / det2 (b - a) (d - c)

/-- The formula gives the parameter of a common point of two lines that are not parallel. -/
theorem crossParam_eq {a b c d : ℝ × ℝ} {s t : ℝ} (hdet : det2 (b - a) (d - c) ≠ 0)
    (h : lineMap a b s = lineMap c d t) : crossParam a b c d = s := by
  rw [crossParam, div_eq_iff hdet]
  simp only [lineMap_apply_module, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h
  simp only [det2, Prod.fst_sub, Prod.snd_sub]
  linear_combination (d.1 - c.1) * h.2 - (d.2 - c.2) * h.1

/-- The other segment of the crossing of a segment, or the segment itself. -/
def otherEdge (D : DrawnDiagram) : Fin D.numEdges → Fin D.numEdges :=
  Function.extend (Sum.elim D.overEdge D.underEdge) (Sum.elim D.underEdge D.overEdge) id

theorem otherEdge_overEdge (c : Fin D.numCrossings) :
    otherEdge D (D.overEdge c) = D.underEdge c :=
  D.crossing_injective.extend_apply _ id (.inl c)

theorem otherEdge_underEdge (c : Fin D.numCrossings) :
    otherEdge D (D.underEdge c) = D.overEdge c :=
  D.crossing_injective.extend_apply _ id (.inr c)

open Classical in
/-- Where a segment is cut if the ends of the segments of `D` are put at `p`. -/
def splitParam (D : DrawnDiagram) (p : Fin D.numEdges → (ℝ × ℝ) × ℝ × ℝ) (e : Fin D.numEdges) :
    ℝ :=
  if D.IsPlain e then 1 / 2
  else crossParam (p e).1 (p e).2 (p (otherEdge D e)).1 (p (otherEdge D e)).2

/-- The cut itself. -/
def splitPoint (D : DrawnDiagram) (p : Fin D.numEdges → (ℝ × ℝ) × ℝ × ℝ) (e : Fin D.numEdges) :
    ℝ × ℝ :=
  lineMap (p e).1 (p e).2 (splitParam D p e)

/-- The ends of the segments of a diagram whose segments correspond to those of `D`. -/
def endPairs {D' : DrawnDiagram} (ε : Fin D.numEdges ≃ Fin D'.numEdges) (e : Fin D.numEdges) :
    (ℝ × ℝ) × ℝ × ℝ :=
  (D'.tail (ε e), D'.head (ε e))

theorem splitParam_of_isPlain {e : Fin D.numEdges} (he : D.IsPlain e)
    (p : Fin D.numEdges → (ℝ × ℝ) × ℝ × ℝ) : splitParam D p e = 1 / 2 :=
  if_pos he

/-- In a diagram with the segments and crossings of `D` the cuts are inside and the two cuts at a
crossing are one point. -/
theorem splitParam_spec {D' : DrawnDiagram} (ε : Fin D.numEdges ≃ Fin D'.numEdges)
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (ho : ∀ c, D'.overEdge (σ c) = ε (D.overEdge c))
    (hu : ∀ c, D'.underEdge (σ c) = ε (D.underEdge c)) :
    (∀ e, splitParam D (endPairs ε) e ∈ Ioo (0 : ℝ) 1) ∧
      ∀ c, splitPoint D (endPairs ε) (D.overEdge c) =
        splitPoint D (endPairs ε) (D.underEdge c) := by
  have hnot : ∀ c, ¬ D.IsPlain (D.overEdge c) ∧ ¬ D.IsPlain (D.underEdge c) :=
    fun c => ⟨fun h => (h c).1 rfl, fun h => (h c).2 rfl⟩
  have key : ∀ c, splitParam D (endPairs ε) (D.overEdge c) ∈ Ioo (0 : ℝ) 1 ∧
      splitParam D (endPairs ε) (D.underEdge c) ∈ Ioo (0 : ℝ) 1 ∧
      splitPoint D (endPairs ε) (D.overEdge c) = splitPoint D (endPairs ε) (D.underEdge c) := by
    intro c
    obtain ⟨hdet, p, hp, hp'⟩ := D'.crosses (σ c)
    rw [ho, hu] at hdet
    rw [ho, openSegment_eq_image_lineMap] at hp
    rw [hu, openSegment_eq_image_lineMap] at hp'
    obtain ⟨s, hs, rfl⟩ := hp
    obtain ⟨t, ht, heq⟩ := hp'
    have hdet' : det2 (D'.head (ε (D.underEdge c)) - D'.tail (ε (D.underEdge c)))
        (D'.head (ε (D.overEdge c)) - D'.tail (ε (D.overEdge c))) ≠ 0 := fun h => hdet (by
      simp only [det2, Prod.fst_sub, Prod.snd_sub] at h ⊢
      linarith)
    have h₁ : splitParam D (endPairs ε) (D.overEdge c) = s := by
      rw [splitParam, if_neg (hnot c).1, otherEdge_overEdge]
      exact crossParam_eq hdet heq.symm
    have h₂ : splitParam D (endPairs ε) (D.underEdge c) = t := by
      rw [splitParam, if_neg (hnot c).2, otherEdge_underEdge]
      exact crossParam_eq hdet' heq
    exact ⟨h₁ ▸ hs, h₂ ▸ ht, by simp only [splitPoint, h₁, h₂]; exact heq.symm⟩
  refine ⟨fun e => ?_, fun c => (key c).2.2⟩
  by_cases he : D.IsPlain e
  · rw [splitParam_of_isPlain he]
    norm_num
  · simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at he
    obtain ⟨c, rfl | rfl⟩ := he
    exacts [(key c).1, (key c).2.1]

/-- The ends of the segments of `D` itself. -/
abbrev ownEnds (D : DrawnDiagram) : Fin D.numEdges → (ℝ × ℝ) × ℝ × ℝ :=
  endPairs (Equiv.refl _)

/-- The cuts of `D` are inside. -/
theorem splitParam_own_mem (D : DrawnDiagram) (e : Fin D.numEdges) :
    splitParam D (ownEnds D) e ∈ Ioo (0 : ℝ) 1 :=
  (splitParam_spec (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) fun _ => rfl).1 e

/-- The cuts depend continuously on the ends. -/
theorem continuousAt_splitPoint (D : DrawnDiagram) :
    ContinuousAt (splitPoint D) (ownEnds D) := by
  refine continuousAt_pi.2 fun e => ?_
  suffices h : ContinuousAt (fun p => splitParam D p e) (ownEnds D) by
    unfold splitPoint
    simp only [lineMap_apply_module]
    exact ((continuousAt_const.sub h).smul (continuous_apply e).fst.continuousAt).add
      (h.smul (continuous_apply e).snd.continuousAt)
  by_cases he : D.IsPlain e
  · simp only [splitParam_of_isPlain he]
    exact continuousAt_const
  · simp only [splitParam, if_neg he, crossParam]
    refine ContinuousAt.div ?_ ?_ ?_
    · simp only [det2]
      fun_prop
    · simp only [det2]
      fun_prop
    · simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at he
      obtain ⟨c, rfl | rfl⟩ := he
      · rw [otherEdge_overEdge]
        exact (D.crosses c).1
      · rw [otherEdge_underEdge]
        intro h
        apply (D.crosses c).1
        simp only [endPairs, Equiv.refl_apply, det2, Prod.fst_sub, Prod.snd_sub] at h ⊢
        linarith

/-- Two segments meet at a common end of both, or they cross and meet at their cuts. -/
theorem eq_split_or_end {e e' : Fin D.numEdges} (hne : e ≠ e') {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : lineMap (D.tail e) (D.head e) s = lineMap (D.tail e') (D.head e') s') :
    ((∃ c, D.overEdge c = e ∧ D.underEdge c = e' ∨ D.overEdge c = e' ∧ D.underEdge c = e) ∧
      s = splitParam D (ownEnds D) e ∧ s' = splitParam D (ownEnds D) e') ∨
      (s = 0 ∨ s = 1) ∧ (s' = 0 ∨ s' = 1) := by
  by_cases hc : ∃ c, D.overEdge c = e ∧ D.underEdge c = e' ∨ D.overEdge c = e' ∧ D.underEdge c = e
  · refine .inl ⟨hc, ?_⟩
    obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hc
    all_goals
      obtain ⟨hin, heq⟩ :=
        splitParam_spec (Equiv.refl _) (Equiv.refl _) (D := D) (fun _ => rfl) fun _ => rfl
      have hd := (D.crosses c).1
      have hd' : det2 (D.head (D.underEdge c) - D.tail (D.underEdge c))
          (D.head (D.overEdge c) - D.tail (D.overEdge c)) ≠ 0 := fun h' => hd (by
        simp only [det2, Prod.fst_sub, Prod.snd_sub] at h' ⊢
        linarith)
      have hn : ¬ D.IsPlain (D.overEdge c) ∧ ¬ D.IsPlain (D.underEdge c) :=
        ⟨fun h => (h c).1 rfl, fun h => (h c).2 rfl⟩
      simp only [splitParam, if_neg hn.1, if_neg hn.2, otherEdge_overEdge, otherEdge_underEdge,
        endPairs, Equiv.refl_apply]
    exacts [⟨(crossParam_eq hd h).symm, (crossParam_eq hd' h.symm).symm⟩,
      ⟨(crossParam_eq hd' h).symm, (crossParam_eq hd h.symm).symm⟩]
  · refine .inr ?_
    simp only [not_exists, not_or] at hc
    obtain ⟨h₁, h₂⟩ : lineMap (D.tail e) (D.head e) s ∈ ({D.tail e, D.head e} : Set (ℝ × ℝ)) ∧
        lineMap (D.tail e) (D.head e) s ∈ ({D.tail e', D.head e'} : Set (ℝ × ℝ)) := by
      refine D.meet e e' hne hc ⟨?_, ?_⟩ <;> rw [segment_eq_image_lineMap]
      exacts [⟨s, hs, rfl⟩, ⟨s', hs', h.symm⟩]
    refine ⟨h₁.imp ?_ ?_, (h ▸ h₂).imp ?_ ?_⟩ <;> intro he
    · exact lineMap_injective ℝ (D.tail_ne_head e) (he.trans (lineMap_apply_zero _ _).symm)
    · exact lineMap_injective ℝ (D.tail_ne_head e) (he.trans (lineMap_apply_one _ _).symm)
    · exact lineMap_injective ℝ (D.tail_ne_head e') (he.trans (lineMap_apply_zero _ _).symm)
    · exact lineMap_injective ℝ (D.tail_ne_head e') (he.trans (lineMap_apply_one _ _).symm)

/-- Where a half of a segment cut at `κ` starts, as a parameter. -/
def halfLow (κ : ℝ) (b : Bool) : ℝ :=
  bif b then κ else 0

/-- Where a half of a segment cut at `κ` stops, as a parameter. -/
def halfHigh (κ : ℝ) (b : Bool) : ℝ :=
  bif b then 1 else κ

/-- Where a half of a segment of `D` starts. -/
def halfStart (D : DrawnDiagram) (i : Fin D.numEdges × Bool) : ℝ × ℝ :=
  lineMap (D.tail i.1) (D.head i.1) (halfLow (splitParam D (ownEnds D) i.1) i.2)

/-- Where a half of a segment of `D` stops. -/
def halfStop (D : DrawnDiagram) (i : Fin D.numEdges × Bool) : ℝ × ℝ :=
  lineMap (D.tail i.1) (D.head i.1) (halfHigh (splitParam D (ownEnds D) i.1) i.2)

theorem halfLow_lt_halfHigh {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (b : Bool) :
    halfLow κ b < halfHigh κ b := by
  cases b
  exacts [hκ.1, hκ.2]

/-- A half is not a point. -/
theorem halfStart_ne_halfStop (D : DrawnDiagram) (i : Fin D.numEdges × Bool) :
    halfStart D i ≠ halfStop D i := fun h =>
  (halfLow_lt_halfHigh (splitParam_own_mem D i.1) i.2).ne
    (lineMap_injective ℝ (D.tail_ne_head i.1) h)

/-- **The halves.**  They meet only in common ends. -/
theorem isSegmentSystem_halves (D : DrawnDiagram) :
    IsSegmentSystem (halfStart D) (halfStop D) := by
  have hseg : ∀ i, segment ℝ (halfStart D i) (halfStop D i) =
      lineMap (D.tail i.1) (D.head i.1) '' Icc (halfLow (splitParam D (ownEnds D) i.1) i.2)
        (halfHigh (splitParam D (ownEnds D) i.1) i.2) := fun i => by
    rw [← segment_eq_Icc (halfLow_lt_halfHigh (splitParam_own_mem D i.1) i.2).le, image_segment]
    rfl
  refine ⟨?_, fun i _ _ h => absurd h (halfStart_ne_halfStop D i)⟩
  rintro ⟨e, b⟩ ⟨e', b'⟩ hne p ⟨hp, hp'⟩
  rw [hseg] at hp hp'
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨s', hs', heq⟩ := hp'
  dsimp only at hs hs' heq
  have hκ := splitParam_own_mem D e
  have hκ' := splitParam_own_mem D e'
  set κ := splitParam D (ownEnds D) e with hκdef
  set κ' := splitParam D (ownEnds D) e' with hκdef'
  have hend : ∀ {κ s : ℝ} (b : Bool), κ ∈ Ioo (0 : ℝ) 1 → s ∈ Icc (halfLow κ b) (halfHigh κ b) →
      s = 0 ∨ s = κ ∨ s = 1 → s = halfLow κ b ∨ s = halfHigh κ b := by
    intro κ s b hκ hs h
    cases b <;> simp only [halfLow, halfHigh, cond_true, cond_false, mem_Icc] at hs ⊢ <;>
      rcases h with rfl | rfl | rfl <;>
      first
        | exact .inl rfl
        | exact .inr rfl
        | linarith [hκ.1, hκ.2]
  suffices h : (s = 0 ∨ s = κ ∨ s = 1) ∧ (s' = 0 ∨ s' = κ' ∨ s' = 1) by
    refine ⟨(hend b hκ hs h.1).imp (congrArg _) (congrArg _), ?_⟩
    rw [← heq]
    exact (hend b' hκ' hs' h.2).imp (congrArg _) (congrArg _)
  rcases eq_or_ne e e' with rfl | hee
  · obtain rfl := lineMap_injective ℝ (D.tail_ne_head e) heq.symm
    have : s = κ := by
      cases b <;> cases b' <;> simp only [halfLow, halfHigh, cond_true, cond_false, mem_Icc]
        at hs hs' <;> first
          | exact absurd rfl hne
          | linarith [hs.1, hs.2, hs'.1, hs'.2]
    exact ⟨.inr (.inl this), .inr (.inl this)⟩
  · have hI : ∀ {κ s : ℝ} (b : Bool), κ ∈ Ioo (0 : ℝ) 1 →
        s ∈ Icc (halfLow κ b) (halfHigh κ b) → s ∈ Icc (0 : ℝ) 1 := by
      intro κ s b hκ hs
      cases b <;> simp only [halfLow, halfHigh, cond_true, cond_false, mem_Icc] at hs ⊢ <;>
        constructor <;> linarith [hκ.1, hκ.2, hs.1, hs.2]
    rcases eq_split_or_end hee (hI b hκ hs) (hI b' hκ' hs') heq.symm with ⟨-, h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨.inr (.inl h₁), .inr (.inl h₂)⟩
    · exact ⟨h₁.imp_right .inr, h₂.imp_right .inr⟩

/-- The map of `[0, 1]` that takes `κ` to `l` and is linear before and after. -/
def kinkMap (κ l s : ℝ) : ℝ :=
  l / κ * min s κ + (1 - l) / (1 - κ) * max (s - κ) 0

theorem continuous_kinkMap (κ l : ℝ) : Continuous (kinkMap κ l) := by
  unfold kinkMap
  fun_prop

variable {κ l : ℝ}

theorem kinkMap_zero (hκ : κ ∈ Ioo (0 : ℝ) 1) : kinkMap κ l 0 = 0 := by
  simp [kinkMap, hκ.1.le]

theorem kinkMap_one (hκ : κ ∈ Ioo (0 : ℝ) 1) : kinkMap κ l 1 = 1 := by
  rw [kinkMap, min_eq_right hκ.2.le, max_eq_left (sub_nonneg.2 hκ.2.le)]
  field_simp [hκ.1.ne', (show (1 : ℝ) - κ ≠ 0 by linarith [hκ.2])]
  exact add_sub_cancel _ _

theorem strictMono_kinkMap (hκ : κ ∈ Ioo (0 : ℝ) 1) (hl : l ∈ Ioo (0 : ℝ) 1) :
    StrictMono (kinkMap κ l) := by
  intro s t hst
  have h₁ : 0 < l / κ := div_pos hl.1 hκ.1
  have h₂ : 0 < (1 - l) / (1 - κ) := div_pos (sub_pos.2 hl.2) (by linarith [hκ.2])
  unfold kinkMap
  rcases lt_or_ge s κ with hs | hs
  · refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ?_ h₁)
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) h₂.le)
    rw [min_eq_left hs.le]
    exact lt_min hst hs
  · rw [min_eq_right hs, min_eq_right (hs.trans hst.le), max_eq_left (sub_nonneg.2 hs),
      max_eq_left (sub_nonneg.2 (hs.trans hst.le))]
    linarith [mul_lt_mul_of_pos_left (show s - κ < t - κ by linarith) h₂]

/-- The map follows both halves. -/
theorem kinkMap_half (hκ : κ ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (b : Bool) :
    kinkMap κ l (lineMap (halfLow κ b) (halfHigh κ b) u) =
      lineMap (halfLow l b) (halfHigh l b) u := by
  have h1 : (1 : ℝ) - κ ≠ 0 := (sub_pos.2 hκ.2).ne'
  cases b <;>
    simp only [kinkMap, halfLow, halfHigh, cond_true, cond_false, lineMap_apply_ring']
  · have : u * (κ - 0) + 0 ≤ κ := by nlinarith [hu.2, hκ.1]
    rw [min_eq_left this, max_eq_right (sub_nonpos.2 this)]
    field_simp [hκ.1.ne']
    ring
  · have : κ ≤ u * (1 - κ) + κ := by nlinarith [hu.1, hκ.2]
    rw [min_eq_right this, max_eq_left (sub_nonneg.2 this)]
    field_simp [hκ.1.ne', h1]
    ring

/-- A parameter lies in one of the halves. -/
theorem exists_half (hκ : κ ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ b, ∃ u ∈ Icc (0 : ℝ) 1, lineMap (halfLow κ b) (halfHigh κ b) u = s := by
  have h : ∀ {a c : ℝ}, a ≤ c → s ∈ Icc a c → ∃ u ∈ Icc (0 : ℝ) 1, lineMap a c u = s :=
    fun {a c} hac hs => by
      rw [← segment_eq_Icc hac, segment_eq_image_lineMap] at hs
      exact hs
  rcases le_total s κ with hle | hle
  · exact ⟨false, h hκ.1.le ⟨hs.1, hle⟩⟩
  · exact ⟨true, h hκ.2.le ⟨hle, hs.2⟩⟩

/-- A kink at an unmoved point moves nothing. -/
theorem kinkMap_self (hκ : κ ∈ Ioo (0 : ℝ) 1) (s : ℝ) : kinkMap κ κ s = s := by
  rw [kinkMap, div_self hκ.1.ne', div_self (show (1 : ℝ) - κ ≠ 0 by linarith [hκ.2]), one_mul,
    one_mul]
  rcases le_total s κ with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), add_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]
    exact add_sub_cancel _ _

end FloerLinks.SmallMove
