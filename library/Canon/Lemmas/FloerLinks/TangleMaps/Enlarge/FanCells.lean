/-
The fan of an upright rectangle whose upright sides are cut into steps.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.RimSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuadFan

/-!
# Fans with steps

The fan at the middle of an upright rectangle over a segment, whose sides over the two ends are
cut at given heights, is a triangulation of it: its rim is one cycle, and two of its triangles
meet in what their common points span.

## Main results

* `FloerLinks.TangleMaps.IsLayer.inter`: the triangles of the fan meet properly.
* `FloerLinks.TangleMaps.IsLayer.exists_succ`: the rim goes on.
* `FloerLinks.TangleMaps.IsLayer.face_end`: what a triangle has over an end.
-/

noncomputable section

open GlFoam Set

namespace FloerLinks.TangleMaps

/-- Parts of two steps over one point meet in what their common points span. -/
theorem IsStepChain.hull_inter {lo hi : ℝ} {S : Set (ℝ × ℝ)} (h : IsStepChain lo hi S) {p : ℝ × ℝ}
    {z w : ℝ × ℝ} (hz : z ∈ S) (hw : w ∈ S) {A B : Set ((ℝ × ℝ) × ℝ)}
    (hA : A ⊆ {(p, z.1), (p, z.2)}) (hB : B ⊆ {(p, w.1), (p, w.2)}) :
    convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
  by_cases hzw : z = w
  · subst hzw
    exact convexHull_inter_of_subset_pair hA hB
  have height : ∀ {v : ℝ × ℝ} {C : Set ((ℝ × ℝ) × ℝ)}, v.1 ≤ v.2 → C ⊆ {(p, v.1), (p, v.2)} →
      ∀ x ∈ convexHull ℝ C, x.1 = p ∧ x.2 ∈ Icc v.1 v.2 := fun {v C} hv hC x hx => by
    refine convexHull_min (t := ({p} : Set (ℝ × ℝ)) ×ˢ Icc v.1 v.2) (fun y hy => ?_)
      ((convex_singleton p).prod (convex_Icc _ _)) hx
    rcases hC hy with rfl | rfl
    exacts [⟨rfl, le_rfl, hv⟩, ⟨rfl, hv, le_rfl⟩]
  rintro x ⟨hxA, hxB⟩
  obtain ⟨hxp, hx₁, hx₂⟩ := height (h.mem z hz).2.1.le hA x hxA
  obtain ⟨-, hy₁, hy₂⟩ := height (h.mem w hw).2.1.le hB x hxB
  have hend : (x = (p, z.1) ∨ x = (p, z.2)) ∧ (x = (p, w.1) ∨ x = (p, w.2)) := by
    rcases le_or_gt w.2 z.1 with h₁ | h₁
    · exact ⟨Or.inl (Prod.ext hxp (show x.2 = z.1 by linarith)),
        Or.inr (Prod.ext hxp (show x.2 = w.2 by linarith))⟩
    rcases le_or_gt z.2 w.1 with h₂ | h₂
    · exact ⟨Or.inr (Prod.ext hxp (show x.2 = z.2 by linarith)),
        Or.inl (Prod.ext hxp (show x.2 = w.1 by linarith))⟩
    exact absurd (h.eq_of_overlap z hz w hw h₁ h₂) hzw
  exact subset_convexHull ℝ _ ⟨mem_of_mem_convexHull_pair hA hend.1 hxA,
    mem_of_mem_convexHull_pair hB hend.2 hxB⟩

/-- A point of a pair's hull on the far side of one of them is that one. -/
theorem eq_of_height_eq {q r : ℝ × ℝ} {u v : ℝ} (huv : u ≠ v) {C : Set ((ℝ × ℝ) × ℝ)}
    (hC : C ⊆ {(q, u), (r, v)}) {x : (ℝ × ℝ) × ℝ} (hx : x ∈ convexHull ℝ C) (hxu : x.2 = u) :
    x = (q, u) ∧ (q, u) ∈ C := by
  have hx' := convexHull_mono hC hx
  rw [convexHull_pair, segment_eq_image] at hx'
  obtain ⟨t, -, e⟩ := hx'
  have ht : t * (v - u) = 0 := by
    have := congrArg Prod.snd e
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hxu] at this
    linarith
  obtain rfl : t = 0 := (mul_eq_zero.1 ht).resolve_right (sub_ne_zero.2 huv.symm)
  have e' : x = (q, u) := by rw [← e]; simp
  exact ⟨e', e' ▸ mem_of_mem_convexHull_pair hC (Or.inl e') hx⟩

/-- A rectangle over a segment with steps on its two upright sides. -/
structure IsLayer (a b : ℝ × ℝ) (lo hi : ℝ) (Sa Sb : Set (ℝ × ℝ)) : Prop where
  /-- The ends differ. -/
  ne : a ≠ b
  /-- The lower height is below the upper. -/
  lt : lo < hi
  /-- The steps over the first end. -/
  left : IsStepChain lo hi Sa
  /-- The steps over the second end. -/
  right : IsStepChain lo hi Sb

namespace IsLayer

variable {a b : ℝ × ℝ} {lo hi : ℝ} {Sa Sb : Set (ℝ × ℝ)} (h : IsLayer a b lo hi Sa Sb)

/-- A step of the rim is the bottom, the top or a step over an end. -/
theorem side_cases {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb) :
    s = ((b, lo), (a, lo)) ∨ s = ((a, hi), (b, hi)) ∨
      (∃ z ∈ Sa, s = ((a, z.1), (a, z.2))) ∨ ∃ z ∈ Sb, s = ((b, z.2), (b, z.1)) := by
  rcases hs with ((rfl | rfl) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl ⟨z, hz, rfl⟩)),
    Or.inr (Or.inr (Or.inr ⟨z, hz, rfl⟩))]

include h

/-- Both ends of a step of the rim are on the rim, over an end. -/
theorem side_ends {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb) :
    (s.1.1 = a ∨ s.1.1 = b) ∧ (s.2.1 = a ∨ s.2.1 = b) ∧ s.1.2 ∈ Icc lo hi ∧
      s.2.2 ∈ Icc lo hi := by
  rcases side_cases hs with rfl | rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · exact ⟨Or.inr rfl, Or.inl rfl, ⟨le_rfl, h.lt.le⟩, le_rfl, h.lt.le⟩
  · exact ⟨Or.inl rfl, Or.inr rfl, ⟨h.lt.le, le_rfl⟩, h.lt.le, le_rfl⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.left.mem z hz
    exact ⟨Or.inl rfl, Or.inl rfl, ⟨h₁, by linarith⟩, by linarith, h₃⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.right.mem z hz
    exact ⟨Or.inr rfl, Or.inr rfl, ⟨by linarith, h₃⟩, h₁, by linarith⟩

/-- The centre is over neither end and at neither height. -/
theorem centre_off :
    (layerCentre a b lo hi).1 ≠ a ∧ (layerCentre a b lo hi).1 ≠ b ∧
      lo < (layerCentre a b lo hi).2 ∧ (layerCentre a b lo hi).2 < hi := by
  have half : ∀ {u v : ℝ × ℝ}, u ≠ v → (1 / 2 : ℝ) • (u + v) ≠ u := fun {u v} huv e => huv (by
    have : (1 / 2 : ℝ) • (v - u) = 0 := by linear_combination (norm := module) e
    exact (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (by norm_num))).symm)
  refine ⟨half h.ne, fun e => half h.ne.symm (by rw [add_comm]; exact e), ?_, ?_⟩ <;>
    simp only [layerCentre] <;> linarith [h.lt]

/-- The centre is no point of the rim. -/
theorem centre_ne {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb) :
    layerCentre a b lo hi ≠ s.1 ∧ layerCentre a b lo hi ≠ s.2 := by
  obtain ⟨hc₁, hc₂, -⟩ := h.centre_off
  obtain ⟨h₁, h₂, -⟩ := h.side_ends hs
  exact ⟨fun e => h₁.elim (e ▸ hc₁) (e ▸ hc₂), fun e => h₂.elim (e ▸ hc₁) (e ▸ hc₂)⟩

/-- The two ends of a step differ. -/
theorem side_ne {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb) :
    s.1 ≠ s.2 := by
  rcases side_cases hs with rfl | rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;> intro e
  · exact h.ne (congrArg Prod.fst e).symm
  · exact h.ne (congrArg Prod.fst e)
  · exact (h.left.mem z hz).2.1.ne (congrArg Prod.snd e)
  · exact (h.right.mem z hz).2.1.ne' (congrArg Prod.snd e)

/-- The rim leaves a point once. -/
theorem eq_of_tail {s s' : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb)
    (hs' : s' ∈ layerSides a b lo hi Sa Sb) (e : s.1 = s'.1) : s = s' := by
  rcases side_cases hs with rfl | rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;>
    rcases side_cases hs' with rfl | rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;>
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  · rfl
  · exact absurd e₁.symm h.ne
  · exact absurd e₁.symm h.ne
  · obtain ⟨p₁, p₂, -⟩ := h.right.mem w hw; linarith
  · exact absurd e₁ h.ne
  · rfl
  · obtain ⟨-, p₂, p₃⟩ := h.left.mem w hw; linarith
  · exact absurd e₁ h.ne
  · exact absurd e₁ h.ne
  · obtain ⟨-, p₂, p₃⟩ := h.left.mem z hz; linarith
  · rw [h.left.eq_of_fst hz hw e₂]
  · exact absurd e₁ h.ne
  · obtain ⟨p₁, p₂, -⟩ := h.right.mem z hz; linarith
  · exact absurd e₁.symm h.ne
  · exact absurd e₁.symm h.ne
  · rw [h.right.eq_of_snd hz hw e₂]

/-- The rim reaches a point once. -/
theorem eq_of_head {s s' : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb)
    (hs' : s' ∈ layerSides a b lo hi Sa Sb) (e : s.2 = s'.2) : s = s' := by
  rcases side_cases hs with rfl | rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;>
    rcases side_cases hs' with rfl | rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;>
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  · rfl
  · exact absurd e₁ h.ne
  · obtain ⟨p₁, p₂, -⟩ := h.left.mem w hw; linarith
  · exact absurd e₁ h.ne
  · exact absurd e₁.symm h.ne
  · rfl
  · exact absurd e₁.symm h.ne
  · obtain ⟨-, p₂, p₃⟩ := h.right.mem w hw; linarith
  · obtain ⟨p₁, p₂, -⟩ := h.left.mem z hz; linarith
  · exact absurd e₁ h.ne
  · rw [h.left.eq_of_snd hz hw e₂]
  · exact absurd e₁ h.ne
  · exact absurd e₁.symm h.ne
  · obtain ⟨-, p₂, p₃⟩ := h.right.mem z hz; linarith
  · exact absurd e₁.symm h.ne
  · rw [h.right.eq_of_fst hz hw e₂]

/-- The rim does not turn back at once. -/
theorem no_turn_back {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb) :
    (s.2, s.1) ∉ layerSides a b lo hi Sa Sb := by
  intro hs'
  rcases side_cases hs with rfl | rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;>
    rcases side_cases hs' with e | e | ⟨w, hw, e⟩ | ⟨w, hw, e⟩ <;>
    simp only [Prod.mk.injEq] at e <;> obtain ⟨⟨e₁, e₂⟩, e₃, e₄⟩ := e
  all_goals first
    | exact absurd e₁ h.ne | exact absurd e₁.symm h.ne
    | exact absurd e₃ h.ne | exact absurd e₃.symm h.ne
    | linarith [h.lt, (h.left.mem z hz).2.1, (h.left.mem w hw).2.1]
    | linarith [h.lt, (h.right.mem z hz).2.1, (h.right.mem w hw).2.1]
    | linarith [h.lt, (h.left.mem z hz).2.1]
    | linarith [h.lt, (h.right.mem z hz).2.1]
    | linarith [h.lt, (h.left.mem w hw).2.1]
    | linarith [h.lt, (h.right.mem w hw).2.1]
    | linarith [h.lt]

/-- The rim goes on. -/
theorem exists_succ {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb) :
    ∃ s' ∈ layerSides a b lo hi Sa Sb, s'.1 = s.2 := by
  rcases side_cases hs with rfl | rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · obtain ⟨w, hw, e⟩ := h.left.exists_first h.lt
    exact ⟨_, Or.inl (Or.inr ⟨w, hw, rfl⟩), by simp [e]⟩
  · obtain ⟨w, hw, e⟩ := h.right.exists_last h.lt
    exact ⟨_, Or.inr ⟨w, hw, rfl⟩, by simp [e]⟩
  · by_cases hne : z.2 = hi
    · exact ⟨_, Or.inl (Or.inl (Or.inr rfl)), by simp [hne]⟩
    · obtain ⟨w, hw, e⟩ := h.left.exists_next hz hne
      exact ⟨_, Or.inl (Or.inr ⟨w, hw, rfl⟩), by simp [e]⟩
  · by_cases hne : z.1 = lo
    · exact ⟨_, Or.inl (Or.inl (Or.inl rfl)), by simp [hne]⟩
    · obtain ⟨w, hw, e⟩ := h.right.exists_prev h.lt hz hne
      exact ⟨_, Or.inr ⟨w, hw, rfl⟩, by simp [e]⟩

/-- The points of the rim are all reached. -/
theorem exists_pred {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb) :
    ∃ s' ∈ layerSides a b lo hi Sa Sb, s'.2 = s.1 := by
  rcases side_cases hs with rfl | rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · obtain ⟨w, hw, e⟩ := h.right.exists_first h.lt
    exact ⟨_, Or.inr ⟨w, hw, rfl⟩, by simp [e]⟩
  · obtain ⟨w, hw, e⟩ := h.left.exists_last h.lt
    exact ⟨_, Or.inl (Or.inr ⟨w, hw, rfl⟩), by simp [e]⟩
  · by_cases hne : z.1 = lo
    · exact ⟨_, Or.inl (Or.inl (Or.inl rfl)), by simp [hne]⟩
    · obtain ⟨w, hw, e⟩ := h.left.exists_prev h.lt hz hne
      exact ⟨_, Or.inl (Or.inr ⟨w, hw, rfl⟩), by simp [e]⟩
  · by_cases hne : z.2 = hi
    · exact ⟨_, Or.inl (Or.inl (Or.inr rfl)), by simp [hne]⟩
    · obtain ⟨w, hw, e⟩ := h.right.exists_next hz hne
      exact ⟨_, Or.inr ⟨w, hw, rfl⟩, by simp [e]⟩

/-- Steps of the rim meet in what their common ends span. -/
theorem side_inter {s s' : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb)
    (hs' : s' ∈ layerSides a b lo hi Sa Sb) :
    convexHull ℝ {s.1, s.2} ∩ convexHull ℝ {s'.1, s'.2} ⊆
      convexHull ℝ ({s.1, s.2} ∩ {s'.1, s'.2}) := by
  -- the place and height of a point of a step
  have bounds : ∀ {p q : (ℝ × ℝ) × ℝ} (T : Set ((ℝ × ℝ) × ℝ)), Convex ℝ T → p ∈ T → q ∈ T →
      ∀ x ∈ convexHull ℝ ({p, q} : Set _), x ∈ T := fun T hT hp hq x hx =>
    convexHull_min (by rintro _ (rfl | rfl) <;> assumption) hT hx
  have level : ∀ {p q : ℝ × ℝ} {u : ℝ} (x : (ℝ × ℝ) × ℝ),
      x ∈ convexHull ℝ ({(p, u), (q, u)} : Set _) → x.2 = u := fun {p q u} x hx =>
    (bounds (p := (p, u)) (q := (q, u)) (univ ×ˢ {u}) (convex_univ.prod (convex_singleton u))
      ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ x hx).2
  have place : ∀ {p : ℝ × ℝ} {u v : ℝ} (x : (ℝ × ℝ) × ℝ),
      x ∈ convexHull ℝ ({(p, u), (p, v)} : Set _) → x.1 = p := fun {p u v} x hx =>
    (bounds (p := (p, u)) (q := (p, v)) ({p} ×ˢ univ) ((convex_singleton p).prod convex_univ)
      ⟨rfl, trivial⟩ ⟨rfl, trivial⟩ x hx).1
  -- a level side meets an upright one in a corner
  have corner : ∀ {p q r : ℝ × ℝ} {u v w : ℝ}, v ≠ w → p ≠ q → (r = p ∨ r = q) → u ≤ min v w ∨ max v w ≤ u →
      convexHull ℝ ({(p, u), (q, u)} : Set ((ℝ × ℝ) × ℝ)) ∩ convexHull ℝ {(r, v), (r, w)} ⊆
        convexHull ℝ ({(p, u), (q, u)} ∩ {(r, v), (r, w)}) := by
    rintro p q r u v w hvw hpq hr huvw x ⟨hx, hx'⟩
    have hxu : x.2 = u := level x hx
    have hxr : x.1 = r := place x hx'
    have hmem : x.2 ∈ Icc (min v w) (max v w) :=
      (bounds (univ ×ˢ Icc _ _) (convex_univ.prod (convex_Icc _ _))
        ⟨trivial, min_le_left _ _, le_max_left _ _⟩ ⟨trivial, min_le_right _ _, le_max_right _ _⟩
        x hx').2
    rw [hxu] at hmem
    have hcase : u = v ∨ u = w := by
      rcases huvw with hu | hu
      · rcases min_choice v w with e | e
        · exact Or.inl (by rw [← e]; exact le_antisymm hu hmem.1)
        · exact Or.inr (by rw [← e]; exact le_antisymm hu hmem.1)
      · rcases max_choice v w with e | e
        · exact Or.inl (by rw [← e]; exact le_antisymm hmem.2 hu)
        · exact Or.inr (by rw [← e]; exact le_antisymm hmem.2 hu)
    have e : x = (r, u) := Prod.ext hxr hxu
    refine subset_convexHull ℝ _ ⟨?_, ?_⟩
    · rw [e]; rcases hr with rfl | rfl <;> simp
    · rw [e]; rcases hcase with rfl | rfl <;> simp
  have left_ord : ∀ z ∈ Sa, lo ≤ min z.1 z.2 ∧ max z.1 z.2 ≤ hi ∧ z.1 ≠ z.2 := fun z hz => by
    obtain ⟨h₁, h₂, h₃⟩ := h.left.mem z hz
    exact ⟨le_min h₁ (by linarith), max_le (by linarith) h₃, h₂.ne⟩
  have right_ord : ∀ z ∈ Sb, lo ≤ min z.2 z.1 ∧ max z.2 z.1 ≤ hi ∧ z.2 ≠ z.1 := fun z hz => by
    obtain ⟨h₁, h₂, h₃⟩ := h.right.mem z hz
    exact ⟨le_min (by linarith) h₁, max_le h₃ (by linarith), h₂.ne'⟩
  rcases side_cases hs with rfl | rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;>
    rcases side_cases hs' with rfl | rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · rw [inter_self, inter_self]
  · rintro x ⟨hx, hx'⟩
    exact absurd ((level x hx).symm.trans (level x hx')) h.lt.ne
  · obtain ⟨l₁, -, l₃⟩ := left_ord w hw
    exact corner l₃ h.ne.symm (Or.inr rfl) (Or.inl l₁)
  · obtain ⟨l₁, -, l₃⟩ := right_ord w hw
    exact corner l₃ h.ne.symm (Or.inl rfl) (Or.inl l₁)
  · rintro x ⟨hx, hx'⟩
    exact absurd ((level x hx').symm.trans (level x hx)) h.lt.ne
  · rw [inter_self, inter_self]
  · obtain ⟨-, l₂, l₃⟩ := left_ord w hw
    exact corner l₃ h.ne (Or.inl rfl) (Or.inr l₂)
  · obtain ⟨-, l₂, l₃⟩ := right_ord w hw
    exact corner l₃ h.ne (Or.inr rfl) (Or.inr l₂)
  · obtain ⟨l₁, -, l₃⟩ := left_ord z hz
    rw [inter_comm, inter_comm {(a, z.1), (a, z.2)}]
    exact corner l₃ h.ne.symm (Or.inr rfl) (Or.inl l₁)
  · obtain ⟨-, l₂, l₃⟩ := left_ord z hz
    rw [inter_comm, inter_comm {(a, z.1), (a, z.2)}]
    exact corner l₃ h.ne (Or.inl rfl) (Or.inr l₂)
  · exact h.left.hull_inter hz hw subset_rfl subset_rfl
  · rintro x ⟨hx, hx'⟩
    exact absurd ((place x hx).symm.trans (place x hx')) h.ne
  · obtain ⟨l₁, -, l₃⟩ := right_ord z hz
    rw [inter_comm, inter_comm {(b, z.2), (b, z.1)}]
    exact corner l₃ h.ne.symm (Or.inl rfl) (Or.inl l₁)
  · obtain ⟨-, l₂, l₃⟩ := right_ord z hz
    rw [inter_comm, inter_comm {(b, z.2), (b, z.1)}]
    exact corner l₃ h.ne (Or.inr rfl) (Or.inr l₂)
  · rintro x ⟨hx, hx'⟩
    exact absurd ((place x hx').symm.trans (place x hx)) h.ne
  · exact h.right.hull_inter hz hw (Set.pair_comm _ _).subset (Set.pair_comm _ _).subset

omit h in
/-- The triangle of a step with the centre. -/
theorem range_triangle (s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) :
    range ![s.1, s.2, layerCentre a b lo hi] = insert (layerCentre a b lo hi) {s.1, s.2} := by
  ext x
  simp only [mem_range, Fin.exists_fin_succ, mem_insert_iff, mem_singleton_iff]
  simp [eq_comm]
  tauto

/-- Two triangles with the same points are one. -/
theorem eq_of_range {s s' : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb)
    (hs' : s' ∈ layerSides a b lo hi Sa Sb)
    (e : range ![s.1, s.2, layerCentre a b lo hi] = range ![s'.1, s'.2, layerCentre a b lo hi]) :
    s = s' := by
  rw [range_triangle, range_triangle] at e
  have h₁ : s.1 ∈ insert (layerCentre a b lo hi) ({s'.1, s'.2} : Set _) := e ▸ by simp
  have h₂ : s.2 ∈ insert (layerCentre a b lo hi) ({s'.1, s'.2} : Set _) := e ▸ by simp
  simp only [mem_insert_iff, mem_singleton_iff] at h₁ h₂
  rcases h₁.resolve_left (h.centre_ne hs).1.symm with e₁ | e₁
  · exact h.eq_of_tail hs hs' e₁
  · rcases h₂.resolve_left (h.centre_ne hs).2.symm with e₂ | e₂
    · exact absurd (show (s'.2, s'.1) ∈ layerSides a b lo hi Sa Sb by rw [← e₁, ← e₂]; exact hs)
        (h.no_turn_back hs')
    · exact absurd (e₁.trans e₂.symm) (h.side_ne hs)

/-- The place along the segment and the height, from `-1` to `1` across the rectangle. -/
theorem exists_gauge : ∃ ξ η : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ,
    (∀ u, ξ (a, u) = -1) ∧ (∀ u, ξ (b, u) = 1) ∧ (∀ q, η (q, lo) = -1) ∧ (∀ q, η (q, hi) = 1) ∧
      (∀ x, η x = (2 * x.2 - lo - hi) / (hi - lo)) ∧
      ξ (layerCentre a b lo hi) = 0 ∧ η (layerCentre a b lo hi) = 0 := by
  set N := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 with hN
  have hN0 : N ≠ 0 := fun e => h.ne (Prod.ext
    (by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)])
    (by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]))
  let L : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (2 * (b.1 - a.1) / N) • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) ℝ) +
      (2 * (b.2 - a.2) / N) • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let ξ : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ := L.toAffineMap + AffineMap.const ℝ _ (-1 - L (a, 0))
  let η : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ := ((2 / (hi - lo)) • LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap +
    AffineMap.const ℝ _ (-(lo + hi) / (hi - lo))
  have hne : hi - lo ≠ 0 := (sub_pos.2 h.lt).ne'
  have hη : ∀ x, η x = (2 * x.2 - lo - hi) / (hi - lo) := fun x => by
    simp [η]; field_simp; ring
  refine ⟨ξ, η, fun u => ?_, fun u => ?_, fun q => ?_, fun q => ?_, hη, ?_, ?_⟩
  · simp [ξ, L]
  · simp [ξ, L]; field_simp; rw [hN]; ring
  · rw [hη]; field_simp; ring
  · rw [hη]; field_simp; ring
  · simp [ξ, L, layerCentre]; field_simp; rw [hN]; ring
  · rw [hη]; simp only [layerCentre]; ring

/-- **Two triangles of the fan meet in what their common points span.** -/
theorem inter {s s' : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb)
    (hs' : s' ∈ layerSides a b lo hi Sa Sb) :
    convexHull ℝ (range ![s.1, s.2, layerCentre a b lo hi]) ∩
        convexHull ℝ (range ![s'.1, s'.2, layerCentre a b lo hi]) ⊆
      convexHull ℝ (range ![s.1, s.2, layerCentre a b lo hi] ∩
        range ![s'.1, s'.2, layerCentre a b lo hi]) := by
  obtain ⟨ξ, η, ξa, ξb, ηlo, ηhi, hη, ξc, ηc⟩ := h.exists_gauge
  set C := layerCentre a b lo hi
  have hne : 0 < hi - lo := sub_pos.2 h.lt
  -- on the rim the gauge is one
  have ends : ∀ {r : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)}, r ∈ layerSides a b lo hi Sa Sb →
      ∀ y ∈ convexHull ℝ ({r.1, r.2} : Set _), max |ξ y| |η y| = 1 := by
    intro r hr y hy
    have box : ∀ {g : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ} {T : Set ℝ}, Convex ℝ T → g r.1 ∈ T → g r.2 ∈ T →
        g y ∈ T := fun {g T} hT h₁ h₂ =>
      convexHull_min (t := g ⁻¹' T) (by rintro _ (rfl | rfl) <;> assumption)
        (hT.affine_preimage g) hy
    obtain ⟨p₁, p₂, q₁, q₂⟩ := h.side_ends hr
    have ξr : ∀ v : (ℝ × ℝ) × ℝ, v.1 = a ∨ v.1 = b → ξ v ∈ Icc (-1 : ℝ) 1 := by
      rintro ⟨v₁, v₂⟩ (rfl | rfl)
      · rw [ξa]; norm_num
      · rw [ξb]; norm_num
    have ηr : ∀ v : (ℝ × ℝ) × ℝ, v.2 ∈ Icc lo hi → η v ∈ Icc (-1 : ℝ) 1 := fun v hv => by
      rw [hη, mem_Icc, le_div_iff₀ hne, div_le_iff₀ hne]
      constructor <;> linarith [hv.1, hv.2]
    obtain ⟨ξl, ξu⟩ := box (convex_Icc _ _) (ξr _ p₁) (ξr _ p₂)
    obtain ⟨ηl, ηu⟩ := box (convex_Icc _ _) (ηr _ q₁) (ηr _ q₂)
    refine le_antisymm (max_le (abs_le.2 ⟨ξl, ξu⟩) (abs_le.2 ⟨ηl, ηu⟩)) ?_
    rcases side_cases hr with rfl | rfl | ⟨z, -, rfl⟩ | ⟨z, -, rfl⟩
    · have e : η y ∈ ({-1} : Set ℝ) := box (convex_singleton _) (ηlo _) (ηlo _)
      rw [mem_singleton_iff] at e
      exact le_max_of_le_right (by simp [e])
    · have e : η y ∈ ({1} : Set ℝ) := box (convex_singleton _) (ηhi _) (ηhi _)
      rw [mem_singleton_iff] at e
      exact le_max_of_le_right (by simp [e])
    · have e : ξ y ∈ ({-1} : Set ℝ) := box (convex_singleton _) (ξa _) (ξa _)
      rw [mem_singleton_iff] at e
      exact le_max_of_le_left (by simp [e])
    · have e : ξ y ∈ ({1} : Set ℝ) := box (convex_singleton _) (ξb _) (ξb _)
      rw [mem_singleton_iff] at e
      exact le_max_of_le_left (by simp [e])
  have scale : ∀ {t : ℝ} {y : (ℝ × ℝ) × ℝ} {u : ℝ}, 0 ≤ t → u + t = 1 →
      max |ξ y| |η y| = 1 → max |ξ (u • C + t • y)| |η (u • C + t • y)| = t := by
    intro t y u ht hu hy
    rw [Convex.combo_affine_apply hu, Convex.combo_affine_apply hu, ξc, ηc, smul_zero,
      zero_add, zero_add, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg ht,
      ← mul_max_of_nonneg _ _ ht, hy, mul_one]
  rw [range_triangle, range_triangle]
  rintro x ⟨hx, hx'⟩
  rw [convexHull_insert (insert_nonempty _ _), mem_convexJoin] at hx hx'
  obtain ⟨c, rfl, y, hy, u, t, hu, ht, hut, rfl⟩ := hx
  obtain ⟨c', hc', y', hy', u', t', hu', ht', hut', he⟩ := hx'
  rw [mem_singleton_iff] at hc'
  subst hc'
  have htt : t' = t := by
    rw [← scale ht hut (ends hs y hy), ← scale ht' hut' (ends hs' y' hy'), he]
  subst htt
  obtain rfl : u' = u := by linarith
  have hC : C ∈ convexHull ℝ (insert C ({s.1, s.2} : Set _) ∩ insert C {s'.1, s'.2}) :=
    subset_convexHull ℝ _ ⟨mem_insert _ _, mem_insert _ _⟩
  rcases eq_or_ne t' 0 with rfl | hne'
  · rw [show u' = 1 by linarith]
    simpa using hC
  · rw [add_right_inj] at he
    obtain rfl : y' = y := smul_right_injective _ hne' he
    refine (convex_convexHull ℝ _) hC (convexHull_mono ?_ (h.side_inter hs hs' ⟨hy, hy'⟩)) hu ht hut
    exact fun z hz => ⟨mem_insert_of_mem _ hz.1, mem_insert_of_mem _ hz.2⟩

/-- A triangle of the fan is over the segment, between the two heights. -/
theorem mem_box {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb) :
    convexHull ℝ (range ![s.1, s.2, layerCentre a b lo hi]) ⊆ segment ℝ a b ×ˢ Icc lo hi := by
  obtain ⟨p₁, p₂, q₁, q₂⟩ := h.side_ends hs
  obtain ⟨-, -, c₁, c₂⟩ := h.centre_off
  refine convexHull_min (range_subset_iff.2 fun k => ?_)
    ((convex_segment _ _).prod (convex_Icc _ _))
  have seg : ∀ {q : ℝ × ℝ}, q = a ∨ q = b → q ∈ segment ℝ a b := by
    rintro q (rfl | rfl)
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  fin_cases k
  · exact ⟨seg p₁, q₁⟩
  · exact ⟨seg p₂, q₂⟩
  · refine ⟨?_, c₁.le, c₂.le⟩
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩

/-- The triangles are not degenerate. -/
theorem affineIndependent {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)}
    (hs : s ∈ layerSides a b lo hi Sa Sb) :
    AffineIndependent ℝ ![s.1, s.2, layerCentre a b lo hi] := by
  obtain ⟨c₁, c₂, c₃, c₄⟩ := h.centre_off
  have hne := h.side_ne hs
  obtain ⟨f, hf₁, hf₂⟩ : ∃ f : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ,
      f s.1 = f s.2 ∧ f s.1 ≠ f (layerCentre a b lo hi) := by
    obtain ⟨ξ, η, ξa, ξb, ηlo, ηhi, -, ξc, ηc⟩ := h.exists_gauge
    rcases side_cases hs with rfl | rfl | ⟨z, -, rfl⟩ | ⟨z, -, rfl⟩
    · exact ⟨η, by simp [ηlo], by rw [ηlo, ηc]; norm_num⟩
    · exact ⟨η, by simp [ηhi], by rw [ηhi, ηc]; norm_num⟩
    · exact ⟨ξ, by simp [ξa], by rw [ξa, ξc]; norm_num⟩
    · exact ⟨ξ, by simp [ξb], by rw [ξb, ξc]; norm_num⟩
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hsum
  simp only [Fin.sum_univ_three, Matrix.cons_val] at hw hsum
  have h₁ : f.linear (w 0 • s.1 + w 1 • s.2 + w 2 • layerCentre a b lo hi) = 0 := by rw [hsum, map_zero]
  have hlin : ∀ v, f.linear v = f v - f 0 := fun v => by
    rw [AffineMap.decomp f]; simp
  rw [map_add, map_add, map_smul, map_smul, map_smul, hlin, hlin, hlin] at h₁
  simp only [smul_eq_mul] at h₁
  have h₂ : w 2 * (f (layerCentre a b lo hi) - f s.1) = 0 := by
    linear_combination h₁ - (f s.1 - f 0) * hw + w 1 * hf₁
  have w2 : w 2 = 0 := (mul_eq_zero.1 h₂).resolve_right (sub_ne_zero.2 hf₂.symm)
  have w1 : w 1 = -w 0 := by linarith
  have w0 : w 0 = 0 := by
    have e : w 0 • (s.1 - s.2) = 0 := by
      rw [w2, w1] at hsum; linear_combination (norm := module) hsum
    exact (smul_eq_zero.1 e).resolve_right (sub_ne_zero.2 hne)
  intro k
  fin_cases k <;> simp_all

/-- What a triangle has over an end lies in one step there. -/
theorem face_end {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb)
    {p : ℝ × ℝ} (hp : p = a ∨ p = b) :
    ∃ z, ((p = a ∧ z ∈ Sa) ∨ (p = b ∧ z ∈ Sb)) ∧
      range ![s.1, s.2, layerCentre a b lo hi] ∩ Prod.fst ⁻¹' {p} ⊆ {(p, z.1), (p, z.2)} := by
  obtain ⟨c₁, c₂, -⟩ := h.centre_off
  have hcp : (layerCentre a b lo hi).1 ≠ p := by rcases hp with rfl | rfl <;> assumption
  obtain ⟨z₀, hz₀, e₀⟩ := h.left.exists_first h.lt
  obtain ⟨z₁, hz₁, e₁⟩ := h.left.exists_last h.lt
  obtain ⟨z₂, hz₂, e₂⟩ := h.right.exists_first h.lt
  obtain ⟨z₃, hz₃, e₃⟩ := h.right.exists_last h.lt
  rw [range_triangle]
  have sub : ∀ {z : ℝ × ℝ}, (s.1.1 = p → s.1 = (p, z.1) ∨ s.1 = (p, z.2)) →
      (s.2.1 = p → s.2 = (p, z.1) ∨ s.2 = (p, z.2)) →
      insert (layerCentre a b lo hi) ({s.1, s.2} : Set _) ∩ Prod.fst ⁻¹' {p} ⊆
        {(p, z.1), (p, z.2)} := by
    rintro z h₁ h₂ x ⟨rfl | rfl | rfl, hx⟩
    exacts [absurd hx hcp, h₁ hx, h₂ hx]
  rcases hp with rfl | rfl <;> rcases side_cases hs with rfl | rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · exact ⟨z₀, Or.inl ⟨rfl, hz₀⟩, sub (fun e => absurd e h.ne.symm) fun _ => Or.inl (by rw [e₀])⟩
  · exact ⟨z₁, Or.inl ⟨rfl, hz₁⟩, sub (fun _ => Or.inr (by rw [e₁])) fun e => absurd e h.ne.symm⟩
  · exact ⟨z, Or.inl ⟨rfl, hz⟩, sub (fun _ => Or.inl rfl) fun _ => Or.inr rfl⟩
  · exact ⟨z₀, Or.inl ⟨rfl, hz₀⟩, sub (fun e => absurd e h.ne.symm) fun e => absurd e h.ne.symm⟩
  · exact ⟨z₂, Or.inr ⟨rfl, hz₂⟩, sub (fun _ => Or.inl (by rw [e₂])) fun e => absurd e h.ne⟩
  · exact ⟨z₃, Or.inr ⟨rfl, hz₃⟩, sub (fun e => absurd e h.ne) fun _ => Or.inr (by rw [e₃])⟩
  · exact ⟨z₂, Or.inr ⟨rfl, hz₂⟩, sub (fun e => absurd e h.ne) fun e => absurd e h.ne⟩
  · exact ⟨z, Or.inr ⟨rfl, hz⟩, sub (fun _ => Or.inr rfl) fun _ => Or.inl rfl⟩

/-- What a triangle has at one of the two heights lies in the side there. -/
theorem face_level {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb)
    {u : ℝ} (hu : u = lo ∨ u = hi) :
    range ![s.1, s.2, layerCentre a b lo hi] ∩ Prod.snd ⁻¹' {u} ⊆ {(a, u), (b, u)} := by
  obtain ⟨-, -, c₃, c₄⟩ := h.centre_off
  obtain ⟨p₁, p₂, -, -⟩ := h.side_ends hs
  rw [range_triangle]
  rintro x ⟨hx, hxu⟩
  rw [mem_preimage, mem_singleton_iff] at hxu
  rcases hx with rfl | rfl | rfl
  · rcases hu with rfl | rfl <;> linarith
  · rcases p₁ with e | e
    exacts [Or.inl (Prod.ext e hxu), Or.inr (Prod.ext e hxu)]
  · rcases p₂ with e | e
    exacts [Or.inl (Prod.ext e hxu), Or.inr (Prod.ext e hxu)]

end IsLayer

end FloerLinks.TangleMaps

end
