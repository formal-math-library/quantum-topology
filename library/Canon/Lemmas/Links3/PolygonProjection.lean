/-
When the vertical projection of a polygonal link is regular, in terms of pairs of edges.
-/
import Canon.Published3.Knot.PolygonProjection
import Canon.Lemmas.Diagram.Polygon
import Mathlib.Tactic.LinearCombination

/-!
# Regular projections of polygonal links, edge by edge

The projection of closed polygons in `ℝ³` is regular exactly if no edge is vertical, the shadows of
any two different edges are in general position, and no three edges cross over one point.
-/

namespace Published3.PolygonLink

open Diagram

variable {k : ℕ} {m : Fin k → ℕ} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- The shadows of two points of edges agree exactly if their first two coordinates do. -/
theorem shadow_eq_iff {e f : Σ j : Fin k, Fin (m j + 1)} {s t : ℝ} :
    polygonShadow (polygonPoint v (e, s)) = polygonShadow (polygonPoint v (f, t)) ↔
      (1 - s) * v e.1 e.2 0 + s * v e.1 (e.2 + 1) 0 =
          (1 - t) * v f.1 f.2 0 + t * v f.1 (f.2 + 1) 0 ∧
        (1 - s) * v e.1 e.2 1 + s * v e.1 (e.2 + 1) 1 =
          (1 - t) * v f.1 f.2 1 + t * v f.1 (f.2 + 1) 1 := by
  rw [polygonShadow, polygonShadow, Prod.mk.injEq, polygonPoint_apply, polygonPoint_apply,
    polygonPoint_apply, polygonPoint_apply]

/-- The last point of an edge is the first point of the next edge. -/
theorem polygonPoint_one (e : Σ j : Fin k, Fin (m j + 1)) :
    polygonPoint v (e, 1) = polygonPoint v (⟨e.1, e.2 + 1⟩, 0) := by
  rw [polygonPoint_eq, polygonPoint_eq]
  simp

/-- An edge and itself are parallel. -/
theorem polygonTurn_self (e : Σ j : Fin k, Fin (m j + 1)) : polygonTurn v e e = 0 := by
  unfold polygonTurn
  ring

/-- The shadows of two edges that are not parallel have at most one point in common. -/
theorem eq_of_shadow_eq {e f : Σ j : Fin k, Fin (m j + 1)} (h : polygonTurn v e f ≠ 0)
    {s t s' t' : ℝ}
    (h1 : polygonShadow (polygonPoint v (e, s)) = polygonShadow (polygonPoint v (f, t)))
    (h2 : polygonShadow (polygonPoint v (e, s')) = polygonShadow (polygonPoint v (f, t'))) :
    s = s' ∧ t = t' := by
  rw [shadow_eq_iff] at h1 h2
  obtain ⟨a, b⟩ := h1
  obtain ⟨c, d⟩ := h2
  constructor
  · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right h)
    unfold polygonTurn
    linear_combination (v f.1 (f.2 + 1) 1 - v f.1 f.2 1) * (a - c) -
      (v f.1 (f.2 + 1) 0 - v f.1 f.2 0) * (b - d)
  · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right h)
    unfold polygonTurn
    linear_combination (v e.1 (e.2 + 1) 1 - v e.1 e.2 1) * (a - c) -
      (v e.1 (e.2 + 1) 0 - v e.1 e.2 0) * (b - d)

/-- If two different points of an edge have the same shadow, then the edge is vertical. -/
theorem vertical_of_shadow_eq {e : Σ j : Fin k, Fin (m j + 1)} {s t : ℝ} (hst : s ≠ t)
    (h : polygonShadow (polygonPoint v (e, s)) = polygonShadow (polygonPoint v (e, t))) :
    polygonShadow (v e.1 e.2) = polygonShadow (v e.1 (e.2 + 1)) := by
  rw [shadow_eq_iff] at h
  have h0 : s - t ≠ 0 := sub_ne_zero.2 hst
  refine Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left h0))
    (sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left h0))
  · show (s - t) * (v e.1 e.2 0 - v e.1 (e.2 + 1) 0) = 0
    linear_combination -h.1
  · show (s - t) * (v e.1 e.2 1 - v e.1 (e.2 + 1) 1) = 0
    linear_combination -h.2

/-- All points of a vertical edge have the same shadow. -/
theorem shadow_eq_of_vertical {e : Σ j : Fin k, Fin (m j + 1)}
    (h : polygonShadow (v e.1 e.2) = polygonShadow (v e.1 (e.2 + 1))) (s t : ℝ) :
    polygonShadow (polygonPoint v (e, s)) = polygonShadow (polygonPoint v (e, t)) := by
  have h0 : v e.1 e.2 0 = v e.1 (e.2 + 1) 0 := congrArg Prod.fst h
  have h1 : v e.1 e.2 1 = v e.1 (e.2 + 1) 1 := congrArg Prod.snd h
  rw [shadow_eq_iff, h0, h1]
  exact ⟨by ring, by ring⟩

/-- In a regular projection two different places over one point are no vertices, their edges are not
parallel, and no third place lies over the point. -/
theorem IsRegular.crossing (h : IsRegular v) {x : ℝ × ℝ}
    {p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ} (hp : p ∈ placesOver v x) (hq : q ∈ placesOver v x)
    (hpq : p ≠ q) :
    p.2 ≠ 0 ∧ q.2 ≠ 0 ∧ polygonTurn v p.1 q.1 ≠ 0 ∧ ∀ r ∈ placesOver v x, r = p ∨ r = q := by
  obtain ⟨p', q', he, h1, h2, h3⟩ := h.2 x ⟨p, hp, q, hq, hpq⟩
  rw [he] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact absurd rfl hpq
  · exact ⟨h1, h2, h3, fun r hr => by rwa [he] at hr⟩
  · refine ⟨h2, h1, ?_, fun r hr => ?_⟩
    · rw [polygonTurn_swap]
      exact neg_ne_zero.2 h3
    · rw [he] at hr
      exact hr.symm
  · exact absurd rfl hpq

/-- In a regular projection no edge is vertical. -/
theorem IsRegular.not_vertical (h : IsRegular v) (e : Σ j : Fin k, Fin (m j + 1)) :
    polygonShadow (v e.1 e.2) ≠ polygonShadow (v e.1 (e.2 + 1)) := by
  intro he
  have h1 := h.crossing (x := polygonShadow (polygonPoint v (e, 0))) (p := (e, 0)) (q := (e, 1 / 2))
    ⟨by norm_num, rfl⟩ ⟨by norm_num, shadow_eq_of_vertical he _ _⟩ (by simp)
  exact h1.1 rfl

/-- In a regular projection the shadows of two different edges are in general position. -/
theorem IsRegular.inGeneralPosition (h : IsRegular v) {e f : Σ j : Fin k, Fin (m j + 1)}
    (hef : e ≠ f) : InGeneralPosition v e f := by
  have next_inj : ∀ {e f : Σ j : Fin k, Fin (m j + 1)},
      (⟨e.1, e.2 + 1⟩ : Σ j : Fin k, Fin (m j + 1)) = ⟨f.1, f.2 + 1⟩ → e = f := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact congrArg (Sigma.mk j) (add_right_cancel (eq_of_heq h))
  intro s hs t ht hst
  rcases eq_or_ne s 1 with rfl | hs1
  · rcases eq_or_ne t 1 with rfl | ht1
    · rw [polygonPoint_one, polygonPoint_one] at hst
      exact absurd rfl (h.crossing ⟨by norm_num, hst⟩ ⟨by norm_num, rfl⟩
        (fun h => hef (next_inj (congrArg Prod.fst h)))).1
    · rw [polygonPoint_one] at hst
      have ht' : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
      by_cases hc : ((⟨e.1, e.2 + 1⟩, 0) : (Σ j : Fin k, Fin (m j + 1)) × ℝ) = (f, t)
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hc
        exact Or.inr (Or.inl ⟨rfl, h2.symm, h1.symm⟩)
      · exact absurd rfl (h.crossing ⟨by norm_num, hst⟩ ⟨ht', rfl⟩ hc).1
  · have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
    rcases eq_or_ne t 1 with rfl | ht1
    · rw [polygonPoint_one] at hst
      by_cases hc : (e, s) = ((⟨f.1, f.2 + 1⟩, 0) : (Σ j : Fin k, Fin (m j + 1)) × ℝ)
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hc
        exact Or.inr (Or.inr ⟨h2, rfl, h1⟩)
      · exact absurd rfl (h.crossing ⟨hs', hst⟩ ⟨by norm_num, rfl⟩ hc).2.1
    · have ht' : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
      obtain ⟨h1, h2, h3, -⟩ := h.crossing ⟨hs', hst⟩ ⟨ht', rfl⟩
        (fun h => hef (congrArg Prod.fst h))
      exact Or.inl ⟨⟨lt_of_le_of_ne hs.1 (Ne.symm h1), hs'.2⟩,
        ⟨lt_of_le_of_ne ht.1 (Ne.symm h2), ht'.2⟩, h3⟩

/-- **The projection of closed polygons is regular exactly if no edge is vertical, the shadows of
two different edges are always in general position, and no three edges cross over one point.** -/
theorem isRegular_iff :
    IsRegular v ↔
      (∀ e : Σ j : Fin k, Fin (m j + 1), polygonShadow (v e.1 e.2) ≠ polygonShadow (v e.1 (e.2 + 1))) ∧
      (∀ e f : Σ j : Fin k, Fin (m j + 1), e ≠ f → InGeneralPosition v e f) ∧
      ∀ e f g : Σ j : Fin k, Fin (m j + 1), e ≠ f → e ≠ g → f ≠ g →
        ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
          polygonShadow (polygonPoint v (e, s)) = polygonShadow (polygonPoint v (f, t)) →
            polygonShadow (polygonPoint v (e, s)) ≠ polygonShadow (polygonPoint v (g, u)) := by
  constructor
  · refine fun h => ⟨h.not_vertical, fun e f hef => h.inGeneralPosition hef, ?_⟩
    intro e f g hef heg hfg s hs t ht u hu h1 h2
    rcases (h.crossing (x := polygonShadow (polygonPoint v (e, s))) (p := (e, s)) (q := (f, t))
      ⟨⟨hs.1.le, hs.2⟩, rfl⟩ ⟨⟨ht.1.le, ht.2⟩, h1.symm⟩ (fun h => hef (congrArg Prod.fst h))).2.2.2
        (g, u) ⟨⟨hu.1.le, hu.2⟩, h2.symm⟩ with h3 | h3
    · exact heg (congrArg Prod.fst h3).symm
    · exact hfg (congrArg Prod.fst h3).symm
  · rintro ⟨h1, h2, h3⟩
    have key : ∀ x, ∀ p ∈ placesOver v x, ∀ q ∈ placesOver v x, p ≠ q →
        p.1 ≠ q.1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
          polygonTurn v p.1 q.1 ≠ 0 := by
      rintro x ⟨e, s⟩ ⟨hs, hsx⟩ ⟨f, t⟩ ⟨ht, htx⟩ hne
      have hef : e ≠ f := by
        rintro rfl
        exact h1 e (vertical_of_shadow_eq (fun h => hne (by rw [h])) (hsx.trans htx.symm))
      rcases h2 e f hef s ⟨hs.1, hs.2.le⟩ t ⟨ht.1, ht.2.le⟩ (hsx.trans htx.symm) with h | h | h
      · exact ⟨hef, h⟩
      · exact absurd h.1 hs.2.ne
      · exact absurd h.2.1 ht.2.ne
    constructor
    · refine Set.Finite.subset (Set.finite_range
        fun c : (Σ j : Fin k, Fin (m j + 1)) × (Σ j : Fin k, Fin (m j + 1)) =>
          open Classical in
          if h : ∃ x, ∃ p ∈ placesOver v x, ∃ q ∈ placesOver v x, p ≠ q ∧ p.1 = c.1 ∧ q.1 = c.2 then
            h.choose else 0) ?_
      rintro x ⟨p, hp, q, hq, hne⟩
      refine ⟨(p.1, q.1), ?_⟩
      have h : ∃ x, ∃ p' ∈ placesOver v x, ∃ q' ∈ placesOver v x, p' ≠ q' ∧ p'.1 = p.1 ∧
          q'.1 = q.1 := ⟨x, p, hp, q, hq, hne, rfl, rfl⟩
      dsimp only
      rw [dif_pos h]
      obtain ⟨p', hp', q', hq', hne', h4, h5⟩ := h.choose_spec
      obtain ⟨e, s⟩ := p
      obtain ⟨f, t⟩ := q
      obtain ⟨e', s'⟩ := p'
      obtain ⟨f', t'⟩ := q'
      obtain rfl : e' = e := h4
      obtain rfl : f' = f := h5
      have h6 := eq_of_shadow_eq (key x _ hp _ hq hne).2.2.2 (hp.2.trans hq.2.symm)
        (hp'.2.trans hq'.2.symm)
      have h7 := hp'.2
      rw [← h6.1] at h7
      exact h7.symm.trans hp.2
    · rintro x ⟨p, hp, q, hq, hne⟩
      obtain ⟨h4, h5, h6, h7⟩ := key x p hp q hq hne
      refine ⟨p, q, ?_, h5.1.ne', h6.1.ne', h7⟩
      ext r
      constructor
      · intro hr
        by_contra hcon
        obtain ⟨h8, h9⟩ := not_or.1 hcon
        exact h3 p.1 q.1 r.1 h4 (key x p hp r hr (Ne.symm h8)).1 (key x q hq r hr (Ne.symm h9)).1
          p.2 h5 q.2 h6 r.2 (key x p hp r hr (Ne.symm h8)).2.2.1 (hp.2.trans hq.2.symm)
          (hp.2.trans hr.2.symm)
      · rintro (rfl | rfl)
        · exact hp
        · exact hq

end Published3.PolygonLink
