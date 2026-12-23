/-
Heights of the regions around a closed foam in space.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleParity
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamColouringBalance
import Canon.Lemmas.LinkPoly.FoamEvaluation.RegionLabels
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHanded

/-!
# Heights of the regions around a closed foam in space

A weight on the triangles of a closed foam that balances along the edges is a cycle.  When the foam
lies in space, the regions of the complement have heights that change by the weight across each
triangle.  The surface of a pigment of a colouring is such a cycle.

## Main results

* `GlFoam.Foam.IsEmbedded.exists_height`: the heights on the lower sides of the triangles.
* `GlFoam.Foam.IsEmbedded.exists_isLowerHeight`: the heights for the surface of a pigment.
-/

namespace GlFoam

open Triangulation

variable {α : Type} [DecidableEq α] {F : Foam α}

namespace Foam

/-- The sides of a closed foam along an edge carry the same total weight in both directions. -/
theorem IsCycleWeight.sum_eq (hF : F.IsClosed) {w : Fin F.numTriangles → ℤ}
    (hw : F.IsCycleWeight w) (a b : α) :
    ∑ s with tail F.vertex s = a ∧ head F.vertex s = b, w s.1 =
      ∑ s with tail F.vertex s = b ∧ head F.vertex s = a, w s.1 := by
  classical
  by_cases h : ∃ s, edge F.vertex s = s(a, b)
  swap
  · have h1 : ∀ s, ¬ (tail F.vertex s = a ∧ head F.vertex s = b) := fun s hs =>
      h ⟨s, Sym2.eq_iff.2 (Or.inl hs)⟩
    have h2 : ∀ s, ¬ (tail F.vertex s = b ∧ head F.vertex s = a) := fun s hs =>
      h ⟨s, Sym2.eq_iff.2 (Or.inr hs)⟩
    simp [h1, h2]
  obtain ⟨s, hs⟩ := h
  have hsum : ∑ x ∈ sidesAlong F.vertex s,
      (if tail F.vertex x = tail F.vertex s then w x.1 else -w x.1) = 0 := by
    rcases hF.regular_or_binding s with hr | hb
    · obtain ⟨s', hall, hne, ht⟩ := exists_opposite_of_regular hr
      rw [hall, Finset.sum_pair hne, if_pos rfl, if_neg (by rw [ht]; exact F.head_ne_tail s),
        hw.regular s s' hr (mem_sidesAlong.1 (by rw [hall]; simp)), add_neg_cancel]
    · obtain ⟨d, ⟨hd, he⟩, -⟩ := existsUnique_thick hb
      rw [sum_signed_binding hd he fun x => w x.1, hw.binding d hd]
      ring
  rw [Finset.sum_ite, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at hsum
  have e1 : (sidesAlong F.vertex s).filter (fun x => tail F.vertex x = tail F.vertex s) =
      Finset.univ.filter fun x => tail F.vertex x = tail F.vertex s ∧
        head F.vertex x = head F.vertex s := by
    ext x
    simp only [Finset.mem_filter, mem_sidesAlong, Finset.mem_univ, true_and]
    refine ⟨fun h => ⟨h.2, ?_⟩, fun h => ⟨Sym2.eq_iff.2 (Or.inl h), h.1⟩⟩
    rcases ends_of_edge_eq h.1 with h' | h'
    · exact h'.2
    · exact absurd (h'.1.symm.trans h.2) (F.head_ne_tail s)
  have e2 : (sidesAlong F.vertex s).filter (fun x => ¬ tail F.vertex x = tail F.vertex s) =
      Finset.univ.filter fun x => tail F.vertex x = head F.vertex s ∧
        head F.vertex x = tail F.vertex s := by
    ext x
    simp only [Finset.mem_filter, mem_sidesAlong, Finset.mem_univ, true_and]
    refine ⟨fun h => (ends_of_edge_eq h.1).resolve_left fun h' => h.2 h'.1,
      fun h => ⟨Sym2.eq_iff.2 (Or.inr h), fun h' => F.head_ne_tail s (h.1.symm.trans h')⟩⟩
  rw [e1, e2] at hsum
  rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hsum
  · exact hsum.symm

/-- A weight on the triangles of a closed foam in space that balances along the edges gives the
regions heights, of which these are the ones on the lower sides of the triangles. -/
theorem IsEmbedded.exists_height {place : α → (ℝ × ℝ) × ℝ} (he : F.IsEmbedded place)
    (hF : F.IsClosed) {w : Fin F.numTriangles → ℤ} (hw : F.IsCycleWeight w) :
    ∃ η : Fin F.numTriangles → ℤ, (∀ t t', RegularAdj F.vertex t t' → η t = η t') ∧
      (∀ s, IsThick F.vertex F.prev s → η (F.prev s).1 = η s.1) ∧
      ∀ s, IsThick F.vertex F.prev s →
        η (F.prev (F.prev s)).1 = η s.1 + w (F.prev s).1 := by
  classical
  obtain ⟨hinj, haff, hmeet, hhand⟩ := he
  let q : Fin F.numTriangles → Fin 3 → (ℝ × ℝ) × ℝ := fun t => place ∘ F.vertex t
  have hpt : ∀ t k, F.vertex t k ∈ (points F.vertex : Set α) := fun t k =>
    Finset.mem_coe.2 (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩)
  have hpl : ∀ {t k t' k'}, place (F.vertex t k) = place (F.vertex t' k') ↔
      F.vertex t k = F.vertex t' k' := fun {t k t' k'} =>
    ⟨fun h => hinj (hpt t k) (hpt t' k') h, fun h => congrArg place h⟩
  have htri : Function.Injective fun t => Finset.univ.image (q t) := by
    intro t t' h
    refine F.triangle_injective (Finset.ext fun x => ?_)
    have key : ∀ t t', Finset.univ.image (q t) = Finset.univ.image (q t') →
        x ∈ Finset.univ.image (F.vertex t) → x ∈ Finset.univ.image (F.vertex t') := by
      intro t t' h hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨l, -, hl⟩ := Finset.mem_image.1
        (h ▸ Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩ : q t k ∈ Finset.univ.image (q t'))
      exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, hpl.1 hl⟩
    exact ⟨key t t' h, key t' t h.symm⟩
  have hm : ∀ v v', ∑ s with tail q s = v ∧ head q s = v', w s.1 =
      ∑ s with tail q s = v' ∧ head q s = v, w s.1 := by
    intro v v'
    by_cases h : ∃ s : F.Side, edge q s = s(v, v')
    · obtain ⟨s, hs⟩ := h
      have key : ∀ (r r' : F.Side), (∑ x with tail q x = tail q r ∧ head q x = tail q r', w x.1) =
          ∑ x with tail F.vertex x = tail F.vertex r ∧ head F.vertex x = tail F.vertex r', w x.1 :=
        fun r r' => Finset.sum_congr (Finset.filter_congr fun x _ => and_congr hpl hpl)
          fun _ _ => rfl
      obtain ⟨r, r', rfl, rfl⟩ : ∃ r r' : F.Side, tail q r = v ∧ tail q r' = v' := by
        rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨s, (s.1, s.2 + 1), h1, h2⟩
        · exact ⟨(s.1, s.2 + 1), s, h2, h1⟩
      rw [key, key]
      exact hw.sum_eq hF _ _
    · have h1 : ∀ s : F.Side, ¬ (tail q s = v ∧ head q s = v') := fun s hs =>
        h ⟨s, Sym2.eq_iff.2 (Or.inl hs)⟩
      have h2 : ∀ s : F.Side, ¬ (tail q s = v' ∧ head q s = v) := fun s hs =>
        h ⟨s, Sym2.eq_iff.2 (Or.inr hs)⟩
      simp [h1, h2]
  obtain ⟨η, θ, hθ, hturn⟩ := exists_regionLabels (vertex := q) haff htri
    (fun t t' => (hmeet t t').trans (convexHull_mono (by
      rintro - ⟨x, ⟨⟨k, rfl⟩, l, hl⟩, rfl⟩
      exact ⟨⟨k, rfl⟩, l, congrArg place hl⟩))) w hm
  -- the same, in terms of the foam
  have turn : ∀ (a b : α) (s s' : F.Side), s ≠ s' → edge F.vertex s = s(a, b) →
      edge F.vertex s' = s(a, b) → (∀ r, edge F.vertex r = s(a, b) →
        ¬ RightHandOrder (place b - place a) (place (F.vertex s.1 (s.2 + 2)) - place a)
          (place (F.vertex r.1 (r.2 + 2)) - place a) (place (F.vertex s'.1 (s'.2 + 2)) - place a)) →
      (if tail F.vertex s = a then θ s.1 else η s.1) =
        if tail F.vertex s' = a then η s'.1 else θ s'.1 := by
    intro a b s s' hne hs hs' hr
    have hend : ∀ c, c ∈ edge F.vertex s → ∃ t k, F.vertex t k = c := fun c hc => by
      rcases Sym2.mem_iff.1 hc with rfl | rfl
      exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩]
    obtain ⟨t, k, rfl⟩ := hend a (hs ▸ Sym2.mem_mk_left _ _)
    obtain ⟨t', k', rfl⟩ := hend b (hs ▸ Sym2.mem_mk_right _ _)
    have hedge : ∀ r : F.Side, edge q r = s(place (F.vertex t k), place (F.vertex t' k')) ↔
        edge F.vertex r = s(F.vertex t k, F.vertex t' k') := fun r => by
      unfold edge
      rw [Sym2.eq_iff, Sym2.eq_iff]
      exact or_congr (and_congr hpl hpl) (and_congr hpl hpl)
    have h := hturn _ _ s s' hne ((hedge s).2 hs) ((hedge s').2 hs') fun r h => hr r ((hedge r).1 h)
    have hite : ∀ (r : F.Side) (x y : ℤ), (if tail q r = place (F.vertex t k) then x else y) =
        if tail F.vertex r = F.vertex t k then x else y := fun r x y => if_congr hpl rfl rfl
    rwa [hite, hite] at h
  have next : ∀ s, IsThick F.vertex F.prev s → η (F.prev s).1 = η s.1 := fun s hs => by
    obtain ⟨n1, n2, n3, hall⟩ := sidesAlong_of_binding hs.1
    obtain ⟨a1, a2, a3, a4⟩ := ends_of_thick hs
    have h1 := turn (head F.vertex s) (tail F.vertex s) s (F.prev s) n1.symm Sym2.eq_swap
      ((edge_prev hs.1).trans Sym2.eq_swap) fun r hr => by
      have hm' := mem_sidesAlong.2 (hr.trans Sym2.eq_swap)
      rw [hall] at hm'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with rfl | rfl | rfl
      exacts [fun h => not_rightHandOrder_swap h h.rotate, fun h => not_rightHandOrder_swap h h,
        not_rightHandOrder_swap (hhand s hs)]
    rw [if_neg (F.head_ne_tail s).symm, if_pos a1] at h1
    exact h1.symm
  refine ⟨η, ?_, next, fun s hs => ?_⟩
  · rintro t t' ⟨hne, k, k', he, hr⟩
    obtain ⟨s', hall, hss, ht⟩ := exists_opposite_of_regular hr
    have hm' := mem_sidesAlong.2 he.symm
    rw [hall] at hm'
    obtain rfl : (t', k') = s' := by simpa [hne.symm] using hm'
    have h1 := turn _ _ (t, k) (t', k') hss rfl he.symm fun r hr' => by
      have hm' := mem_sidesAlong.2 hr'
      rw [hall] at hm'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with rfl | rfl
      exacts [fun h => not_rightHandOrder_swap h h.rotate, fun h => not_rightHandOrder_swap h h]
    rw [if_pos rfl, if_neg (by rw [ht]; exact F.head_ne_tail _), hθ, hθ] at h1
    have h2 := hw.regular (t, k) (t', k') hr he.symm
    exact add_right_cancel (h1.trans (congrArg (η t' + ·) h2))
  · obtain ⟨n1, n2, n3, hall⟩ := sidesAlong_of_binding hs.1
    obtain ⟨a1, a2, a3, a4⟩ := ends_of_thick hs
    have h1 := turn (head F.vertex s) (tail F.vertex s) (F.prev s) (F.prev (F.prev s)) n3.symm
      ((edge_prev hs.1).trans Sym2.eq_swap)
      (((edge_prev (isBinding_prev hs.1)).trans (edge_prev hs.1)).trans Sym2.eq_swap) fun r hr => by
      have hm' := mem_sidesAlong.2 (hr.trans Sym2.eq_swap)
      rw [hall] at hm'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with rfl | rfl | rfl
      exacts [not_rightHandOrder_swap (hhand _ hs).rotate,
        fun h => not_rightHandOrder_swap h h.rotate, fun h => not_rightHandOrder_swap h h]
    rw [if_pos a1, if_pos a3, hθ, next s hs] at h1
    exact h1.symm

/-- **The heights of a pigment.**  The surface of a pigment in a coloured closed foam in space cuts
space into regions with heights. -/
theorem IsEmbedded.exists_isLowerHeight {place : α → (ℝ × ℝ) × ℝ} (he : F.IsEmbedded place)
    (hF : F.IsClosed) {N : ℕ} (c : Colouring N F) (j : Fin N) :
    ∃ η : Fin F.numTriangles → ℤ, c.IsLowerHeight j η := by
  obtain ⟨η, h1, h2, h3⟩ := he.exists_height hF (c.isUnitCycle_indicator j).toIsCycleWeight
  exact ⟨η, h1, h2, h3⟩

end Foam

end GlFoam
