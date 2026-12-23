/-
Radii in the rectangle for a right-angled pattern on a combinatorial sphere.
-/
import Canon.Lemmas.Geometry.CirclePattern.Bridge
import Canon.Lemmas.Geometry.CirclePattern.RectangleLayout
import Canon.Lemmas.Geometry.CirclePattern.RightAngled

/-!
# Radii for the rectangle

A right-angled pattern on a combinatorial sphere with an ideal quadrilateral has radii as the
layout in the rectangle needs them: the conditions on short cycles are the only hypotheses, apart
from there being more than one disc.

## Main results

* `CirclePattern.Sphere.IdealQuad.lines`: the set of the four lines.
* `CirclePattern.Sphere.IdealQuad.isRightAngledPattern`: the counting form of the pattern.
* `CirclePattern.Sphere.IdealQuad.exists_isRectangleRadii`: the radii.
-/

noncomputable section

open Real
open scoped Real

namespace CirclePattern

namespace Sphere

variable {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]

/-- The vertices of a face in a set correspond to its corners there. -/
theorem numIn_triangle (S : Sphere V F) (M : Finset V) (f : F) :
    numIn M (S.triangle f) = (Finset.univ.filter fun k => S.corner f k ∈ M).card := by
  rw [numIn, ← Finset.card_image_of_injective _ (S.corner_injective f)]
  congr 1
  ext v
  simp only [Finset.mem_filter, mem_vertices_triangle, Finset.mem_image, Finset.mem_univ, true_and]
  grind

/-- The share of one vertex in a face, in terms of the darts starting there. -/
theorem share_triangle [DecidableEq F] (S : Sphere V F) {θ : V → V → ℝ} {r : V → ℝ}
    (hsymm : ∀ u v, θ u v = θ v u) (f : F) (v : V) :
    share {v} θ r (S.triangle f) =
      ∑ i : Fin 3, if S.corner f i = v then S.cornerAt θ r (f, i) else 0 :=
  share_eq_sum_cornerAt hsymm f v

namespace IdealQuad

variable {S : Sphere V F} (Q : S.IdealQuad)

/-- The set of the four lines. -/
def lines : Finset V := Finset.univ.image Q.line

/-- A vertex is a line exactly when it is no disc. -/
theorem mem_lines {v : V} : v ∈ Q.lines ↔ ¬Q.IsDisc v := by
  simp [lines, IsDisc]

/-- A vertex outside the four lines is a disc. -/
theorem notMem_lines {v : V} : v ∉ Q.lines ↔ Q.IsDisc v := by simp [mem_lines]

omit [DecidableEq V] in
/-- A dart between two lines is the diagonal or lies along a side. -/
theorem line_line_cases {d : F × Fin 3} {i j : Fin 4} (ht : S.tail d = Q.line i)
    (hh : S.head d = Q.line j) :
    d = Q.diag ∨ d = S.mate Q.diag ∨ j = i + 1 ∨ i = j + 1 := by
  have hne : i ≠ j := fun e => tail_ne_head (S := S) d (by rw [ht, hh, e])
  by_cases h02 : i = 0 ∧ j = 2
  · exact Or.inl (Q.simple (Prod.ext (show S.tail d = S.tail Q.diag by rw [ht, h02.1]; rfl)
      (show S.head d = S.head Q.diag by rw [hh, h02.2]; rfl)))
  by_cases h20 : i = 2 ∧ j = 0
  · refine Or.inr (Or.inl (Q.simple (Prod.ext ?_ ?_)))
    · show S.tail d = S.tail (S.mate Q.diag)
      rw [ht, h20.1, S.tail_mate]; rfl
    · show S.head d = S.head (S.mate Q.diag)
      rw [hh, h20.2, S.head_mate]; rfl
  have h13 : ¬(i = 1 ∧ j = 3) := fun ⟨e1, e2⟩ =>
    Q.not_adjacent d ⟨by rw [ht, e1]; rfl, by rw [hh, e2]; rfl⟩
  have h31 : ¬(i = 3 ∧ j = 1) := fun ⟨e1, e2⟩ =>
    Q.not_adjacent (S.mate d) ⟨by rw [S.tail_mate, hh, e2]; rfl, by rw [S.head_mate, ht, e1]; rfl⟩
  refine Or.inr (Or.inr ?_)
  revert hne h02 h20 h13 h31
  fin_cases i <;> fin_cases j <;> decide

omit [DecidableEq V] in
/-- A face at three lines is one of the two triangles at the ideal vertex. -/
theorem eq_diag_face (f : F) (h : ∀ k, ¬Q.IsDisc (S.corner f k)) :
    f = Q.diag.1 ∨ f = (S.mate Q.diag).1 := by
  obtain ⟨a, ha⟩ := (Q.isDisc_or_line (S.corner f 0)).resolve_left (h 0)
  obtain ⟨b, hb⟩ := (Q.isDisc_or_line (S.corner f 1)).resolve_left (h 1)
  obtain ⟨c, hc⟩ := (Q.isDisc_or_line (S.corner f 2)).resolve_left (h 2)
  have up : ∀ (d : F × Fin 3) (i j : Fin 4), d.1 = f → S.tail d = Q.line i →
      S.head d = Q.line j → ¬j = i + 1 := fun d i j hd ht hh e => by
    subst e
    have hth := h (next (next d)).2
    rw [← hd] at hth
    exact hth (Q.third_ascending ht hh)
  by_contra hno
  push Not at hno
  have step : ∀ (k : Fin 3) (i j : Fin 4), S.corner f k = Q.line i →
      S.corner f (k + 1) = Q.line j → i = j + 1 := fun k i j ht hh => by
    rcases Q.line_line_cases (d := (f, k)) ht hh with e | e | e | e
    · exact absurd (congrArg Prod.fst e) hno.1
    · exact absurd (congrArg Prod.fst e) hno.2
    · exact absurd e (up (f, k) i j rfl ht hh)
    · exact e
  have e1 := step 0 a b ha.symm hb.symm
  have e2 := step 1 b c hb.symm hc.symm
  have e3 := step 2 c a hc.symm ha.symm
  rw [e1, e2] at e3
  revert e3
  fin_cases c <;> decide

/-- Two triangles have all corners at lines. -/
theorem card_three : (withNumIn S.triangles Q.lines 3).card = 2 := by
  classical
  have hinj := S.triangle_injective Q.simple
  have hset : withNumIn S.triangles Q.lines 3 =
      {S.triangle Q.diag.1, S.triangle (S.mate Q.diag).1} := by
    ext t
    simp only [withNumIn, triangles, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨f, rfl⟩, h⟩
      rw [numIn_triangle] at h
      refine (Q.eq_diag_face f fun k => ?_).imp (congrArg _) (congrArg _)
      have := Finset.eq_univ_of_card _ (h.trans (Fintype.card_fin 3).symm)
      exact Q.mem_lines.1 (Finset.mem_filter.1 (show k ∈ Finset.univ.filter
        (fun k => S.corner f k ∈ Q.lines) by rw [this]; exact Finset.mem_univ k)).2
    · have main : ∀ (d : F × Fin 3) (i j k : Fin 4), S.tail d = Q.line i → S.head d = Q.line j →
          S.third d = Q.line k → numIn Q.lines (S.triangle d.1) = 3 := fun d i j k h1 h2 h3 => by
        rw [numIn_triangle, Finset.filter_eq_self.2, Finset.card_univ, Fintype.card_fin]
        intro l _
        obtain rfl | rfl | rfl : l = d.2 ∨ l = d.2 + 1 ∨ l = d.2 + 1 + 1 := by
          have : ∀ l m : Fin 3, l = m ∨ l = m + 1 ∨ l = m + 1 + 1 := by decide
          exact this _ _
        · exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, h1.symm⟩
        · exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, h2.symm⟩
        · exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, h3.symm⟩
      rintro (rfl | rfl)
      · exact ⟨⟨_, rfl⟩, main Q.diag 0 2 1 rfl rfl rfl⟩
      · exact ⟨⟨_, rfl⟩, main (S.mate Q.diag) 2 0 3 (S.tail_mate _) (S.head_mate _) rfl⟩
  rw [hset, Finset.card_pair fun e => S.face_mate_ne Q.diag (hinj e).symm]

/-- Four triangles have two corners at lines. -/
theorem card_two : (withNumIn S.triangles Q.lines 2).card = 4 := by
  classical
  choose side hs using Q.exists_side
  have hthird : ∀ i, Q.IsDisc (S.third (side i)) := fun i => Q.third_ascending (hs i).1 (hs i).2
  have hnum : ∀ i, numIn Q.lines (S.triangle (side i).1) = 2 := fun i => by
    rw [numIn_triangle]
    have : (Finset.univ.filter fun k => S.corner (side i).1 k ∈ Q.lines) =
        {(side i).2, (side i).2 + 1} := by
      ext k
      have hcases : ∀ l m : Fin 3, l = m ∨ l = m + 1 ∨ l = m + 1 + 1 := by decide
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rcases hcases k (side i).2 with rfl | rfl | rfl
      · simp [lines, show S.corner (side i).1 (side i).2 = Q.line i from (hs i).1]
      · simp [lines, show S.corner (side i).1 ((side i).2 + 1) = Q.line (i + 1) from (hs i).2]
      · refine iff_of_false (Q.notMem_lines.2 (hthird i)) ?_
        generalize (side i).2 = m
        fin_cases m <;> decide
    rw [this, Finset.card_pair]
    generalize (side i).2 = m
    fin_cases m <;> decide
  have hset : withNumIn S.triangles Q.lines 2 =
      Finset.univ.image fun i => S.triangle (side i).1 := by
    ext t
    simp only [withNumIn, triangles, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨f, rfl⟩, h⟩
      rw [numIn_triangle] at h
      obtain ⟨k, hk⟩ : ∃ k, S.corner f k ∉ Q.lines := by
        by_contra hall
        push Not at hall
        rw [Finset.filter_eq_self.2 fun k _ => hall k, Finset.card_univ, Fintype.card_fin] at h
        omega
      have hother : ∀ l, l ≠ k → S.corner f l ∈ Q.lines := fun l hl => by
        by_contra hno
        have hsub : (Finset.univ.filter fun m => S.corner f m ∈ Q.lines) ⊆
            Finset.univ \ {k, l} := fun m hm => by
          simp only [Finset.mem_filter] at hm
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or]
          exact ⟨fun e => hk (e ▸ hm.2), fun e => hno (e ▸ hm.2)⟩
        have hcard := Finset.card_le_card hsub
        rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hl.symm,
          Finset.card_univ, Fintype.card_fin] at hcard
        omega
      have hne : k + 1 ≠ k ∧ k + 1 + 1 ≠ k := by fin_cases k <;> decide
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hother (k + 1) hne.1)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hother (k + 1 + 1) hne.2)
      have hdisc : Q.IsDisc (S.third (f, k + 1)) := Q.notMem_lines.1 (by
        show S.corner f (k + 1 + 1 + 1) ∉ Q.lines
        rwa [show k + 1 + 1 + 1 = k by fin_cases k <;> rfl])
      have hji := Q.eq_succ_of_third (d := (f, k + 1)) hi.symm hj.symm hdisc
      subst hji
      exact ⟨i, congrArg S.triangle (congrArg Prod.fst (Q.simple (a₁ := side i) (a₂ := (f, k + 1))
        (Prod.ext ((hs i).1.trans hi) ((hs i).2.trans hj))))⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨_, rfl⟩, hnum i⟩
  rw [hset, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  have hf : (side i).1 = (side j).1 := S.triangle_injective Q.simple hij
  by_contra hne
  have hpos : (side i).2 ≠ (side j).2 := fun e => hne (Q.line_injective (by
    rw [← (hs i).1, ← (hs j).1, show side i = side j from Prod.ext hf e]))
  have h3 : ∀ a b : Fin 3, a ≠ b → b = a + 1 + 1 ∨ a = b + 1 + 1 := by decide
  rcases h3 _ _ hpos with e | e
  · refine hthird i j ?_
    rw [← (hs j).1]
    show S.corner (side j).1 (side j).2 = S.corner (side i).1 ((side i).2 + 1 + 1)
    rw [hf, e]
  · refine hthird j i ?_
    rw [← (hs i).1]
    show S.corner (side i).1 (side i).2 = S.corner (side j).1 ((side j).2 + 1 + 1)
    rw [hf, e]

/-- The counting form of a right-angled pattern seen from the ideal vertex. -/
theorem isRightAngledPattern {Z : Finset (Sym2 V)}
    (htri : ∀ a b c : V, a ≠ b → b ≠ c → c ≠ a →
      ({s(a, b), s(b, c), s(c, a)} : Finset _) ⊆ edgeSet S.triangles →
      (({s(a, b), s(b, c), s(c, a)} : Finset _) ∩ Z).card ≤ 1 →
      ∃ t ∈ S.triangles, vertices t = {a, b, c})
    (hsquare : ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset _) ⊆ edgeSet S.triangles →
      Disjoint ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset _) Z →
      (∃ t ∈ S.triangles, ∃ s ∈ S.triangles, vertices t = {a, b, c} ∧ vertices s = {a, c, d}) ∨
        ∃ t ∈ S.triangles, ∃ s ∈ S.triangles, vertices t = {d, a, b} ∧ vertices s = {d, b, c})
    (hZ : ∀ d, Q.IsDisc (S.third d) ∨ Q.IsDisc (S.tail d) ∨ Q.IsDisc (S.head d) →
      ¬(Q.IsDisc (S.tail d) ∧ Q.IsDisc (S.head d)) → s(S.tail d, S.head d) ∉ Z) :
    IsRightAngledPattern S.triangles Z Q.lines where
  toIsSphereTriangulation := S.isSphereTriangulation Q.simple
  triangle := htri
  square := hsquare
  card_lines := by
    rw [lines, Finset.card_image_of_injective _ Q.line_injective, Finset.card_univ,
      Fintype.card_fin]
  card_two_lines := Q.card_two
  card_three_lines := Q.card_three
  notMem_diagonal t ht hv e he hb := by
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨k, rfl⟩ := S.mem_sides_triangle.1 he
    obtain ⟨v, hvt, hvL⟩ := hv
    obtain ⟨l, rfl⟩ := S.mem_vertices_triangle.1 hvt
    obtain ⟨b, hbL, hbe⟩ := hb
    refine hZ (f, k) ?_ fun h => ?_
    · have hcases : ∀ l m : Fin 3, l = m ∨ l = m + 1 ∨ l = m + 1 + 1 := by decide
      have hd := Q.notMem_lines.1 hvL
      rcases hcases l k with rfl | rfl | rfl
      · exact Or.inr (Or.inl hd)
      · exact Or.inr (Or.inr hd)
      · exact Or.inl hd
    · rcases Sym2.mem_iff.1 hbe with rfl | rfl
      · exact Q.mem_lines.1 hbL h.1
      · exact Q.mem_lines.1 hbL h.2

variable [DecidableEq F]

/-- **Radii in the rectangle.** A right-angled pattern with more than one disc has radii with a
full turn at every disc. -/
theorem exists_isRectangleRadii {Z : Finset (Sym2 V)}
    (h : IsRightAngledPattern S.triangles Z Q.lines) (hcard : 6 ≤ Fintype.card V) :
    ∃ r, Q.IsRectangleRadii (rightAngle Z) r := by
  classical
  obtain ⟨r, hr, hfull⟩ := h.exists_radius
  have hsymm : ∀ u v, rightAngle Z u v = rightAngle Z v u := fun u v => by
    simp only [rightAngle, Sym2.eq_swap (a := u) (b := v)]
  have hfin : ∀ f, S.triangle f ∈ finiteTriangles S.triangles Q.lines ↔ Q.IsDiscFace (f, 0) := by
    intro f
    simp only [finiteTriangles, withNumIn, Finset.mem_filter, numIn_triangle, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
    constructor
    · rintro ⟨-, hall⟩
      exact ⟨Q.notMem_lines.1 (hall (x := 0)), Q.notMem_lines.1 (hall (x := 1)),
        Q.notMem_lines.1 (hall (x := 2))⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ f), fun k => Q.notMem_lines.2 ?_⟩
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
  have hface : ∀ d : F × Fin 3, Q.IsDiscFace d ↔ Q.IsDiscFace (d.1, 0) := by
    rintro ⟨f, k⟩
    fin_cases k
    · rfl
    · exact Q.isDiscFace_next (f, 0)
    · exact (Q.isDiscFace_next (f, 1)).trans (Q.isDiscFace_next (f, 0))
  have hinj := S.triangle_injective Q.simple
  have hsplit : ∀ v, ∑ d with S.tail d = v, (if Q.IsDiscFace d then S.cornerAt (rightAngle Z) r d
      else π / 2) = angleTotal (finiteTriangles S.triangles Q.lines) (rightAngle Z) r {v} +
      π / 2 * ({t ∈ S.triangles \ finiteTriangles S.triangles Q.lines | v ∈ vertices t}).card := by
    intro v
    have e1 : angleTotal (finiteTriangles S.triangles Q.lines) (rightAngle Z) r {v} =
        ∑ f, if Q.IsDiscFace (f, 0) then share {v} (rightAngle Z) r (S.triangle f) else 0 := by
      rw [← Finset.sum_filter, angleTotal, ← Finset.sum_image fun f _ g _ e => hinj e]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ht => ?_, fun ⟨f, hf, e⟩ => e ▸ (hfin f).2 hf⟩
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ht).1
      exact ⟨f, (hfin f).1 ht, rfl⟩
    have e2 : (({t ∈ S.triangles \ finiteTriangles S.triangles Q.lines | v ∈ vertices t}).card : ℝ) =
        ∑ f, if Q.IsDiscFace (f, 0) then (0 : ℝ) else ∑ i, if S.corner f i = v then 1 else 0 := by
      rw [Finset.natCast_card_filter, ← Finset.sum_filter_add_sum_filter_not (Finset.univ)
        (fun f => Q.IsDiscFace (f, 0)),
        Finset.sum_congr rfl (fun f hf => if_pos (Finset.mem_filter.1 hf).2), Finset.sum_const_zero,
        zero_add, Finset.sum_congr rfl (fun f hf => if_neg (Finset.mem_filter.1 hf).2),
        show S.triangles \ finiteTriangles S.triangles Q.lines =
          (Finset.univ.filter fun f => ¬Q.IsDiscFace (f, 0)).image S.triangle by
          ext t
          simp only [Finset.mem_sdiff, triangles, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨f, rfl⟩, hn⟩
            exact ⟨f, fun hh => hn ((hfin f).2 hh), rfl⟩
          · rintro ⟨f, hn, rfl⟩
            exact ⟨⟨f, rfl⟩, fun hh => hn ((hfin f).1 hh)⟩,
        Finset.sum_image fun f _ g _ e => hinj e]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hv : v ∈ vertices (S.triangle f)
      · obtain ⟨i, rfl⟩ := S.mem_vertices_triangle.1 hv
        rw [if_pos hv]
        simp [(S.corner_injective f).eq_iff]
      · rw [if_neg hv]
        exact (Finset.sum_eq_zero fun i _ => if_neg fun e =>
          hv (S.mem_vertices_triangle.2 ⟨i, e⟩)).symm
    rw [e1, e2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : Q.IsDiscFace (f, 0)
    · rw [if_pos hf, if_pos hf, share_triangle S hsymm, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ => by simp [(hface (f, i)).2 hf, tail]
    · rw [if_neg hf, if_neg hf, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [tail, mul_ite, mul_one, mul_zero]
      rw [if_neg fun e => hf ((hface (f, i)).1 e)]
      congr
  refine ⟨r, rightAngle_mem_Icc Z, hsymm, hr, fun v hv => ?_, fun v hv => ?_⟩
  · have e := hsplit v
    rw [hfull v (Q.notMem_lines.2 hv), rectangleTarget, sub_add_cancel] at e
    convert e
  · by_contra hno
    push Not at hno
    have hvL := Q.notMem_lines.2 hv
    have hsub : ({v} : Finset V) ≠ Q.linesᶜ := fun e => by
      have h1 := congrArg Finset.card e
      rw [Finset.card_singleton, Finset.card_compl, h.card_lines] at h1
      omega
    have hdisj : Disjoint ({v} : Finset V) Q.lines := Finset.disjoint_singleton_left.2 hvL
    have h1 := h.pi_mul_twoChi_lt (Finset.singleton_nonempty v) hdisj hsub
    have h2 := h.maxAngle_sub_eq hdisj
    have hnot : ∀ t ∈ finiteTriangles S.triangles Q.lines, v ∉ vertices t := fun t ht hvt => by
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ht).1
      obtain ⟨i, rfl⟩ := S.mem_vertices_triangle.1 hvt
      exact hno (f, i) rfl ((hface (f, i)).2 ((hfin f).1 ht))
    have hshare : ∀ t ∈ finiteTriangles S.triangles Q.lines,
        share {v} (rightAngle Z) r t = 0 ∧ shrinkLimit {v} (rightAngle Z) t = 0 := fun t ht => by
      have := hnot t ht
      simp only [vertices, Finset.mem_insert, Finset.mem_singleton, not_or] at this
      simp [share, shrinkLimit, Ne.symm this.1, Ne.symm this.2.1, Ne.symm this.2.2]
    have h3 := hfull v hvL
    rw [angleTotal, Finset.sum_eq_zero fun t ht => (hshare t ht).1] at h3
    rw [maxAngle, Finset.sum_eq_zero fun t ht => (hshare t ht).2, Finset.sum_singleton, ← h3] at h2
    linarith

end IdealQuad

end Sphere

end CirclePattern
