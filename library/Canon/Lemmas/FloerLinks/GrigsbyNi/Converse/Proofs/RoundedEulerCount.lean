/-
Lemmas only: the alternating count of the cut cells of a two-sided set.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedLayoutCurve
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.RoundedEulerCells

/-!
# The alternating count of the cut cells

The cut vertices of a two-sided set are the vertices of its boundary squares, the cut squares are
these squares, no cube is cut, and since no edge is pinched a cut edge lies on two of the squares.
So the alternating count of the cut cells is the number of vertices less the number of squares.

## Main results

* `FloerLinks.Lattice.IsTwoSided.sum_cells`
-/

noncomputable section

open Grid.Cubical Finset
open FloerLinks.Detection (outerFaces squareVertices mem_squareVertices)

namespace FloerLinks.Lattice

variable {P : Finset Vertex} {a : Vertex}

open Classical in
/-- The signed indicator of a cut cell. -/
def cellSign (P : Finset Vertex) (a : Vertex) (t : Octant) : ℤ :=
  (if t.1 then -1 else 1) * (if t.2.1 then -1 else 1) * (if t.2.2 then -1 else 1) *
    if IsCutCell P a t.side then 1 else 0

/-- The cut vertices are those of the boundary squares. -/
theorem isCutCell_vertex_iff :
    IsCutCell P a (Octant.side (false, false, false)) ↔
      a ∈ (outerFaces P).biUnion squareVertices := by
  rw [mem_biUnion]
  refine ⟨fun ⟨o, o', _, _, ho, ho'⟩ => ?_, fun ⟨s, hs, ha⟩ => ?_⟩
  · obtain ⟨b, p, hb⟩ : ∃ b p, IsExposed (↑(outerFaces P) : Set Square) a b p := by
      by_contra! hnone
      have step : ∀ b p, octantCube a (b.flip p) ∈ P ↔ octantCube a b ∈ P := fun b p =>
        not_not.1 fun h => hnone b p (isExposed_outerFaces_iff.2 h)
      have all : ∀ b, octantCube a b ∈ P ↔ octantCube a (false, false, false) ∈ P := by
        rintro ⟨i, j, k⟩
        have e₁ := step (false, false, false) .yz
        have e₂ := step (false, false, false) .xz
        have e₃ := step (false, false, false) .xy
        have e₄ := step (true, false, false) .xz
        have e₅ := step (true, false, false) .xy
        have e₆ := step (false, true, false) .xy
        have e₇ := step (true, true, false) .xy
        simp only [Octant.flip, Bool.not_false] at e₁ e₂ e₃ e₄ e₅ e₆ e₇
        cases i <;> cases j <;> cases k
        exacts [Iff.rfl, e₃, e₂, e₆.trans e₂, e₁, e₅.trans e₁, e₄.trans e₁,
          e₇.trans (e₄.trans e₁)]
      exact ho' ((all o').2 ((all o).1 ho))
    exact ⟨_, Finset.mem_coe.1 hb, Detection.squareVertices_octantFace a b p⟩
  · obtain ⟨o, hf, -, -⟩ := FloerLinks.exists_octantFace_eq (mem_squareVertices.1 ha) true
    have he : IsExposed (↑(outerFaces P) : Set Square) a o s.plane := by
      rw [IsExposed, hf]
      exact Finset.mem_coe.2 hs
    by_cases h : octantCube a o ∈ P
    · exact ⟨o, o.flip s.plane, fun q hq => by cases q <;> simp [Octant.side] at hq,
        fun q hq => by cases q <;> simp [Octant.side] at hq, h,
        fun h' => (mem_iff_of_isExposed he).1 h' h⟩
    · exact ⟨o.flip s.plane, o, fun q hq => by cases q <;> simp [Octant.side] at hq,
        fun q hq => by cases q <;> simp [Octant.side] at hq, (mem_iff_of_isExposed he).2 h, h⟩

/-- The cut squares are the boundary squares. -/
theorem isCutCell_square_iff {r : Plane} {t : Octant} (ht : ∀ q, t.side q = decide (q ≠ r)) :
    IsCutCell P a t.side ↔ octantFace a (true, true, true) r ∈ outerFaces P := by
  have he : (octantFace a (true, true, true) r ∈ outerFaces P) ↔ _ :=
    Iff.trans Finset.mem_coe.symm
      (isExposed_outerFaces_iff (v := a) (o := (true, true, true)) (p := r))
  rw [he]
  have h2 : ∀ o : Octant, (∀ q, t.side q = true → o.side q = true) →
      o = (true, true, true) ∨ o = Octant.flip (true, true, true) r := fun o h => by
    by_cases hr : o.side r = true
    · refine .inl (Octant.ext_side fun q => ?_)
      by_cases hq : q = r
      · subst hq; cases q <;> exact hr
      · rw [h q (by simp [ht, hq])]; cases q <;> rfl
    · refine .inr (Octant.ext_side fun q => ?_)
      by_cases hq : q = r
      · subst hq; rw [Octant.side_flip_self]; cases q <;> simpa [Octant.side] using hr
      · rw [h q (by simp [ht, hq]), Octant.side_flip_of_ne _ hq]; cases q <;> rfl
  constructor
  · rintro ⟨o, o', ho, ho', hm, hm'⟩
    rcases h2 o ho with rfl | rfl <;> rcases h2 o' ho' with rfl | rfl <;> tauto
  · intro h
    have hA : ∀ q, t.side q = true → Octant.side (true, true, true) q = true := fun q _ => by
      cases q <;> rfl
    have hB : ∀ q, t.side q = true →
        (Octant.flip (true, true, true) r).side q = true := fun q hq => by
      rw [Octant.side_flip_of_ne _ (by simpa [ht] using hq)]
      cases q <;> rfl
    by_cases hm : octantCube a (true, true, true) ∈ P
    · exact ⟨_, _, hA, hB, hm, fun hm' => h ⟨fun _ => hm, fun _ => hm'⟩⟩
    · refine ⟨_, _, hB, hA, by_contra fun hm' => h ?_, hm⟩
      exact ⟨fun h' => absurd h' hm', fun h' => absurd h' hm⟩

/-- No cube is cut. -/
theorem not_isCutCell_cube : ¬IsCutCell P a (Octant.side (true, true, true)) := by
  rintro ⟨o, o', ho, ho', hm, hm'⟩
  have h : ∀ {b : Octant}, (∀ q, Octant.side (true, true, true) q = true → b.side q = true) →
      b = (true, true, true) := fun h => Octant.ext_side fun q => by
    rw [h q (by cases q <;> rfl)]; cases q <;> rfl
  exact hm' (h ho' ▸ h ho ▸ hm)

open Classical in
/-- A boundary square at each of a finite set of vertices with all corners is one of its plane. -/
theorem sum_octantFace_mem {S : Finset Vertex} (hS : (outerFaces P).biUnion squareVertices ⊆ S)
    (o : Octant) (r : Plane) :
    ∑ a ∈ S, (if octantFace a o r ∈ outerFaces P then (1 : ℤ) else 0) =
      ((outerFaces P).filter fun s => s.plane = r).card := by
  rw [sum_boole]
  refine congrArg Nat.cast (card_bij (fun a _ => octantFace a o r) (fun a ha => ?_)
    (fun a _ b _ h => ?_) fun s hs => ?_)
  · exact mem_filter.2 ⟨(mem_filter.1 ha).2, by cases r <;> rfl⟩
  · obtain ⟨i, j, k⟩ := o
    cases r <;> simp [octantFace, Vertex.ext_iff] at h ⊢ <;> omega
  · obtain ⟨hs', rfl⟩ := mem_filter.1 hs
    obtain ⟨⟨x, y, z⟩, p⟩ := s
    obtain ⟨v, hv⟩ : ∃ v, octantFace v o p = ⟨⟨x, y, z⟩, p⟩ := by
      obtain ⟨i, j, k⟩ := o
      cases p
      exacts [⟨⟨x + if i then 0 else 1, y + if j then 0 else 1, z⟩, by simp [octantFace]⟩,
        ⟨⟨x + if i then 0 else 1, y, z + if k then 0 else 1⟩, by simp [octantFace]⟩,
        ⟨⟨x, y + if j then 0 else 1, z + if k then 0 else 1⟩, by simp [octantFace]⟩]
    have hm : v ∈ S := hS (mem_biUnion.2 ⟨_, hs', hv ▸ Detection.squareVertices_octantFace v o p⟩)
    exact ⟨v, mem_filter.2 ⟨hm, by rwa [hv]⟩, hv⟩

/-- Four places in a circle without pinch, if not alike, change twice. -/
theorem two_mul_ite_round (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (h : (A ↔ C) → (B ↔ D) → (A ↔ B)) :
    2 * (if (A ∨ B ∨ C ∨ D) ∧ ¬(A ∧ B ∧ C ∧ D) then (1 : ℤ) else 0) =
      (if ¬(B ↔ A) then 1 else 0) + (if ¬(C ↔ D) then 1 else 0) + (if ¬(D ↔ A) then 1 else 0) +
        (if ¬(C ↔ B) then 1 else 0) := by
  by_cases A <;> by_cases B <;> by_cases C <;> by_cases D <;> simp_all

open Classical in
/-- **A cut edge lies on two squares.** -/
theorem IsTwoSided.two_mul_cut_edge (hP : IsTwoSided P) {q r r' : Plane} (hqr : r ≠ q)
    (hqr' : r' ≠ q) (hrr : r ≠ r') {t : Octant} (ht : ∀ p, t.side p = decide (p = q)) :
    2 * (if IsCutCell P a t.side then (1 : ℤ) else 0) =
      (if octantFace a (true, true, true) r ∈ outerFaces P then (1 : ℤ) else 0) +
      (if octantFace a (Octant.flip (true, true, true) r') r ∈ outerFaces P then 1 else 0) +
      (if octantFace a (true, true, true) r' ∈ outerFaces P then 1 else 0) +
      (if octantFace a (Octant.flip (true, true, true) r) r' ∈ outerFaces P then 1 else 0) := by
  set A : Octant := (true, true, true) with hA
  have hAq : ∀ p, A.side p = true := fun p => by cases p <;> rfl
  have hsides : ∀ o : Octant, (∀ p, t.side p = true → o.side p = true) →
      o = A ∨ o = A.flip r ∨ o = A.flip r' ∨ o = (A.flip r).flip r' := fun o ho => by
    have h := ho q (by simp [ht])
    have hall : ∀ p, p = q ∨ p = r ∨ p = r' := fun p => by
      cases p <;> cases q <;> cases r <;> cases r' <;> simp at *
    have ext : ∀ b : Octant, b.side q = true → b.side r = o.side r → b.side r' = o.side r' →
        o = b := fun b hb hbr hbr' => Octant.ext_side fun p => by
      rcases hall p with rfl | rfl | rfl
      exacts [h.trans hb.symm, hbr.symm, hbr'.symm]
    cases hor : o.side r <;> cases hor' : o.side r'
    · refine .inr (.inr (.inr (ext _ ?_ ?_ ?_))) <;>
        simp [Octant.side_flip_of_ne _ (Ne.symm hqr), Octant.side_flip_of_ne _ (Ne.symm hqr'),
          Octant.side_flip_of_ne _ hrr, Octant.side_flip_of_ne _ (Ne.symm hrr), hAq, hor, hor']
    · refine .inr (.inl (ext _ ?_ ?_ ?_)) <;>
        simp [Octant.side_flip_of_ne _ (Ne.symm hqr), Octant.side_flip_of_ne _ (Ne.symm hrr), hAq,
          hor, hor']
    · refine .inr (.inr (.inl (ext _ ?_ ?_ ?_))) <;>
        simp [Octant.side_flip_of_ne _ (Ne.symm hqr'), Octant.side_flip_of_ne _ hrr, hAq,
          hor, hor']
    · exact .inl (ext _ (hAq q) ((hAq r).trans hor.symm) ((hAq r').trans hor'.symm))
  have hin : ∀ o : Octant, o.side q = true → ∀ p, t.side p = true → o.side p = true :=
    fun o ho p hp => by
      obtain rfl : p = q := by simpa [ht] using hp
      exact ho
  have hB : (A.flip r).side q = true := by rw [Octant.side_flip_of_ne _ (Ne.symm hqr), hAq]
  have hD : (A.flip r').side q = true := by rw [Octant.side_flip_of_ne _ (Ne.symm hqr'), hAq]
  have hC : ((A.flip r).flip r').side q = true := by
    rw [Octant.side_flip_of_ne _ (Ne.symm hqr'), hB]
  have hcomm : (A.flip r').flip r = (A.flip r).flip r' := by
    cases r <;> cases r' <;> rfl
  have iff_face : ∀ (o : Octant) (p : Plane), octantFace a o p ∈ outerFaces P ↔
      ¬(octantCube a (o.flip p) ∈ P ↔ octantCube a o ∈ P) := fun o p =>
    Iff.trans Finset.mem_coe.symm isExposed_outerFaces_iff
  have hpinch : (octantCube a A ∈ P ↔ octantCube a ((A.flip r).flip r') ∈ P) →
      (octantCube a (A.flip r) ∈ P ↔ octantCube a (A.flip r') ∈ P) →
      (octantCube a A ∈ P ↔ octantCube a (A.flip r) ∈ P) := by
    intro h₁ h₂
    by_contra hne
    have hs : SameSector (↑(outerFaces P) : Set Square) a A ((A.flip r).flip r') :=
      (hP.sameSector a _ _).2 h₁
    have he : IsExposed (↑(outerFaces P) : Set Square) a A r :=
      isExposed_outerFaces_iff.2 fun h => hne h.symm
    have he' : IsExposed (↑(outerFaces P) : Set Square) a ((A.flip r).flip r') r := by
      rw [isExposed_outerFaces_iff,
        show ((A.flip r).flip r').flip r = A.flip r' by cases r <;> cases r' <;> rfl]
      exact fun e => hne (h₁.trans (e.symm.trans h₂.symm))
    have := hP.acute a _ _ r hs he he'
    rw [Octant.side_flip_of_ne _ hrr, Octant.side_flip_self] at this
    simp at this
  have hcut : IsCutCell P a t.side ↔
      (octantCube a A ∈ P ∨ octantCube a (A.flip r) ∈ P ∨
        octantCube a ((A.flip r).flip r') ∈ P ∨ octantCube a (A.flip r') ∈ P) ∧
      ¬(octantCube a A ∈ P ∧ octantCube a (A.flip r) ∈ P ∧
        octantCube a ((A.flip r).flip r') ∈ P ∧ octantCube a (A.flip r') ∈ P) := by
    constructor
    · rintro ⟨o, o', ho, ho', hm, hm'⟩
      refine ⟨?_, fun h => hm' ?_⟩
      · rcases hsides o ho with e | e | e | e <;> rw [e] at hm <;> simp [hm]
      · rcases hsides o' ho' with e | e | e | e <;> rw [e]
        exacts [h.1, h.2.1, h.2.2.2, h.2.2.1]
    · rintro ⟨h₁, h₂⟩
      obtain ⟨o, ho, hm⟩ : ∃ o : Octant, o.side q = true ∧ octantCube a o ∈ P := by
        rcases h₁ with h | h | h | h
        exacts [⟨_, hAq q, h⟩, ⟨_, hB, h⟩, ⟨_, hC, h⟩, ⟨_, hD, h⟩]
      obtain ⟨o', ho', hm'⟩ : ∃ o : Octant, o.side q = true ∧ octantCube a o ∉ P := by
        by_contra! hall
        exact h₂ ⟨hall _ (hAq q), hall _ hB, hall _ hC, hall _ hD⟩
      exact ⟨o, o', hin o ho, hin o' ho', hm, hm'⟩
  simp only [hcut, iff_face, hcomm]
  exact two_mul_ite_round _ _ _ _ hpinch

open Classical in
/-- **The alternating count of the cut cells** is the vertices of the boundary squares less the
squares. -/
theorem IsTwoSided.sum_cells (hP : IsTwoSided P) {S : Finset Vertex}
    (hS : (outerFaces P).biUnion squareVertices ⊆ S) :
    ∑ a ∈ S, ∑ t : Octant, cellSign P a t =
      ((outerFaces P).biUnion squareVertices).card - (outerFaces P).card := by
  have hexp : ∀ a, ∑ t : Octant, cellSign P a t =
      cellSign P a (false, false, false) + cellSign P a (true, false, false) +
      cellSign P a (false, true, false) + cellSign P a (false, false, true) +
      cellSign P a (false, true, true) + cellSign P a (true, false, true) +
      cellSign P a (true, true, false) + cellSign P a (true, true, true) := fun a => by
    simp [Fintype.sum_prod_type]
    ring
  set F : Plane → ℤ := fun r => ((outerFaces P).filter fun s => s.plane = r).card with hF
  have hV : ∑ a ∈ S, cellSign P a (false, false, false) =
      ((outerFaces P).biUnion squareVertices).card := by
    simp only [cellSign, isCutCell_vertex_iff, Bool.false_eq_true, if_false, one_mul, sum_boole]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]
  have hQ : ∀ (r : Plane) (t : Octant), (∀ q, t.side q = decide (q ≠ r)) →
      ∑ a ∈ S, (if IsCutCell P a t.side then (1 : ℤ) else 0) = F r := fun r t ht => by
    simp only [isCutCell_square_iff ht, sum_octantFace_mem hS, hF]
  have hE : ∀ (q r r' : Plane) (t : Octant), r ≠ q → r' ≠ q → r ≠ r' →
      (∀ p, t.side p = decide (p = q)) →
      ∑ a ∈ S, (if IsCutCell P a t.side then (1 : ℤ) else 0) = F r + F r' := by
    intro q r r' t h₁ h₂ h₃ ht
    have : 2 * ∑ a ∈ S, (if IsCutCell P a t.side then (1 : ℤ) else 0) = 2 * (F r + F r') := by
      rw [mul_sum, sum_congr rfl fun a _ => hP.two_mul_cut_edge h₁ h₂ h₃ ht]
      simp only [sum_add_distrib, sum_octantFace_mem hS, hF]
      ring
    linarith
  have hcard : ((outerFaces P).card : ℤ) = F .xy + F .xz + F .yz := by
    rw [card_eq_sum_card_fiberwise (f := Square.plane) (t := planes) fun s _ =>
      Finset.mem_coe.2 (mem_planes _)]
    simp [planes, hF]
    ring
  have h0 : ∀ a, cellSign P a (true, true, true) = 0 := fun a => by
    simp [cellSign, not_isCutCell_cube]
  simp only [hexp, sum_add_distrib, hV, h0, add_zero]
  simp only [cellSign, Bool.false_eq_true, if_false, if_true, one_mul, mul_one, neg_mul, neg_neg,
    sum_neg_distrib]
  rw [hE .yz .xy .xz (true, false, false) (by decide) (by decide) (by decide) (fun p => by
      cases p <;> rfl),
    hE .xz .xy .yz (false, true, false) (by decide) (by decide) (by decide) (fun p => by
      cases p <;> rfl),
    hE .xy .xz .yz (false, false, true) (by decide) (by decide) (by decide) (fun p => by
      cases p <;> rfl),
    hQ .yz (false, true, true) (fun p => by cases p <;> rfl),
    hQ .xz (true, false, true) (fun p => by cases p <;> rfl),
    hQ .xy (true, true, false) (fun p => by cases p <;> rfl), hcard]
  ring

end FloerLinks.Lattice

end
