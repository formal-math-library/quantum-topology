/-
Normal arcs in a face of a tetrahedron, and layouts of them.
-/
import Canon.Lemmas.Links3.NormalSurface.EdgeSegment
import Canon.Lemmas.Links3.NormalSurface.FaceArc
import Canon.Published3.NormalSurface.CornerArc

/-!
# Normal arcs and their layouts

The zero sets, in a face, of the affine functions that separate a corner from the other two are
normal arcs.  A normal arc meets each of its two edges in one point, and the third edge not at all.
-/

namespace Published3

open NormalSurface

/-- The normal arcs are the images of the embedded paths in the face with ends inside two edges. -/
theorem isCornerArc_iff_exists_path {a b : Fin 4} {E : Set (stdSimplex ℝ (Fin 4))} :
    IsCornerArc a b E ↔ ∃ c d : Fin 4, [a, b, c, d].Nodup ∧
      ∃ γ : C(unitInterval, stdSimplex ℝ (Fin 4)), Function.Injective γ ∧ Set.range γ = E ∧
        (∀ i, (γ 0 : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = d) ∧
        (∀ i, (γ 1 : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = c) ∧
        ∀ t ∈ Set.Ioo 0 1, ∀ i, (γ t : Fin 4 → ℝ) i = 0 ↔ i = a :=
  exists_isNormalArc_iff

/-- **Straight normal arcs.**  The zero set in a face of an affine function that is negative at the
corner `b` and positive at the other two corners is a normal arc that cuts off `b`. -/
theorem isCornerArc_of_affine {a b : Fin 4} (hab : b ≠ a) {v : Fin 4 → ℝ} (hb : v b < 0)
    (hv : ∀ i, i ≠ a → i ≠ b → 0 < v i) :
    IsCornerArc a b {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) a = 0 ∧ affineValue v x = 0} := by
  obtain ⟨c, d, h, hca, hcb, hda, hdb⟩ : ∃ c d, [a, b, c, d].Nodup ∧
      c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b := by clear hb hv; revert a b; decide
  exact isCornerArc_iff_exists_path.2
    ⟨c, d, h, exists_path_affine h hb (hv c hca hcb) (hv d hda hdb)⟩

/-- The points of a face with the same weight above `0` and below `1` at a corner are a normal
arc. -/
theorem isCornerArc_weight {a b : Fin 4} (hab : b ≠ a) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    IsCornerArc a b {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) a = 0 ∧ (x : Fin 4 → ℝ) b = s} := by
  obtain ⟨c, d, h⟩ : ∃ c d, [a, b, c, d].Nodup := by revert a b; decide
  exact isCornerArc_iff_exists_path.2 ⟨c, d, h, exists_path_weight h hs⟩

/-- A normal arc in the face opposite `a` cuts off a corner of this face. -/
theorem IsCornerArc.ne {a b : Fin 4} {E : Set (stdSimplex ℝ (Fin 4))} (hE : IsCornerArc a b E) :
    b ≠ a := by
  obtain ⟨c, d, h, -⟩ := isCornerArc_iff_exists_path.1 hE
  rintro rfl
  simp at h

/-- An arc that cuts off the corner `b` of a face meets each of the two edges at `b` in one point.
-/
theorem IsCornerArc.existsUnique {a b d : Fin 4} {E : Set (stdSimplex ℝ (Fin 4))}
    (hE : IsCornerArc a b E) (hda : d ≠ a) (hdb : d ≠ b) :
    ∃! x : stdSimplex ℝ (Fin 4), x ∈ E ∧ (x : Fin 4 → ℝ) d = 0 := by
  obtain ⟨c, e, h, γ, -, rfl, h0, h1, ht⟩ := isCornerArc_iff_exists_path.1 hE
  have hd : d = c ∨ d = e := by clear * - h hda hdb; revert a b c d e; decide
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases hd with rfl | rfl
  · refine ⟨γ 1, ⟨⟨1, rfl⟩, (h1 d).2 (.inr rfl)⟩, ?_⟩
    rintro _ ⟨⟨t, rfl⟩, hx⟩
    rcases eq_zero_or_eq_one_or_mem_Ioo t with rfl | rfl | h'
    · exact (((h0 d).1 hx).elim hda h.2.2.1).elim
    · rfl
    · exact (hda ((ht t h' d).1 hx)).elim
  · refine ⟨γ 0, ⟨⟨0, rfl⟩, (h0 d).2 (.inr rfl)⟩, ?_⟩
    rintro _ ⟨⟨t, rfl⟩, hx⟩
    rcases eq_zero_or_eq_one_or_mem_Ioo t with rfl | rfl | h'
    · rfl
    · exact (((h1 d).1 hx).elim hda (Ne.symm h.2.2.1)).elim
    · exact (hda ((ht t h' d).1 hx)).elim

/-- The arcs of a normal curve in a face meet the edge opposite the corner `d` of the face in as
many points as there are arcs at the two ends of this edge. -/
theorem IsArcLayout.ncard_edge {a d : Fin 4} {n : Fin 4 → ℕ}
    {E : (b : Fin 4) → Fin (n b) → Set (stdSimplex ℝ (Fin 4))} (h : IsArcLayout a n E)
    (hd : d ≠ a) :
    {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) d = 0 ∧ ∃ b, b ≠ a ∧ ∃ k, x ∈ E b k}.ncard =
      ∑ b with b ≠ a ∧ b ≠ d, n b := by
  choose f hf hf' using fun p : Σ b : {b // b ≠ a ∧ b ≠ d}, Fin (n b) =>
    (h.isCornerArc p.1 p.1.2.1 p.2).existsUnique hd p.1.2.2.symm
  have hinj : Function.Injective f := fun p q hpq => by
    by_contra hne
    refine Set.disjoint_left.1 (h.disjoint ⟨p.1, p.2⟩ ⟨q.1, q.2⟩ p.1.2.1 q.1.2.1 fun h' => hne ?_)
      (hf p).1 (hpq ▸ (hf q).1)
    obtain ⟨⟨b, hb⟩, k⟩ := p
    obtain ⟨⟨c, hc⟩, l⟩ := q
    cases h'
    rfl
  have hrange : {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) d = 0 ∧
      ∃ b, b ≠ a ∧ ∃ k, x ∈ E b k} = Set.range f := by
    ext x
    constructor
    · rintro ⟨hx, b, hb, k, hk⟩
      have hbd : b ≠ d := by
        rintro rfl
        exact (h.isCornerArc b hb k).2 x hk hx
      exact ⟨⟨⟨b, hb, hbd⟩, k⟩, (hf' _ x ⟨hk, hx⟩).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(hf p).2, p.1, p.1.2.1, p.2, (hf p).1⟩
  rw [hrange, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_sigma]
  simp only [Nat.card_fin]
  exact (Finset.sum_subtype _ (by simp) n).symm

/-- Arcs parallel to the opposite sides, at heights above `1/2` that decrease outwards from each
corner, are a layout. -/
theorem isArcLayout_of_heights (a : Fin 4) {n : Fin 4 → ℕ} {θ : (b : Fin 4) → Fin (n b) → ℝ}
    (hθ : ∀ b k, θ b k ∈ Set.Ioo (1 / 2 : ℝ) 1) (hlt : ∀ b k l, k < l → θ b l < θ b k) :
    IsArcLayout a n fun b k => {x | (x : Fin 4 → ℝ) a = 0 ∧ (x : Fin 4 → ℝ) b = θ b k} := by
  refine ⟨fun b hb k => ?_, fun p q hp hq hpq => ?_, fun b c hb hc hbc k l hkl x hx y hy _ _ => ?_⟩
  · exact isCornerArc_weight hb ⟨one_half_pos.trans (hθ b k).1, (hθ b k).2⟩
  · rw [Set.disjoint_left]
    rintro x ⟨-, hx⟩ ⟨-, hx'⟩
    obtain ⟨b, k⟩ := p
    obtain ⟨c, l⟩ := q
    by_cases hbc : b = c
    · subst hbc
      rcases lt_trichotomy k l with h | rfl | h
      · exact (hlt b k l h).ne (hx'.symm.trans hx)
      · exact hpq rfl
      · exact (hlt b l k h).ne (hx.symm.trans hx')
    · have h1 : (x : Fin 4 → ℝ) b + (x : Fin 4 → ℝ) c ≤ 1 := (Finset.add_le_sum
        (fun i _ => x.2.1 i) (Finset.mem_univ b) (Finset.mem_univ c) hbc).trans_eq x.2.2
      have h2 := (hθ b k).1
      have h3 := (hθ c l).1
      simp only at hx hx'
      linarith
  · rw [hx.2, hy.2]
    exact hlt b k l hkl

/-- Any numbers of arcs at the three corners of a face can be laid out. -/
theorem exists_isArcLayout (a : Fin 4) (n : Fin 4 → ℕ) : ∃ E, IsArcLayout a n E := by
  refine ⟨_, isArcLayout_of_heights a (θ := fun b k => 1 - (k + 1) / (2 * (n b + 1)))
    (fun b k => ?_) fun b k l h => ?_⟩
  · have h1 : (k + 1 : ℝ) ≤ n b := by exact_mod_cast k.2
    have h2 : (k + 1 : ℝ) / (2 * (n b + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      linarith
    exact ⟨by linarith, sub_lt_self 1 (by positivity)⟩
  · have : (k : ℝ) < l := by exact_mod_cast h
    exact sub_lt_sub_left (div_lt_div_of_pos_right (by linarith) (by positivity)) 1

end Published3
