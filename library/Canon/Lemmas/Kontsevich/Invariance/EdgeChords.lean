/-
The chords of a knot at a regular level are the pairs of the points of two edges of a picture
that presents the knot.
-/
import Canon.Lemmas.Kontsevich.Invariance.EdgeArcs

/-!
# The chords of a presented knot at a regular level

Let the picture `M` present the knot `K` with the critical parameters `s`. At a height `t`, every
edge `e` that has this height carries one point of the knot, `edgePoint K s e t`. This file shows
that the horizontal chords of the knot at a regular level are exactly the chords
`edgeChord K s (e, f) t` of the pairs `e < f` of edges that have this height, each pair giving a
different chord.

## Main results

* `Picture.PresentsBy.edgePoint_injective`: different edges have different points at a height.
* `Picture.PresentsBy.isChord_edgeChord`: the points of two different edges form a chord.
* `Picture.PresentsBy.exists_edgeChord_of_isChord`: at a regular level every chord is one of them.
* `Picture.PresentsBy.edgeChord_injective`: different pairs of edges give different chords.
-/

open ChordDiagram Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### Parameters on the circle -/

/-- Two parameters of one window of length `2π` are the same if they give the same point of the
circle. -/
theorem eq_of_toIcoMod_eq {a x y : ℝ} (hx : x ∈ Ico a (a + 2 * Real.pi))
    (hy : y ∈ Ico a (a + 2 * Real.pi))
    (h : toIcoMod Real.two_pi_pos 0 x = toIcoMod Real.two_pi_pos 0 y) : x = y := by
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod Real.two_pi_pos).1 h
  have h2 : toIcoMod Real.two_pi_pos a x = toIcoMod Real.two_pi_pos a y :=
    (toIcoMod_eq_toIcoMod Real.two_pi_pos).2 ⟨n, hn⟩
  rwa [(toIcoMod_eq_self Real.two_pi_pos).2 hx, (toIcoMod_eq_self Real.two_pi_pos).2 hy] at h2

/-- The height of the knot at a parameter is its height at the parameter of the same point in
`[0, 2π)`. -/
theorem height_toIcoMod (K : Knot3) (x : ℝ) :
    K.height 0 (toIcoMod Real.two_pi_pos 0 x) = K.height 0 x := by
  rw [toIcoMod]
  exact (K.periodic_height 0).sub_zsmul_eq _

/-- The parameter of the point of an edge lies in `[0, 2π)`. -/
theorem edgePoint_mem (K : Knot3) {c : ℕ} (s : Fin (c + 1) → ℝ) (e : Fin c) (t : ℝ) :
    0 ≤ (edgePoint K s e t).2 ∧ (edgePoint K s e t).2 < 2 * Real.pi := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos 0 (edgeParam K s e t)
  rw [zero_add] at h
  exact ⟨h.1, h.2⟩

/-- The chord of a pair of edges is made of the points of the two edges, in one of the two
orders. -/
theorem edgeChord_eq_or (K : Knot3) {c : ℕ} (s : Fin (c + 1) → ℝ) (e f : Fin c) (t : ℝ) :
    edgeChord K s (e, f) t = (edgePoint K s e t, edgePoint K s f t) ∨
      edgeChord K s (e, f) t = (edgePoint K s f t, edgePoint K s e t) := by
  unfold edgeChord
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

namespace Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-! ### The arcs of the edges lie in one window of the circle of parameters -/

/-- The open arc of an edge lies in the window of length `2π` that starts at the first critical
parameter. -/
theorem mem_Ico_of_mem_Ioo (hP : M.PresentsBy K s) {e : Fin M.c} {x : ℝ}
    (hx : x ∈ Ioo (s e.castSucc) (s e.succ)) : x ∈ Ico (s 0) (s 0 + 2 * Real.pi) := by
  have h1 : s 0 ≤ s e.castSucc := hP.strictMono.monotone (Fin.zero_le _)
  have h2 : s e.succ ≤ s (Fin.last M.c) := hP.strictMono.monotone (Fin.le_last _)
  rw [hP.last] at h2
  exact ⟨h1.trans hx.1.le, hx.2.trans_le h2⟩

/-- The open arcs of two different edges have no common point. -/
theorem eq_of_mem_Ioo (hP : M.PresentsBy K s) {e f : Fin M.c} {x : ℝ}
    (hx : x ∈ Ioo (s e.castSucc) (s e.succ)) (hy : x ∈ Ioo (s f.castSucc) (s f.succ)) :
    e = f := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : s e.succ ≤ s f.castSucc :=
      hP.strictMono.monotone (Fin.succ_le_castSucc_iff.2 h)
    exact absurd (hx.2.trans_le h1) (not_lt.2 hy.1.le)
  · have h1 : s f.succ ≤ s e.castSucc :=
      hP.strictMono.monotone (Fin.succ_le_castSucc_iff.2 h)
    exact absurd (hy.2.trans_le h1) (not_lt.2 hx.1.le)

/-- The point of an edge at one of its heights has that height. -/
theorem height_edgePoint (hP : M.PresentsBy K s) {e : Fin M.c} {t : ℝ} (he : M.Alive e t) :
    K.height 0 (edgePoint K s e t).2 = t := by
  rw [edgePoint, height_toIcoMod, hP.height_edgeParam he]

/-! ### The chords of the knot at a regular level -/

/-- The points of two edges at a common height are the same only if the edges are. -/
theorem edgePoint_injective (hP : M.PresentsBy K s) {e f : Fin M.c} {t : ℝ}
    (he : M.Alive e t) (hf : M.Alive f t) (h : edgePoint K s e t = edgePoint K s f t) : e = f := by
  have hx := hP.edgeParam_mem he
  have hy := hP.edgeParam_mem hf
  have h2 : edgeParam K s e t = edgeParam K s f t :=
    eq_of_toIcoMod_eq (hP.mem_Ico_of_mem_Ioo hx) (hP.mem_Ico_of_mem_Ioo hy)
      (congrArg Prod.snd h)
  rw [h2] at hx
  exact hP.eq_of_mem_Ioo hx hy

/-- The points of two different edges at a common height are joined by a chord of the knot. -/
theorem isChord_edgeChord (hP : M.PresentsBy K s) {e f : Fin M.c} (hef : e ≠ f) {t : ℝ}
    (he : M.Alive e t) (hf : M.Alive f t) : integral.IsChord K t (edgeChord K s (e, f) t) := by
  have hne : (edgePoint K s e t).2 ≠ (edgePoint K s f t).2 := fun h =>
    hef (hP.edgePoint_injective he hf (Prod.ext rfl h))
  unfold edgeChord
  split_ifs with hlt
  · exact ⟨edgePoint_mem K s e t, edgePoint_mem K s f t, hP.height_edgePoint he,
      hP.height_edgePoint hf, Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hlt⟩)⟩
  · exact ⟨edgePoint_mem K s f t, edgePoint_mem K s e t, hP.height_edgePoint hf,
      hP.height_edgePoint he,
      Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)⟩)⟩

/-- A point of the knot at a regular level is the point of an edge that has this height. -/
theorem exists_edgePoint_eq (hP : M.PresentsBy K s) {t : ℝ}
    (ht : integral.IsRegularLevel K t) {p : Fin 1 × ℝ}
    (hp : 0 ≤ p.2 ∧ p.2 < 2 * Real.pi) (hh : K.height p.1 p.2 = t) :
    ∃ e : Fin M.c, M.Alive e t ∧ edgePoint K s e t = p := by
  obtain ⟨i, a⟩ := p
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨e, k, hk⟩ := hP.exists_mem_Ioo_of_deriv_ne_zero (ht.2 0 a hh)
  have hper : K.height 0 (a + k * (2 * Real.pi)) = t := by
    rw [← hh]
    have h := (K.periodic_height 0).int_mul k a
    simpa using h
  have hal : M.Alive e t := by
    have h := hP.alive_height hk
    rwa [hper] at h
  refine ⟨e, hal, ?_⟩
  have h1 : edgeParam K s e t = a + k * (2 * Real.pi) := by
    have h := hP.edgeParam_height hk
    rwa [hper] at h
  have h2 : toIcoMod Real.two_pi_pos 0 (a + k * (2 * Real.pi)) = a := by
    have h3 : a + k * (2 * Real.pi) = a + k • (2 * Real.pi) := by simp
    rw [h3, toIcoMod_add_zsmul]
    exact (toIcoMod_eq_self Real.two_pi_pos).2 ⟨hp.1, by simpa using hp.2⟩
  rw [edgePoint, h1, h2]

/-- Every chord of the knot at a regular level joins the points of two edges. -/
theorem exists_edgeChord_of_isChord (hP : M.PresentsBy K s) {t : ℝ}
    (ht : integral.IsRegularLevel K t) {q : (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    (hq : integral.IsChord K t q) :
    ∃ e f : Fin M.c, e < f ∧ M.Alive e t ∧ M.Alive f t ∧ q = edgeChord K s (e, f) t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  obtain ⟨e, he, hpe⟩ := hP.exists_edgePoint_eq ht h1 h3
  obtain ⟨f, hf, hpf⟩ := hP.exists_edgePoint_eq ht h2 h4
  have hlt : q.1.2 < q.2.2 := by
    rcases Prod.Lex.toLex_lt_toLex.1 h5 with h | h
    · exact absurd h (by rw [Subsingleton.elim q.1.1 q.2.1]; exact lt_irrefl _)
    · exact h.2
  have hne : e ≠ f := by
    rintro rfl
    rw [hpe] at hpf
    exact hlt.ne (congrArg Prod.snd hpf)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨e, f, h, he, hf, ?_⟩
    rw [edgeChord, hpe, hpf, if_pos hlt]
  · refine ⟨f, e, h, hf, he, ?_⟩
    rw [edgeChord, hpe, hpf, if_neg (not_lt.2 hlt.le)]

/-- A chord determines the pair of edges that it joins. -/
theorem edgeChord_injective (hP : M.PresentsBy K s) {e f e' f' : Fin M.c} {t : ℝ}
    (hef : e < f) (hef' : e' < f') (he : M.Alive e t) (hf : M.Alive f t) (he' : M.Alive e' t)
    (hf' : M.Alive f' t) (h : edgeChord K s (e, f) t = edgeChord K s (e', f') t) :
    e = e' ∧ f = f' := by
  have key : (e = e' ∧ f = f') ∨ (e = f' ∧ f = e') := by
    rcases edgeChord_eq_or K s e f t with h1 | h1 <;>
      rcases edgeChord_eq_or K s e' f' t with h2 | h2 <;>
      rw [h1, h2] at h
    · exact Or.inl ⟨hP.edgePoint_injective he he' (congrArg Prod.fst h),
        hP.edgePoint_injective hf hf' (congrArg Prod.snd h)⟩
    · exact Or.inr ⟨hP.edgePoint_injective he hf' (congrArg Prod.fst h),
        hP.edgePoint_injective hf he' (congrArg Prod.snd h)⟩
    · exact Or.inr ⟨hP.edgePoint_injective he hf' (congrArg Prod.snd h),
        hP.edgePoint_injective hf he' (congrArg Prod.fst h)⟩
    · exact Or.inl ⟨hP.edgePoint_injective he he' (congrArg Prod.snd h),
        hP.edgePoint_injective hf hf' (congrArg Prod.fst h)⟩
  rcases key with h1 | h1
  · exact h1
  · rw [h1.1, h1.2] at hef
    exact absurd hef (not_lt.2 hef'.le)

end Picture.PresentsBy

end Invariance

end Kontsevich

end
