/-
The words of the discs between two slices of a thin knot round the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisKnot
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlockWords
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.NearDiscs

/-!
# The words of discs at short chords

A short chord at a wide slice bounds the same chords at the two narrow slices beside it, and words
with at least two shorter chords.  The strips between these slices have the classes by which the two
strands pass the cut, and turns of the covector that are known for the two chords of a letter.

## Main definitions

* `KnotContact.Thin.AxisNames.shortWord`: a short chord beside a step as a word.
* `KnotContact.Thin.AxisKnot.down`: the chords that go down.

## Main result

* `KnotContact.Thin.AxisKnot.eventually_shortWord`: the words.
-/

open Braid.ClosedBraid Filter Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)
open NgDGA Multiplicative

variable {n m M q : ℕ}

/-- The flat words of a short chord that have only short chords at narrow slices. -/
private theorem Blocks.FlatWord.eq_or_exists {β : Blocks n} {length : SlicedChord n m → ℝ}
    {s : ZMod (2 * m)} {p : OffDiag (Fin n)} {w : List (SlicedChord n m)}
    (h : β.FlatWord q length (.b s p) w) (hw : ∀ y ∈ w, ∃ t o, y = .a t o) :
    (∃ v, w = [β.short q s (p, v)]) ∨
      (∀ g, β.letter q s = some g → p ≠ outward g ∧ p ≠ inward g) ∧ 2 ≤ w.length ∧
        ∀ y ∈ w, ∃ o v, length (.b s o) < length (.b s p) ∧ y = β.short q s (o, v) := by
  have key {o y} (hy : y ∈ β.beside q s o) (hy' : ∃ t o, y = .a t o) :
      ∃ v, y = β.short q s (o, v) := by
    rcases hy with rfl | rfl | rfl
    · exact ⟨false, rfl⟩
    · simp at hy'
    · exact ⟨true, rfl⟩
  rcases h with _ | h | ⟨hg, ho, hi, h2, h⟩
  · simp at hw
  · obtain ⟨v, rfl⟩ := key h (hw _ (by simp))
    exact .inl ⟨v, rfl⟩
  · refine .inr ⟨fun g hg' => ?_, h2, fun y hy => ?_⟩
    · obtain rfl := Option.some.inj (hg.symm.trans hg')
      exact ⟨ho, hi⟩
    · obtain ⟨o, ho, hy'⟩ := h y hy
      obtain ⟨v, hv⟩ := key hy' (hw y hy)
      exact ⟨o, v, ho, hv⟩

/-- The end of an arc that is not longer than the way to the next narrow slice. -/
theorem Blocks.HasNumber.add_eq {β : Blocks n} {i₀ i j : Fin n} {s : ZMod (2 * m)}
    (hm : 1 < m) {T T' g : ℝ} (hg : |g| = Real.pi / (2 * m)) (h : β.HasNumber q i₀ T s 0 i)
    (h' : β.HasNumber q i₀ T' s g j) {A : ℤ}
    (hA : |T' + 2 * Real.pi * n * A - T| ≤ Real.pi / (2 * m)) :
    T' + 2 * Real.pi * n * A = T + g := by
  obtain ⟨k, rfl, -⟩ := h
  obtain ⟨l, rfl, -⟩ := h'
  have hpi := Real.pi_pos
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have h1 : Real.pi / (2 * m) < Real.pi := div_lt_self hpi (by linarith)
  have h2 : wideAngle s + g + l * (2 * Real.pi) + 2 * Real.pi * n * A -
      (wideAngle s + 0 + k * (2 * Real.pi)) = g + 2 * Real.pi * (l + n * A - k : ℤ) := by
    push_cast
    ring
  have h3 : (l + n * A - k : ℤ) = 0 := by
    rw [h2] at hA
    have h4 := abs_sub_abs_le_abs_sub (2 * Real.pi * (l + n * A - k : ℤ) : ℝ) (-g)
    rw [abs_neg, sub_neg_eq_add, add_comm _ g, abs_mul, abs_of_pos (by positivity)] at h4
    have h5 : |((l + n * A - k : ℤ) : ℝ)| < 1 := by
      by_contra! h5
      nlinarith
    rw [← Int.cast_abs] at h5
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
  rw [h3, Int.cast_zero, mul_zero, add_zero] at h2
  linarith

/-- How often the two arcs of a strip between a wide slice and a narrow one next to it pass the
cut. -/
private theorem strip_classes {β : Blocks n} {i₀ i j : Fin n} {s : ZMod (2 * m)}
    (hρ : ∀ i j, (β.slot β.length).SameCycle i j) (h0 : i₀.val = 0) (hm : 1 < m) (hq : 1 < q)
    {g : ℝ} (hg : |g| = Real.pi / (2 * m)) {L R L' R' : Fin 3 → ℝ} {A : Fin 2 → Fin 3 → ℤ}
    (hcut : ∀ v ∈ ({L, R, L', R'} : Set (Fin 3 → ℝ)),
      n * v 0 ∈ Ico (9 * Real.pi / (4 * m)) (9 * Real.pi / (4 * m) + 2 * Real.pi * n))
    (hL : β.HasNumber q i₀ (n * L 0) s 0 i) (hR : β.HasNumber q i₀ (n * R 0) s 0 j)
    (hL' : β.HasNumber q i₀ (n * L' 0) s g i) (hR' : β.HasNumber q i₀ (n * R' 0) s g j)
    (h1 : |n * (L' + turns (A 0)) 0 - n * L 0| ≤ Real.pi / (2 * m))
    (h2 : n * (L' + turns (A 0)) 0 - n * L 0 + (n * (R + turns (A 1)) 0 - n * R' 0) = 0) :
    A 0 0 = (if 0 < g ∧ s = 1 ∧ i.val = 0 then 1 else 0) ∧
      A 1 0 = -if 0 < g ∧ s = 1 ∧ j.val = 0 then 1 else 0 := by
  have h3 (v : Fin 3 → ℝ) (a : Fin 3 → ℤ) :
      n * (v + turns a) 0 = n * v 0 + 2 * Real.pi * n * a 0 := by
    simp [turns]
    ring
  simp only [h3] at h1 h2
  have h4 := hL.add_eq hm hg hL' h1
  refine ⟨hL.class_eq hρ h0 hm hq (hcut _ (by simp)) (hcut _ (by simp)) hg hL' h4,
    neg_eq_iff_eq_neg.1 (hR.class_eq hρ h0 hm hq (hcut _ (by simp)) (hcut _ (by simp)) hg hR' ?_)⟩
  push_cast
  linarith

/-- Two angles of one turn that nearly agree up to whole turns agree if one of them is not near the
ends. -/
private theorem eq_zero_of_cos_lt {a b t κ : ℝ} {d : ℤ} (ha : a ∈ Ico t (t + 2 * Real.pi))
    (hb : b ∈ Ico t (t + 2 * Real.pi)) (hκ : κ ≤ Real.pi) (h : |a - b - 2 * Real.pi * d| < κ)
    (hcos : Real.cos (b - t) < Real.cos κ) : d = 0 := by
  have hpi := Real.pi_pos
  rw [abs_lt] at h
  obtain h1 | h1 | h1 := lt_trichotomy d 0
  · have h2 : (d : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h1
    refine absurd hcos (not_lt.2 ?_)
    rw [← Real.cos_two_pi_sub (b - t)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hb.2]) hκ (by nlinarith [ha.1])
  · exact h1
  · have h2 : (1 : ℝ) ≤ d := by exact_mod_cast h1
    exact absurd hcos (not_lt.2 (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hb.1]) hκ
      (by nlinarith [ha.2])))

/-- The direction of a vector that does not point to the left unless it is steep. -/
private theorem neg_cos_lt {X Y D κ a l φ : ℝ} (hl : 0 < l) (hX : X = l * Real.cos φ)
    (hY : Y = l * Real.sin φ) (hD : |X| ≤ 2 * D) (hD' : |Y| ≤ 2 * D) (hκ : κ ∈ Icc 0 1)
    (ha : 4 * D * κ ≤ a) (h : |Y| ≤ a → 0 < X) : -Real.cos κ < Real.cos φ := by
  by_contra! h1
  have h2 : 0 < Real.cos κ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hκ.1, Real.pi_pos],
    by linarith [hκ.2, Real.pi_gt_three]⟩
  have h3 : |Real.sin φ| ≤ κ := by
    refine le_trans ?_ (Real.sin_le hκ.1)
    refine abs_le_of_sq_le_sq ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hκ.1
      (by linarith [hκ.2, Real.pi_gt_three]))
    nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq κ]
  have h4 : l ≤ 4 * D := by
    have h5 : l ^ 2 = X ^ 2 + Y ^ 2 := by
      rw [hX, hY]
      linear_combination -l ^ 2 * Real.sin_sq_add_cos_sq φ
    rw [← sq_abs X, ← sq_abs Y] at h5
    nlinarith [abs_nonneg X, abs_nonneg Y]
  have h5 : 0 < X := h (by
    rw [hY, abs_mul, abs_of_pos hl]
    exact (mul_le_mul h4 h3 (abs_nonneg _) (hl.le.trans h4)).trans ha)
  rw [hX] at h5
  nlinarith

/-- The covector of the short chord `p` at a wide slice is not level inwards if `p` goes to the
outer strand of a letter, and not level outwards if it goes to the inner one. -/
private theorem Blocks.HasPlaces.cos_lt {β : Blocks n} {r z : Fin n → ℝ → ℝ} {z₀ D η ε κ φ : ℝ}
    {g₀ : ℝ} (hP : β.HasPlaces q m r z z₀ D g₀ η) (hε : 0 < ε) {K : SpaceKnot}
    {N : SlicedChord n m → ReebChord K} (hN : IsNaming r z ε (β.strandAt q) N)
    (hD : ∀ i θ, |r i θ| ≤ D ∧ |z i θ| ≤ D) (hκ : κ ∈ Icc 0 1) (hn : 4 * D * κ ≤ 1 / (8 * n))
    {s : ZMod (2 * m)} {g : Fin (n - 1) × Bool} (hg : β.letter q s = some g) {p : OffDiag (Fin n)}
    (hφ : HasAngle (wideAngle s) φ (N (.b s p)).start.2) :
    (p = outward g → -Real.cos κ < Real.cos φ) ∧ (p = inward g → Real.cos φ < Real.cos κ) := by
  set c := N (.b s p) with hc
  have h1 : c.length • c.start.2 = cyl (ε * (r (β.strandAt q s p.1.1) (wideAngle s) -
      r (β.strandAt q s p.1.2) (wideAngle s)), ε * (z (β.strandAt q s p.1.1) (wideAngle s) -
        z (β.strandAt q s p.1.2) (wideAngle s))) (wideAngle s) := by
    rw [← point_sub_point]
    have h1 := hN.start (.b s p)
    have h2 := hN.finish (.b s p)
    rw [← hc] at h1 h2
    exact (eq_sub_of_add_eq' h2).trans (congrArg _ h1)
  have h2 := hφ.eq_mul_exp (Chord.ofReebChord c).norm_start c.length_pos h1
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_zero, mul_one, add_zero,
    zero_add] at h3 h4
  have h5 := (hP.isPlaced s).re_le g hg
  simp only [widePlace_re, widePlace_im, sub_sub_sub_cancel_right] at h5
  have hl : 0 < c.length / ε := div_pos c.length_pos hε
  have h6 (i j : Fin n) (x : ℝ) : |r i x - r j x| ≤ 2 * D ∧ |z i x - z j x| ≤ 2 * D :=
    ⟨(abs_sub _ _).trans (by linarith [(hD i x).1, (hD j x).1]),
      (abs_sub _ _).trans (by linarith [(hD i x).2, (hD j x).2])⟩
  rw [mul_comm ε, ← eq_div_iff hε.ne', mul_div_right_comm] at h3 h4
  constructor
  · rintro rfl
    exact neg_cos_lt hl h3 h4 (h6 _ _ _).1 (h6 _ _ _).2 hκ hn fun h => one_half_pos.trans_le (h5 h)
  · rintro rfl
    rw [← neg_lt_neg_iff, ← Real.cos_add_pi φ]
    refine neg_cos_lt hl (by rw [Real.cos_add_pi, mul_neg, ← h3, neg_sub]; rfl)
      (by rw [Real.sin_add_pi, mul_neg, ← h4, neg_sub]; rfl) (h6 _ _ _).1 (h6 _ _ _).2 hκ hn
      fun h => one_half_pos.trans_le (h5 h)

/-- The short chord `p` at the narrow slice before the step `s`, or after it, as a word. -/
def AxisNames.shortWord {A₀ A₁ B₀ B₁ C₁ C₂ : Type} (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂)
    (C : AxisChoice n m) (β : Blocks n) (q : ℕ) (s : ZMod (2 * m)) (p : OffDiag (Fin n)) :
    Bool → ChordWord A₀
  | false => chordLetter (N.short (s, p))
  | true => Monoid.Coprod.inl (C.passage s p.1.1) *
      chordLetter (N.short (s + 1, pairMap (β.renumber q s) p)) *
        Monoid.Coprod.inl (C.passage s p.1.2)⁻¹

namespace AxisKnot

open Classical in
/-- One for a chord whose covector goes down at its end, and zero for the others. -/
def down (A : AxisKnot n m) (x : SlicedChord n m) : ℤ :=
  if A.angle (A.framing ((A.name x).toLinkChord 0)).left < 0 then 1 else 0

/-- The word of a strip with these classes. -/
private theorem strip_word {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
    {K : SpaceKnot} {p₀ : Space} {S : LinkCoordinates K p₀} {Θ : (Fin 3 → ℝ) → ℝ}
    {f : ZMod (2 * m) → OffDiag (Fin n) → S.FramedChord} {σ : ZMod (2 * m) → Fin n → ℤˣ}
    {β : Blocks n} {s : ZMod (2 * m)} {p : OffDiag (Fin n)} {v : Bool}
    {o : ZMod (2 * m) × OffDiag (Fin n)} (h : SlicedChord.a o.1 o.2 = β.short q s (p, v))
    {a : Fin 2 → Fin 3 → ℤ} {d e : ℤ} (h0 : a 0 0 = if v ∧ s = 1 ∧ p.1.1.val = 0 then 1 else 0)
    (h1 : a 1 0 = -if v ∧ s = 1 ∧ p.1.2.val = 0 then 1 else 0) (h2 : a 0 1 = β.exponent * a 0 0 + d)
    (h3 : a 1 1 = β.exponent * a 1 0 + e) :
    Monoid.Coprod.inl (ofAdd (a 0 0, a 0 1)) *
        (Monoid.Coprod.inr (FreeMonoid.of (N.short o)) * Monoid.Coprod.inl (ofAdd (a 1 0, a 1 1))) =
      Monoid.Coprod.inl (ofAdd (0, d)) * N.shortWord (axisChoice β Θ f σ) β q s p v *
        Monoid.Coprod.inl (ofAdd (0, e)) := by
  have h4 : ofAdd (a 0 0, a 0 1) = ofAdd (0, d) *
      if v ∧ s = 1 ∧ p.1.1.val = 0 then ofAdd (1, β.exponent) else 1 := by
    rw [h2, h0]
    split_ifs
    · simp [← ofAdd_add, add_comm]
    · simp
  have h5 : ofAdd (a 1 0, a 1 1) =
      (if v ∧ s = 1 ∧ p.1.2.val = 0 then ofAdd (1, β.exponent) else 1)⁻¹ * ofAdd (0, e) := by
    rw [h3, h1]
    split_ifs
    · simp [← ofAdd_add, ← ofAdd_neg]
    · simp
  rw [h4, h5]
  cases v with
  | false =>
    obtain rfl : o = (s, p) := by simpa [Blocks.short, Prod.ext_iff] using h
    simp [AxisNames.shortWord, chordLetter, mul_assoc]
  | true =>
    obtain rfl : o = (s + 1, pairMap (β.renumber q s) p) := by
      simpa [Blocks.short, Prod.ext_iff] using h
    simp only [AxisNames.shortWord, chordLetter, axisChoice, map_mul, mul_assoc, true_and]

/-- **The words of buildings over short chords.**  They are those of the strips to the same chord at
the narrow slices beside it, and words with at least two shorter chords. -/
theorem eventually_shortWord (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ β : Blocks n, β.length = M →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (A : AxisKnot n (M * q)) (hA : A.IsThin β q δ b c ε), β.IsClosed M →
      ∀ σ s p, ∃ d : Bool → ℤ, (∀ g, β.letter q s = some g → p = outward g → d = 0) ∧
        (∀ g, β.letter q s = some g → p = inward g →
          ∀ v, d v = A.down (.b s p) - A.down (β.short q s (p, v))) ∧
        ∀ (k : ℕ) (o : Fin k → ZMod (2 * (M * q)) × OffDiag (Fin n)) (a : Fin (k + 1) → Fin 3 → ℤ),
          IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
            (A.coordinates.IsDiscClass modelStructure
              fun c => A.framing (c.toReebChord.toLinkChord 0)) (.ofReebChord (A.name (.b s p)))
            (arcWord (wordClass _) a
              fun i => (chordLetter (.ofReebChord (A.name (.a (o i).1 (o i).2))), 1)) →
          (∃ v, alternatingWord (fun j => ofAdd (a j 0, a j 1)) (fun i => hA.names.short (o i)) =
            .inl (ofAdd (0, d v)) * hA.names.shortWord (A.choice β σ) β q s p v *
              .inl (ofAdd (0, A.down (.b s p) - A.down (β.short q s (p, v)) - d v))) ∨
          (∀ g, β.letter q s = some g → p ≠ outward g ∧ p ≠ inward g) ∧ 2 ≤ k ∧
            ∀ i, ∃ o' v, (A.name (.b s o')).length < (A.name (.b s p)).length ∧
              SlicedChord.a (o i).1 (o i).2 = β.short q s (o', v) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · exact .of_forall fun q β _ => .of_forall fun ε A hA => absurd hA.pos (lt_irrefl 0)
  obtain ⟨D, g₀, hg₀, hstrands⟩ := Blocks.exists_strands n hM hδ b c
  obtain ⟨κ, hκ, hκ1, hκD⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 4 * D * κ ≤ 1 / (8 * n) := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨1 / (8 * n) / (4 * |D| + 1), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg D]
    · rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      gcongr
      linarith [le_abs_self D]
  obtain ⟨η, hη, hslow⟩ := exists_margin_of_slow_building n (D := D) hg₀ (half_pos hκ)
  filter_upwards [hstrands η hη, Blocks.eventually_words_add n hM hδ b c, eventually_gt_atTop 2]
    with q hq hwords hq2 β hβM
  by_cases hsl : IsSliced (M * q) (β.slot M) (ripple (M * q) b (b ^ 2) (β.radius δ))
    (ripple (M * q) b 0 fun i θ => β.height δ i θ + c)
  swap
  · exact .of_forall fun ε A hA => absurd (hβM ▸ hA.isSliced) hsl
  obtain rfl : β.length = M := hβM
  have hm0 : 1 < β.length * q := by nlinarith
  have hm0' : 0 < β.length * q := by omega
  obtain ⟨hD, hgap, hη', hP, -⟩ := hq β _ _ rfl rfl rfl
  obtain ⟨C, -, htame⟩ := hsl.exists_isTame hm0'
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hk₁ (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  filter_upwards [self_mem_nhdsWithin, hwords β _ _ rfl rfl rfl hsl hk hk₀ hk₁,
    IsTame.eventually_building_turns (n := n) hm0' C hk hk₀ hk₁, hslow hm0' C hk hk₀ hk₁,
    Blocks.eventually_hasEnds (β := β) (q := q) hm0' C one_pos]
    with ε (hε : 0 < ε) hwords hturn hslow hends A hA hβ σ s p
  -- the framed chords and their angles
  let F (c : Chord (conormalCone A.knot)) : A.coordinates.FramedChord :=
    A.framing (c.toReebChord.toLinkChord 0)
  have hF (c) : (F c).IsOver (stripCylinder (c, false)) := (hA.isChordFraming _).2.1
  let L (x : SlicedChord n (β.length * q)) : Fin 3 → ℝ := (F (.ofReebChord (A.name x))).left
  let R (x : SlicedChord n (β.length * q)) : Fin 3 → ℝ := (F (.ofReebChord (A.name x))).right
  have hpure (x) : ((A.name x).toLinkChord 0).IsPure := (A.name x).isPure_toLinkChord
  have hL (x) := hA.isAxisFraming.left_mem _ (hpure x).2
  have hR (x) := hA.isAxisFraming.right_mem _ (hpure x).1
  change ∀ x, _ ∧ A.angle (L x) ∈ _ at hL
  change ∀ x, _ ∧ A.angle (R x) ∈ _ at hR
  replace hends := hends htame _ _ _ hA.knot_eq _ hA.isNaming _ _ hA.continuous_angle hA.hasAngle F
    hF
  have h0 : turns 0 = 0 := by
    funext i
    simp [turns]
  have hends' (x) := hends x 0 0
  simp only [h0, add_zero] at hends'
  change ∀ x, β.HasEnds q ⟨0, hA.pos⟩ _ _ ε 1 A.name x (n * R x 0) (n * L x 0) (A.angle (R x))
    (A.angle (L x)) at hends'
  have hLR (x) (hx : ¬ x.IsLong) : A.angle (R x) = A.angle (L x) + 2 * Real.pi * A.down x := by
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ((hends' x).joins.coe_eq hx)
    have h1 := hA.isAxisFraming.right_eq hA.hasAngle hA.isEndCoordinates hA.isChordFraming (hpure x)
      (hk.trans (mul_comm _ _))
    refine h1.trans (congrArg _ ?_)
    rw [down]
    split_ifs <;> simp
  obtain ⟨hj, hj'⟩ := (hends' (.b s p)).joins
  have hcos (g) (hg : β.letter q s = some g) := hP.cos_lt hε hA.isNaming hD ⟨hκ.le, hκ1⟩ hκD hg
    ((hends' (.b s p)).angle.congr (t := wideAngle s) (by
      obtain ⟨k, hk, -⟩ := hj'
      exact ⟨k, by rw [hk]; ring⟩))
  -- the neighbours of the chord
  let u : ℝ := Real.pi / (2 * (β.length * q : ℕ))
  have hu : 0 < u := by positivity
  have hnum (v : Bool) : ∃ g : ℝ, |g| = u ∧ (0 < g ↔ v) ∧
      β.HasNumber q ⟨0, hA.pos⟩ (n * L (β.short q s (p, v)) 0) s g p.1.1 ∧
        β.HasNumber q ⟨0, hA.pos⟩ (n * R (β.short q s (p, v)) 0) s g p.1.2 := by
    cases v with
    | false =>
      obtain ⟨h1, h2⟩ := (hends' (.a s p)).joins
      exact ⟨-u, by rw [abs_neg, abs_of_pos hu], by simpa using hu.le, h2, h1⟩
    | true =>
      obtain ⟨h1, h2⟩ := (hends' (.a (s + 1) (pairMap (β.renumber q s) p))).joins
      have h3 : -u = u - Real.pi / (β.length * q : ℕ) := by
        simp only [u]
        field_simp
        norm_num
      refine ⟨u, abs_of_pos hu, by simpa using hu, ?_, ?_⟩ <;>
        rw [← Blocks.HasNumber.next rfl hm0', ← h3]
      exacts [h2, h1]
  classical
  let d (v : Bool) : ℤ := if ∃ g, β.letter q s = some g ∧ p = outward g then 0 else
    if ∃ g, β.letter q s = some g ∧ p = inward g then
      A.down (.b s p) - A.down (β.short q s (p, v)) else
      round ((A.angle (L (β.short q s (p, v))) - A.angle (L (.b s p))) / (2 * Real.pi))
  have hstrip (v : Bool) (a : Fin 2 → Fin 3 → ℤ)
      (h1 : |n * (L (β.short q s (p, v)) + turns (a 0)) 0 - n * L (.b s p) 0| ≤ u)
      (h2 : n * (L (β.short q s (p, v)) + turns (a 0)) 0 - n * L (.b s p) 0 +
        (n * (R (.b s p) + turns (a 1)) 0 - n * R (β.short q s (p, v)) 0) = 0)
      (h3 : |A.angle (L (β.short q s (p, v)) + turns (a 0)) - A.angle (L (.b s p))| < κ / 2)
      (h4 : |A.angle (L (β.short q s (p, v)) + turns (a 0)) - A.angle (L (.b s p)) +
        (A.angle (R (.b s p) + turns (a 1)) - A.angle (R (β.short q s (p, v))))| < κ / 2) :
      (a 0 0 = if v ∧ s = 1 ∧ p.1.1.val = 0 then 1 else 0) ∧
        (a 1 0 = -if v ∧ s = 1 ∧ p.1.2.val = 0 then 1 else 0) ∧
        a 0 1 = β.loopClass 1 * a 0 0 + d v ∧ a 1 1 = β.loopClass 1 * a 1 0 +
          (A.down (.b s p) - A.down (β.short q s (p, v)) - d v) := by
    obtain ⟨g, hg, hg', hl, hr⟩ := hnum v
    have hcut : ∀ w ∈ ({L (.b s p), R (.b s p), L (β.short q s (p, v)), R (β.short q s (p, v))} :
        Set (Fin 3 → ℝ)), n * w 0 ∈ Ico (9 * Real.pi / (4 * (β.length * q : ℕ)))
          (9 * Real.pi / (4 * (β.length * q : ℕ)) + 2 * Real.pi * n) := by
      rintro w (rfl | rfl | rfl | rfl)
      exacts [(hL _).1, (hR _).1, (hL _).1, (hR _).1]
    obtain ⟨h5, h6⟩ := strip_classes hβ.sameCycle rfl hm0 (by omega) hg hcut hj' hj hl hr h1 h2
    simp only [hg'] at h5 h6
    have h7 : A.angle (R (β.short q s (p, v))) =
        A.angle (L (β.short q s (p, v))) + 2 * Real.pi * A.down (β.short q s (p, v)) :=
      hLR _ (by cases v <;> exact id)
    have h8 := hLR (.b s p) id
    rw [hA.angle_add_turns] at h3
    rw [hA.angle_add_turns, hA.angle_add_turns] at h4
    have hpi := Real.pi_gt_three
    have h9 : a 0 1 - β.loopClass 1 * a 0 0 + (a 1 1 - β.loopClass 1 * a 1 0) =
        A.down (.b s p) - A.down (β.short q s (p, v)) := by
      rw [← sub_eq_zero, ← Int.abs_lt_one_iff, ← Int.cast_lt (R := ℝ), Int.cast_abs]
      refine lt_of_mul_lt_mul_left ?_ Real.two_pi_pos.le
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos, ← abs_neg]
      refine lt_of_eq_of_lt (congrArg _ ?_) (h4.trans ?_)
      · push_cast
        linarith
      · norm_num
        linarith
    have h10 : a 0 1 - β.loopClass 1 * a 0 0 = d v := by
      have h11 : |A.angle (L (β.short q s (p, v))) - A.angle (L (.b s p)) -
          2 * Real.pi * (a 0 1 - β.loopClass 1 * a 0 0 : ℤ)| < κ / 2 := by
        convert h3 using 2
        push_cast
        ring
      simp only [d]
      split_ifs with h12 h12
      · obtain ⟨g, hg, hp⟩ := h12
        refine eq_zero_of_cos_lt (t := -Real.pi) ?_ ?_ (by linarith) (h11.trans (half_lt_self hκ))
          ?_
        · convert (hL (β.short q s (p, v))).2 using 2
          ring
        · convert (hL (.b s p)).2 using 2
          ring
        · rw [sub_neg_eq_add, Real.cos_add_pi]
          linarith [(hcos g hg).1 hp]
      · obtain ⟨g, hg, hp⟩ := h12
        rw [← sub_eq_zero, ← h9, sub_add_cancel_left]
        refine eq_zero_of_cos_lt (a := A.angle (R (β.short q s (p, v)))) (b := A.angle (R (.b s p)))
          (t := 0) ?_ ?_ (by linarith) (κ := κ) ?_ ?_
        · simpa using (hR _).2
        · simpa using (hR _).2
        · rw [abs_lt] at h3 h4 ⊢
          push_cast
          constructor <;> linarith
        · rw [sub_zero, h8, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
          exact (hcos g hg).2 hp
      · refine (round_eq_iff.2 ?_).symm
        rw [abs_lt] at h11
        constructor
        · rw [le_div_iff₀ Real.two_pi_pos]
          nlinarith
        · rw [div_lt_iff₀ Real.two_pi_pos]
          nlinarith
    exact ⟨h5, h6, by linarith, by linarith⟩
  refine ⟨d, fun g hg hp => funext fun v => if_pos ⟨g, hg, hp⟩, fun g hg hp v =>
    (if_neg ?_).trans (if_pos ⟨g, hg, hp⟩), fun k o a hw => ?_⟩
  · rintro ⟨g', hg', hp'⟩
    obtain rfl := Option.some.inj (hg.symm.trans hg')
    exact outer_ne_inner g (congrArg (fun p => p.1.1) (hp'.symm.trans hp))
  have hshort : (Chord.ofReebChord (A.name (.b s p))).length < 1 := ((hends' (.b s p)).short id).1
  obtain ⟨-, -, hflat⟩ := (hwords _ _ _ hA.knot_eq _ hA.isNaming _ _ hA.continuous_angle
    hA.hasAngle F hF (.b s p) k (fun i => .a (o i).1 (o i).2) a hw).1 fun h => h.elim
  obtain ⟨-, hsum, hpart, -⟩ := (hturn htame _ _ _ hA.knot_eq _ _ hA.continuous_angle hA.hasAngle F
    hF _ k _ a hw _ _ rfl rfl).1 (.inl hshort)
  replace hslow := hslow htame hD hgap hη' _ _ _ hA.knot_eq _ _ hA.continuous_angle hA.hasAngle F
    hF _ k _ a hw _ _ rfl rfl (.inl hshort)
  obtain ⟨v, hv⟩ | ⟨h1, h2, h3⟩ := hflat.eq_or_exists fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact ⟨_, _, rfl⟩
  · obtain rfl : k = 1 := by simpa using congrArg List.length hv
    obtain ⟨o, rfl⟩ : ∃ x, o = fun _ => x := ⟨o 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
    have h1 : SlicedChord.a o.1 o.2 = β.short q s (p, v) := by simpa using hv
    have h2 := hpart 0
    have h3 := hslow 0
    have h4 := hslow 1
    rw [show Finset.Iic (0 : Fin 2) = {0} from rfl, Finset.sum_singleton] at h2 h3
    rw [show Finset.Iic (1 : Fin 2) = Finset.univ from rfl, Fin.sum_univ_two] at h4
    rw [Fin.sum_univ_two] at hsum
    simp only [mul_sub, h1] at h2 h3 h4 hsum
    obtain ⟨h5, h6, h7, h8⟩ := hstrip v a h2 hsum h3 h4
    have h9 : β.loopClass 1 = β.exponent := Braid.BraidGroup.toAdd_exponentSum_mk _
    refine .inl ⟨v, ?_⟩
    rw [alternatingWord, List.ofFn_succ, List.ofFn_zero, List.prod_singleton]
    rw [h9] at h7 h8
    exact strip_word h1 h5 h6 h7 h8
  · refine .inr ⟨h1, by simpa using h2, fun i => ?_⟩
    obtain ⟨o', v, h4, h5⟩ := h3 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    exact ⟨o', v, h4, h5⟩

end AxisKnot

end KnotContact.Thin

end
