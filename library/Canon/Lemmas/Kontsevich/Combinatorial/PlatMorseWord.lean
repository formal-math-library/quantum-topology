/-
The diagram of the link of a plat word reads as the slabs of the plat.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.PictureLevels
import Canon.Lemmas.Kontsevich.Combinatorial.PlatLevels
import Canon.Lemmas.Kontsevich.Combinatorial.PlatSlabs

/-!
# The diagram of the link of a plat word

A Morse link presented by the picture of the datum of a plat word `W` on real places is isotopic
to the link of a tangle without arcs whose diagram, projected along the imaginary axis, reads as
the slabs `Kontsevich.Plat.platSlabs W`.

## Main statements

* `Kontsevich.Plat.picture_isMorseWord`.
-/

open Set Filter Topology Braid StrandChord.Plat Kontsevich.LinkInvariance Autonomous.WordCat

noncomputable section

namespace Kontsevich

namespace Plat

variable {n k : ℕ} {x : Fin (2 * n) → ℝ} {δ : Fin (2 * n - 1) → ℝ}
  {W : List (Fin (2 * n - 1) × Bool)} {f : Fin k → Fin n} {g : Fin n → Fin k} {L : Link3 k}
  {T : TangleB 0 k} {A B C : ℝ}

/-- The slabs of the letters, read upwards, letter by letter. -/
theorem forall₂_letterSlabs {R : ℝ → Slab TangleB.RibbonCat.sig → Prop}
    (W : List (Fin (2 * n - 1) × Bool)) (zl : ℕ → ℝ)
    (h : ∀ i (hi : i < W.length), R (zl i) (letterSlab (strandSigns (W.drop (i + 1))) W[i])) :
    List.Forall₂ R ((List.range W.length).reverse.map zl) (letterSlabs W) := by
  induction W generalizing zl with
  | nil => exact List.Forall₂.nil
  | cons a W ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.reverse_cons, List.map_append,
      letterSlabs, List.map_singleton, ← List.map_reverse, List.map_map]
    refine List.rel_append (ih (zl ∘ Nat.succ) fun i hi => ?_) (List.Forall₂.cons ?_ .nil)
    · exact h (i + 1) (Nat.succ_lt_succ hi)
    · exact h 0 (Nat.zero_lt_succ _)

/-- A tip of the picture is at the height `2 + s` or `-(2 + s)` of a pair `s`. -/
theorem picture_tipLevel (e : Fin (2 * n)) :
    ((wordDatum x δ W).picture f g).tipLevel e =
      if isUp e then (2 : ℝ) + ((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ)
      else -(2 + (((slot e : Fin n) : ℕ) : ℝ)) :=
  rfl

/-- The heights at which an edge of the picture is alive. -/
theorem picture_alive (e : Fin (2 * n)) (t : ℝ) :
    ((wordDatum x δ W).picture f g).Alive e t ↔
      -(2 + (((slot e : Fin n) : ℕ) : ℝ)) < t ∧
        t < 2 + ((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ) :=
  Iff.rfl

/-- Every edge is alive between the heights `-1` and `1`. -/
theorem picture_alive_of_abs_le (e : Fin (2 * n)) {t : ℝ} (ht : |t| ≤ 1) :
    ((wordDatum x δ W).picture f g).Alive e t := by
  obtain ⟨h0, h1⟩ := abs_le.1 ht
  constructor
  · show -(2 + (((slot e : Fin n) : ℕ) : ℝ)) < t
    linarith [Nat.cast_nonneg (α := ℝ) ((slot e : Fin n) : ℕ)]
  · show t < 2 + (((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ) : ℝ)
    linarith [Nat.cast_nonneg (α := ℝ) ((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ)]

/-- No tip is between the heights `-1` and `1`. -/
theorem picture_tipLevel_ne (e : Fin (2 * n)) {t : ℝ} (ht : |t| ≤ 1) :
    ((wordDatum x δ W).picture f g).tipLevel e ≠ t := by
  obtain ⟨h0, h1⟩ := abs_le.1 ht
  rw [picture_tipLevel]
  intro he
  split_ifs at he with hb
  · linarith [Nat.cast_nonneg (α := ℝ) ((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ)]
  · linarith [Nat.cast_nonneg (α := ℝ) ((slot e : Fin n) : ℕ)]

section Items

variable (h : IsAdmissible x δ) (hW : IsPlatWord W)
  (hB : ((wordDatum x δ W).picture f g).IsBoxOf L T A B C)

include hW in
/-- Different edges end at different heights. -/
theorem picture_tipLevel_injective :
    Function.Injective ((wordDatum x δ W).picture f g).tipLevel := by
  intro e e' he
  change Fin (2 * n) at e e'
  have hτ : ∀ a, ((wordDatum x δ W).τ a).val % 2 = a.val % 2 := hW
  rw [picture_tipLevel, picture_tipLevel] at he
  have h0 := fun q : Fin n => Nat.cast_nonneg (α := ℝ) (q : ℕ)
  cases hb : isUp e <;> cases hb' : isUp e' <;> simp only [hb, hb'] at he
  · have hs : slot e = slot e' := Fin.ext (by exact_mod_cast (by simpa using he : _))
    simp only [isUp, decide_eq_false_iff_not] at hb hb'
    rw [← odd_slot (a := e) (by omega), ← odd_slot (a := e') (by omega), hs]
  · simp at he
    linarith [h0 (slot e), h0 (slot ((wordDatum x δ W).τ e'))]
  · simp at he
    linarith [h0 (slot ((wordDatum x δ W).τ e)), h0 (slot e')]
  · have hs : slot ((wordDatum x δ W).τ e) = slot ((wordDatum x δ W).τ e') :=
      Fin.ext (by exact_mod_cast (by simpa using he : _))
    simp only [isUp, decide_eq_true_eq] at hb hb'
    refine (wordDatum x δ W).τ.injective ?_
    rw [← even_slot (a := (wordDatum x δ W).τ e) (by rw [hτ]; exact hb),
      ← even_slot (a := (wordDatum x δ W).τ e') (by rw [hτ]; exact hb'), hs]

include h hW hB

/-- **The regular levels.** At a height that is neither a tip nor the middle of a letter the
edges alive have different real parts. -/
theorem picture_exists_isLevelWord {t : ℝ}
    (htip : ∀ e, ((wordDatum x δ W).picture f g).tipLevel e ≠ t)
    (hmid : ∀ i < W.length, t ≠ 1 - (2 * i + 1) / W.length) :
    ∃ l, T.IsLevelWord 0 T.width (t + B) l := by
  refine hB.exists_isLevelWord htip fun e e' he he' hre => ?_
  change Fin (2 * n) at e e'
  change ((wordDatum x δ W).pos e t).re = ((wordDatum x δ W).pos e' t).re at hre
  rw [picture_alive] at he he'
  rcases le_or_gt 1 t with ht | ht
  · rw [wordDatum_pos_of_one_le x δ W e ht, wordDatum_pos_of_one_le x δ W e' ht] at hre
    refine (wordDatum x δ W).τ.injective ?_
    rcases lt_trichotomy ((wordDatum x δ W).τ e) ((wordDatum x δ W).τ e') with hlt | heq | hlt
    · exact absurd hre (legPos_re_lt h.strictMono hlt
        fun hs => ⟨by rw [hs], by linarith [he.2]⟩).ne
    · exact heq
    · exact absurd hre.symm (legPos_re_lt h.strictMono hlt
        fun hs => ⟨by rw [hs], by linarith [he'.2]⟩).ne
  rcases le_or_gt t (-1) with ht' | ht'
  · rw [wordDatum_pos_of_le_neg_one x δ W e ht', wordDatum_pos_of_le_neg_one x δ W e' ht'] at hre
    rcases lt_trichotomy e e' with hlt | heq | hlt
    · exact absurd hre (legPos_re_lt h.strictMono hlt
        fun hs => ⟨by rw [hs], by linarith [he.1]⟩).ne
    · exact heq
    · exact absurd hre.symm (legPos_re_lt h.strictMono hlt
        fun hs => ⟨by rw [hs], by linarith [he'.1]⟩).ne
  have habs : |t| < 1 := abs_lt.2 ⟨ht', ht⟩
  rcases Nat.eq_zero_or_pos W.length with hlen | hlen
  · obtain rfl := List.length_eq_zero_iff.1 hlen
    rw [wordDatum_pos_of_abs_le x δ [] e habs.le, wordDatum_pos_of_abs_le x δ [] e' habs.le,
      wordPath, wordPath, wordStrand_nil, wordStrand_nil, Complex.ofReal_re,
      Complex.ofReal_re] at hre
    exact (BraidGroup.toPerm _ _).injective (h.strictMono.injective hre)
  obtain ⟨i, hi, h0, h1⟩ := exists_letterDepth_mem hlen habs
  have hne : letterDepth W.length i t ≠ 1 / 2 := by
    intro hd
    refine hmid i hi ?_
    have hℓ : (W.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hlen.ne'
    rw [letterDepth] at hd
    field_simp
    linarith
  obtain ⟨q, rfl⟩ := (strandPerm (W.drop (i + 1))).surjective e
  obtain ⟨q', rfl⟩ := (strandPerm (W.drop (i + 1))).surjective e'
  rw [wordDatum_pos_letter x δ W hi q h0 h1, wordDatum_pos_letter x δ W hi q' h0 h1] at hre
  exact congrArg _
    ((BraidGroup.adjSwap (2 * n) W[i].1).injective (h.letterMove_re_injective W[i] hne hre))

omit hW in
/-- **The level of a letter** carries one crossing. -/
theorem picture_isLayerAt_letter {i : ℕ} (hi : i < W.length) :
    T.IsLayerAt 0 T.width (1 - (2 * i + 1) / W.length + B)
      (letterSlab (strandSigns (W.drop (i + 1))) W[i]) := by
  set t₀ : ℝ := 1 - (2 * i + 1) / W.length with ht₀
  have hmid : letterDepth W.length i t₀ = 1 / 2 := letterDepth_middle (by omega) i
  have habs : |t₀| ≤ 1 :=
    abs_le_one_of_letterDepth hi (by rw [hmid]; norm_num) (by rw [hmid]; norm_num)
  set a := W[i] with ha
  set σ := strandPerm (W.drop (i + 1)) with hσ
  have hp : a.1.val + 1 < 2 * n := by omega
  have hδ := h.pos a.1
  have hg := h.slide_pos a.1
  set r : ℝ := x ⟨a.1.val + 1, hp⟩ - δ a.1 with hr
  have hpos : ∀ q, (wordDatum x δ W).pos (σ q) t₀ =
      letterMove x δ a (BraidGroup.adjSwap (2 * n) a.1 q) (1 / 2) := by
    intro q
    rw [wordDatum_pos_letter x δ W hi q (by rw [hmid]; norm_num) (by rw [hmid]; norm_num), hmid]
  have hother : ∀ q : Fin (2 * n), q.val ≠ a.1.val → q.val ≠ a.1.val + 1 →
      ((wordDatum x δ W).pos (σ q) t₀).re = x q := by
    intro q h1 h2
    have hswap : BraidGroup.adjSwap (2 * n) a.1 q = q := Fin.ext (adjSwap_val_other a.1 h1 h2)
    rw [hpos, hswap, letterMove_other x δ a h1 h2, Complex.ofReal_re]
  have hxp : x ⟨a.1.val, by omega⟩ < r := by
    have := base_succ_eq_add_slideLength x δ a.1
    rw [hr]
    linarith
  have hlt : ∀ q : Fin (2 * n), q.val < a.1.val → ((wordDatum x δ W).pos (σ q) t₀).re < r := by
    intro q hq
    rw [hother q (by omega) (by omega)]
    exact (h.strictMono (Fin.lt_def.2 hq)).trans hxp
  have hgt : ∀ q : Fin (2 * n), a.1.val + 1 < q.val →
      r < ((wordDatum x δ W).pos (σ q) t₀).re := by
    intro q hq
    rw [hother q (by omega) (by omega)]
    have : x ⟨a.1.val + 1, hp⟩ < x q := h.strictMono (Fin.lt_def.2 hq)
    rw [hr]
    linarith
  set ql : Fin (2 * n) := ⟨a.1.val, by omega⟩ with hql
  set qr : Fin (2 * n) := ⟨a.1.val + 1, hp⟩ with hqr
  have hleft : (wordDatum x δ W).pos (σ ql) t₀ =
      ⟨r, -(bif a.2 then δ a.1 else -δ a.1)⟩ := by
    rw [hpos, letterMove_half a (Or.inr (adjSwap_val_left a.1 rfl)),
      if_neg (by rw [adjSwap_val_left a.1 rfl]; omega), neg_one_mul]
  have hright : (wordDatum x δ W).pos (σ qr) t₀ = ⟨r, bif a.2 then δ a.1 else -δ a.1⟩ := by
    rw [hpos, letterMove_half a (Or.inl (adjSwap_val_right a.1 rfl)),
      if_pos (adjSwap_val_right a.1 rfl), one_mul]
  have hmem := hB.mem_openBox (e := σ ql) (picture_alive_of_abs_le _ habs)
  have hrA : 0 < r + A ∧ r + A < T.width := by
    have h0 := hmem.1
    have h1 := hmem.2.1
    simp only [LinkPicture.boxPoint, Datum.picture, hleft] at h0 h1
    exact ⟨h0, h1⟩
  have hbox : ∀ q : Fin (2 * n), 0 < ((wordDatum x δ W).pos (σ q) t₀).re + A ∧
      ((wordDatum x δ W).pos (σ q) t₀).re + A < T.width := fun q =>
    ⟨(hB.mem_openBox (picture_alive_of_abs_le _ habs)).1,
      (hB.mem_openBox (picture_alive_of_abs_le _ habs)).2.1⟩
  have hlen : (strandSigns (W.drop (i + 1))).length = 2 * n := by simp [strandSigns]
  have hget : ∀ (m : ℕ) (hm : m < 2 * n),
      (strandSigns (W.drop (i + 1))).getD m false = !isUp (σ ⟨m, hm⟩) := by
    intro m hm
    rw [← List.getElem_eq_getD (h := by rw [hlen]; exact hm)]
    simp [strandSigns, platSign, hσ]
  refine ⟨T.isClearLevel_zero_width _, r + A, hrA.1, hrA.2, ?_, ?_, ?_⟩
  · -- the crossing
    show T.IsCross (r + A, t₀ + B) a.2 ((strandSigns (W.drop (i + 1))).getD a.1 false)
      ((strandSigns (W.drop (i + 1))).getD (a.1 + 1) false)
    rw [hget a.1.val (by omega), hget (a.1.val + 1) hp]
    refine hB.isCross (e := σ ql) (e' := σ qr) (picture_alive_of_abs_le _ habs)
      (picture_alive_of_abs_le _ habs) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show ((wordDatum x δ W).pos (σ ql) t₀).re = r
      rw [hleft]
    · show ((wordDatum x δ W).pos (σ qr) t₀).re = r
      rw [hright]
    · show ((wordDatum x δ W).pos (σ ql) t₀).im ≠ ((wordDatum x δ W).pos (σ qr) t₀).im
      rw [hleft, hright]
      cases a.2 <;> simp <;> intro hh <;> linarith
    · show (deriv ((wordDatum x δ W).pos (σ qr)) t₀).re <
        (deriv ((wordDatum x δ W).pos (σ ql)) t₀).re
      rw [hσ, ht₀, (hasDerivAt_wordDatum_pos_middle W hi (q := qr) (Or.inr rfl)).deriv,
        (hasDerivAt_wordDatum_pos_middle W hi (q := ql) (Or.inl rfl)).deriv, Complex.ofReal_re,
        Complex.ofReal_re, ← ha, if_pos rfl, if_neg (by simp [hqr])]
      have : (0 : ℝ) < W.length := by exact_mod_cast (show 0 < W.length by omega)
      have : 0 < 3 * Real.pi * δ a.1 * W.length := by positivity
      linarith
    · intro e _ he
      obtain ⟨q, rfl⟩ := σ.surjective e
      change ((wordDatum x δ W).pos (σ q) t₀).re = r at he
      rcases lt_trichotomy q.val a.1.val with hq | hq | hq
      · exact absurd he (hlt q hq).ne
      · exact Or.inl (congrArg σ (Fin.ext hq))
      · rcases (Nat.succ_le_of_lt hq).lt_or_eq with hq' | hq'
        · exact absurd he (hgt q hq').ne'
        · exact Or.inr (congrArg σ (Fin.ext hq'.symm))
    · exact fun e he => absurd he (picture_tipLevel_ne e habs)
    · show a.2 = true ↔
        ((wordDatum x δ W).pos (σ ql) t₀).im < ((wordDatum x δ W).pos (σ qr) t₀).im
      rw [hleft, hright]
      cases a.2 <;> simp <;> linarith
  · -- the strands on the left
    let es : List (Fin (2 * n)) :=
      List.ofFn fun q : Fin a.1.val => σ ⟨q, by omega⟩
    have hl : (strandSigns (W.drop (i + 1))).take a.1 =
        es.map fun e => !isUp e := by
      refine List.ext_getElem (by simp [es, hlen]; omega) fun m h1 h2 => ?_
      simp [es, strandSigns, platSign, hσ]
    show T.IsStrandWord 0 (r + A) (t₀ + B) ((strandSigns (W.drop (i + 1))).take a.1)
    rw [hl]
    refine hB.isStrandWord (fun e => ?_) ?_ fun e he => absurd he (picture_tipLevel_ne e habs)
    · change Fin (2 * n) at e
      refine Iff.trans (List.mem_ofFn (f := _)) ?_
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨picture_alive_of_abs_le _ habs, (hbox _).1,
          add_lt_add_left (hlt ⟨q, by omega⟩ q.isLt) A⟩
      · rintro ⟨-, -, he⟩
        obtain ⟨q, rfl⟩ := σ.surjective e
        refine ⟨⟨q.val, ?_⟩, rfl⟩
        by_contra hq
        change ((wordDatum x δ W).pos (σ q) t₀).re + A < r + A at he
        rcases Nat.lt_or_ge (a.1.val + 1) q.val with hq' | hq'
        · linarith [hgt q hq']
        · rcases (show q = ql ∨ q = qr by
            simp only [hql, hqr, Fin.ext_iff]; omega) with rfl | rfl
          · rw [hleft] at he; simp at he
          · rw [hright] at he; simp at he
    · refine List.pairwise_ofFn.2 fun q q' hqq => ?_
      show ((wordDatum x δ W).pos (σ _) t₀).re < ((wordDatum x δ W).pos (σ _) t₀).re
      have : (q : ℕ) < (q' : ℕ) := hqq
      rw [hother _ (by simp; omega) (by simp; omega), hother _ (by simp; omega) (by simp; omega)]
      exact h.strictMono (Fin.lt_def.2 this)
  · -- the strands on the right
    let es : List (Fin (2 * n)) :=
      List.ofFn fun q : Fin (2 * n - (a.1.val + 2)) => σ ⟨a.1.val + 2 + q, by omega⟩
    have hl : (strandSigns (W.drop (i + 1))).drop (a.1 + 2) =
        es.map fun e => !isUp e := by
      refine List.ext_getElem (by simp [es, hlen]) fun m h1 h2 => ?_
      simp [es, strandSigns, platSign, hσ]
    show T.IsStrandWord (r + A) T.width (t₀ + B) ((strandSigns (W.drop (i + 1))).drop (a.1 + 2))
    rw [hl]
    refine hB.isStrandWord (fun e => ?_) ?_ fun e he => absurd he (picture_tipLevel_ne e habs)
    · change Fin (2 * n) at e
      refine Iff.trans (List.mem_ofFn (f := _)) ?_
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨picture_alive_of_abs_le _ habs,
          add_lt_add_left (hgt ⟨a.1.val + 2 + q, by omega⟩ (by simp; omega)) A, (hbox _).2⟩
      · rintro ⟨-, he, -⟩
        obtain ⟨q, rfl⟩ := σ.surjective e
        change r + A < ((wordDatum x δ W).pos (σ q) t₀).re + A at he
        have hq : a.1.val + 2 ≤ q.val := by
          by_contra hq
          rcases Nat.lt_or_ge q.val a.1.val with hq' | hq'
          · linarith [hlt q hq']
          · rcases (show q = ql ∨ q = qr by
              simp only [hql, hqr, Fin.ext_iff]; omega) with rfl | rfl
            · rw [hleft] at he; simp at he
            · rw [hright] at he; simp at he
        exact ⟨⟨q.val - (a.1.val + 2), by omega⟩, congrArg σ (Fin.ext (by simp; omega))⟩
    · refine List.pairwise_ofFn.2 fun q q' hqq => ?_
      show ((wordDatum x δ W).pos (σ _) t₀).re < ((wordDatum x δ W).pos (σ _) t₀).re
      have : (q : ℕ) < (q' : ℕ) := hqq
      rw [hother _ (by simp; omega) (by simp; omega), hother _ (by simp; omega) (by simp; omega)]
      exact h.strictMono (Fin.lt_def.2 (by simp; omega))

/-- **The level of a cup** carries one minimum, to the left of the pairs after it. -/
theorem picture_isLayerAt_cup (s : Fin n) :
    T.IsLayerAt 0 T.width (-(2 + ((s : ℕ) : ℝ)) + B) (cupSlab (n - 1 - s)) := by
  set t₀ : ℝ := -(2 + ((s : ℕ) : ℝ)) with ht₀
  have ht : t₀ ≤ -1 := by
    rw [ht₀]
    linarith [Nat.cast_nonneg (α := ℝ) (s : ℕ)]
  let e₀ : Fin (2 * n) := StrandChord.Plat.odd s
  have htl : ((wordDatum x δ W).picture f g).tipLevel e₀ = t₀ := by
    rw [picture_tipLevel, isUp_odd, if_neg Bool.false_ne_true, slot_odd]
  set m : ℝ := (x (StrandChord.Plat.odd s) + x (StrandChord.Plat.even s)) / 2 with hm
  have hmid : ((wordDatum x δ W).pos e₀ t₀).re = m := by
    rw [wordDatum_pos_of_le_neg_one x δ W e₀ ht]
    simp only [e₀, slot_odd, ht₀, neg_add_cancel]
    rw [legPos_re_zero, partner_odd]
  have halive : ∀ e, ((wordDatum x δ W).picture f g).Alive e t₀ ↔ s < slot e := by
    intro e
    change Fin (2 * n) at e
    rw [picture_alive, ht₀, Fin.lt_def]
    have := Nat.cast_nonneg (α := ℝ) ((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ)
    have := Nat.cast_nonneg (α := ℝ) (s : ℕ)
    constructor
    · intro hh
      exact_mod_cast (show ((s : ℕ) : ℝ) < ((slot e : Fin n) : ℕ) by linarith [hh.1])
    · intro hh
      have hh' : ((s : ℕ) : ℝ) < ((slot e : Fin n) : ℕ) := by exact_mod_cast hh
      constructor <;> linarith
  have hright : ∀ e, s < slot e → m < ((wordDatum x δ W).pos e t₀).re := by
    intro e he
    rw [← hmid, wordDatum_pos_of_le_neg_one x δ W e ht,
      wordDatum_pos_of_le_neg_one x δ W e₀ ht]
    exact legPos_re_lt_of_slot_lt h.strictMono (by rw [slot_odd]; exact he) _ _
  have htb := hB.tip_mem_openBox e₀
  rw [htl] at htb
  refine ⟨T.isClearLevel_zero_width _, m + A, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hmid]; exact htb.1
  · rw [← hmid]; exact htb.2.1
  · show T.IsTurn (m + A, t₀ + B) false false
    have := hB.isTurn (e := e₀) (s := false) ⟨1, one_pos, fun u hu hu' => ?_⟩
      (fun e he => ?_) fun e he _ => picture_tipLevel_injective hW he
    · rw [htl] at this
      change T.IsTurn (((wordDatum x δ W).pos e₀ t₀).re + A, t₀ + B) (isUp e₀) false at this
      rwa [hmid, isUp_odd] at this
    · rw [htl] at hu' ⊢
      rw [picture_alive] at hu
      simp only [e₀, slot_odd] at hu
      have hu1 : u ≤ -1 := by
        rw [ht₀] at hu'
        linarith [(abs_lt.1 hu').2, Nat.cast_nonneg (α := ℝ) (s : ℕ)]
      change ((wordDatum x δ W).pos e₀ u).im = ((wordDatum x δ W).pos e₀ t₀).im ∧
        ((wordDatum x δ W).pos e₀ t₀).re < ((wordDatum x δ W).pos e₀ u).re
      constructor
      · rw [wordDatum_pos_of_le_neg_one x δ W e₀ hu1, wordDatum_pos_of_le_neg_one x δ W e₀ ht,
          legPos_im, legPos_im]
      · rw [hmid, wordDatum_pos_of_le_neg_one x δ W e₀ hu1, legPos_re]
        simp only [e₀, slot_odd, partner_odd]
        have hP := capProfile_pos (show 0 < u + (2 + ((s : ℕ) : ℝ)) by linarith [hu.1])
        have hx : x (StrandChord.Plat.even s) < x (StrandChord.Plat.odd s) :=
          h.strictMono (Fin.lt_def.2 (by simp))
        rw [hm]
        nlinarith
    · rw [htl] at he ⊢
      change ((wordDatum x δ W).pos e t₀).re ≠ ((wordDatum x δ W).pos e₀ t₀).re
      rw [hmid]
      exact (hright e ((halive e).1 he)).ne'
  · show T.IsStrandWord 0 (m + A) (t₀ + B) []
    refine hB.isStrandWord (es := []) (fun e => ⟨fun he => absurd he List.not_mem_nil, ?_⟩)
      List.Pairwise.nil fun e he => ?_
    · rintro ⟨he, -, he'⟩
      have := hright e ((halive e).1 he)
      change ((wordDatum x δ W).pos e t₀).re + A < m + A at he'
      linarith
    · obtain rfl := picture_tipLevel_injective hW (he.trans htl.symm)
      right
      show m + A ≤ ((wordDatum x δ W).pos e₀ t₀).re + A
      rw [hmid]
  · let es : List (Fin (2 * n)) :=
      List.ofFn fun i : Fin (2 * (n - 1 - s)) => ⟨2 * ((s : ℕ) + 1) + i, by omega⟩
    have hl : pairWord (n - 1 - s) = es.map fun e => !isUp e := by
      rw [← strandSigns_nil (n := n - 1 - s)]
      refine List.ext_getElem (by simp [es, strandSigns]) fun j h1 h2 => ?_
      simp only [es, strandSigns, List.getElem_map, List.getElem_ofFn, strandPerm_nil,
        Equiv.Perm.one_apply, platSign, isUp]
      congr 2
      simp
    show T.IsStrandWord (m + A) T.width (t₀ + B) (pairWord (n - 1 - s))
    rw [hl]
    refine hB.isStrandWord (fun e => ?_) ?_ fun e he => ?_
    · change Fin (2 * n) at e
      refine Iff.trans (List.mem_ofFn (f := _)) ?_
      constructor
      · rintro ⟨j, rfl⟩
        have hs : s < slot (⟨2 * ((s : ℕ) + 1) + j, by omega⟩ : Fin (2 * n)) := by
          rw [Fin.lt_def, val_slot]
          simp only
          omega
        exact ⟨(halive _).2 hs, add_lt_add_left (hright _ hs) A,
          (hB.mem_openBox ((halive _).2 hs)).2.1⟩
      · rintro ⟨he, -, -⟩
        have hs := (halive e).1 he
        change Fin (2 * n) at e
        rw [Fin.lt_def, val_slot] at hs
        exact ⟨⟨e.val - 2 * ((s : ℕ) + 1), by omega⟩, Fin.ext (by simp; omega)⟩
    · refine List.pairwise_ofFn.2 fun j j' hjj => ?_
      have hjj' : (j : ℕ) < (j' : ℕ) := hjj
      show ((wordDatum x δ W).pos _ t₀).re < ((wordDatum x δ W).pos _ t₀).re
      rw [wordDatum_pos_of_le_neg_one x δ W _ ht, wordDatum_pos_of_le_neg_one x δ W _ ht]
      refine legPos_re_lt h.strictMono (Fin.lt_def.2 (by simp; omega)) fun hs => ⟨by rw [hs], ?_⟩
      have hsj : ((s : ℕ) : ℝ) <
          ((slot (⟨2 * ((s : ℕ) + 1) + j, by omega⟩ : Fin (2 * n)) : Fin n) : ℕ) :=
        Nat.cast_lt.2 (by simp only [val_slot]; omega)
      rw [ht₀]
      linarith
    · obtain rfl := picture_tipLevel_injective hW (he.trans htl.symm)
      left
      show ((wordDatum x δ W).pos e₀ t₀).re + A ≤ m + A
      rw [hmid]

/-- **The level of a cap** carries one maximum, to the left of the pairs after it. -/
theorem picture_isLayerAt_cap (s : Fin n) :
    T.IsLayerAt 0 T.width (2 + ((s : ℕ) : ℝ) + B) (capSlab (n - 1 - s)) := by
  set t₀ : ℝ := 2 + ((s : ℕ) : ℝ) with ht₀
  have ht : 1 ≤ t₀ := by
    rw [ht₀]
    linarith [Nat.cast_nonneg (α := ℝ) (s : ℕ)]
  set τ := (wordDatum x δ W).τ with hτdef
  have hτ : ∀ a, (τ a).val % 2 = a.val % 2 := hW
  let e₀ : Fin (2 * n) := τ.symm (StrandChord.Plat.even s)
  have hup : isUp e₀ = true := by
    rw [← isUp_apply hτ, Equiv.apply_symm_apply, isUp_even]
  have htl : ((wordDatum x δ W).picture f g).tipLevel e₀ = t₀ := by
    rw [picture_tipLevel, hup, if_pos rfl, ← hτdef, Equiv.apply_symm_apply, slot_even]
  set m : ℝ := (x (StrandChord.Plat.even s) + x (StrandChord.Plat.odd s)) / 2 with hm
  have hmid : ((wordDatum x δ W).pos e₀ t₀).re = m := by
    rw [wordDatum_pos_of_one_le x δ W e₀ ht]
    simp only [e₀, ← hτdef, Equiv.apply_symm_apply, slot_even, ht₀, sub_self]
    rw [legPos_re_zero, partner_even]
  have halive : ∀ e, ((wordDatum x δ W).picture f g).Alive e t₀ ↔ s < slot (τ e) := by
    intro e
    change Fin (2 * n) at e
    rw [picture_alive, ht₀, Fin.lt_def]
    have := Nat.cast_nonneg (α := ℝ) ((slot e : Fin n) : ℕ)
    have := Nat.cast_nonneg (α := ℝ) (s : ℕ)
    constructor
    · intro hh
      exact_mod_cast (show ((s : ℕ) : ℝ) < ((slot (τ e) : Fin n) : ℕ) by linarith [hh.2])
    · intro hh
      have hh' : ((s : ℕ) : ℝ) < ((slot (τ e) : Fin n) : ℕ) := by exact_mod_cast hh
      constructor <;> linarith
  have hright : ∀ e, s < slot (τ e) → m < ((wordDatum x δ W).pos e t₀).re := by
    intro e he
    rw [← hmid, wordDatum_pos_of_one_le x δ W e ht, wordDatum_pos_of_one_le x δ W e₀ ht]
    refine legPos_re_lt_of_slot_lt h.strictMono ?_ _ _
    rw [← hτdef, Equiv.apply_symm_apply, slot_even]
    exact he
  have htb := hB.tip_mem_openBox e₀
  rw [htl] at htb
  refine ⟨T.isClearLevel_zero_width _, m + A, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hmid]; exact htb.1
  · rw [← hmid]; exact htb.2.1
  · show T.IsTurn (m + A, t₀ + B) true true
    have := hB.isTurn (e := e₀) (s := true) ⟨1, one_pos, fun u hu hu' => ?_⟩
      (fun e he => ?_) fun e he _ => picture_tipLevel_injective hW he
    · rw [htl] at this
      change T.IsTurn (((wordDatum x δ W).pos e₀ t₀).re + A, t₀ + B) (isUp e₀) true at this
      rwa [hmid, hup] at this
    · rw [htl] at hu' ⊢
      rw [picture_alive, ← hτdef] at hu
      simp only [e₀, Equiv.apply_symm_apply, slot_even] at hu
      have hu1 : 1 ≤ u := by
        rw [ht₀] at hu'
        linarith [(abs_lt.1 hu').1, Nat.cast_nonneg (α := ℝ) (s : ℕ)]
      change ((wordDatum x δ W).pos e₀ u).im = ((wordDatum x δ W).pos e₀ t₀).im ∧
        ((wordDatum x δ W).pos e₀ u).re < ((wordDatum x δ W).pos e₀ t₀).re
      constructor
      · rw [wordDatum_pos_of_one_le x δ W e₀ hu1, wordDatum_pos_of_one_le x δ W e₀ ht,
          legPos_im, legPos_im]
      · rw [hmid, wordDatum_pos_of_one_le x δ W e₀ hu1, legPos_re]
        simp only [e₀, ← hτdef, Equiv.apply_symm_apply, slot_even, partner_even]
        have hP := capProfile_pos (show 0 < 2 + ((s : ℕ) : ℝ) - u by linarith [hu.2])
        have hx : x (StrandChord.Plat.even s) < x (StrandChord.Plat.odd s) :=
          h.strictMono (Fin.lt_def.2 (by simp))
        rw [hm]
        nlinarith
    · rw [htl] at he ⊢
      change ((wordDatum x δ W).pos e t₀).re ≠ ((wordDatum x δ W).pos e₀ t₀).re
      rw [hmid]
      exact (hright e ((halive e).1 he)).ne'
  · show T.IsStrandWord 0 (m + A) (t₀ + B) []
    refine hB.isStrandWord (es := []) (fun e => ⟨fun he => absurd he List.not_mem_nil, ?_⟩)
      List.Pairwise.nil fun e he => ?_
    · rintro ⟨he, -, he'⟩
      have := hright e ((halive e).1 he)
      change ((wordDatum x δ W).pos e t₀).re + A < m + A at he'
      linarith
    · obtain rfl := picture_tipLevel_injective hW (he.trans htl.symm)
      right
      show m + A ≤ ((wordDatum x δ W).pos e₀ t₀).re + A
      rw [hmid]
  · let es : List (Fin (2 * n)) :=
      List.ofFn fun i : Fin (2 * (n - 1 - s)) => τ.symm ⟨2 * ((s : ℕ) + 1) + i, by omega⟩
    have hl : pairWord (n - 1 - s) = es.map fun e => !isUp e := by
      rw [← strandSigns_nil (n := n - 1 - s)]
      refine List.ext_getElem (by simp [es, strandSigns]) fun j h1 h2 => ?_
      simp only [es, strandSigns, List.getElem_map, List.getElem_ofFn, strandPerm_nil,
        Equiv.Perm.one_apply, platSign]
      rw [← isUp_apply hτ (τ.symm _), Equiv.apply_symm_apply]
      simp [isUp]
    show T.IsStrandWord (m + A) T.width (t₀ + B) (pairWord (n - 1 - s))
    rw [hl]
    refine hB.isStrandWord (fun e => ?_) ?_ fun e he => ?_
    · change Fin (2 * n) at e
      refine Iff.trans (List.mem_ofFn (f := _)) ?_
      constructor
      · rintro ⟨j, rfl⟩
        have hs : s < slot (τ (τ.symm (⟨2 * ((s : ℕ) + 1) + j, by omega⟩ : Fin (2 * n)))) := by
          rw [Equiv.apply_symm_apply, Fin.lt_def, val_slot]
          simp only
          omega
        exact ⟨(halive _).2 hs, add_lt_add_left (hright _ hs) A,
          (hB.mem_openBox ((halive _).2 hs)).2.1⟩
      · rintro ⟨he, -, -⟩
        have hs := (halive e).1 he
        rw [Fin.lt_def, val_slot] at hs
        exact ⟨⟨(τ e).val - 2 * ((s : ℕ) + 1), by omega⟩,
          τ.injective ((τ.apply_symm_apply _).trans (Fin.ext (by simp; omega)))⟩
    · refine List.pairwise_ofFn.2 fun j j' hjj => ?_
      have hjj' : (j : ℕ) < (j' : ℕ) := hjj
      show ((wordDatum x δ W).pos _ t₀).re < ((wordDatum x δ W).pos _ t₀).re
      rw [wordDatum_pos_of_one_le x δ W _ ht, wordDatum_pos_of_one_le x δ W _ ht]
      simp only [← hτdef, Equiv.apply_symm_apply]
      refine legPos_re_lt h.strictMono (Fin.lt_def.2 (by simp; omega)) fun hs => ⟨by rw [hs], ?_⟩
      have hsj : ((s : ℕ) : ℝ) <
          ((slot (⟨2 * ((s : ℕ) + 1) + j, by omega⟩ : Fin (2 * n)) : Fin n) : ℕ) :=
        Nat.cast_lt.2 (by simp only [val_slot]; omega)
      rw [ht₀]
      linarith
    · obtain rfl := picture_tipLevel_injective hW (he.trans htl.symm)
      left
      show ((wordDatum x δ W).pos e₀ t₀).re + A ≤ m + A
      rw [hmid]

/-- **The diagram reads as the slabs of the plat.** -/
theorem picture_isMorseWord : T.IsMorseWord (platSlabs W) := by
  let zc : ℕ → ℝ := fun j => -(2 + ((n - 1 - j : ℕ) : ℝ)) + B
  let zl : ℕ → ℝ := fun i => 1 - (2 * i + 1) / W.length + B
  let zk : ℕ → ℝ := fun j => 2 + ((n - 1 - j : ℕ) : ℝ) + B
  have hcup : ∀ j < n, T.IsLayerAt 0 T.width (zc j) (cupSlab j) := by
    intro j hj
    have := picture_isLayerAt_cup h hW hB ⟨n - 1 - j, by omega⟩
    rwa [show n - 1 - (n - 1 - j) = j by omega] at this
  have hcap : ∀ j < n, T.IsLayerAt 0 T.width (zk j) (capSlab j) := by
    intro j hj
    have := picture_isLayerAt_cap h hW hB ⟨n - 1 - j, by omega⟩
    rwa [show n - 1 - (n - 1 - j) = j by omega] at this
  refine ⟨(List.range n).map zc ++
      ((List.range W.length).reverse.map zl ++ (List.range n).reverse.map zk),
    (platSlabs W).map fun s => [s], ?_, ?_, ?_, by simp [← List.flatMap_def], ?_⟩
  · have hc0 := fun j : ℕ => Nat.cast_nonneg (α := ℝ) (n - 1 - j)
    have hlr : ∀ i ∈ List.range W.length, -1 + B < zl i ∧ zl i < 1 + B := by
      intro i hi
      have hi' : (i : ℝ) + 1 ≤ W.length := by exact_mod_cast List.mem_range.1 hi
      have hℓ : (0 : ℝ) < W.length := by linarith [Nat.cast_nonneg (α := ℝ) i]
      have h1 : (2 * (i : ℝ) + 1) / W.length < 2 := by
        rw [div_lt_iff₀ hℓ]
        linarith
      have h2 : 0 < (2 * (i : ℝ) + 1) / W.length := by positivity
      exact ⟨by simp only [zl]; linarith, by simp only [zl]; linarith⟩
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {a b} _ hb hab => ?_),
      ⟨List.pairwise_map.2 (List.pairwise_reverse.2
          (List.pairwise_lt_range.imp_of_mem fun {a b} _ hb hab => ?_)),
        List.pairwise_map.2 (List.pairwise_reverse.2
          (List.pairwise_lt_range.imp_of_mem fun {a b} _ hb hab => ?_)), ?_⟩, ?_⟩
    · have : ((n - 1 - b : ℕ) : ℝ) < ((n - 1 - a : ℕ) : ℝ) := by
        exact_mod_cast (by have := List.mem_range.1 hb; omega : n - 1 - b < n - 1 - a)
      simp only [zc]
      linarith
    · have hℓ : (0 : ℝ) < W.length := by
        exact_mod_cast lt_of_le_of_lt (Nat.zero_le b) (List.mem_range.1 hb)
      have hab' : (a : ℝ) < b := by exact_mod_cast hab
      simp only [zl]
      have := (div_lt_div_iff_of_pos_right hℓ).2 (show 2 * (a : ℝ) + 1 < 2 * b + 1 by linarith)
      linarith
    · have : ((n - 1 - b : ℕ) : ℝ) < ((n - 1 - a : ℕ) : ℝ) := by
        exact_mod_cast (by have := List.mem_range.1 hb; omega : n - 1 - b < n - 1 - a)
      simp only [zk]
      linarith
    · intro u hu v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
      have := hlr i (List.mem_reverse.1 hi)
      simp only [zk]
      linarith [hc0 j]
    · intro u hu v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
      simp only [List.mem_append, List.mem_map, List.mem_reverse] at hv
      rcases hv with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · have := hlr i hi
        simp only [zc]
        linarith [hc0 j]
      · simp only [zc, zk]
        linarith [hc0 j, hc0 i]
  · intro z hz
    simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_range] at hz
    have key : ∀ {q : ℝ × ℝ} {g : Gen TangleB.RibbonCat.sig}, T.IsNode q g →
        0 < q.2 ∧ q.2 < T.height := by
      intro q g hq
      obtain ⟨j, hj, hjq⟩ : ∃ j ∈ T.jets, TangleB.proj j.1 = q := by
        cases g with
        | box g =>
          obtain ⟨j, hj, j', -, hjq, -⟩ := hq
          exact ⟨j, hj, hjq⟩
        | cup s =>
          obtain ⟨i | i, t, -, hjq, -⟩ := hq
          · exact i.elim0
          · exact ⟨_, Or.inr ⟨i, t, rfl⟩, hjq⟩
        | cap s =>
          obtain ⟨i | i, t, -, hjq, -⟩ := hq
          · exact i.elim0
          · exact ⟨_, Or.inr ⟨i, t, rfl⟩, hjq⟩
      rcases hj with ⟨i, -⟩ | ⟨i, t, rfl⟩
      · exact i.elim0
      · rw [← hjq]
        exact ⟨(T.circle_mem_openBox i t).2.2.2.2.1, (T.circle_mem_openBox i t).2.2.2.2.2⟩
    rcases hz with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · obtain ⟨-, X, -, -, hX, -⟩ := hcup j hj
      exact key hX
    · obtain ⟨-, X, -, -, hX, -⟩ := picture_isLayerAt_letter h hB hi
      exact key hX
    · obtain ⟨-, X, -, -, hX, -⟩ := hcap j hj
      exact key hX
  · rw [platSlabs, List.map_append, List.map_append]
    refine List.rel_append ?_ (List.rel_append ?_ ?_)
    · rw [cupSlabs, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
        List.forall₂_same]
      exact fun j hj => TangleB.isItemAt_nil_iff.2 ⟨_, hcup j (List.mem_range.1 hj), rfl⟩
    · rw [List.forall₂_map_right_iff]
      exact forall₂_letterSlabs W zl fun i hi =>
        TangleB.isItemAt_nil_iff.2 ⟨_, picture_isLayerAt_letter h hB hi, rfl⟩
    · rw [capSlabs, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
        List.forall₂_same]
      exact fun j hj => TangleB.isItemAt_nil_iff.2
        ⟨_, hcap j (List.mem_range.1 (List.mem_reverse.1 hj)), rfl⟩
  · intro z _ hz
    simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_range, not_or] at hz
    obtain ⟨hzc, hzl, hzk⟩ := hz
    refine ⟨?_, fun _ hm => absurd hm List.not_mem_nil⟩
    have := picture_exists_isLevelWord h hW hB (t := z - B) (fun e he => ?_)
      fun i hi he => hzl ⟨i, hi, by simp only [zl]; linarith⟩
    · rwa [sub_add_cancel] at this
    change Fin (2 * n) at e
    rw [picture_tipLevel] at he
    split_ifs at he with hb
    · have hs := (slot ((wordDatum x δ W).τ e)).isLt
      refine hzk ⟨n - 1 - (slot ((wordDatum x δ W).τ e) : ℕ), by omega, ?_⟩
      simp only [zk, show n - 1 - (n - 1 - (slot ((wordDatum x δ W).τ e) : ℕ)) =
        (slot ((wordDatum x δ W).τ e) : ℕ) by omega]
      linarith
    · have hs := (slot e).isLt
      refine hzc ⟨n - 1 - (slot e : ℕ), by omega, ?_⟩
      simp only [zc, show n - 1 - (n - 1 - (slot e : ℕ)) = (slot e : ℕ) by omega]
      linarith

end Items

/-- The edges of the picture of a plat word have continuous positions. -/
theorem continuous_wordDatum_pos (h : IsAdmissible x δ) (hW : IsPlatWord W) (e : Fin (2 * n)) :
    Continuous fun t => (wordDatum x δ W).pos e t := by
  have hsm := (isPlat_wordDatum h hW).smooth e
  simp only [Datum.pos]
  have hcap : Continuous capProfile := contDiff_capShape.continuous.comp Real.continuous_sqrt
  have h1 : Continuous fun t : ℝ =>
      ((capProfile (t + (wordDatum x δ W).H (slot e)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hcap.comp (continuous_id.add continuous_const))
  have h2 : Continuous fun t : ℝ =>
      ((capProfile ((wordDatum x δ W).H (slot ((wordDatum x δ W).τ e)) - t) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hcap.comp (continuous_const.sub continuous_id))
  exact (hsm.continuous.add ((h1.sub continuous_const).mul continuous_const)).add
    ((h2.sub continuous_const).mul continuous_const)

end Plat

end Kontsevich

end
