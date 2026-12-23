/-
The series of the gaps label the regions of a q-tangle diagram by marks.
-/
import Canon.Lemmas.Kontsevich.Bracketed.GapLevels
import Canon.Lemmas.Kontsevich.Bracketed.MarkLevels
import Canon.Lemmas.Kontsevich.Bracketed.MarkUniqueness

/-!
# The series of the gaps label the regions of a q-tangle diagram

Modulo the relations between marks, the inverses of the series of the gaps of the cuts of a q-tangle
diagram are labels of its regions.

## Main definitions

* `FiniteTypeFoundations.QTangleDecomposition.gapMark`: the series of a gap as a mark.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_isRegionLabelling_gap`
-/

open StrandChord Jacobi Jacobi.Forest Kontsevich Kontsevich.Bracketed

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

variable {K : Type*} [CommRing K] [Algebra ℚ K] {m : ℕ} (D : QTangleDecomposition (Fin m))

/-- The place above the level `j` of a strand. -/
def placeAbove (j : Fin D.levels.length) (x : D.Strand ⊕ Unit) :
    Option (Fin D.levels[j].shape.width) :=
  (Sum.elim some (fun _ => none) x).bind fun s =>
    if h : s.1.1 = (j : ℕ) ∧ s.1.2 < D.levels[j].shape.width then some ⟨s.1.2, h.2⟩ else none

omit [Algebra ℚ K] in
/-- The chords from the strands above a level to `*` are letters. -/
theorem isLetters_letter (j : Fin D.levels.length) :
    IsLetters (D.placeAbove j) (fun p => .inl ⟨(j, p), (mem_cut_above j.2).2 p.2⟩)
      (.inr ()) fun q => D.starHom (D.letter K j q) where
  star := rfl
  eq_some x p := by
    rcases x with ⟨⟨j', p'⟩, hs⟩ | x
    · change (if h : j' = (j : ℕ) ∧ p' < _ then some (⟨p', h.2⟩ : Fin _) else none) = some p ↔ _
      constructor
      · intro h
        split_ifs at h with h1
        cases h
        obtain ⟨rfl, -⟩ := h1
        rfl
      · intro h
        obtain ⟨rfl, rfl⟩ : j' = (j : ℕ) ∧ p' = (p : ℕ) := by simpa using h
        simp
    · simp [placeAbove]
  letter p := by
    rw [letter, dif_pos ((mem_cut_above j.2).2 p.2), starHom, FreeAlgebra.lift_ι_apply]
  zero p hp := by
    rw [letter, dif_neg (mt (mem_cut_above j.2).1 (not_lt.2 hp)), map_zero]

/-- The value of a level beside `*` lies on the strands above the level. -/
theorem starLevel_eq (Φ : CompletedChordAlgebra K (Fin 3)) (j : Fin D.levels.length) :
    D.starLevel Φ j = cabledSeries (D.placeAbove j) (D.levels[j].shape.value Φ) :=
  congrArg Subtype.val (CompletedChordAlgebra.pull_pull K _ _ _)

/-- A maximum and a minimum have no chords. -/
theorem starLevel_eq_one {Φ : CompletedChordAlgebra K (Fin 3)} {j : Fin D.levels.length}
    {t : FreeMagma Unit} {i : ℕ} {hi : i < t.length}
    (h : D.levels[j].shape = .cap t i (hi := hi) ∨ D.levels[j].shape = .cup t i (hi := hi)) :
    D.starLevel Φ j = 1 := by
  have : ∀ (l : Level.Shape) (f : D.Strand ⊕ Unit → Option (Fin l.width)),
      l = .cap t i (hi := hi) ∨ l = .cup t i (hi := hi) → cabledSeries f (l.value Φ) = 1 := by
    rintro _ f (rfl | rfl)
    exacts [map_one _, map_one _]
  rw [starLevel_eq, this _ _ h]

/-- The brackets of the cuts above and below a level. -/
theorem cutWord_eq (j : Fin D.levels.length) :
    D.cutWord j = D.levels[j].shape.above ∧ D.cutWord (j + 1) = D.levels[j].shape.below := by
  constructor
  · rw [cutWord, ← D.joins, List.getD_append _ _ _ _ (by simp)]
    simpa using D.levels[j].unsigned_top
  · rw [cutWord]
    simpa using D.levels[j].unsigned_bottom

variable {D} {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
  {Φ : CompletedChordAlgebra K (Fin 3)}

/-- Two series of words are equal as marks when their difference lies in the ideal. -/
theorem mark_eq_mark_iff {r r' : PowerSeries (FreeAlgebra K D.Strand)} :
    D.mark Φ r = D.mark Φ r' ↔ r - r' ∈ D.markIdeal Φ := by
  rw [← sub_eq_zero, ← map_sub, mark_eq_zero_iff]

/-- Letters that are equal as marks have series of the gaps that are equal as marks. -/
theorem mark_gap_congr {a b : ℕ → FreeAlgebra K D.Strand}
    (h : ∀ p, PowerSeries.C (a p - b p) ∈ D.markIdeal Φ) (w : NonAssocWord Unit) (i : ℕ) :
    D.mark Φ (gap φ a w i) = D.mark Φ (gap φ b w i) := by
  let I := TwoSidedIdeal.comap (PowerSeries.C (R := FreeAlgebra K D.Strand)) (D.markIdeal Φ)
  have hI : ∀ x y : FreeAlgebra K D.Strand, I.ringCon.mkₐ K x = I.ringCon.mkₐ K y ↔
      PowerSeries.C (x - y) ∈ D.markIdeal Φ := fun x y =>
    (RingCon.eq _).trans ((TwoSidedIdeal.rel_iff _ _ _).trans (TwoSidedIdeal.mem_comap _))
  have key : PowerSeries.map (I.ringCon.mkₐ K).toRingHom (gap φ a w i) =
      PowerSeries.map (I.ringCon.mkₐ K).toRingHom (gap φ b w i) := by
    rw [map_gap, map_gap]
    exact congrArg (gap φ · w i) (funext fun p => (hI _ _).2 (h p))
  refine mark_eq_mark_iff.2 (mem_markIdeal_of_coeff fun d => ?_)
  have := congrArg (PowerSeries.coeff d) key
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at this
  rw [map_sub]
  exact (hI _ _).1 this

variable (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)

/-- The series of the gap `i` of the cut `j` as a mark. -/
def gapMark (D : QTangleDecomposition (Fin m)) (Φ : CompletedChordAlgebra K (Fin 3)) (j i : ℕ) :
    (D.MarkRing Φ)ˣ :=
  Units.map (D.mark Φ).toMonoidHom (isUnit_gap hφ (D.letter K j) (D.cutWord j) i).unit

theorem val_gapMark (j i : ℕ) :
    (gapMark hφ D Φ j i).val = D.mark Φ (gap φ (D.letter K j) (D.cutWord j) i) := rfl

/-- The series of the gaps in letters that are carried to the strands at a level. -/
theorem map_gap_letter (j : ℕ) (r : ℕ → ℕ) (b : ℕ → ℕ) (w : NonAssocWord Unit) (q : ℕ) :
    PowerSeries.map (FreeAlgebra.lift K fun q => D.letter K j (r q)).toRingHom
        (gap φ (fun p => FreeAlgebra.ι K (b p)) w q) =
      gap φ (fun p => D.letter K j (r (b p))) w q := by
  simp only [map_gap, FreeAlgebra.lift_ι_apply]

theorem map_starHom_gap (j : ℕ) (r : ℕ → ℕ) (b : ℕ → ℕ) (w : NonAssocWord Unit) (q : ℕ) :
    PowerSeries.map (D.starHom.comp (FreeAlgebra.lift K fun q => D.letter K j (r q))).toRingHom
        (gap φ (fun p => FreeAlgebra.ι K (b p)) w q) =
      gap φ (fun p => D.starHom (D.letter K j (r (b p)))) w q := by
  simp only [map_gap, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]

include hφ in
/-- Two neighbouring letters that cancel as marks can be left out. -/
theorem mark_gap_pair {t : FreeMagma Unit} {i : ℕ} (hi : i < t.length)
    {a : ℕ → FreeAlgebra K D.Strand} (h : PowerSeries.C (a i + a (i + 1)) ∈ D.markIdeal Φ) :
    let b : ℕ → FreeAlgebra K D.Strand := fun p => a (if p < i then p else p + 2)
    (∀ q ≤ i, D.mark Φ (gap φ a (NonAssocWord.substAt Level.Shape.pair t i) q) =
        D.mark Φ (gap φ b (NonAssocWord.substAt 1 t i) q)) ∧
      ∀ q, D.mark Φ (gap φ a (NonAssocWord.substAt Level.Shape.pair t i) (i + 2 + q)) =
        D.mark Φ (gap φ b (NonAssocWord.substAt 1 t i) (i + q)) := by
  intro b
  have hc : ∀ p, PowerSeries.C (collect a i (Level.Shape.pair).length p -
      collect b i (1 : NonAssocWord Unit).length p) ∈ D.markIdeal Φ := fun p => by
    have e2 : Level.Shape.pair.length = 2 := rfl
    rw [e2, NonAssocWord.length_one]
    rcases lt_trichotomy p i with hp | rfl | hp
    · rw [collect_of_lt _ _ hp, collect_of_lt _ _ hp]
      simp [b, hp]
    · rw [collect_self, collect_self, letterSum_zero, sub_zero, letterSum, Finset.sum_range_succ,
        Finset.sum_range_one]
      exact h
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [collect_add_one _ _ (by omega), collect_add_one _ _ (by omega)]
      simp [b, show ¬q < i by omega]
  refine ⟨fun q hq => ?_, fun q => ?_⟩
  · rw [gap_substAt_of_le hφ _ _ hi hq, gap_substAt_of_le hφ _ _ hi hq]
    exact mark_gap_congr hc _ _
  · have e1 := gap_substAt_of_ge hφ Level.Shape.pair a hi (Nat.le_add_right i q)
    have e2 := gap_substAt_of_ge hφ 1 b hi (Nat.le_add_right i q)
    rw [show i + 2 + q = i + q + Level.Shape.pair.length from add_right_comm _ _ _, e1]
    exact (mark_gap_congr hc _ _).trans (congrArg _ e2.symm)

variable (hc : ∀ x, D.closed x = false)

include hc

/-- At a move of brackets the series of the gaps do not change as marks. -/
theorem gapMark_move {j : Fin D.levels.length} {rev : Bool} {t : FreeMagma Unit} {i : ℕ}
    {P Q R : FreeMagma Unit} {hi : i < t.length}
    (hl : D.levels[j].shape = .move rev t i P Q R (hi := hi)) (q : ℕ) :
    gapMark hφ D (associatorOfSeries K φ) (j + 1) q =
      gapMark hφ D (associatorOfSeries K φ) j q := by
  have h := (D.isLetters_letter j).gap_move_mul hφ hl q
  rw [← starLevel_eq, ← (D.cutWord_eq j).1, ← (D.cutWord_eq j).2] at h
  have h' := mark_eq_mark_iff.2 (sub_mem_markIdeal_of_level hc (Φ := associatorOfSeries K φ) j
    (f := gap φ (fun p => FreeAlgebra.ι K p) (D.cutWord j) q)
    (f' := gap φ (fun p => FreeAlgebra.ι K p) (D.cutWord (j + 1)) q)
    (by rw [map_starHom_gap _ _ fun p => p, map_starHom_gap _ _ fun p => p, hl]; exact h))
  rw [map_gap_letter _ _ fun p => p, map_gap_letter _ _ fun p => p, hl] at h'
  exact Units.ext h'.symm

/-- At a crossing the series of the gaps change as marks like the labels of the regions. -/
theorem gapMark_crossing {j : Fin D.levels.length} {pos : Bool} {t : FreeMagma Unit} {i : ℕ}
    {hi : i < t.length} (hl : D.levels[j].shape = .crossing pos t i (hi := hi)) :
    (∀ q ≠ i + 1, gapMark hφ D Φ (j + 1) q = gapMark hφ D Φ j q) ∧
      gapMark hφ D Φ (j + 1) (i + 1) =
        if pos then gapMark hφ D Φ j i * (gapMark hφ D Φ j (i + 1))⁻¹ * gapMark hφ D Φ j (i + 2)
        else gapMark hφ D Φ j (i + 2) * (gapMark hφ D Φ j (i + 1))⁻¹ * gapMark hφ D Φ j i := by
  set b : ℕ → ℕ := fun p => Equiv.swap i (i + 1) p with hb
  have h := (D.isLetters_letter j).gap_crossing_mul hφ hl Φ
    (a' := fun p => D.starHom (D.letter K j (b p))) (by simp [hb]) (by simp [hb])
    fun p hp hp' => by simp [hb, Equiv.swap_apply_of_ne_of_ne hp hp']
  rw [← starLevel_eq, ← (D.cutWord_eq j).1, ← (D.cutWord_eq j).2] at h
  have hlow : ∀ p, lowPlace (.crossing pos t i (hi := hi)) (b p) = p := fun p =>
    (Equiv.swap_apply_def i (i + 1) (b p)).symm.trans (Equiv.swap_apply_self _ _ p)
  constructor
  · intro q hq
    have h' := mark_eq_mark_iff.2 (sub_mem_markIdeal_of_level hc (Φ := Φ) j
      (f := gap φ (fun p => FreeAlgebra.ι K p) (D.cutWord j) q)
      (f' := gap φ (fun p => FreeAlgebra.ι K (b p)) (D.cutWord (j + 1)) q)
      (by rw [map_starHom_gap _ _ fun p => p, map_starHom_gap _ _ b, hl]; exact h.1 q hq))
    rw [map_gap_letter _ _ fun p => p, map_gap_letter _ _ b, hl] at h'
    simp only [hlow] at h'
    exact Units.ext h'.symm
  · let c := fun q => gap φ (fun p => FreeAlgebra.ι K p) (D.cutWord j) q
    let u := (isUnit_gap hφ (fun p => FreeAlgebra.ι K p) (D.cutWord j) (i + 1)).unit
    have h' := mark_eq_mark_iff.2 (sub_mem_markIdeal_of_level hc (Φ := Φ) j
      (f := if pos then c i * ↑u⁻¹ * c (i + 2) else c (i + 2) * ↑u⁻¹ * c i)
      (f' := gap φ (fun p => FreeAlgebra.ι K (b p)) (D.cutWord (j + 1)) (i + 1)) ?_)
    · rw [map_gap_letter _ _ b, hl] at h'
      simp only [hlow] at h'
      refine Units.ext (h'.symm.trans ?_)
      have hc : ∀ q, D.mark Φ (PowerSeries.map (FreeAlgebra.lift K fun q =>
          D.letter K j (upPlace (.crossing pos t i (hi := hi)) q)).toRingHom (c q)) =
            gapMark hφ D Φ j q := fun q => congrArg _ (map_gap_letter _ _ (fun p => p) _ _)
      have hu : Units.map ((D.mark Φ).comp (PowerSeries.map (FreeAlgebra.lift K fun q =>
          D.letter K j (upPlace (.crossing pos t i (hi := hi)) q)).toRingHom)).toMonoidHom u =
            gapMark hφ D Φ j (i + 1) := Units.ext (hc _)
      have hu' := congrArg (fun v => (v⁻¹).val) hu
      split_ifs
      · rw [map_mul, map_mul, map_mul, map_mul, hc, hc]
        exact congrArg (fun v => _ * v * _) hu'
      · rw [map_mul, map_mul, map_mul, map_mul, hc, hc]
        exact congrArg (fun v => _ * v * _) hu'
    · rw [map_starHom_gap _ _ b, hl]
      have hc : ∀ q, PowerSeries.map (D.starHom.comp (FreeAlgebra.lift K fun q =>
          D.letter K j (upPlace (.crossing pos t i (hi := hi)) q))).toRingHom (c q) =
            gap φ (fun p => D.starHom (D.letter K j p)) (D.cutWord j) q := fun q =>
        map_starHom_gap _ _ (fun p => p) _ _
      refine Eq.trans (congrArg (· * _) ?_) (h.2 (Units.map (PowerSeries.map (D.starHom.comp
        (FreeAlgebra.lift K fun q => D.letter K j
          (upPlace (.crossing pos t i (hi := hi)) q))).toRingHom).toMonoidHom u) (hc _))
      split_ifs <;> rw [map_mul, map_mul, hc, hc] <;> rfl

/-- At a level without chords the series of the gaps of a word in the strands that run through it do
not change as marks. -/
theorem mark_gap_of_starLevel_eq_one {j : Fin D.levels.length} (h : D.starLevel Φ j = 1)
    (w : NonAssocWord Unit) (q : ℕ) :
    D.mark Φ (gap φ (fun p => D.letter K j (upPlace D.levels[j].shape p)) w q) =
      D.mark Φ (gap φ (fun p => D.letter K (j + 1) (lowPlace D.levels[j].shape p)) w q) := by
  have h' := mark_eq_mark_iff.2 (sub_mem_markIdeal_of_level hc (Φ := Φ) j
    (f := gap φ (fun p => FreeAlgebra.ι K p) w q) (f' := gap φ (fun p => FreeAlgebra.ι K p) w q)
    (by rw [h, one_mul, mul_one]))
  rwa [map_gap_letter _ _ fun p => p, map_gap_letter _ _ fun p => p] at h'

/-- At a maximum the series of the gaps inside the new arc appear. -/
theorem gapMark_cap {j : Fin D.levels.length} {t : FreeMagma Unit} {i : ℕ}
    {hi : i < t.length} (hl : D.levels[j].shape = .cap t i (hi := hi)) :
    (∀ q ≤ i, gapMark hφ D Φ (j + 1) q = gapMark hφ D Φ j q) ∧
      ∀ q, gapMark hφ D Φ (j + 1) (i + 2 + q) = gapMark hφ D Φ j (i + q) := by
  have h := fun q => mark_gap_of_starLevel_eq_one (φ := φ) (Φ := Φ) hc
    (D.starLevel_eq_one (.inl hl)) (NonAssocWord.substAt 1 t i) q
  obtain ⟨c1, c2⟩ := mark_gap_pair hφ hi (letter_add_mem_markIdeal_of_cap hc (Φ := Φ) j hl)
  have e1 : D.cutWord j = NonAssocWord.substAt 1 t i := by rw [(D.cutWord_eq j).1, hl]; rfl
  have e2 : D.cutWord (j + 1) = NonAssocWord.substAt Level.Shape.pair t i := by
    rw [(D.cutWord_eq j).2, hl]; rfl
  rw [hl] at h
  refine ⟨fun q hq => Units.ext ?_, fun q => Units.ext ?_⟩
  · rw [val_gapMark, val_gapMark, e1, e2]
    exact (c1 q hq).trans (h q).symm
  · rw [val_gapMark, val_gapMark, e1, e2]
    exact (c2 q).trans (h _).symm

/-- At a minimum the series of the gaps inside the arc disappear. -/
theorem gapMark_cup {j : Fin D.levels.length} {t : FreeMagma Unit} {i : ℕ}
    {hi : i < t.length} (hl : D.levels[j].shape = .cup t i (hi := hi)) :
    (∀ q ≤ i, gapMark hφ D Φ (j + 1) q = gapMark hφ D Φ j q) ∧
      ∀ q, gapMark hφ D Φ (j + 1) (i + q) = gapMark hφ D Φ j (i + 2 + q) := by
  have h := fun q => mark_gap_of_starLevel_eq_one (φ := φ) (Φ := Φ) hc
    (D.starLevel_eq_one (.inr hl)) (NonAssocWord.substAt 1 t i) q
  obtain ⟨c1, c2⟩ := mark_gap_pair hφ hi (letter_add_mem_markIdeal_of_cup hc (Φ := Φ) j hl)
  have e1 : D.cutWord j = NonAssocWord.substAt Level.Shape.pair t i := by
    rw [(D.cutWord_eq j).1, hl]; rfl
  have e2 : D.cutWord (j + 1) = NonAssocWord.substAt 1 t i := by rw [(D.cutWord_eq j).2, hl]; rfl
  rw [hl] at h
  refine ⟨fun q hq => Units.ext ?_, fun q => Units.ext ?_⟩
  · rw [val_gapMark, val_gapMark, e1, e2]
    exact ((c1 q hq).trans (h q)).symm
  · rw [val_gapMark, val_gapMark, e1, e2]
    exact ((c2 q).trans (h _)).symm

omit hc in
/-- **The series of the gaps label the regions**: their inverses as marks are labels of the regions
of the diagram. -/
theorem exists_isRegionLabelling_gap (D : QTangleDecomposition (Fin m))
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) (hc : ∀ x, D.closed x = false) :
    ∃ g : ℕ → ℕ → (D.MarkRing (associatorOfSeries K φ))ˣ, D.IsRegionLabelling g ∧
      ∀ j i, ((g j i)⁻¹ : (D.MarkRing (associatorOfSeries K φ))ˣ).val =
        D.mark _ (gap φ (D.letter K j) (D.cutWord j) i) := by
  refine ⟨fun j i => (gapMark hφ D _ j i)⁻¹, ⟨fun j _ => ?_, fun j => ?_⟩, fun j i => ?_⟩
  · rw [inv_eq_one]
    refine Units.ext ?_
    rw [val_gapMark, gap_zero hφ, map_one, Units.val_one]
  · obtain ⟨l, hl⟩ : ∃ l, D.levels[j].shape = l := ⟨_, rfl⟩
    rw [hl]
    cases l with
    | crossing pos t i =>
      obtain ⟨h1, h2⟩ := gapMark_crossing hφ hc (Φ := associatorOfSeries K φ) hl
      refine ⟨fun k hk => congrArg _ (h1 k hk), ?_⟩
      beta_reduce
      rw [h1 i (by omega), h1 (i + 2) (by omega), h2]
      split_ifs <;> group
    | cap t i =>
      obtain ⟨h1, h2⟩ := gapMark_cap hφ hc (Φ := associatorOfSeries K φ) hl
      exact ⟨fun k hk => congrArg _ (h1 k hk), fun k => congrArg _ (h2 k)⟩
    | cup t i =>
      obtain ⟨h1, h2⟩ := gapMark_cup hφ hc (Φ := associatorOfSeries K φ) hl
      exact ⟨fun k hk => congrArg _ (h1 k hk), fun k => congrArg _ (h2 k)⟩
    | move rev t i P Q R => exact fun k => congrArg _ (gapMark_move hφ hc hl k)
  · rw [inv_inv]
    rfl

end FiniteTypeFoundations.QTangleDecomposition
