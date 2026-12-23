/-
Marks pass the levels of a q-tangle diagram.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.DeltaCuts
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.Expansion
import Canon.Lemmas.Kontsevich.Bracketed.Marks
import Canon.Lemmas.Kontsevich.Bracketed.StarMarks
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows

/-!
# Marks pass the levels of a q-tangle diagram

In a q-tangle diagram all of whose components are arcs, marks on the strands above a level agree
with marks on the strands below it if the value of the level carries the ones to the others. At a
maximum and at a minimum the marks on the two legs cancel.

## Main definitions

* `FiniteTypeFoundations.upPlace`, `lowPlace`: the places of the strands that run through a level.
* `FiniteTypeFoundations.QTangleDecomposition.starLevel`: the value of a level beside the strand
  `*`.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.sub_mem_markIdeal_of_level`: marks pass a level.
* `FiniteTypeFoundations.QTangleDecomposition.letter_add_mem_markIdeal_of_cap`,
  `letter_add_mem_markIdeal_of_cup`: marks at a maximum and at a minimum.
-/

open StrandChord Jacobi Jacobi.Forest Kontsevich

noncomputable section

namespace FiniteTypeFoundations

/-- A factor that is changed by every factor of a product is changed by the product. -/
theorem semiconjBy_prod_ofFn {M : Type*} [Monoid M] {n : ℕ} {a : Fin n → M} {g : ℕ → M}
    (h : ∀ k : Fin n, SemiconjBy (a k) (g (k + 1)) (g k)) :
    SemiconjBy (List.ofFn a).prod (g n) (g 0) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    exact (h 0).mul_left (ih (g := fun k => g (k + 1)) fun k => h k.succ)

/-- The place above a level of the strand number `q` that runs through it; at a crossing the
strands are numbered as above it. -/
def upPlace : Level.Shape → ℕ → ℕ
  | .cup _ i, q => if q < i then q else q + 2
  | .crossing .., q => q
  | .cap .., q => q
  | .move .., q => q

/-- The place below a level of the strand number `q` that runs through it. -/
def lowPlace : Level.Shape → ℕ → ℕ
  | .cap _ i, q => if q < i then q else q + 2
  | .crossing _ _ i, q => if q = i then i + 1 else if q = i + 1 then i else q
  | .cup .., q => q
  | .move .., q => q

/-- The strand at the place `upPlace l q` above a level runs through it to the place `lowPlace l q`
below it. -/
theorem thru_upPlace (l : Level.Shape) (q : ℕ) :
    l.thru (upPlace l q) = lowPlace l q ∧ ¬l.IsCupEnd (upPlace l q) := by
  cases l with
  | crossing pos t i => exact ⟨rfl, id⟩
  | cap t i => exact ⟨rfl, id⟩
  | move rev t i A B C => exact ⟨rfl, id⟩
  | cup t i =>
    simp only [Level.Shape.thru, upPlace, lowPlace, Level.Shape.IsCupEnd]
    split_ifs <;> omega

/-- Different strands through a level have different places above it. -/
theorem upPlace_injective (l : Level.Shape) : Function.Injective (upPlace l) := by
  intro a b h
  cases l with
  | crossing pos t i => exact h
  | cap t i => exact h
  | move rev t i A B C => exact h
  | cup t i =>
    simp only [upPlace] at h
    split_ifs at h <;> omega

/-- Different strands through a level have different places below it. -/
theorem lowPlace_injective (l : Level.Shape) : Function.Injective (lowPlace l) := by
  intro a b h
  cases l with
  | crossing pos t i =>
    simp only [lowPlace] at h
    split_ifs at h <;> omega
  | cup t i => exact h
  | move rev t i A B C => exact h
  | cap t i =>
    simp only [lowPlace] at h
    split_ifs at h <;> omega

/-- A strand that runs through a level is there above it exactly if it is there below it. -/
theorem upPlace_lt_iff (l : Level.Shape) (q : ℕ) :
    upPlace l q < l.above.length ↔ lowPlace l q < l.below.length := by
  cases l with
  | @crossing pos t i hi =>
    obtain ⟨h1, h2⟩ := Level.Shape.width_crossing pos t i hi
    have hi' : i < t.length := hi
    simp only [upPlace, lowPlace]
    split_ifs <;> omega
  | @cap t i hi =>
    obtain ⟨h1, h2⟩ := Level.Shape.width_cap t i hi
    have hi' : i < t.length := hi
    simp only [upPlace, lowPlace]
    split_ifs <;> omega
  | @cup t i hi =>
    obtain ⟨h1, h2⟩ := Level.Shape.width_cup t i hi
    have hi' : i < t.length := hi
    simp only [upPlace, lowPlace]
    split_ifs <;> omega
  | @move rev t i A B C hi =>
    obtain ⟨h1, h2⟩ := Level.Shape.width_move rev t i A B C hi
    simp only [upPlace, lowPlace]
    omega

namespace QTangleDecomposition

section joint

variable {X : Type} (D : QTangleDecomposition X) (j : Fin D.levels.length)

/-- One of the two short strands at the ends of a strand of a row follows the other. -/
theorem next?_exitPoint {x : Bool × ℕ} (hx : x.2 < Diagram.simpleEnds D.levels[j].shape.row x.1) :
    (D.isUp (QTangle.exitPoint j x) = (!x.1) →
      QTangle.next? D.top D.levels (QTangle.exitPoint j x) =
        some (QTangle.exitPoint j (Diagram.simpleThrough D.levels[j].shape.row x))) ∧
    (D.isUp (QTangle.exitPoint j x) = x.1 →
      QTangle.next? D.top D.levels
          (QTangle.exitPoint j (Diagram.simpleThrough D.levels[j].shape.row x)) =
        some (QTangle.exitPoint j x)) := by
  obtain ⟨h1, -, h2, h3⟩ := QTangle.exitPoint_step D.joins j.2 hx
  exact ⟨h2, fun h => (QTangle.prev?_some D.joins h1 (h3 h)).2⟩

variable {D} (hc : ∀ x, D.closed x = false)
include hc

/-- The lower end of a strand above a level is glued to the upper end of the strand below it that
it runs to. -/
theorem isJoint_piece {p q : ℕ} (hne : ¬D.levels[j].shape.IsCupEnd p)
    (hq : D.levels[j].shape.thru p = q) (h : (j.1, p) ∈ QTangle.points D.top D.levels)
    (h' : (j.1 + 1, q) ∈ QTangle.points D.top D.levels) :
    Diagram.IsJoint D.piece (fun s => !D.isUp s.1) ⟨_, h⟩ ⟨_, h'⟩ := by
  subst hq
  have hp : p < D.levels[j].shape.above.length := (mem_cut_above j.2).mp h
  have hn := next?_exitPoint D j (x := (true, p))
    (by rw [Level.Shape.simpleEnds_row.1]; exact hp)
  rw [(Level.Shape.simpleThrough_row hp hne).1] at hn
  have ht := isUp_thru j.2 hp hne
  rcases hu : D.isUp (j, p) with _ | _
  · have := D.piece_next hc (a := ⟨_, h⟩) (b := ⟨_, h'⟩) (hn.1 hu)
    exact ⟨by rw [this], congrArg Bool.not ht, by simpa [hu] using congrArg Prod.snd this⟩
  · have := D.piece_next hc (a := ⟨_, h'⟩) (b := ⟨_, h⟩) (hn.2 hu)
    exact ⟨by rw [this], congrArg Bool.not ht, by simpa [hu] using congrArg Prod.snd this⟩

omit j

/-- Two neighbouring strands, the first directed upwards and the second downwards, form a
maximum. -/
theorem isCap_piece {a b : D.Strand} (h : QTangle.next? D.top D.levels a.1 = some b.1)
    (ha : D.isUp a.1 = true) (hb : D.isUp b.1 = false) :
    Diagram.IsCap D.piece (fun s => !D.isUp s.1) a b := by
  have h' := D.piece_next hc h
  exact ⟨by rw [h'], by simp [h'], by simp [ha], by simp [hb], fun c _ => by rw [h']; omega⟩

/-- Two neighbouring strands, the first directed downwards and the second upwards, form a
minimum. -/
theorem isCup_piece {a b : D.Strand} (h : QTangle.next? D.top D.levels a.1 = some b.1)
    (ha : D.isUp a.1 = false) (hb : D.isUp b.1 = true) :
    Diagram.IsCup D.piece (fun s => !D.isUp s.1) b a := by
  have h' := D.piece_next hc h
  exact ⟨by rw [h'], by simp [h'], by simp [hb], by simp [ha], fun c _ => by rw [h']; omega⟩

end joint

variable {K : Type*} [CommRing K] [Algebra ℚ K] {m : ℕ} (D : QTangleDecomposition (Fin m))

/-- The value of one level, with the strand `*` beside it. -/
def starLevel (Φ : CompletedChordAlgebra K (Fin 3)) (j : Fin D.levels.length) :
    PowerSeries (ChordAlgebra K (D.Strand ⊕ Unit)) :=
  (CompletedChordAlgebra.pull K (Sum.elim some fun _ => none) (D.levelValue Φ j) :
    CompletedChordAlgebra K (D.Strand ⊕ Unit))

/-- The values of all levels are the product of the values of the levels. -/
theorem starLevels_eq_prod (Φ : CompletedChordAlgebra K (Fin 3)) :
    D.starLevels Φ = (List.ofFn (D.starLevel Φ)).prod := by
  rw [starLevels, map_list_prod, List.map_ofFn]
  exact (map_list_prod (Subalgebra.val _) _).trans (by rw [List.map_ofFn]; rfl)

/-- The value of a level commutes with chords from the strands of another cut to `*`. -/
theorem commute_starLevel (Φ : CompletedChordAlgebra K (Fin 3)) (k : Fin D.levels.length)
    {ι₀ : Type} [DecidableEq ι₀] {e : ι₀ → D.Strand} (he : Function.Injective e)
    (h : ∀ i, (e i).1.1 ≠ k) (f : PowerSeries (FreeAlgebra K ι₀)) :
    Commute (D.starLevel Φ k) (PowerSeries.map (starChords K D.Strand ()).toRingHom
      (PowerSeries.map (FreeAlgebra.lift K fun i => FreeAlgebra.ι K (e i)).toRingHom f)) := by
  refine PowerSeries.commute_of_forall_coeff fun i j => ?_
  rw [starLevel, coe_pull_inl]
  simp only [PowerSeries.coeff_map]
  refine ChordAlgebra.commute_of_supportedOn_of_disjoint
    (S := Sum.inl '' {s : D.Strand | s.1.1 = k.1}) (S' := {s | ∀ t, s = .inl t → t.1.1 ≠ k.1}) ?_
    (ChordAlgebra.relabel_mem_supportedOn _ ?_) ?_
  · rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ h
    exact h s rfl hs
  · refine (CompletedChordAlgebra.supportedOn_pull _ _).mono (fun s hs => ?_) i
    by_contra hne
    exact hs (dif_neg fun h => hne h.1)
  · change starChords K D.Strand () (FreeAlgebra.lift K _ _) ∈ _
    rw [starChords_lift he]
    refine ChordAlgebra.supportedOn_mono ?_
      (ChordAlgebra.relabel_mem_supportedOn _ (ChordAlgebra.mem_supportedOn_univ _))
    rintro _ ⟨s | s, -, rfl⟩ t ht
    · cases ht
      exact h s
    · cases ht

/-- The ideal `markIdeal` in terms of `starValue`. -/
theorem mem_markIdeal_iff {Φ : CompletedChordAlgebra K (Fin 3)}
    {r : PowerSeries (FreeAlgebra K D.Strand)} :
    r ∈ D.markIdeal Φ ↔ ∀ g₁ g₂ d, starValue K D.piece (fun s => !D.isUp s.1) (fun _ : Unit => 0)
      (PowerSeries.coeff d (PowerSeries.map (starChords K D.Strand ()).toRingHom (g₁ * r * g₂) *
        PowerSeries.map (ChordAlgebra.relabel K Sum.inl_injective).toRingHom
          (List.ofFn (D.levelValue Φ)).prod.1)) = 0 := by
  refine (TwoSidedIdeal.mem_mk' ..).trans (forall₃_congr fun g₁ g₂ d => ?_)
  rw [← Submodule.Quotient.mk_eq_zero, markValue, starLevels, coe_pull_inl]
  rfl

variable {D}

/-- A series of chords to `*` that is changed by the value of a level is changed by the product of
the values of all levels. -/
theorem mul_starLevels {Φ : CompletedChordAlgebra K (Fin 3)} (j : Fin D.levels.length)
    {ι₀ : Type} [DecidableEq ι₀] {e : ι₀ → D.Strand} (he : Function.Injective e)
    (hj : ∀ i, (e i).1.1 = j.1) {f f' : PowerSeries (FreeAlgebra K ι₀)}
    (h : PowerSeries.map (starChords K D.Strand ()).toRingHom
        (PowerSeries.map (FreeAlgebra.lift K fun i => FreeAlgebra.ι K (e i)).toRingHom f) *
          D.starLevel Φ j =
      D.starLevel Φ j * PowerSeries.map (starChords K D.Strand ()).toRingHom
        (PowerSeries.map (FreeAlgebra.lift K fun i => FreeAlgebra.ι K (e i)).toRingHom f')) :
    PowerSeries.map (starChords K D.Strand ()).toRingHom
        (PowerSeries.map (FreeAlgebra.lift K fun i => FreeAlgebra.ι K (e i)).toRingHom f) *
          D.starLevels Φ =
      D.starLevels Φ * PowerSeries.map (starChords K D.Strand ()).toRingHom
        (PowerSeries.map (FreeAlgebra.lift K fun i => FreeAlgebra.ι K (e i)).toRingHom f') := by
  rw [starLevels_eq_prod]
  have key := semiconjBy_prod_ofFn (a := D.starLevel Φ) (g := fun k : ℕ =>
    PowerSeries.map (starChords K D.Strand ()).toRingHom (PowerSeries.map
      (FreeAlgebra.lift K fun i => FreeAlgebra.ι K (e i)).toRingHom (if k ≤ j then f else f')))
    fun k => ?_
  · simpa only [if_neg (not_le.mpr j.2), Nat.zero_le, if_true] using key.eq.symm
  · rcases lt_trichotomy k.1 j.1 with hk | hk | hk
    · simp only [if_pos hk.le, if_pos (Nat.succ_le_of_lt hk)]
      exact D.commute_starLevel Φ k he (fun i => by rw [hj]; exact hk.ne') f
    · obtain rfl := Fin.ext hk
      simp only [le_refl, if_true, if_neg (Nat.not_succ_le_self _)]
      exact h.symm
    · simp only [if_neg (not_le.mpr hk), if_neg (not_le.mpr (hk.trans (Nat.lt_succ_self _)))]
      exact D.commute_starLevel Φ k he (fun i => by rw [hj]; exact hk.ne) f'

/-- A strand that runs through a level has a point below it exactly if it has one above it. -/
theorem mem_points_lowPlace (j : Fin D.levels.length) (q : ℕ) :
    (j.1 + 1, lowPlace D.levels[j].shape q) ∈ QTangle.points D.top D.levels ↔
      (j.1, upPlace D.levels[j].shape q) ∈ QTangle.points D.top D.levels :=
  (mem_cut_below j.2).trans ((upPlace_lt_iff _ q).symm.trans (mem_cut_above j.2).symm)

/-- **Marks pass a level.** If a series `f` in the strands that run through the level, above it,
and a series `f'`, below it, satisfy `f * E = E * f'` with the value `E` of the level, then they
agree as marks, `f` on the cut above and `f'` on the cut below the level. -/
theorem sub_mem_markIdeal_of_level (hc : ∀ x, D.closed x = false)
    {Φ : CompletedChordAlgebra K (Fin 3)}
    (j : Fin D.levels.length) {f f' : PowerSeries (FreeAlgebra K ℕ)}
    (h : PowerSeries.map (D.starHom.comp (FreeAlgebra.lift K fun q =>
          D.letter K j (upPlace D.levels[j].shape q))).toRingHom f * D.starLevel Φ j =
        D.starLevel Φ j * PowerSeries.map (D.starHom.comp (FreeAlgebra.lift K fun q =>
          D.letter K j (upPlace D.levels[j].shape q))).toRingHom f') :
    PowerSeries.map (FreeAlgebra.lift K fun q =>
          D.letter K j (upPlace D.levels[j].shape q)).toRingHom f -
        PowerSeries.map (FreeAlgebra.lift K fun q =>
          D.letter K (j + 1) (lowPlace D.levels[j].shape q)).toRingHom f' ∈ D.markIdeal Φ := by
  let ι₀ := {q // (j.1, upPlace D.levels[j].shape q) ∈ QTangle.points D.top D.levels}
  let e : ι₀ → D.Strand := fun q => ⟨_, q.2⟩
  let e' : ι₀ → D.Strand := fun q => ⟨_, (mem_points_lowPlace j q.1).mpr q.2⟩
  have he : Function.Injective e := fun a b h =>
    Subtype.ext (upPlace_injective _ (congrArg (fun s : D.Strand => s.1.2) h))
  have he' : Function.Injective e' := fun a b h =>
    Subtype.ext (lowPlace_injective _ (congrArg (fun s : D.Strand => s.1.2) h))
  let π : FreeAlgebra K ℕ →ₐ[K] FreeAlgebra K ι₀ := FreeAlgebra.lift K fun q =>
    if h : (j.1, upPlace D.levels[j].shape q) ∈ QTangle.points D.top D.levels then
      FreeAlgebra.ι K ⟨q, h⟩ else 0
  have hπ : (FreeAlgebra.lift K fun q => D.letter K j (upPlace D.levels[j].shape q)) =
      (FreeAlgebra.lift K fun i => FreeAlgebra.ι K (e i)).comp π := by
    refine FreeAlgebra.hom_ext (funext fun q => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, π, FreeAlgebra.lift_ι_apply, letter]
    split_ifs with h
    · rw [FreeAlgebra.lift_ι_apply]
    · rw [map_zero]
  have hπ' : (FreeAlgebra.lift K fun q => D.letter K (j + 1) (lowPlace D.levels[j].shape q)) =
      (FreeAlgebra.lift K fun i => FreeAlgebra.ι K (e' i)).comp π := by
    refine FreeAlgebra.hom_ext (funext fun q => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, π, FreeAlgebra.lift_ι_apply, letter]
    by_cases h : (j.1, upPlace D.levels[j].shape q) ∈ QTangle.points D.top D.levels
    · rw [dif_pos h, dif_pos ((mem_points_lowPlace j q).mpr h), FreeAlgebra.lift_ι_apply]
    · rw [dif_neg h, dif_neg (mt (mem_points_lowPlace j q).mp h), map_zero]
  rw [mem_markIdeal_iff]
  intro g₁ g₂ d
  rw [mul_sub, sub_mul, map_sub, sub_mul, map_sub, map_sub, sub_eq_zero, hπ, hπ']
  rw [hπ] at h
  refine starValue_eq_of_isJoint D.piece_injective he he' (fun q => ?_)
    (f := PowerSeries.map π.toRingHom f) (f' := PowerSeries.map π.toRingHom f') ?_ g₁ g₂ d
  · exact isJoint_piece j hc (thru_upPlace _ _).2 (thru_upPlace _ _).1 q.2 _
  · have := mul_starLevels (Φ := Φ) j he (fun _ => rfl) (f := PowerSeries.map π.toRingHom f)
      (f' := PowerSeries.map π.toRingHom f') h
    rwa [starLevels, coe_pull_inl] at this

/-- At a maximum the marks on its two legs cancel. -/
theorem letter_add_mem_markIdeal_of_cap (hc : ∀ x, D.closed x = false)
    {Φ : CompletedChordAlgebra K (Fin 3)}
    (j : Fin D.levels.length) {t : FreeMagma Unit} {i : ℕ} {hi : i < t.length}
    (h : D.levels[j].shape = .cap t i (hi := hi)) :
    PowerSeries.C (D.letter K (j + 1) i + D.letter K (j + 1) (i + 1)) ∈ D.markIdeal Φ := by
  have hw := (Level.Shape.width_cap t i hi).2
  have ha : (j.1 + 1, i) ∈ QTangle.points D.top D.levels := (mem_cut_below j.2).mpr <| by
    change i < D.levels[j].shape.below.length
    rw [h]; omega
  have hb : (j.1 + 1, i + 1) ∈ QTangle.points D.top D.levels := (mem_cut_below j.2).mpr <| by
    change i + 1 < D.levels[j].shape.below.length
    rw [h]; omega
  have hn := next?_exitPoint D j (x := (false, i)) (by
    rw [Level.Shape.simpleEnds_row.2, h]; exact (show i < _ by omega))
  rw [h, (Level.Shape.simpleThrough_row_cap t i).1] at hn
  have hu : D.isUp (j.1 + 1, i + 1) = !D.isUp (j.1 + 1, i) := by
    simp only [isUp, QTangle.isUp, QTangle.getD_dirs_bottom j.2]
    exact (Level.Shape.dirs_of_orientedRow D.levels[j].oriented).2.2.2.1 t i hi h
  rw [mem_markIdeal_iff]
  intro g₁ g₂ d
  rw [letter, letter, dif_pos ha, dif_pos hb]
  rcases ha' : D.isUp (j.1 + 1, i) with _ | _
  · rw [add_comm]
    exact starValue_eq_zero_of_isCap D.piece_injective
      (isCap_piece hc (a := ⟨_, hb⟩) (b := ⟨_, ha⟩) (hn.2 ha') (by rw [hu, ha']; rfl) ha') _ _ _ _
  · exact starValue_eq_zero_of_isCap D.piece_injective
      (isCap_piece hc (a := ⟨_, ha⟩) (b := ⟨_, hb⟩) (hn.1 ha') ha' (by rw [hu, ha']; rfl)) _ _ _ _

/-- A minimum has no chord. -/
theorem levelValue_cup (Φ : CompletedChordAlgebra K (Fin 3)) (j : Fin D.levels.length)
    {t : FreeMagma Unit} {i : ℕ} {hi : i < t.length}
    (h : D.levels[j].shape = .cup t i (hi := hi)) : D.levelValue Φ j = 1 := by
  have hv : ∀ {l : Level.Shape}, l = .cup t i (hi := hi) → l.value Φ = 1 := by
    rintro _ rfl
    rfl
  rw [levelValue, hv h, map_one]

/-- At a minimum the marks on its two legs cancel. -/
theorem letter_add_mem_markIdeal_of_cup (hc : ∀ x, D.closed x = false)
    {Φ : CompletedChordAlgebra K (Fin 3)}
    (j : Fin D.levels.length) {t : FreeMagma Unit} {i : ℕ} {hi : i < t.length}
    (h : D.levels[j].shape = .cup t i (hi := hi)) :
    PowerSeries.C (D.letter K j i + D.letter K j (i + 1)) ∈ D.markIdeal Φ := by
  have hw := (Level.Shape.width_cup t i hi).1
  have ha : (j.1, i) ∈ QTangle.points D.top D.levels := (mem_cut_above j.2).mpr <| by
    change i < D.levels[j].shape.above.length
    rw [h]; omega
  have hb : (j.1, i + 1) ∈ QTangle.points D.top D.levels := (mem_cut_above j.2).mpr <| by
    change i + 1 < D.levels[j].shape.above.length
    rw [h]; omega
  have hn := next?_exitPoint D j (x := (true, i)) (by
    rw [Level.Shape.simpleEnds_row.1, h]; exact (show i < _ by omega))
  rw [h, (Level.Shape.simpleThrough_row_cup t i).1] at hn
  have hu : D.isUp (j.1, i + 1) = !D.isUp (j.1, i) := by
    simp only [isUp, QTangle.isUp, QTangle.getD_dirs_top D.joins j.2]
    exact (Level.Shape.dirs_of_orientedRow D.levels[j].oriented).2.2.2.2 t i hi h
  have hV : ∀ a b : {p // (j.1, p) ∈ QTangle.points D.top D.levels},
      PowerSeries.map (starChords K D.Strand ()).toRingHom
          (PowerSeries.C (FreeAlgebra.ι K ⟨_, a.2⟩ + FreeAlgebra.ι K ⟨_, b.2⟩)) *
          PowerSeries.map (ChordAlgebra.relabel K Sum.inl_injective).toRingHom
            (List.ofFn (D.levelValue Φ)).prod.1 =
        PowerSeries.map (ChordAlgebra.relabel K Sum.inl_injective).toRingHom
            (List.ofFn (D.levelValue Φ)).prod.1 *
          PowerSeries.map (starChords K D.Strand ()).toRingHom
            (PowerSeries.C (FreeAlgebra.ι K ⟨_, a.2⟩ + FreeAlgebra.ι K ⟨_, b.2⟩)) := by
    intro a b
    have := mul_starLevels (Φ := Φ) j
      (e := fun p : {p // (j.1, p) ∈ QTangle.points D.top D.levels} => ⟨_, p.2⟩)
      (fun p q h => Subtype.ext (congrArg (fun s : D.Strand => s.1.2) h)) (fun _ => rfl)
      (f := PowerSeries.C (FreeAlgebra.ι K a + FreeAlgebra.ι K b))
      (f' := PowerSeries.C (FreeAlgebra.ι K a + FreeAlgebra.ι K b)) (by
        rw [starLevel, levelValue_cup Φ j h, map_one]
        exact (mul_one _).trans (one_mul _).symm)
    rw [starLevels, coe_pull_inl] at this
    simpa [PowerSeries.map_C] using this
  rw [mem_markIdeal_iff]
  intro g₁ g₂ d
  rw [letter, letter, dif_pos ha, dif_pos hb]
  rcases ha' : D.isUp (j.1, i) with _ | _
  · rw [add_comm]
    exact starValue_eq_zero_of_isCup D.piece_injective
      (isCup_piece hc (a := ⟨_, ha⟩) (b := ⟨_, hb⟩) (hn.1 ha') ha' (by rw [hu, ha']; rfl))
      (hV ⟨_, hb⟩ ⟨_, ha⟩) _ _ _
  · exact starValue_eq_zero_of_isCup D.piece_injective
      (isCup_piece hc (a := ⟨_, hb⟩) (b := ⟨_, ha⟩) (hn.2 ha') (by rw [hu, ha']; rfl) ha')
      (hV ⟨_, ha⟩ ⟨_, hb⟩) _ _ _

/-- A series whose coefficients lie in the ideal lies in it. -/
theorem mem_markIdeal_of_coeff {Φ : CompletedChordAlgebra K (Fin 3)}
    {r : PowerSeries (FreeAlgebra K D.Strand)}
    (h : ∀ d, PowerSeries.C (PowerSeries.coeff d r) ∈ D.markIdeal Φ) : r ∈ D.markIdeal Φ := by
  rw [mem_markIdeal_iff]
  intro g₁ g₂ d
  let L := (starValue K D.piece (fun s => !D.isUp s.1) (fun _ : Unit => 0)).toAddMonoidHom
  rw [map_mul (PowerSeries.map _), map_mul (PowerSeries.map _)]
  refine map_coeff_mul_congr (L := L) (L' := (0 : K →+ _)) (f' := 0) (g' := 0) (fun i j => ?_) d
  refine map_coeff_mul_congr (L := L.comp (AddMonoidHom.mulRight _)) (L' := (0 : K →+ _))
    (f' := 0) (g' := 0) (fun i' j' => ?_) i
  refine map_coeff_mul_congr
    (L := (L.comp (AddMonoidHom.mulRight _)).comp (AddMonoidHom.mulRight _)) (L' := (0 : K →+ _))
    (f' := 0) (g' := 0) (fun k l => ?_) i'
  have := (mem_markIdeal_iff D).mp (h l) (PowerSeries.C (PowerSeries.coeff k g₁))
    (PowerSeries.C (PowerSeries.coeff j' g₂)) j
  rw [← map_mul, ← map_mul, PowerSeries.map_C, PowerSeries.coeff_C_mul] at this
  simp only [map_mul] at this
  exact this

end QTangleDecomposition

end FiniteTypeFoundations

end
