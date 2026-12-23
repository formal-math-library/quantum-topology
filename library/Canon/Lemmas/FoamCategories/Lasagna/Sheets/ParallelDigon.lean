/-
Between two strands and both crossings thick a parallel second move has one piece each way.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.CombDisc
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.ParallelBigon
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.ThickParts

/-!
# The part of thickness two of a parallel second move

On the way from two strands to a bigon with both crossings thick, and back, the strands run together
along the left one: over one crossing during one interval of time, and twice over the way to the
other crossing and, for longer, over that one.  So the part of thickness two is a disc.

* `FoamCat.StandardBigon.wallsOver`: walls over the left strand.
* `FoamCat.StandardBigon.nonempty_homeomorph_wallsOver`: some of them are discs.
* `FoamCat.StandardBigon.isDigon_intoThick`, `FoamCat.StandardBigon.isDigon_fromThick`: the pieces,
  with their signs.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram FloerLinks

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

section Halves

/-- The set `A` squeezed into the lower half of the unit interval and `B` into the upper half. -/
def halves (A B : Set ℝ) : Set ℝ := {z | 2 * z ∈ A ∨ 2 * z - 1 ∈ B}

variable {a b : ℝ}

/-- Nothing in both halves. -/
theorem halves_empty : halves ∅ ∅ = ∅ := by
  ext z
  simp [halves]

/-- An interval in the upper half. -/
theorem halves_empty_left :
    halves ∅ (Set.Icc a b) = Set.Icc ((a + 1) / 2) ((b + 1) / 2) := by
  ext z
  simp only [halves, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_or, Set.mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- An interval in the lower half. -/
theorem halves_empty_right : halves (Set.Icc a b) ∅ = Set.Icc (a / 2) (b / 2) := by
  ext z
  simp only [halves, Set.mem_ofPred_eq, Set.mem_empty_iff_false, or_false, Set.mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Two intervals that meet in the middle. -/
theorem halves_Icc (ha : a ≤ 1) (hb : 0 ≤ b) :
    halves (Set.Icc a 1) (Set.Icc 0 b) = Set.Icc (a / 2) ((b + 1) / 2) := by
  ext z
  simp only [halves, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    rcases le_total (2 * z) 1 with h | h
    · exact .inl ⟨by linarith, h⟩
    · exact .inr ⟨by linarith, by linarith⟩

/-- Two intervals. -/
theorem halves_Icc_Icc (c d : ℝ) : halves (Set.Icc a b) (Set.Icc c d) =
    Set.Icc (a / 2) (b / 2) ∪ Set.Icc ((c + 1) / 2) ((d + 1) / 2) := by
  rw [← halves_empty_right, ← halves_empty_left]
  ext z
  simp [halves]

/-- Unions in one half. -/
theorem halves_union (A B : Set ℝ) : halves (A ∪ B) ∅ = halves A ∅ ∪ halves B ∅ ∧
    halves ∅ (A ∪ B) = halves ∅ A ∪ halves ∅ B := by
  constructor <;> ext z <;> simp [halves]

end Halves

namespace StandardBigon

/-- The heights in the plane of the lower crossing, of the part between the crossings and of the
upper crossing. -/
def stretch : Fin 3 → Set ℝ := ![Set.Icc 3 9, Set.Icc 9 23, Set.Icc 23 29]

/-- Walls over the left strand: over each of the three stretches during the times `c`. -/
def wallsOver (c : Fin 3 → Set ℝ) : Set Space :=
  {x | x.1.1 = bump x.1.2 ∧ ∃ i, x.1.2 ∈ stretch i ∧ x.2 ∈ c i}

/-- Stacks of walls. -/
theorem stackSet_wallsOver (c c' : Fin 3 → Set ℝ) :
    stackSet (wallsOver c) (wallsOver c') = wallsOver fun i => halves (c i) (c' i) := by
  ext x
  simp only [stackSet, wallsOver, halves, Set.mem_ofPred_eq, ← and_or_left, ← exists_or]

/-- The segments of the left strand on the three stretches. -/
def stretchSteps : Fin 3 → List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ![[((6, 3), (6, 9))], [((6, 9), (0, 12)), ((0, 12), (0, 20)), ((0, 20), (6, 23))],
    [((6, 23), (6, 29))]]

/-- Their points. -/
theorem mem_stretchSteps (i : Fin 3) (x : ℝ × ℝ) :
    (∃ s ∈ stretchSteps i, x ∈ segment ℝ (intPoint s.1) (intPoint s.2)) ↔
      x.1 = bump x.2 ∧ x.2 ∈ stretch i := by
  have graph : ∀ {a b : ℝ}, x ∈ (fun y => (bump y, y)) '' Set.Icc a b ↔
      x.1 = bump x.2 ∧ x.2 ∈ Set.Icc a b := fun {a b} => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨rfl, hy⟩
    · rintro ⟨h, hy⟩
      exact ⟨x.2, hy, Prod.ext h.symm rfl⟩
  have e₁ := (segment_bump (P := (6, 3)) (Q := (6, 9))
    (by norm_num : (3 : ℝ) ≤ 9) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.1 h)).1 (by norm_num) (by norm_num)
  have e₂ := (segment_bump (P := (6, 9)) (Q := (0, 12))
    (by norm_num : (9 : ℝ) ≤ 12) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.1 h)).1 (by norm_num) (by norm_num)
  have e₃ := (segment_bump (P := (0, 12)) (Q := (0, 20))
    (by norm_num : (12 : ℝ) ≤ 20) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.2.1 h)).1 (by norm_num) (by norm_num)
  have e₄ := (segment_bump (P := (0, 20)) (Q := (6, 23))
    (by norm_num : (20 : ℝ) ≤ 23) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.2.2.1 h)).1 (by norm_num) (by norm_num)
  have e₅ := (segment_bump (P := (6, 23)) (Q := (6, 29))
    (by norm_num : (23 : ℝ) ≤ 29) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.2.2.2.1 h)).1 (by norm_num) (by norm_num)
  fin_cases i
  · simp [stretchSteps, e₁, graph, stretch]
  · simp only [stretchSteps, stretch, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, e₂, e₃, e₄,
      graph, ← and_or_left, ← Set.mem_union]
    norm_num [Set.Icc_union_Icc_eq_Icc]
  · simp [stretchSteps, e₅, graph, stretch]

/-- The stretches on which the strands run together in the web with the choices `a`. -/
def thickSpots (a : Fin 2 → Fin 2) : Fin 3 → Bool := ![a 0 = 1, false, a 1 = 1]

/-- The common steps of the strands in a web of the bigon are those on these stretches. -/
theorem thickSpots_table : ∀ a : Fin 2 → Fin 2,
    (∀ s ∈ steps (strandPaths a 0), s ∈ steps (strandPaths a 1) →
      ∃ i, thickSpots a i ∧ s ∈ stretchSteps i) ∧
    ∀ i, thickSpots a i → ∀ s ∈ stretchSteps i,
      s ∈ steps (strandPaths a 0) ∧ s ∈ steps (strandPaths a 1) := fun a =>
  ⟨by revert a; decide +kernel, by revert a; decide +kernel⟩

/-- In the collapsed web the strands run together on all three. -/
theorem stretchSteps_table : (∀ s ∈ steps (collapsedPaths 0), s ∈ steps (collapsedPaths 1) →
      ∃ i, s ∈ stretchSteps i) ∧
    ∀ i, ∀ s ∈ stretchSteps i, s ∈ steps (collapsedPaths 0) ∧ s ∈ steps (collapsedPaths 1) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The points of thickness two of a web in which two strands run together on given stretches. -/
theorem mem_thickRoad {Γ : PlaneWeb} {l : Fin 2 → List (ℤ × ℤ)}
    (h : IsRouted disc Γ fun i => trail (l i)) {s : Fin 3 → Bool}
    (h₁ : ∀ x ∈ steps (l 0), x ∈ steps (l 1) → ∃ i, s i ∧ x ∈ stretchSteps i)
    (h₂ : ∀ i, s i → ∀ x ∈ stretchSteps i, x ∈ steps (l 0) ∧ x ∈ steps (l 1)) (x : ℝ × ℝ) :
    x ∈ thickRoad 2 disc Γ ↔ x.1 = bump x.2 ∧ ∃ i, s i ∧ x.2 ∈ stretch i := by
  rw [h.thickRoad_two]
  constructor
  · intro hx
    obtain ⟨_, ⟨⟨y, hy, rfl⟩, hy'⟩, hx⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨i, hi, hyi⟩ := h₁ y hy (mem_trail.1 hy')
    obtain ⟨q₁, q₂⟩ := (mem_stretchSteps i x).1 ⟨y, hyi, hx⟩
    exact ⟨q₁, i, hi, q₂⟩
  · rintro ⟨q₁, i, hi, q₂⟩
    obtain ⟨y, hyi, hx⟩ := (mem_stretchSteps i x).2 ⟨q₁, q₂⟩
    exact Set.mem_iUnion₂.2 ⟨_, ⟨⟨y, (h₂ i hi y hyi).1, rfl⟩, y, (h₂ i hi y hyi).2, rfl⟩, hx⟩

/-- The times at which a stretch is thick that is so before (`p`) or after (`q`) a membrane. -/
def membraneTimes : Bool → Bool → Set ℝ
  | false, false => ∅
  | false, true => Set.Icc (1 / 2) 1
  | true, false => Set.Icc 0 (1 / 2)
  | true, true => Set.Icc 0 1

/-- The times before and after. -/
theorem mem_membraneTimes (p q : Bool) (z : ℝ) : z ∈ membraneTimes p q ↔
    p ∧ z ∈ Set.Icc (0 : ℝ) (1 / 2) ∨ q ∧ z ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  cases p <;> cases q <;> simp only [membraneTimes, Set.mem_empty_iff_false, Bool.false_eq_true,
    false_and, or_false, true_and, false_or]
  rw [← Set.mem_union, Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]

/-- The part of thickness two of a membrane of thickness one. -/
theorem thickPart_membrane {Γ Γ' : PlaneWeb} {l : ℕ} [NeZero l] {W : FoamBetween Γ Γ'}
    {Q : Fin l → ℝ × ℝ} {C : ℝ × ℝ} (hW : IsPolygonShaped W Q C 1)
    (hΓ : IsClearOutside disc Γ) (hΓ' : IsClearOutside disc Γ') {s s' : Fin 3 → Bool}
    (h : ∀ x, x ∈ thickRoad 2 disc Γ ↔ x.1 = bump x.2 ∧ ∃ i, s i ∧ x.2 ∈ stretch i)
    (h' : ∀ x, x ∈ thickRoad 2 disc Γ' ↔ x.1 = bump x.2 ∧ ∃ i, s' i ∧ x.2 ∈ stretch i) :
    thickPart 2 (localPieces disc W) = wallsOver fun i => membraneTimes (s i) (s' i) := by
  rw [hW.thickPart_eq (by norm_num) convex_disc hΓ hΓ']
  ext x
  simp only [wallsOver, Set.mem_union, Set.mem_prod, h, h', Set.mem_ofPred_eq, mem_membraneTimes]
  constructor
  · rintro (⟨⟨q₁, i, hi, q₂⟩, q₃⟩ | ⟨⟨q₁, i, hi, q₂⟩, q₃⟩)
    exacts [⟨q₁, i, q₂, .inl ⟨hi, q₃⟩⟩, ⟨q₁, i, q₂, .inr ⟨hi, q₃⟩⟩]
  · rintro ⟨q₁, i, q₂, ⟨hi, q₃⟩ | ⟨hi, q₃⟩⟩
    exacts [.inl ⟨⟨q₁, i, hi, q₂⟩, q₃⟩, .inr ⟨⟨q₁, i, hi, q₂⟩, q₃⟩]

/-- The list is one piece with coefficient one and no dots whose part of thickness two is the walls
over the stretches of the left strand during the times `c`. -/
def IsWalled {N : ℕ} (L : List (LocalTerm N)) (c : Fin 3 → Set ℝ) : Prop :=
  ∃ T : LocalTerm N, L = [T] ∧ T.coeff = 1 ∧ T.dots = [] ∧ thickPart 2 T.pieces = wallsOver c

/-- Stacks of such pieces. -/
theorem IsWalled.stack {N : ℕ} {L L' : List (LocalTerm N)} {c c' : Fin 3 → Set ℝ}
    (h : IsWalled L c) (h' : IsWalled L' c') :
    IsWalled (stackTerms L L') fun i => halves (c i) (c' i) := by
  obtain ⟨T, rfl, e, d, h⟩ := h
  obtain ⟨T', rfl, e', d', h'⟩ := h'
  refine ⟨stackTerm T T', rfl, ?_, ?_, ?_⟩
  · rw [stackTerm_coeff, e, e', one_mul]
  · show T.dots.map _ ++ T'.dots.map _ = []
    rw [d, d']
    rfl
  · rw [← stackSet_wallsOver, ← h, ← h']
    exact thickPart_stackTiles _ _

section Pieces

variable {N : ℕ} (pos : Bool)

/-- The points of thickness two of a web of the bigon. -/
theorem mem_thickRoad_standard (a : Fin 2 → Fin 2) (x : ℝ × ℝ) :
    x ∈ thickRoad 2 disc ((bigon pos).resolution (standardState pos a)) ↔
      x.1 = bump x.2 ∧ ∃ i, thickSpots a i ∧ x.2 ∈ stretch i :=
  mem_thickRoad (isRouted_standard pos a) (thickSpots_table a).1 (thickSpots_table a).2 x

/-- The membrane up at a crossing. -/
theorem isWalled_riseTerm {a a' : Fin 2 → Fin 2} {c : Fin 2} (hne : ∀ d, d ≠ c → a' d = a d)
    (hc : (a' c : ℕ) = a c + 1) : IsWalled [riseTerm N pos hne hc]
      fun i => membraneTimes (thickSpots a i) (thickSpots a' i) :=
  ⟨_, rfl, rfl, rfl, thickPart_membrane (isPolygonShaped_membrane _)
    (isClearOutside_bigon (fitsDisc_bigon pos) _) (isClearOutside_bigon (fitsDisc_bigon pos) _)
    (mem_thickRoad_standard pos a) (mem_thickRoad_standard pos a')⟩

/-- The membrane down at a crossing. -/
theorem isWalled_fallTerm {a a' : Fin 2 → Fin 2} {c : Fin 2} (hne : ∀ d, d ≠ c → a' d = a d)
    (hc : (a' c : ℕ) = a c + 1) : IsWalled [fallTerm N pos hne hc]
      fun i => membraneTimes (thickSpots a' i) (thickSpots a i) :=
  ⟨_, rfl, rfl, rfl, thickPart_membrane (isPolygonShaped_membrane _)
    (isClearOutside_bigon (fitsDisc_bigon pos) _) (isClearOutside_bigon (fitsDisc_bigon pos) _)
    (mem_thickRoad_standard pos a') (mem_thickRoad_standard pos a)⟩

/-- The pinch. -/
theorem isWalled_pinchTerms : IsWalled (pinchTerms N pos) fun i =>
    halves (membraneTimes (thickSpots (fun _ => 1) i) true)
      (membraneTimes true (thickSpots (fun _ => 1) i)) := by
  have clear := isClearOutside_bigon (fitsDisc_bigon pos) (standardState pos fun _ => 1)
  have clear' := isClearOutside_collapsed (sameInside_refl (bigon pos) disc 0) (fitsDisc_bigon pos)
    (fun _ => rfl) (r := standardState pos fun _ => 1) rfl rfl
  have thick := mem_thickRoad (isRouted_collapsed pos) (s := fun _ => true)
    (fun x h h' => (stretchSteps_table.1 x h h').imp fun _ q => ⟨rfl, q⟩)
    fun i _ => stretchSteps_table.2 i
  exact .stack (L := [_]) (L' := [_])
    ⟨_, rfl, rfl, rfl, thickPart_membrane (isPolygonShaped_polygonStep _ _) clear clear'
      (mem_thickRoad_standard pos _) thick⟩
    ⟨_, rfl, rfl, rfl, thickPart_membrane (isPolygonShaped_polygonStep _ _) clear' clear thick
      (mem_thickRoad_standard pos _)⟩

/-- Straight pieces have no part of thickness two. -/
theorem isWalled_straight : IsWalled [straightTerm N pos] (fun _ => ∅) ∧
    IsWalled [straightBackTerm N pos] fun _ => ∅ := by
  have none : wallsOver (fun _ => ∅) = ∅ := by
    ext x
    simp [wallsOver]
  have clear : IsClearOutside disc (strands.resolution fun c => c.elim0) :=
    isClearOutside_resolution convex_disc interior_disc_nonempty fitsDisc_strands
      (hasClearSegments_of_strictConvex strictConvex_disc fitsDisc_strands) _
  have lower : IsRouted disc (strands.resolution fun c => c.elim0) (roads fun _ => 0) :=
    isRouted_of_table (innerSegments_strands (sameInside_refl strands disc 0) fitsDisc_strands
      (fun _ => rfl) _) (strandPaths_table _).1 (strandPaths_table _).2.1
      (strandPaths_table _).2.2.1 (strandPaths_table _).2.2.2
  have empty : ∀ {Γ : PlaneWeb}, IsRouted disc Γ (roads fun _ => 0) → thickRoad 2 disc Γ = ∅ :=
    fun h => Set.eq_empty_iff_forall_notMem.2 fun x hx => by
      obtain ⟨-, i, hi, -⟩ := (mem_thickRoad h (thickSpots_table _).1 (thickSpots_table _).2 x).1 hx
      revert hi
      fin_cases i <;> decide
  refine ⟨⟨_, rfl, rfl, rfl, ?_⟩, _, rfl, rfl, rfl, ?_⟩
  · rw [none, ← Set.subset_empty_iff]
    refine (thickPart_downFoam_subset _ (exists_standard_straight pos).1.choose_spec.2 convex_disc
      clear).trans ?_
    rw [empty lower, Set.empty_prod]
  · rw [none, ← Set.subset_empty_iff]
    refine (thickPart_downFoam_subset _ (exists_standard_straight pos).2.choose_spec.2 convex_disc
      (isClearOutside_bigon (fitsDisc_bigon pos) _)).trans ?_
    rw [empty (isRouted_standard pos _), Set.empty_prod]

end Pieces

/-- The times at which a stretch is thick in the pinch if it is thick or not before and after. -/
theorem halves_membraneTimes (b : Bool) :
    halves (membraneTimes b true) (membraneTimes true b) =
      bif b then Set.Icc 0 1 else Set.Icc (1 / 4) (3 / 4) := by
  cases b <;> simp only [membraneTimes, cond_true, cond_false] <;>
    rw [halves_Icc (by norm_num) (by norm_num)] <;> norm_num

/-- The times at which a stretch is thick on the way from the strands to both crossings thick, if it
is thick with one crossing thick (`q`) and with both (`b`). -/
def intoTimes (q b : Bool) : Set ℝ :=
  halves (halves ∅ (membraneTimes false q))
    (halves (halves (membraneTimes q b)
        (halves (halves (membraneTimes b true) (membraneTimes true b)) (membraneTimes b q)))
      (halves (membraneTimes q b) (halves (membraneTimes b true) (membraneTimes true b))))

/-- These times for the three stretches. -/
theorem intoTimes_eq : intoTimes true true = Set.Icc (3 / 8) 1 ∧
    intoTimes false false = Set.Icc (41 / 64) (43 / 64) ∪ Set.Icc (29 / 32) (31 / 32) ∧
    intoTimes false true = Set.Icc (9 / 16) (23 / 32) ∪ Set.Icc (13 / 16) 1 := by
  simp only [intoTimes, halves_membraneTimes]
  simp only [membraneTimes, cond_true, cond_false]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [halves_Icc, halves_empty_left, halves_empty_right]
  · norm_num [halves_empty, halves_empty_left, halves_empty_right, halves_Icc_Icc, halves_union]
  · norm_num [halves_Icc, halves_empty, halves_empty_left, halves_empty_right]
    norm_num [halves_Icc_Icc, halves_union, halves_empty_left]

/-- The times at which a stretch is thick on the way from both crossings thick to the strands, if it
is thick with one crossing thick (`p`) and with both (`b`). -/
def fromTimes (p b : Bool) : Set ℝ :=
  halves (halves (halves (halves (membraneTimes b true) (membraneTimes true b)) (membraneTimes b p))
      (halves (membraneTimes p b)
        (halves (halves (membraneTimes b true) (membraneTimes true b)) (membraneTimes b p))))
    (halves (membraneTimes p false) (halves (halves ∅ ∅) ∅))

/-- These times for the three stretches. -/
theorem fromTimes_eq : fromTimes true true = Set.Icc 0 (5 / 8) ∧
    fromTimes false false = Set.Icc (1 / 32) (3 / 32) ∪ Set.Icc (25 / 64) (27 / 64) ∧
    fromTimes false true = Set.Icc 0 (3 / 16) ∪ Set.Icc (5 / 16) (15 / 32) := by
  simp only [fromTimes, halves_membraneTimes]
  simp only [membraneTimes, cond_true, cond_false]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [halves_Icc, halves_empty, halves_empty_left, halves_empty_right]
  · norm_num [halves_empty, halves_empty_left, halves_empty_right, halves_Icc_Icc, halves_union]
  · norm_num [halves_Icc, halves_empty, halves_empty_left, halves_empty_right]
    norm_num [halves_Icc_Icc, halves_union, halves_empty_right]

/-- **Walls over one crossing and, twice, over the way to the other one and over that one, form a
disc.** -/
theorem nonempty_homeomorph_wallsOver {c : Fin 3 → Set ℝ} (i j : Fin 3)
    (hij : i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0) {a b c₁ d₁ e₁ f₁ c₂ d₂ e₂ f₂ : ℝ}
    (h₀ : c i = Set.Icc a b) (h : c 1 = Set.Icc c₁ d₁ ∪ Set.Icc c₂ d₂)
    (h' : c j = Set.Icc e₁ f₁ ∪ Set.Icc e₂ f₂) (h₁ : a ≤ c₁) (h₂ : c₁ < d₁) (h₃ : c₂ < d₂)
    (h₄ : d₂ ≤ b) (h₅ : e₁ ≤ c₁) (h₆ : d₁ ≤ f₁) (h₇ : f₁ < e₂) (h₈ : e₂ ≤ c₂) (h₉ : d₂ ≤ f₂) :
    Nonempty (wallsOver c ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) := by
  obtain ⟨T, hT⟩ := exists_isBallPair_comb h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  obtain ⟨φ, hφ, hφi, hφm⟩ : ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ y, φ (φ y) = y) ∧
      ∀ y, (φ y ∈ Set.Icc 3 9 ↔ y ∈ stretch i) ∧ (φ y ∈ Set.Icc 9 23 ↔ y ∈ stretch 1) ∧
        (φ y ∈ Set.Icc 23 29 ↔ y ∈ stretch j) := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨id, continuous_id, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩
    · refine ⟨fun y => 32 - y, by fun_prop, fun _ => by ring, fun y => ?_⟩
      simp only [stretch, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Set.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rintro ⟨q₁, q₂⟩ <;> constructor <;> linarith
  have hb : Continuous bump := by unfold bump; fun_prop
  let f : ℂ → Space := fun z => ((bump (φ z.re), φ z.re), z.im)
  have hf : Continuous f :=
    ((hb.comp (hφ.comp Complex.continuous_re)).prodMk (hφ.comp Complex.continuous_re)).prodMk
      Complex.continuous_im
  have hfi : Function.Injective f := fun z w h => by
    simp only [f, Prod.mk.injEq] at h
    exact Complex.ext (by rw [← hφi z.re, h.1.2, hφi]) h.2
  have image : f '' comb a b c₁ d₁ e₁ f₁ c₂ d₂ e₂ f₂ = wallsOver c := by
    have ex : ∀ P : Fin 3 → Prop, (∃ k, P k) ↔ P i ∨ P 1 ∨ P j := fun P => by
      rw [Fin.exists_fin_succ, Fin.exists_fin_two]
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Iff.rfl
      · exact ⟨fun h => by tauto, fun h => by tauto⟩
    ext x
    simp only [wallsOver, Set.mem_ofPred_eq, ex, h₀, h, h', ← (hφm _).1, ← (hφm _).2.1,
      ← (hφm _).2.2]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨rfl, ?_⟩
      simp only [f, hφi]
      rcases hz with (((q | q) | q) | q) | q
      exacts [.inl q, .inr (.inl ⟨q.1, .inl q.2⟩), .inr (.inr ⟨q.1, .inl q.2⟩),
        .inr (.inl ⟨q.1, .inr q.2⟩), .inr (.inr ⟨q.1, .inr q.2⟩)]
    · rintro ⟨e, q⟩
      refine ⟨⟨φ x.1.2, x.2⟩, ?_, Prod.ext (Prod.ext ?_ (hφi _)) rfl⟩
      · rcases q with q | ⟨q, q' | q'⟩ | ⟨q, q' | q'⟩
        exacts [.inl (.inl (.inl (.inl q))), .inl (.inl (.inl (.inr ⟨q, q'⟩))),
          .inl (.inr ⟨q, q'⟩), .inl (.inl (.inr ⟨q, q'⟩)), .inr ⟨q, q'⟩]
      · show bump (φ (φ x.1.2)) = x.1.1
        rw [hφi, e]
  rw [← image]
  exact nonempty_homeomorph_ball_of_isBallPair hT hf hfi.injOn

variable (N : ℕ) (pos : Bool)

/-- **From the strands into both crossings thick there is one piece** whose part of thickness two is
a disc. -/
theorem isDigon_intoThick : IsDigon (bif pos then -1 else 1) (intoThick N pos) := by
  have rise := isWalled_riseTerm (N := N) pos (step_thick (posIndex pos)).1
    (step_thick (posIndex pos)).2
  obtain ⟨T, e, hc, hd, ht⟩ :=
    ((isWalled_straight (N := N) pos).1.stack (isWalled_riseTerm pos
      (step_smooth (posIndex_ne pos)).1 (step_smooth (posIndex_ne pos)).2.2)).stack
      ((rise.stack ((isWalled_pinchTerms pos).stack
            (isWalled_fallTerm pos (step_thick (posIndex pos)).1
              (step_thick (posIndex pos)).2))).stack
        (rise.stack (isWalled_pinchTerms pos)))
  refine ⟨scaleTerm _ T, ?_, hd, ?_, congrArg (List.map (scaleTerm _)) e⟩
  · show (_ : SymPoly N ℤ) * T.coeff = _
    rw [hc, mul_one]
    exact congrArg _ ((by decide +kernel : ∀ pos : Bool,
      -(outerSign (posIndex pos) (fun _ : Fin 2 => (1 : Fin 2)) *
        outerSign (negIndex pos) (fun _ : Fin 2 => (0 : Fin 2))) = bif pos then -1 else 1) pos)
  · show Nonempty (thickPart 2 T.pieces ≃ₜ _)
    rw [ht]
    obtain ⟨hA, hB, hC⟩ := intoTimes_eq
    cases pos
    · exact nonempty_homeomorph_wallsOver 0 2 (.inl ⟨rfl, rfl⟩) hA hB hC (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact nonempty_homeomorph_wallsOver 2 0 (.inr ⟨rfl, rfl⟩) hA hB hC (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)

/-- **From both crossings thick to the strands there is one piece** whose part of thickness two is a
disc. -/
theorem isDigon_fromThick : IsDigon (bif pos then 1 else -1) (fromThick N pos) := by
  obtain ⟨straight, back⟩ := isWalled_straight (N := N) pos
  have fall := (isWalled_pinchTerms pos).stack (isWalled_fallTerm (N := N) pos
    (step_thick (negIndex pos)).1 (step_thick (negIndex pos)).2)
  obtain ⟨T, e, hc, hd, ht⟩ :=
    (fall.stack ((isWalled_riseTerm pos (step_thick (negIndex pos)).1
      (step_thick (negIndex pos)).2).stack fall)).stack
      ((isWalled_fallTerm pos (step_smooth (posIndex_ne pos).symm).1
        (step_smooth (posIndex_ne pos).symm).2.2).stack ((back.stack straight).stack back))
  refine ⟨scaleTerm _ T, ?_, hd, ?_, congrArg (List.map (scaleTerm _)) e⟩
  · show (_ : SymPoly N ℤ) * T.coeff = _
    rw [hc, mul_one]
    exact congrArg _ ((by decide +kernel : ∀ pos : Bool,
      -(outerSign (negIndex pos) (oneSmooth (negIndex pos)) *
        outerSign (posIndex pos) (oneSmooth (negIndex pos))) = bif pos then 1 else -1) pos)
  · show Nonempty (thickPart 2 T.pieces ≃ₜ _)
    rw [ht]
    obtain ⟨hA, hB, hC⟩ := fromTimes_eq
    cases pos
    · exact nonempty_homeomorph_wallsOver 2 0 (.inr ⟨rfl, rfl⟩) hA hB hC (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact nonempty_homeomorph_wallsOver 0 2 (.inl ⟨rfl, rfl⟩) hA hB hC (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)

end StandardBigon

end FoamCat
