/-
The levels of a parenthesised diagram as slices of the combinatorial Kontsevich integral.
-/
import Canon.Lemmas.FurtherTheory.LevelSlices.Level
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramValue
import Canon.Lemmas.StatementNotions.Kontsevich.TangleClosure

/-!
# Parenthesised diagrams as products of slices

The levels of a decomposed parenthesised diagram whose crossings join upward strands are slices that
present the same link, and the integral of the diagram with the Knizhnik–Zamolodchikov associator,
taken modulo isolated chords, is the combinatorial Kontsevich integral of these slices.

## Main results

* `FurtherTheory.LevelSlices.isPresentation_slices`: the slices present the link.
* `FurtherTheory.LevelSlices.toReduced_combinatorialIntegral`: the two integrals agree.
-/

namespace FurtherTheory.LevelSlices

open StrandChord Kontsevich Diagram StrandChord.combinatorialKontsevich

/-- Two products of which one begins and the other ends with a factor `1` agree when they do so
after a shift. -/
theorem prod_map_range_shift {M : Type*} [Monoid M] {n : ℕ} (A B : ℕ → M) (h0 : A 0 = 1)
    (hB : ∀ j, j + 1 = n → B j = 1) (h : ∀ j, j + 1 < n → B j = A (j + 1)) :
    ((List.range n).map B).prod = ((List.range n).map A).prod := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, hB m rfl, mul_one, ← List.range_succ, List.range_succ_eq_map,
      List.map_cons, List.prod_cons, h0, one_mul, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun j hj => h j (by simpa using hj))

/-- A gluing that keeps all strands apart is multiplicative on factors on disjoint sets of
strands. -/
theorem glue_map_prod {α ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {p : ι → κ}
    (hp : Function.Injective p) (r : ι → Bool) (f : ι → ℕ) (c : α → ℕ)
    (x : α → CompletedChordAlgebra ℂ ι)
    (hx : ∀ a, CompletedChordAlgebra.SupportedOn ℂ {s | f s = c a} (x a)) (l : List α)
    (hl : l.Pairwise fun a b => c a ≠ c b) :
    CompletedChordAlgebra.glue ℂ (fun s => (p s, 0)) r (l.map x).prod =
        (l.map fun a => CompletedChordAlgebra.glue ℂ (fun s => (p s, 0)) r (x a)).prod ∧
      CompletedChordAlgebra.SupportedOn ℂ {s | ∃ a ∈ l, f s = c a} (l.map x).prod := by
  have hp0 : Function.Injective fun s => (p s, 0) := fun s t h => hp (Prod.mk.inj h).1
  induction l with
  | nil =>
    refine ⟨CompletedChordAlgebra.glue_one hp0 _, fun d => ?_⟩
    rw [List.map_nil, List.prod_nil, GradedCompletion.component_one]
    split_ifs
    · rw [← map_one (ChordAlgebra.of ℂ ι)]
      exact ChordAlgebra.of_mem_supportedOn fun a ha => absurd (StrandChord.Diagram.count_one a) ha
    · exact zero_mem _
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    obtain ⟨h1, h2⟩ := ih hl.2
    simp only [List.map_cons, List.prod_cons]
    refine ⟨?_, ((hx a).mono ?_).mul (h2.mono ?_)⟩
    · rw [CompletedChordAlgebra.glue_mul_of_supportedOn hp0 ?_ (hx a) h2, h1]
      rintro s hs t ⟨b, hb, ht⟩ h
      obtain rfl := hp h
      exact absurd (hs.symm.trans ht) (hl.1 b hb)
    · exact fun s hs => ⟨a, List.mem_cons_self, hs⟩
    · exact fun s ⟨b, hb, hs⟩ => ⟨b, List.mem_cons_of_mem _ hb, hs⟩

section Diagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The slices of a diagram. -/
def slices : List BracketedSlice := D.slices.map slice

/-- The points of the cuts passed by a component, as strands between slices. -/
def walk (c : Fin k) : List (ℕ × ℕ) := (D.walk c).map fun x => (x.1 - 1, x.2)

variable {D}

/-- The slice at a place. -/
theorem getD_slices {j : ℕ} (hj : j < D.slices.length) :
    (slices D).getD j 1 = slice D.slices[j] := by
  simp [slices, List.getD_eq_getElem?_getD, hj]

/-- The directions along a cut are those below the level above it. -/
theorem getD_dirs_succ (j : ℕ) (hj : j < D.slices.length) :
    D.dirs.getD (j + 1) [] = Level.signList D.slices[j].bottom := by
  have h := congrArg (List.map Level.signList) D.joins
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map] at h
  have hdirs : D.dirs = Level.signList 1 :: D.slices.map (Level.signList ∘ Level.bottom) := h
  rw [hdirs, List.getD_cons_succ]
  simp [List.getD_eq_getElem?_getD, hj]

/-- The directions along a cut are those above the level below it. -/
theorem getD_dirs (j : ℕ) (hj : j < D.slices.length) :
    D.dirs.getD j [] = Level.signList D.slices[j].top := by
  show (D.slices.map (fun l : Level => Level.signList l.top) ++ [[]]).getD j [] = _
  rw [List.getD_append _ _ _ _ (by simpa using hj)]
  simp [List.getD_eq_getElem?_getD, hj]

/-- There are no points beyond the last level. -/
theorem getD_dirs_of_le (j : ℕ) (hj : D.slices.length ≤ j) : D.dirs.getD j [] = [] := by
  show (D.slices.map (fun l : Level => Level.signList l.top) ++ [[]]).getD j [] = _
  rw [List.getD_append_right _ _ _ _ (by simpa using hj)]
  rcases h : j - (D.slices.map fun l : Level => Level.signList l.top).length with _ | n <;> simp

/-- The directions at the lower end points of the slices are those along the cuts. -/
theorem bottomDirs_getD_slices (hu : ∀ l ∈ D.slices, IsUpward l) (j : ℕ) :
    ((slices D).getD j 1).bottomDirs = D.dirs.getD (j + 1) [] := by
  rcases Nat.lt_or_ge j D.slices.length with hj | hj
  · rw [getD_slices hj, (dirs_slice _ (hu _ (List.getElem_mem hj))).2, getD_dirs_succ j hj]
  · rw [getD_dirs_of_le _ (by omega), List.getD_eq_default _ _ (by simpa [slices] using hj)]
    rfl

/-- A point of a cut of a diagram. -/
theorem mem_cutPoints_iff {x : ℕ × ℕ} : x ∈ Level.cutPoints D.dirs D.levels.length ↔
    x.2 < (D.dirs.getD x.1 []).length := by
  have hlen : D.levels.length = D.slices.length := List.length_map _
  obtain ⟨j, p⟩ := x
  simp only [Level.cutPoints, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', p', hp', rfl, rfl⟩
    exact hp'
  · intro h
    refine ⟨j, ?_, p, h, rfl, rfl⟩
    by_contra hj
    rw [getD_dirs_of_le j (by omega)] at h
    exact Nat.not_lt_zero _ h

/-- The strand between two slices as the strand of the diagram through the same point of the cut. -/
def toStrand (hu : ∀ l ∈ D.slices, IsUpward l) (x : combinatorialKontsevich.Strand (slices D)) :
    D.Strand :=
  ⟨(x.1.1 + 1, x.1.2), mem_cutPoints_iff.2 (by
    have := x.2
    rwa [bottomDirs_getD_slices hu] at this)⟩

/-- Different strands go to different strands. -/
theorem toStrand_injective (hu : ∀ l ∈ D.slices, IsUpward l) :
    Function.Injective (toStrand hu) := fun x y h => by
  have h' := Prod.mk.inj (congrArg (fun s : D.Strand => s.1) h)
  exact Subtype.ext (Prod.ext (Nat.succ.inj h'.1) h'.2)

/-- The part of the integral at the cut below a slice is the value of the next level. -/
theorem glue_interfaceValue (hu : ∀ l ∈ D.slices, IsUpward l) (j : ℕ)
    (hj : j + 1 < D.levels.length) :
    CompletedChordAlgebra.glue ℂ
        (fun p : Fin ((slices D).getD j 1).bottomDirs.length =>
          (toStrand hu ⟨(j, p), p.2⟩, 0)) (fun _ => true) (interfaceValue (slices D) j) =
      CompletedChordAlgebra.glue ℂ (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
        (D.levelValue kzAssociator ⟨j + 1, hj⟩) := by
  have hlen : D.levels.length = D.slices.length := List.length_map _
  have hj' : j + 1 < D.slices.length := hlen ▸ hj
  set L := D.slices[j + 1] with hL
  have hlast : D.slices[j].bottom = L.top := by
    have h := congrArg (fun l => l.getD (j + 1) 1) D.joins
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left, hj', show j < D.slices.length by
      omega] using h.symm
  have hdirs : ((slices D).getD j 1).bottomDirs = Level.signList L.top := by
    rw [bottomDirs_getD_slices hu, getD_dirs _ hj']
  have hword : ((slices D).getD j 1).bottomWord = L.shape.above := by
    rw [getD_slices (by omega), ← L.unsigned_top, ← hlast, D.slices[j].unsigned_bottom]
    exact (words_slice _ _ _ D.slices[j].oriented).1
  have hm : ((slices D).getD j 1).bottomDirs.length = L.shape.width := by
    rw [hdirs]
    exact (Level.Shape.dirs_of_orientedRow L.oriented).1
  have hi : interfaceValue (slices D) j =
      CompletedChordAlgebra.glue ℂ (fun p => (p, 0))
          (fun p => !((slices D).getD j 1).bottomDirs.get p)
          (boundaryAssociator _ L.shape.above (BracketedSlice.topWord (slice L))) *
        tensorValue _ (pieces L.shape.row (Level.signList L.top) (Level.signList L.bottom)) 0 := by
    unfold interfaceValue reverseDown
    rw [getD_slices hj', hword, factors_slice]
  have hget : ∀ p : Fin ((slices D).getD j 1).bottomDirs.length,
      ((slices D).getD j 1).bottomDirs.get p = D.isUp (j + 1, p) := fun p => by
    rw [ParenthesizedDiagram.isUp, ← bottomDirs_getD_slices hu, List.getD_eq_getElem _ _ p.2]
    rfl
  have hlv : ∀ s : Level.Shape, D.levels[j + 1] = s → ∀ e : Fin s.width → D.Strand,
      (∀ i, (e i).1 = (j + 1, i.val)) →
      CompletedChordAlgebra.glue ℂ (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
        (D.levelValue kzAssociator ⟨j + 1, hj⟩) =
      CompletedChordAlgebra.glue ℂ (fun i => (e i, 0)) (fun i => D.isUp (e i).1)
        (Level.Shape.value kzAssociator s) := by
    rintro _ rfl e he
    have hf := fun (s : D.Strand) i => D.levelPoint_eq_some_iff ⟨j + 1, hj⟩ s i
    have hee : e = D.strandAt ⟨j + 1, hj⟩ := funext fun i => Subtype.ext (he i)
    subst hee
    exact CompletedChordAlgebra.glue_pull_of_injective hf (fun a b h => (Prod.mk.inj h).1) _ _
  have hup : ∀ pos tr i hi, L.shape = .crossing pos tr i (hi := hi) →
      ∀ p : Fin ((slices D).getD j 1).bottomDirs.length, p.val = i ∨ p.val = i + 1 →
        D.isUp (j + 1, p) = true := fun pos tr i hi hs p hp => by
    obtain ⟨h1, h2⟩ := hu L (List.getElem_mem hj') pos tr i hi hs
    rw [ParenthesizedDiagram.isUp, getD_dirs _ hj']
    rcases hp with hp | hp <;> rw [hp] <;> assumption
  have he : Function.Injective fun p : Fin ((slices D).getD j 1).bottomDirs.length =>
      toStrand hu ⟨(j, p), p.2⟩ := fun p q h =>
    Fin.ext (Prod.mk.inj (congrArg Subtype.val (toStrand_injective hu h))).2
  rw [hi, hlv L.shape (List.getElem_map _)
    (fun i => toStrand hu ⟨(j, i.cast hm.symm), (i.cast hm.symm).2⟩) fun i => rfl]
  simp only [hget]
  exact glue_level L.shape _ _ L.oriented hm (fun p => D.isUp (j + 1, p)) hup he

/-- The first level of a diagram carries no chords. -/
theorem levelValue_zero (h : 0 < D.levels.length) (Φ : CompletedChordAlgebra ℂ (Fin 3)) :
    D.levelValue Φ ⟨0, h⟩ = 1 := by
  have habove : (D.levels[0]).above = 1 := by
    have hb := congrArg (fun l => l.getD 0 1) D.brackets
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left, h] using hb
  have hv : Level.Shape.value Φ D.levels[0] = 1 := by
    revert habove
    generalize D.levels[0] = s
    intro habove
    have hl := congrArg NonAssocWord.length habove
    rw [NonAssocWord.length_one] at hl
    cases s with
    | @crossing pos tr i hi =>
      have := (Level.Shape.width_crossing pos tr i hi).1
      omega
    | @cap tr i hi => rfl
    | @cup tr i hi => rfl
    | @move rev tr i A B C hi =>
      have := (Level.Shape.width_move rev tr i A B C hi).1
      have := FreeMagma.length_pos A
      have := FreeMagma.length_pos B
      have hi' : i < tr.length := hi
      omega
  exact (congrArg _ hv).trans (map_one _)

/-- Below the last slice there are no chords. -/
theorem interfaceValue_last {j : ℕ} (hj : D.slices.length ≤ j + 1) :
    interfaceValue (slices D) j = 1 := by
  have h1 : (slices D).getD (j + 1) 1 = 1 :=
    List.getD_eq_default _ _ (by simpa [slices] using hj)
  unfold interfaceValue reverseDown
  rw [h1, map_one, show ∀ m u, boundaryAssociator m u 1 = 1 from fun m u => by cases u <;> rfl,
    CompletedChordAlgebra.glue_one fun p q h => (Prod.mk.inj h).1]
  exact one_mul _

/-- **The product of the slices is the product of the levels.** -/
theorem glue_orderedProduct (hu : ∀ l ∈ D.slices, IsUpward l) :
    CompletedChordAlgebra.glue ℂ (fun x => (toStrand hu x, 0)) (fun _ => true)
        (orderedProduct (slices D)) = D.composite kzAssociator := by
  have hlen : D.levels.length = D.slices.length := List.length_map _
  have hP : (slices D).length = D.levels.length := by rw [hlen]; exact List.length_map _
  have hid : Function.Injective fun s : D.Strand => s := fun s t h => h
  have hid0 : Function.Injective fun s : D.Strand => (s, 0) := fun s t h => (Prod.mk.inj h).1
  have htop0 : Function.Injective fun x : combinatorialKontsevich.Strand (slices D) =>
      (toStrand hu x, 0) := fun s t h => toStrand_injective hu (Prod.mk.inj h).1
  have hj0 : ∀ j, Function.Injective fun p : Fin ((slices D).getD j 1).bottomDirs.length =>
      ((⟨(j, p), p.2⟩ : combinatorialKontsevich.Strand (slices D)), 0) := fun j p q h =>
    Fin.ext (Prod.mk.inj (congrArg Subtype.val (Prod.mk.inj h).1)).2
  unfold orderedProduct ParenthesizedDiagram.composite
  have h1 := (glue_map_prod (toStrand_injective hu) (fun _ => true)
    (fun x : combinatorialKontsevich.Strand (slices D) => x.1.1) id
    (fun j => CompletedChordAlgebra.glue ℂ (fun p : Fin ((slices D).getD j 1).bottomDirs.length =>
        ((⟨(j, p), p.2⟩ : combinatorialKontsevich.Strand (slices D)), 0))
      (fun _ => false) (interfaceValue (slices D) j)) ?_ (List.range (slices D).length) ?_).1
  · rw [h1, List.ofFn_eq_map]
    have h2 := (glue_map_prod hid (fun s => D.isUp s.1) (fun s : D.Strand => s.1.1) Fin.val
      (D.levelValue kzAssociator) (D.supportedOn_levelValue kzAssociator)
      (List.finRange D.levels.length) ?_).1
    · let A : ℕ → CompletedChordAlgebra ℂ D.Strand := fun j =>
        if h : j < D.levels.length then
          CompletedChordAlgebra.glue ℂ (fun s => (s, 0)) (fun s => D.isUp s.1)
            (D.levelValue kzAssociator ⟨j, h⟩) else 1
      have hA : (List.finRange D.levels.length).map (fun a =>
          CompletedChordAlgebra.glue ℂ (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
            (D.levelValue kzAssociator a)) = (List.range D.levels.length).map A := by
        rw [← List.map_coe_finRange_eq_range, List.map_map]
        refine List.map_congr_left fun a _ => ?_
        show _ = if h : a.val < D.levels.length then _ else _
        rw [dif_pos a.2]
      rw [h2, hP, hA]
      refine prod_map_range_shift A _ ?_ (fun j hj => ?_) fun j hj => ?_
      · show (if h : 0 < D.levels.length then _ else _) = _
        split_ifs with h
        · rw [levelValue_zero h, CompletedChordAlgebra.glue_one hid0]
        · rfl
      · rw [interfaceValue_last (by omega), CompletedChordAlgebra.glue_one (hj0 j),
          CompletedChordAlgebra.glue_one htop0]
      · show _ = if h : j + 1 < D.levels.length then _ else _
        rw [dif_pos hj, ← glue_interfaceValue hu j hj]
        refine CompletedChordAlgebra.glue_glue ℂ (hj0 j) htop0 _ _ (fun p q h => hj0 j ?_)
          (fun _ => rfl) (fun a b h1 h2 => absurd h2 (lt_irrefl _)) (fun a => rfl) _
        exact Prod.ext (toStrand_injective hu (Prod.mk.inj h).1) rfl
    · exact (List.pairwise_lt_finRange _).imp fun h => Fin.val_ne_of_ne h.ne
  · intro j d
    rw [CompletedChordAlgebra.component_glue]
    refine ChordAlgebra.supportedOn_mono ?_ (ChordAlgebra.glue_mem_supportedOn
      (fun p q h => Fin.ext (Prod.mk.inj (congrArg Subtype.val (Prod.mk.inj h).1)).2) _
      (ChordAlgebra.mem_supportedOn_univ _))
    rintro _ ⟨p, -, rfl⟩
    rfl
  · exact List.pairwise_lt_range.imp fun h => h.ne

/-- The concatenation of lists of which the first and the last are empty, after a shift. -/
theorem flatMap_range_shift {γ : Type*} {n : ℕ} (A B : ℕ → List γ) (h0 : A 0 = [])
    (hB : ∀ j, j + 1 = n → B j = []) (h : ∀ j, j + 1 < n → B j = A (j + 1)) :
    (List.range n).flatMap B = (List.range n).flatMap A := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hB m rfl, List.append_nil,
      ← List.range_succ, List.range_succ_eq_map, List.flatMap_cons, h0, List.nil_append,
      List.flatMap_map]
    exact congrArg List.flatten (List.map_congr_left fun j hj => h j (by simpa using hj))

/-- The strands between the slices are the points of the cuts. -/
theorem strands_slices (hu : ∀ l ∈ D.slices, IsUpward l) : strands (slices D) =
    (Level.cutPoints D.dirs D.levels.length).map fun x => (x.1 - 1, x.2) := by
  have hlen : D.levels.length = D.slices.length := List.length_map _
  have hP : (slices D).length = D.levels.length := by rw [hlen]; exact List.length_map _
  unfold strands Level.cutPoints
  rw [hP, List.map_flatMap]
  refine flatMap_range_shift _ _ ?_ (fun j hj => ?_) fun j hj => ?_
  · rw [D.getD_dirs_zero]
    rfl
  · rw [bottomDirs_getD_slices hu, getD_dirs_of_le _ (by omega)]
    rfl
  · rw [bottomDirs_getD_slices hu, List.map_map]
    rfl

/-- The arcs of a slice are the strands of the row of its level. -/
theorem exit_rows {j : ℕ} (e : ℕ ⊕ ℕ) : Diagram.Sliced.exit D.rows (j, rowEnd e) =
    (j, rowEnd (arcEnd ((slices D).getD j 1).factors e)) := by
  have hrow : Diagram.Sliced.layer D.rows j = ((slices D).getD j 1).factors.map forget := by
    rcases Nat.lt_or_ge j D.slices.length with hj | hj
    · rw [getD_slices hj, factors_slice, map_forget_pieces D.slices[j].oriented]
      simp [Diagram.Sliced.layer, ParenthesizedDiagram.rows, ParenthesizedDiagram.levels,
        Level.shapes, List.getD_eq_getElem?_getD, hj]
    · rw [Diagram.Sliced.layer, List.getD_eq_default _ _ (by
        simpa [ParenthesizedDiagram.rows, ParenthesizedDiagram.levels, Level.shapes] using hj),
        List.getD_eq_default _ _ (by simpa [slices] using hj)]
      rfl
  rw [rowEnd_arcEnd, ← hrow]
  rfl

/-- The next point of a walk of a list with its entries renamed. -/
theorem formPerm_map {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β} {l : List α}
    (hf : Set.InjOn f {x | x ∈ l}) (hl : l.Nodup) {x : α} (hx : x ∈ l) :
    (l.map f).formPerm (f x) = f (l.formPerm x) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hl' : (l.map f).Nodup := hl.map_on fun a ha b hb h => hf ha hb h
  have h := List.formPerm_apply_getElem _ hl' i (by simpa using hi)
  rw [List.getElem_map] at h
  rw [h, List.formPerm_apply_getElem _ hl i hi, List.getElem_map]
  congr 1
  simp

/-- **The slices present the link**, when all crossings join upward strands. -/
theorem isPresentation_slices (hu : ∀ l ∈ D.slices, IsUpward l) (hD : D.slices ≠ []) :
    IsPresentation (slices D) (walk D) := by
  have hlen : D.levels.length = D.slices.length := List.length_map _
  have hpos : ∀ c, ∀ x ∈ D.walk c, x.1 ≠ 0 := fun c x hx h => by
    have := mem_cutPoints_iff.1 (D.mem_cutPoints_of_mem_walk hx)
    rw [h, D.getD_dirs_zero] at this
    exact Nat.not_lt_zero _ this
  refine ⟨by simpa [slices] using hD, ?_, ?_, fun c => ⟨by simpa [walk] using D.walk_ne_nil c, ?_⟩⟩
  · have h := congrArg (List.map Level.signList) D.joins
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map] at h
    have e1 : (slices D).map BracketedSlice.topDirs =
        D.slices.map (Level.signList ∘ Level.top) := by
      rw [slices, List.map_map]
      exact List.map_congr_left fun l hl => (dirs_slice l (hu l hl)).1
    have e2 : (slices D).map BracketedSlice.bottomDirs =
        D.slices.map (Level.signList ∘ Level.bottom) := by
      rw [slices, List.map_map]
      exact List.map_congr_left fun l hl => (dirs_slice l (hu l hl)).2
    rw [e1, e2]
    exact h
  · rw [strands_slices hu]
    have h := D.covers.map fun x : ℕ × ℕ => (x.1 - 1, x.2)
    rw [List.map_flatten, List.map_ofFn] at h
    exact h
  · intro x' hx'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    have hinj : Set.InjOn (fun x : ℕ × ℕ => (x.1 - 1, x.2)) {x | x ∈ D.walk c} := by
      rintro ⟨a, b⟩ ha ⟨a', b'⟩ hb h
      have h1 := hpos c _ ha
      have h2 := hpos c _ hb
      simp only [Prod.mk.injEq] at h h1 h2 ⊢
      omega
    have hnext := StatementNotions.CombinatorialKontsevich.nextPoint_walk D c hx
    rw [walk, formPerm_map hinj (D.nodup_walk c) hx]
    obtain ⟨j, p⟩ := x
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := Nat.exists_eq_succ_of_ne_zero (hpos c _ hx)
    have hp := mem_cutPoints_iff.1 (D.mem_cutPoints_of_mem_walk hx)
    have hup : ((slices D).getD j 1).bottomDirs.getD p true =
        StandardForms.AssociatorIndependence.isUpAt 1 D.slices (j + 1, p) := by
      rw [bottomDirs_getD_slices hu, StandardForms.AssociatorIndependence.isUpAt,
        StatementNotions.CombinatorialKontsevich.cutDirs_slices, List.getD_eq_getElem _ _ hp,
        List.getD_eq_getElem _ _ hp]
    rw [StandardForms.AssociatorIndependence.nextPoint] at hnext
    split_ifs at hnext with h1 h2
    · rw [← Option.some.inj hnext]
      show _ = if ((slices D).getD j 1).bottomDirs.getD p true then _ else _
      rw [hup, if_pos h2]
      show (fun x : ℕ × ℕ => (x.1 - 1, x.2)) (Level.cutPoint
        (Diagram.Sliced.exit D.rows (j, rowEnd (.inr p)))) =
          Sum.elim (fun q => (j - 1, q)) (fun q => (j, q))
            (arcEnd ((slices D).getD j 1).factors (.inr p))
      rw [exit_rows (D := D) (j := j) (.inr p)]
      cases arcEnd ((slices D).getD j 1).factors (.inr p) <;> rfl
    · rw [← Option.some.inj hnext]
      show _ = if ((slices D).getD j 1).bottomDirs.getD p true then _ else _
      rw [hup, if_neg h2]
      show (fun x : ℕ × ℕ => (x.1 - 1, x.2)) (Level.cutPoint
        (Diagram.Sliced.exit D.rows (j + 1, rowEnd (.inl p)))) =
          Sum.elim (fun q => (j, q)) (fun q => (j + 1, q))
            (arcEnd ((slices D).getD (j + 1) 1).factors (.inl p))
      rw [exit_rows (D := D) (j := j + 1) (.inl p)]
      cases arcEnd ((slices D).getD (j + 1) 1).factors (.inl p) <;> rfl

/-- The points of a walk lie on inner cuts. -/
theorem fst_ne_zero {c : Fin k} {x : ℕ × ℕ} (hx : x ∈ D.walk c) : x.1 ≠ 0 := fun h => by
  have := mem_cutPoints_iff.1 (D.mem_cutPoints_of_mem_walk hx)
  rw [h, D.getD_dirs_zero] at this
  exact Nat.not_lt_zero _ this

/-- A component passes the same points, between slices and along the cuts. -/
theorem mem_walk_iff (hu : ∀ l ∈ D.slices, IsUpward l)
    (s : combinatorialKontsevich.Strand (slices D)) (c : Fin k) :
    s.1 ∈ walk D c ↔ toStrand hu s ∈ D.strandsAlong c := by
  rw [D.mem_strandsAlong_iff, D.componentOf_eq_iff]
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := List.mem_map.1 h
    have h0 := fst_ne_zero hx
    have hs : (toStrand hu s).1 = x := by
      show (s.1.1 + 1, s.1.2) = x
      rw [← he]
      exact Prod.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)) rfl
    exact hs ▸ hx
  · exact fun h => List.mem_map.2 ⟨_, h, rfl⟩

/-- The place of an entry of a list with its entries renamed. -/
theorem idxOf_map {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β}
    (hf : Function.Injective f) (a : α) (l : List α) : (l.map f).idxOf (f a) = l.idxOf a := by
  rw [List.idxOf, List.findIdx_map, List.idxOf]
  refine congrArg (fun p => List.findIdx p _) (funext fun t => ?_)
  rw [Function.comp_apply, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, hf.eq_iff]

/-- The strands along a component, between slices and along the cuts. -/
theorem map_toStrand (hu : ∀ l ∈ D.slices, IsUpward l) (c : Fin k)
    (h : ∀ x ∈ walk D c, x.2 < ((slices D).getD x.1 1).bottomDirs.length) :
    ((walk D c).pmap (fun x hx => (⟨x, hx⟩ : combinatorialKontsevich.Strand (slices D))) h).map
      (toStrand hu) = D.strandsAlong c := by
  refine List.map_injective_iff.2 Subtype.val_injective ?_
  rw [ParenthesizedDiagram.strandsAlong, List.map_pmap, List.map_pmap, List.map_pmap,
    List.pmap_eq_map, List.map_id']
  refine (List.pmap_eq_map (f := fun x : ℕ × ℕ => (x.1 + 1, x.2)) h).trans ?_
  rw [walk, List.map_map]
  refine (List.map_congr_left (g := id) fun x hx => ?_).trans (List.map_id _)
  exact Prod.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fst_ne_zero hx))) rfl

/-- **The combinatorial integral with the Knizhnik–Zamolodchikov associator is the combinatorial
Kontsevich integral** modulo isolated chords. -/
theorem toReduced_combinatorialIntegral (hu : ∀ l ∈ D.slices, IsUpward l) (hD : D.slices ≠ []) :
    ChordDiagram.Space.Completed.toReduced ℂ k (D.combinatorialIntegral kzAssociator) =
      combinatorialKontsevich (slices D) (walk D) := by
  have h := isPresentation_slices hu hD
  have hc : ∀ s : combinatorialKontsevich.Strand (slices D), s.1 ∈ walk D
      ⟨(List.ofFn (walk D)).findIdx fun l => decide (s.1 ∈ l), h.findIdx_lt s⟩ := fun s => by
    have hlt := h.findIdx_lt s
    have := List.findIdx_getElem (p := fun l => decide (s.1 ∈ l)) (xs := List.ofFn (walk D))
      (w := by rwa [List.length_ofFn])
    simpa only [List.getElem_ofFn, decide_eq_true_eq] using this
  unfold combinatorialKontsevich
  rw [dif_pos h]
  funext d
  apply Subtype.ext
  show ChordDiagram.Space.toReduced ℂ k (ChordAlgebra.closures ℂ D.componentOf D.strandsAlong
      (GradedCompletion.component (ChordAlgebra.degreePart ℂ D.Strand) d
        (D.composite kzAssociator))) =
    ChordDiagram.Space.toReduced ℂ k (ChordAlgebra.closures ℂ _ _ _)
  rw [← glue_orderedProduct hu, CompletedChordAlgebra.component_glue]
  congr 1
  refine ChordAlgebra.closures_glue ℂ ?_ (fun s => (D.mem_strandsAlong_iff s _).2 rfl) ?_ _ ?_ ?_ _
  · exact fun s => List.mem_pmap.2 ⟨s.1, hc s, rfl⟩
  · exact fun s t e => toStrand_injective hu (Prod.mk.inj e).1
  · exact fun s => (D.mem_strandsAlong_iff _ _).1 ((mem_walk_iff hu s _).1 (hc s))
  · intro a b hab hlt
    refine Or.inl ?_
    have hidx := @idxOf_map _ _ instBEqOfDecidableEq inferInstance instBEqOfDecidableEq
      inferInstance _ (toStrand_injective hu)
    rw [← map_toStrand hu _ fun _ hx => h.lt_of_mem_walk _ hx]
    exact ((hidx _ _).trans_lt hlt).trans_eq (hidx _ _).symm

end Diagram

end FurtherTheory.LevelSlices
