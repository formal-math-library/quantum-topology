import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.Rebracket
import Canon.Lemmas.StandardForms.AssociatorIndependence.Walk

/-!
# Diagrams of bracketed braids

A bracketed braid is a tangle whose levels are crossings and moves of brackets and whose strands are
directed upwards. There is a diagram for every braid word and all brackets above and below, and the
numbers of the strands at the bottom determine the walks along the strands.

## Main definitions

* `Published2.Links.BracketedBraid.IsLevels`: the levels of a bracketed braid.
* `Published2.Links.BracketedBraid.IsBraid`: the diagrams of a braid word.

## Main results

* `Published2.Links.BracketedBraid.exists_isBraid`: there is a diagram for every braid word.
* `Published2.Links.BracketedBraid.IsBraid.walk_eq`: the strands of a diagram.
-/

namespace Published2.Links.BracketedBraid

open FiniteTypeFoundations (IsChainOf IsMove isChainOf_nil isChainOf_cons isChainOf_append)
open Kontsevich (Level)
open Kontsevich.Level (Shape)
open Kontsevich.Level.Shape (pair leftWord rightWord)
open NonAssocWord (substAt)
open StandardForms.AssociatorIndependence
open StrandChord.MonomialCoherence (leftComb length_leftComb)

/-- The levels `ls`, from the top down, lead from the brackets `w` above to the brackets `w'` below.
Each of them has one crossing or one move of brackets, and the letters of the crossings are `l`. -/
inductive IsLevels : List Shape → NonAssocWord Unit → NonAssocWord Unit → List (ℕ × Bool) → Prop
  | nil (w : NonAssocWord Unit) : IsLevels [] w w []
  | crossing (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) {ls : List Shape}
      {w : NonAssocWord Unit} {l : List (ℕ × Bool)} :
      IsLevels ls (substAt pair t i) w l →
        IsLevels (.crossing pos t i (hi := hi) :: ls) (substAt pair t i) w ((i, pos) :: l)
  | move (rev : Bool) (t : FreeMagma Unit) (i : ℕ) (A B C : FreeMagma Unit) (hi : i < t.length)
      {ls : List Shape} {w : NonAssocWord Unit} {l : List (ℕ × Bool)} :
      IsLevels ls (substAt (if rev then rightWord A B C else leftWord A B C) t i) w l →
        IsLevels (.move rev t i A B C (hi := hi) :: ls)
          (substAt (if rev then leftWord A B C else rightWord A B C) t i) w l

/-! ### Strands directed upwards -/

/-- The word of signs with given brackets all of whose strands are directed upwards. -/
def up : NonAssocWord Unit → NonAssocWord Bool := WithOne.map (FreeMagma.map fun _ => true)

/-- The brackets of a word of upward strands. -/
theorem unsigned_up (w : NonAssocWord Unit) : Level.unsigned (up w) = w := by
  refine WithOne.cases_on w rfl fun t => ?_
  show ((FreeMagma.map (fun _ => ()) (FreeMagma.map (fun _ => true) t) : FreeMagma Unit) :
    NonAssocWord Unit) = t
  congr 1
  induction t with
  | ih1 x => rfl
  | ih2 a b iha ihb => rw [map_mul, map_mul, iha, ihb]

/-- Two words of upward strands side by side. -/
theorem up_mul (u v : NonAssocWord Unit) : up (u * v) = up u * up v := by
  cases u <;> cases v <;> rfl

/-- The signs of a word of upward strands. -/
theorem signList_up (w : NonAssocWord Unit) :
    Level.signList (up w) = List.replicate w.length true := by
  refine WithOne.cases_on w rfl fun t => ?_
  rw [NonAssocWord.length_coe]
  induction t with
  | ih1 x => rfl
  | ih2 a b iha ihb =>
    show Level.signList (up ((a : NonAssocWord Unit) * (b : NonAssocWord Unit))) =
      List.replicate (a.length + b.length) true
    rw [up_mul, Level.signList_mul, iha, ihb, List.replicate_add]

open Diagram (Elementary) in
/-- Upward strands on the left of a level do not matter for its orientation. -/
theorem orientedRow_replicate_append (i : ℕ) (s : List Elementary) (t b : List Bool) :
    Diagram.Sliced.orientedRow (List.replicate i .id ++ s) (List.replicate i true ++ t)
      (List.replicate i true ++ b) = Diagram.Sliced.orientedRow s t b := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [List.replicate_succ, Diagram.Sliced.orientedRow] using ih

/-- The level of a crossing of upward strands. -/
theorem exists_level_crossing (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    ∃ L : Level, L.shape = .crossing pos t i (hi := hi) ∧ L.top = up (substAt pair t i) ∧
      L.bottom = up (substAt pair t i) := by
  have hl : (substAt pair t i).length = i + (2 + (t.length - 1 - i)) := by
    have h1 := NonAssocWord.length_substAt pair t i hi
    have h2 : pair.length = 2 := rfl
    omega
  refine ⟨⟨.crossing pos t i (hi := hi), up (substAt pair t i), up (substAt pair t i),
    unsigned_up _, unsigned_up _, ?_⟩, rfl, rfl, rfl⟩
  have h0 := orientedRow_replicate_append (t.length - 1 - i) [] [] []
  simp only [List.append_nil] at h0
  rw [signList_up, hl, List.replicate_add, List.replicate_add]
  show Diagram.Sliced.orientedRow (List.replicate i .id ++ [if pos then .crossPos else .crossNeg] ++
    List.replicate (t.length - 1 - i) .id) _ _ = true
  rw [List.append_assoc, orientedRow_replicate_append]
  cases pos <;> simpa [Diagram.Sliced.orientedRow, List.replicate_succ] using h0

/-- Moves of brackets above the levels of a braid. -/
theorem isLevels_of_isMove {S : List Level} {u v : NonAssocWord Bool} (h : IsChainOf S u v)
    (hS : ∀ L ∈ S, IsMove L) {ls : List Shape} {w : NonAssocWord Unit} {l : List (ℕ × Bool)}
    (h' : IsLevels ls (Level.unsigned v) w l) :
    IsLevels (Level.shapes S ++ ls) (Level.unsigned u) w l := by
  induction S generalizing u with
  | nil => rwa [← isChainOf_nil.1 h]
  | cons L S ih =>
    obtain ⟨rfl, h0⟩ := isChainOf_cons.1 h
    obtain ⟨rev, t, i, A, B, C, hi, hL⟩ := hS L List.mem_cons_self
    replace h0 := ih h0 fun M hM => hS M (List.mem_cons_of_mem _ hM)
    rw [L.unsigned_bottom, hL] at h0
    rw [L.unsigned_top, hL, Level.shapes, List.map_cons, hL]
    exact .move rev t i A B C hi h0

/-- **There are levels for every braid word** and all brackets above and below. -/
theorem exists_isLevels {w' : NonAssocWord Unit} (l : List (ℕ × Bool)) {w : NonAssocWord Unit}
    (h : w.length = w'.length) (hl : ∀ x ∈ l, x.1 + 1 < w.length) :
    ∃ S, IsChainOf S (up w) (up w') ∧ IsLevels (Level.shapes S) w w' l := by
  have hm : ∀ {v v' : NonAssocWord Unit}, v.length = v'.length →
      Level.signList (up v) = Level.signList (up v') := fun h => by
    rw [signList_up, signList_up, h]
  induction l generalizing w with
  | nil =>
    obtain ⟨S, h1, h2⟩ := FiniteTypeFoundations.exists_moves (hm h)
    have h3 := isLevels_of_isMove h1 h2 (.nil _)
    rw [List.append_nil, unsigned_up, unsigned_up] at h3
    exact ⟨S, h1, h3⟩
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    obtain ⟨k, hk⟩ : ∃ k, w.length = k + 2 := ⟨w.length - 2, by omega⟩
    have hi : x.1 < (leftComb k).length := by
      rw [length_leftComb]
      omega
    have hp : (substAt pair (leftComb k) x.1).length = w.length := by
      have h1 := NonAssocWord.length_substAt pair (leftComb k) x.1 hi
      have h2 := length_leftComb k
      have h3 : pair.length = 2 := rfl
      omega
    obtain ⟨S₁, h1, h2⟩ := FiniteTypeFoundations.exists_moves (hm hp.symm)
    obtain ⟨L, hL, ht, hb⟩ := exists_level_crossing x.2 (leftComb k) x.1 hi
    obtain ⟨S₂, h3, h4⟩ := ih (hp.trans h) fun y hy => hp ▸ hl y (List.mem_cons_of_mem _ hy)
    refine ⟨S₁ ++ L :: S₂, isChainOf_append.2 ⟨_, h1, isChainOf_cons.2 ⟨ht, hb ▸ h3⟩⟩, ?_⟩
    have h5 := isLevels_of_isMove h1 h2 (ls := L.shape :: Level.shapes S₂) (w := w')
      (l := x :: l) (by rw [hL, unsigned_up]; exact .crossing x.2 _ x.1 hi h4)
    rw [unsigned_up] at h5
    rwa [Level.shapes, List.map_append]

/-! ### The tangle of the levels -/

/-- A level of a braid with `n` strands: all its strands go through, and it exchanges at most two
of them. -/
structure IsBraidShape (n : ℕ) (l : Shape) : Prop where
  above_length : l.above.length = n
  below_length : l.below.length = n
  not_isCupEnd (p : ℕ) : ¬ l.IsCupEnd p
  thru_thru (p : ℕ) : l.thru (l.thru p) = p

/-- The number of strands is the same above and below all levels of a braid. -/
theorem IsLevels.isBraidShape {ls : List Shape} {w w' : NonAssocWord Unit} {l : List (ℕ × Bool)}
    (h : IsLevels ls w w' l) : w.length = w'.length ∧ ∀ s ∈ ls, IsBraidShape w.length s := by
  induction h with
  | nil w => exact ⟨rfl, fun s hs => absurd hs List.not_mem_nil⟩
  | crossing pos t i hi _ ih =>
    refine ⟨ih.1, List.forall_mem_cons.2 ⟨⟨rfl, rfl, fun _ => id, fun p => ?_⟩, ih.2⟩⟩
    simp only [Shape.thru]
    split_ifs <;> omega
  | move rev t i A B C hi _ ih =>
    obtain ⟨h1, h2⟩ := Shape.width_move rev t i A B C hi
    have e : (substAt (if rev then rightWord A B C else leftWord A B C) t i).length =
        (substAt (if rev then leftWord A B C else rightWord A B C) t i).length := by
      change (substAt (if rev then leftWord A B C else rightWord A B C) t i).length + 1 = _ at h1
      change (substAt (if rev then rightWord A B C else leftWord A B C) t i).length + 1 = _ at h2
      omega
    rw [e] at ih
    exact ⟨ih.1, List.forall_mem_cons.2 ⟨⟨rfl, e, fun _ => id, fun p => rfl⟩, ih.2⟩⟩

/-- The upper end of the strand with the lower end `i`. -/
def upperEnd : List Shape → ℕ → ℕ
  | [], i => i
  | l :: ls, i => l.thru (upperEnd ls i)

/-- A strand stays among the `n` strands of a level. -/
theorem thru_lt {n : ℕ} {l : Shape} (h : IsBraidShape n l) {p : ℕ} (hp : p < n) : l.thru p < n := by
  have h1 := (Shape.simpleThrough_row (l := l) (h.above_length.symm ▸ hp) (h.not_isCupEnd p)).2.1
  rwa [h.below_length] at h1

/-- The upper end of a strand is one of `n` points. -/
theorem upperEnd_lt {n : ℕ} {ls : List Shape} (h : ∀ l ∈ ls, IsBraidShape n l) {i : ℕ}
    (hi : i < n) : upperEnd ls i < n := by
  induction ls with
  | nil => exact hi
  | cons l ls ih =>
    exact thru_lt (h l List.mem_cons_self) (ih fun m hm => h m (List.mem_cons_of_mem _ hm))

/-- Different strands have different upper ends. -/
theorem upperEnd_injective {n : ℕ} {ls : List Shape} (h : ∀ l ∈ ls, IsBraidShape n l) :
    Function.Injective (upperEnd ls) := by
  induction ls with
  | nil => exact fun _ _ => id
  | cons l ls ih =>
    exact (Function.LeftInverse.injective (h l List.mem_cons_self).thru_thru).comp
      (ih fun m hm => h m (List.mem_cons_of_mem _ hm))

variable {n : ℕ} {S : List Level} {u v : NonAssocWord Bool}

/-- The points through which the strand with the lower end `i` passes, from the bottom to the
top. -/
def arc (S : List Level) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range (S.length + 1)).map fun k =>
    (S.length - k, upperEnd ((Level.shapes S).drop (S.length - k)) i)

/-- The points of a strand. -/
theorem mem_arc {i : ℕ} {x : ℕ × ℕ} :
    x ∈ arc S i ↔ x.1 ≤ S.length ∧ x.2 = upperEnd ((Level.shapes S).drop x.1) i := by
  simp only [arc, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Nat.sub_le _ _, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨S.length - x.1, by omega, Prod.ext (by simp only; omega) ?_⟩
    rw [h2]
    simp only
    rw [Nat.sub_sub_self h1]

/-- A strand passes through every point once. -/
theorem nodup_arc (i : ℕ) : (arc S i).Nodup := by
  refine List.Nodup.map_on (fun a ha b hb h => ?_) List.nodup_range
  have := congrArg Prod.fst h
  simp only [List.mem_range] at ha hb this
  omega

/-- A strand begins at its lower end. -/
theorem head?_arc (i : ℕ) : (arc S i).head? = some (S.length, i) := by
  rw [arc, List.range_succ_eq_map, List.map_cons, List.head?_cons, Nat.sub_zero,
    List.drop_of_length_le (by simp [Level.shapes])]
  rfl

/-- A strand ends at its upper end. -/
theorem getLast?_arc (i : ℕ) : (arc S i).getLast? = some (0, upperEnd (Level.shapes S) i) := by
  rw [arc, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat, Nat.sub_self,
    List.drop_zero]

/-- Every point is listed once. -/
theorem nodup_allPoints : (allPoints u S).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun j _ => List.nodup_range.map fun p q h => (Prod.mk.inj h).2, ?_⟩
  refine (List.nodup_range (n := S.length + 1)).imp fun {j k} hjk => ?_
  intro x hx hx'
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨q, -, h⟩ := List.mem_map.1 hx'
  exact hjk (Prod.mk.inj h).1.symm

section

variable (hS : ∀ l ∈ Level.shapes S, IsBraidShape n l)
  (hd : cutDirs u S = List.replicate (S.length + 1) (List.replicate n true))

include hd

/-- On every cut there are `n` upward strands. -/
theorem getD_cutDirs {j : ℕ} (hj : j ≤ S.length) :
    (cutDirs u S).getD j [] = List.replicate n true := by
  rw [hd, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]

/-- The points of the cuts. -/
theorem mem_allPoints {x : ℕ × ℕ} : x ∈ allPoints u S ↔ x.1 ≤ S.length ∧ x.2 < n := by
  simp only [allPoints, Level.cutPoints, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨j, hj, p, hp, rfl⟩
    rw [getD_cutDirs hd (by omega), List.length_replicate] at hp
    exact ⟨Nat.le_of_lt_succ hj, hp⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x.1, Nat.lt_succ_of_le h1, x.2, by rwa [getD_cutDirs hd h1, List.length_replicate], rfl⟩

/-- The strands are directed upwards at every point. -/
theorem isUpAt_eq {x : ℕ × ℕ} (h1 : x.1 ≤ S.length) (h2 : x.2 < n) : isUpAt u S x = true := by
  rw [isUpAt, getD_cutDirs hd h1, List.getD_eq_getElem _ _ (by rwa [List.length_replicate]),
    List.getElem_replicate]

/-- The strands enter at the bottom. -/
theorem isEntering_iff {x : ℕ × ℕ} (hx : x ∈ allPoints u S) :
    isEntering u S x = true ↔ x.1 = S.length := by
  obtain ⟨h1, h2⟩ := (mem_allPoints hd).1 hx
  simp [isEntering, isUpAt_eq hd h1 h2]

/-- The strands leave at the top. -/
theorem isLeaving_iff {x : ℕ × ℕ} (hx : x ∈ allPoints u S) :
    isLeaving u S x = true ↔ x.1 = 0 := by
  obtain ⟨h1, h2⟩ := (mem_allPoints hd).1 hx
  simp [isLeaving, isUpAt_eq hd h1 h2]

include hS

/-- From a point a strand goes to the point above it. -/
theorem nextPoint_eq {j q : ℕ} (hj : j < S.length) (hq : q < n) :
    nextPoint u S (j + 1, q) =
      some (j, ((Level.shapes S)[j]'(by simpa [Level.shapes])).thru q) := by
  have hj' : j < (Level.shapes S).length := by simpa [Level.shapes]
  have hb := hS _ (List.getElem_mem hj')
  have hu : isUpAt u S (j + 1, q) = true := isUpAt_eq hd (by simp only; omega) hq
  have hm := thru_lt hb hq
  obtain ⟨h1, -, -⟩ := Shape.simpleThrough_row (l := (Level.shapes S)[j])
    (p := (Level.shapes S)[j].thru q) (by rwa [hb.above_length]) (hb.not_isCupEnd _)
  have h2 := Diagram.simpleThrough_simpleThrough_of_lt (s := (Level.shapes S)[j].row)
    (x := (true, (Level.shapes S)[j].thru q)) (by
      rw [Shape.simpleEnds_row.1, hb.above_length]
      exact hm)
  rw [h1, hb.thru_thru] at h2
  rw [nextPoint, if_neg (by simp [isLeaving, hu]), if_pos hu, Diagram.Sliced.exit]
  simp only [Nat.add_sub_cancel]
  rw [Diagram.Sliced.layer, List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map, h2]
  rfl

omit hd in
/-- The upper end of a strand below a cut is one of `n` points. -/
theorem upperEnd_drop_lt (j : ℕ) {i : ℕ} (hi : i < n) :
    upperEnd ((Level.shapes S).drop j) i < n :=
  upperEnd_lt (fun l hl => hS l (List.mem_of_mem_drop hl)) hi

/-- The points of a strand follow one another. -/
theorem isChain_arc {i : ℕ} (hi : i < n) :
    (arc S i).IsChain fun x y => nextPoint u S x = some y := by
  rw [List.isChain_iff_getElem]
  intro k hk
  have hk' : k < S.length := by
    rw [arc, List.length_map, List.length_range] at hk
    omega
  simp only [arc, List.getElem_map, List.getElem_range]
  obtain ⟨j, hj⟩ : ∃ j, S.length - k = j + 1 := ⟨S.length - k - 1, by omega⟩
  have hj' : j < S.length := by omega
  have hj'' : j < (Level.shapes S).length := by simpa [Level.shapes]
  rw [hj, show S.length - (k + 1) = j by omega, nextPoint_eq hS hd hj' (upperEnd_drop_lt hS _ hi),
    List.drop_eq_getElem_cons hj'']
  rfl

/-- The lower ends of the strands through the points of a cut. -/
theorem exists_mem_arc {x : ℕ × ℕ} (hx : x ∈ allPoints u S) : ∃ i : Fin n, x ∈ arc S i := by
  obtain ⟨h1, h2⟩ := (mem_allPoints hd).1 hx
  have hb : ∀ l ∈ (Level.shapes S).drop x.1, IsBraidShape n l :=
    fun l hl => hS l (List.mem_of_mem_drop hl)
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective
    (f := fun i : Fin n => (⟨_, upperEnd_lt hb i.2⟩ : Fin n))).1
    (fun i j h => Fin.ext (upperEnd_injective hb (congrArg Fin.val h))) ⟨x.2, h2⟩
  exact ⟨i, mem_arc.2 ⟨h1, (congrArg Fin.val hi).symm⟩⟩

/-- **The tangle of a bracketed braid**: all strands are directed upwards and numbered by their
lower ends. -/
theorem exists_tangleDiagram (hj : Level.IsProduct u S v) :
    ∃ T : TangleDiagram u v n 0, T.slices = S ∧ ∀ i, T.walk (.inl i) = arc S i := by
  have hinj : ∀ i j : Fin n, ∀ x, x ∈ arc S i → x ∈ arc S j → i = j := fun i j x hi hj =>
    Fin.ext (upperEnd_injective (fun l hl => hS l (List.mem_of_mem_drop hl))
      ((mem_arc.1 hi).2.symm.trans (mem_arc.1 hj).2))
  have hsub : ∀ i : Fin n, ∀ x ∈ arc S i, x ∈ allPoints u S := fun i x hx =>
    (mem_allPoints hd).2 ⟨(mem_arc.1 hx).1, (mem_arc.1 hx).2 ▸ upperEnd_drop_lt hS _ i.2⟩
  refine ⟨⟨S, hj, Sum.elim (fun i => arc S i) Fin.elim0, ?_, fun i => isChain_arc hS hd i.2, ?_, ?_,
    fun j => j.elim0, fun j => j.elim0⟩, rfl, fun _ => rfl⟩
  · rw [List.ofFn_zero, List.flatten_nil, List.append_nil]
    refine (List.perm_ext_iff_of_nodup (List.nodup_flatten.2 ⟨?_, ?_⟩) nodup_allPoints).2
      fun x => ?_
    · intro l hl
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hl
      exact nodup_arc _
    · exact List.pairwise_ofFn.2 fun i j hij x hi hj => hij.ne (hinj i j x hi hj)
    · rw [List.mem_flatten]
      constructor
      · rintro ⟨l, hl, hx⟩
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hl
        exact hsub i x hx
      · intro hx
        obtain ⟨i, hi⟩ := exists_mem_arc hS hd hx
        exact ⟨_, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, hi⟩
  · refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 fun i j h => ?_)
      (((nodup_allPoints).filter _).map (Option.some_injective _))).2 fun o => ?_
    · simp only [Sum.elim_inl, head?_arc, Option.some_inj, Prod.mk.injEq, true_and] at h
      exact Fin.ext h
    · simp only [List.mem_ofFn', Set.mem_range, Sum.elim_inl, head?_arc, List.mem_map,
        List.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        have hx : (S.length, (i : ℕ)) ∈ allPoints u S := (mem_allPoints hd).2 ⟨le_rfl, i.2⟩
        exact ⟨_, ⟨hx, (isEntering_iff hd hx).2 rfl⟩, rfl⟩
      · rintro ⟨x, ⟨hx, he⟩, rfl⟩
        exact ⟨⟨x.2, ((mem_allPoints hd).1 hx).2⟩,
          congrArg some (Prod.ext ((isEntering_iff hd hx).1 he).symm rfl)⟩
  · refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 fun i j h => ?_)
      (((nodup_allPoints).filter _).map (Option.some_injective _))).2 fun o => ?_
    · simp only [Sum.elim_inl, getLast?_arc, Option.some_inj, Prod.mk.injEq, true_and] at h
      exact Fin.ext (upperEnd_injective hS h)
    · simp only [List.mem_ofFn', Set.mem_range, Sum.elim_inl, getLast?_arc, List.mem_map,
        List.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        have hx : (0, upperEnd (Level.shapes S) i) ∈ allPoints u S :=
          (mem_allPoints hd).2 ⟨Nat.zero_le _, upperEnd_lt hS i.2⟩
        exact ⟨_, ⟨hx, (isLeaving_iff hd hx).2 rfl⟩, rfl⟩
      · rintro ⟨x, ⟨hx, he⟩, rfl⟩
        obtain ⟨i, hi⟩ := exists_mem_arc hS hd hx
        have h0 := (isLeaving_iff hd hx).1 he
        have h2 := (mem_arc.1 hi).2
        rw [h0, List.drop_zero] at h2
        exact ⟨i, congrArg some (Prod.ext h0.symm h2.symm)⟩

end

/-! ### Diagrams of braids -/

/-- The tangle `T` is a diagram of a braid with the brackets `w` above and `w'` below: its levels
have crossings with the letters `l`, from the top down, and moves of brackets, and its strands are
directed upwards and numbered by their lower ends. -/
structure IsBraid {w w' : NonAssocWord Unit} (T : TangleDiagram (up w) (up w') n 0)
    (l : List (ℕ × Bool)) : Prop where
  isLevels : IsLevels (Level.shapes T.slices) w w' l
  head?_walk (i : Fin n) : (T.walk (.inl i)).head? = some (T.slices.length, (i : ℕ))

/-- The strands of a braid are directed upwards on all cuts. -/
theorem cutDirs_eq {w w' : NonAssocWord Unit} {l : List (ℕ × Bool)}
    (h : IsLevels (Level.shapes S) w w' l) (hj : Level.IsProduct (up w) S v) :
    cutDirs (up w) S = List.replicate (S.length + 1) (List.replicate w.length true) := by
  have key : ∀ L : Level, IsBraidShape w.length L.shape →
      Level.signList L.top = List.replicate w.length true →
        Level.signList L.bottom = List.replicate w.length true := fun L hb hL => by
    obtain ⟨h1, h2, h3, -, -⟩ := Shape.dirs_of_orientedRow L.oriented
    rw [hb.below_length] at h2
    refine List.eq_replicate_iff.2 ⟨h2, fun b hb' => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb'
    rw [h2] at hq
    have h4 := h3 (L.shape.thru q) (hb.above_length.symm ▸ thru_lt hb hq) (hb.not_isCupEnd _)
    rw [hb.thru_thru, hL, List.getD_eq_getElem _ _ (h2.symm ▸ hq),
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact thru_lt hb hq),
      List.getElem_replicate] at h4
    exact h4
  have hb := h.isBraidShape.2
  have ht := signList_up w
  generalize up w = t at hj ht
  clear h
  induction S generalizing t with
  | nil => exact congrArg (· :: []) ht
  | cons L S ih =>
    obtain ⟨h1, h2⟩ := List.cons.inj hj
    have h3 := ih (fun s hs => hb s (List.mem_cons_of_mem _ hs)) L.bottom h2
      (key L (hb _ List.mem_cons_self) (h1 ▸ ht))
    show Level.signList t :: cutDirs L.bottom S = _
    rw [ht, h3]
    rfl

/-- A list in which a partial function gives every next member, until it is undefined, is determined
by its first member. -/
theorem eq_of_isChain {α : Type*} {f : α → Option α} {l l' : List α}
    (h : l.IsChain fun x y => f x = some y) (h' : l'.IsChain fun x y => f x = some y)
    (h0 : l.head? = l'.head?) (h1 : ∀ x, l.getLast? = some x → f x = none)
    (h1' : ∀ x, l'.getLast? = some x → f x = none) : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons => exact absurd h0 (by simp)
  | cons a l ih =>
    cases l' with
    | nil => exact absurd h0 (by simp)
    | cons b l' =>
      obtain rfl : a = b := by simpa using h0
      cases l with
      | nil =>
        cases l' with
        | nil => rfl
        | cons c l' =>
          have := h1 a rfl
          rw [(List.isChain_cons_cons.1 h').1] at this
          exact absurd this (by simp)
      | cons c l =>
        cases l' with
        | nil =>
          have := h1' a rfl
          rw [(List.isChain_cons_cons.1 h).1] at this
          exact absurd this (by simp)
        | cons c' l' =>
          obtain ⟨e, h⟩ := List.isChain_cons_cons.1 h
          obtain ⟨e', h'⟩ := List.isChain_cons_cons.1 h'
          rw [ih h h' (by rw [List.head?_cons, List.head?_cons, ← e, e']) (fun x hx => h1 x (by
            rw [List.getLast?_cons_cons]; exact hx)) (fun x hx => h1' x (by
            rw [List.getLast?_cons_cons]; exact hx))]

namespace IsBraid

variable {w w' : NonAssocWord Unit} {T : TangleDiagram (up w) (up w') n 0} {l : List (ℕ × Bool)}

/-- The strands of a diagram of a braid. -/
theorem walk_eq (hT : IsBraid T l) (hn : w.length = n) (i : Fin n) :
    T.walk (.inl i) = arc T.slices i := by
  subst hn
  have hS := hT.isLevels.isBraidShape.2
  have hd := cutDirs_eq hT.isLevels T.joins
  refine eq_of_isChain (T.arc_chain i) (isChain_arc hS hd i.2)
    ((hT.head?_walk i).trans (head?_arc _).symm) (fun x hx => ?_) fun x hx => ?_
  · have h1 := T.arc_stops.mem_iff.1 ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)
    simp only [hx, List.mem_map, List.mem_filter, Option.some_inj, exists_eq_right] at h1
    rw [nextPoint, if_pos h1.2]
  · rw [getLast?_arc, Option.some_inj] at hx
    subst hx
    rw [nextPoint, if_pos ((isLeaving_iff hd ((mem_allPoints hd).2
      ⟨Nat.zero_le _, upperEnd_lt hS i.2⟩)).2 rfl)]

end IsBraid

/-- There is a diagram for every braid word and all brackets above and below. -/
theorem exists_isBraid {w w' : NonAssocWord Unit} (hw : w.length = n) (hw' : w'.length = n)
    (l : List (ℕ × Bool)) (hl : ∀ x ∈ l, x.1 + 1 < n) :
    ∃ T : TangleDiagram (up w) (up w') n 0, IsBraid T l := by
  subst hw
  obtain ⟨S, hj, h⟩ := exists_isLevels l hw'.symm hl
  obtain ⟨T, rfl, hT⟩ := exists_tangleDiagram h.isBraidShape.2 (cutDirs_eq h hj) hj
  exact ⟨T, h, fun i => by rw [hT, head?_arc]⟩

end Published2.Links.BracketedBraid
