/-
The element of the levels of a diagram with a ring inserted.
-/
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Diagram
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.StrandChord.GlueSupport
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.PullComp

/-!
# The levels of a diagram with a ring inserted

The strands of a diagram with a ring put in are the old ones, moved, those of fifteen points
near the ring, and points that carry no chord.  The composed element is the product of that of
the old diagram and one element on fifteen strands, the same for every diagram.

* `Kontsevich.ParenthesizedDiagram.IsRingInsertion`: a diagram is another with a ring put in.
* `Kontsevich.ringComposite`: the element of the ring.
* `Kontsevich.ParenthesizedDiagram.IsRingInsertion.composite_eq`: the composed element.
-/

open StrandChord
open StrandChord.CompletedChordAlgebra (pull glue rMatrix SupportedOn)
open Kontsevich.Level.Shape (ringShape ringShapes ringDirs)

noncomputable section

namespace Kontsevich

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The three strands of one of the five cuts of a ring. -/
def ringSlot (a : Fin 5) (x : Fin 5 × Fin 3) : Option (Fin 3) :=
  if x.1 = a then some x.2 else none

/-- The strands of a ring that are directed upwards. -/
def ringTurn (x : Fin 5 × Fin 3) : Bool := decide (x.2 = 2)

/-- A strand of a ring is on one of its cuts when its first coordinate is that cut. -/
theorem ringSlot_eq_some_iff {a : Fin 5} {x : Fin 5 × Fin 3} {i : Fin 3} :
    ringSlot a x = some i ↔ x = (a, i) := by
  revert a x i
  decide

/-- A place lies over one of three single strands from `p` when it is so many places from `p`. -/
theorem cabling_one_eq_some_iff {n p : ℕ} {y : Fin n} {i : Fin 3} :
    Level.Shape.cabling p 1 1 1 y = some i ↔ (y : ℕ) = p + (i : ℕ) := by
  have := i.isLt
  unfold Level.Shape.cabling
  split_ifs <;> simp only [Option.some.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
    false_iff] <;> omega

/-- Cabled over three single strands from `p`, the element of the first two is that of the
strands `p` and `p + 1`. -/
theorem pull_cabling_rMatrix {n p : ℕ} (hn : p + 1 < n) :
    pull R (Level.Shape.cabling (n := n) p 1 1 1) (rMatrix R (0 : Fin 3) 1).val =
      (rMatrix R (⟨p, by omega⟩ : Fin n) ⟨p + 1, hn⟩).val := by
  refine congrArg Units.val (pullU_rMatrix_of_filter R
    (Level.Shape.cabling (n := n) p 1 1 1) (by decide) (a := (⟨p, by omega⟩ : Fin n))
    (b := ⟨p + 1, hn⟩) ?_ ?_) <;>
    refine Finset.ext fun c => ?_ <;>
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, cabling_one_eq_some_iff] <;>
    simp

variable (R) in
/-- The elements of the levels of a ring below its maximum, on the three strands of the ring. -/
def ringFactor (Φ : CompletedChordAlgebra R (Fin 3)) : Fin 5 → CompletedChordAlgebra R (Fin 3) :=
  ![Φ, (rMatrix R (0 : Fin 3) 1).val, (rMatrix R (0 : Fin 3) 1).val, Ring.inverse Φ, 1]

/-- The composed element of a ring. -/
def ringComposite (Φ : CompletedChordAlgebra R (Fin 3)) :
    CompletedChordAlgebra R (Fin 5 × Fin 3) :=
  glue R (fun x => (x, 0)) ringTurn
    (List.ofFn fun a => pull R (ringSlot a) (ringFactor R Φ a)).prod

namespace ParenthesizedDiagram

variable {k : ℕ}

/-- `D'` is the diagram `D` with a ring put in round the strand at the point `p` of the cut `j`
with bracketing `t`, the ring being the last component. -/
structure IsRingInsertion (D : ParenthesizedDiagram k) (j : ℕ) (t : FreeMagma Unit) (p : ℕ)
    (D' : ParenthesizedDiagram (k + 1)) : Prop where
  /-- The place is one for a ring. -/
  site : D.IsRingSite j t p
  /-- The levels are those with a ring put in. -/
  levels_eq : D'.levels = D.insertLevels j t p site.lt_leaves
  /-- So are the directions. -/
  dirs_eq : D'.dirs = D.insertDirs j p
  /-- So are the walks. -/
  walk_eq : D'.walk = D.insertWalk j p

/-- At every place for a ring one can be put in. -/
theorem IsRingSite.exists_isRingInsertion {D : ParenthesizedDiagram k} {j p : ℕ}
    {t : FreeMagma Unit} (h : D.IsRingSite j t p) : ∃ D', D.IsRingInsertion j t p D' :=
  let ⟨D', h1, h2, h3⟩ := h.exists_insertion
  ⟨D', h, h1, h2, h3⟩

/-- The short strands at the cut `r`, as at most `w` strands numbered from the left. -/
def cutStrand (D : ParenthesizedDiagram k) (r w : ℕ) (s : D.Strand) : Option (Fin w) :=
  if h : s.1.1 = r ∧ s.1.2 < w then some ⟨s.1.2, h.2⟩ else none

/-- A strand is one of a cut when it lies there. -/
theorem cutStrand_eq_some_iff (D : ParenthesizedDiagram k) {r w : ℕ} {s : D.Strand} {i : Fin w} :
    D.cutStrand r w s = some i ↔ s.1 = (r, (i : ℕ)) := by
  unfold cutStrand
  constructor
  · intro hi
    split_ifs at hi with hs
    obtain rfl := Option.some.inj hi
    exact Prod.ext hs.1 rfl
  · intro hi
    rw [dif_pos ⟨congrArg Prod.fst hi, (congrArg Prod.snd hi).trans_lt i.isLt⟩]
    exact congrArg some (Fin.ext (congrArg Prod.snd hi))

/-- The elements of the levels, from the top down. -/
theorem ofFn_levelValue (D : ParenthesizedDiagram k) (Φ : CompletedChordAlgebra R (Fin 3)) :
    List.ofFn (D.levelValue Φ) =
      D.levels.mapIdx fun r l => pull R (D.cutStrand r l.width) (Level.Shape.value Φ l) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, List.getElem_mapIdx]
  rfl

namespace IsRingInsertion

variable {D : ParenthesizedDiagram k} {D' : ParenthesizedDiagram (k + 1)} {j p : ℕ}
  {t : FreeMagma Unit} (h : D.IsRingInsertion j t p D')
include h

/-- The points of the cuts with a ring put in. -/
theorem cutPoints_eq :
    Level.cutPoints D'.dirs D'.levels.length =
      Level.cutPoints (D.insertDirs j p) (D.insertLevels j t p h.site.lt_leaves).length := by
  rw [h.dirs_eq, h.levels_eq]

/-- An old point is one of the cuts. -/
theorem shiftCut_mem {x : ℕ × ℕ} (hx : x ∈ Level.cutPoints D.dirs D.levels.length) :
    shiftCut j x ∈ Level.cutPoints D'.dirs D'.levels.length := by
  rw [h.cutPoints_eq, h.site.mem_cutPoints_insert]
  unfold shiftCut
  split_ifs with hlt
  · exact Or.inl ⟨hlt.le, hx⟩
  · exact Or.inr (Or.inr ⟨by simp only; omega, by simpa using hx⟩)

/-- A point near the ring is one of the cuts. -/
theorem ringPoint_mem (b : Fin 5 × Fin 3) :
    (j + 1 + (b.1 : ℕ), p + (b.2 : ℕ)) ∈ Level.cutPoints D'.dirs D'.levels.length := by
  rw [h.cutPoints_eq, h.site.mem_cutPoints_insert]
  have := h.site.lt_leaves
  exact Or.inr (Or.inl (by simp only; omega))

/-- An old strand in the diagram with a ring. -/
def oldStrand (s : D.Strand) : D'.Strand := ⟨shiftCut j s.1, h.shiftCut_mem s.2⟩

/-- A strand near the ring. -/
def ringStrand (b : Fin 5 × Fin 3) : D'.Strand :=
  ⟨(j + 1 + (b.1 : ℕ), p + (b.2 : ℕ)), h.ringPoint_mem b⟩

/-- Different old strands stay different. -/
theorem oldStrand_injective : Function.Injective h.oldStrand := by
  intro a b hab
  have := congrArg Subtype.val hab
  simp only [oldStrand, shiftCut] at this
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    split_ifs at this <;> simp only [Prod.ext_iff] at this <;> omega

/-- The strands near the ring are different. -/
theorem ringStrand_injective : Function.Injective h.ringStrand := by
  intro a b hab
  have := congrArg Subtype.val hab
  simp only [ringStrand, Prod.ext_iff] at this
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- An old strand is none near the ring. -/
theorem oldStrand_ne_ringStrand (s : D.Strand) (b : Fin 5 × Fin 3) :
    h.oldStrand s ≠ h.ringStrand b := by
  intro hab
  have := congrArg Subtype.val hab
  simp only [oldStrand, ringStrand, shiftCut] at this
  split_ifs at this <;> simp only [Prod.ext_iff] at this <;> omega

/-- The old strand that a strand is, if it is one. -/
def toOld (x : D'.Strand) : Option D.Strand := Function.partialInv h.oldStrand x

/-- The strand near the ring that a strand is, if it is one. -/
def toRing (x : D'.Strand) : Option (Fin 5 × Fin 3) := Function.partialInv h.ringStrand x

/-- `toOld` inverts `oldStrand`. -/
theorem toOld_eq_some_iff (x : D'.Strand) (s : D.Strand) :
    h.toOld x = some s ↔ h.oldStrand s = x :=
  Function.Injective.isPartialInv h.oldStrand_injective s x

/-- `toRing` inverts `ringStrand`. -/
theorem toRing_eq_some_iff (x : D'.Strand) (b : Fin 5 × Fin 3) :
    h.toRing x = some b ↔ h.ringStrand b = x :=
  Function.Injective.isPartialInv h.ringStrand_injective b x

/-- The old levels carry the old elements, moved. -/
theorem pull_cutStrand_old (Φ : CompletedChordAlgebra R (Fin 3)) {r r' : ℕ} {l : Level.Shape}
    (hr : r < D.levels.length) (hl : D.levels[r] = l) (hr' : r' = if r < j then r else r + 6) :
    pull R (D'.cutStrand r' l.width) (Level.Shape.value Φ l) =
      pull R h.toOld (pull R (D.cutStrand r l.width) (Level.Shape.value Φ l)) := by
  subst hl hr'
  rw [CompletedChordAlgebra.pull_pull]
  congr 2
  funext x
  refine Option.ext fun i => ?_
  simp only [Option.bind_eq_some_iff, toOld_eq_some_iff, cutStrand_eq_some_iff]
  constructor
  · intro hx
    have hmem : (r, (i : ℕ)) ∈ Level.cutPoints D.dirs D.levels.length :=
      D.mem_cutPoints_iff.2 ⟨hr, (Level.Shape.cutWidth_eq hr).symm ▸ i.isLt⟩
    refine ⟨⟨(r, (i : ℕ)), hmem⟩, Subtype.ext ?_, rfl⟩
    show shiftCut j (r, (i : ℕ)) = x.1
    unfold shiftCut
    rw [hx]
    split_ifs <;> rfl
  · rintro ⟨s, rfl, hs⟩
    show shiftCut j s.1 = _
    unfold shiftCut
    rw [hs]
    split_ifs <;> rfl

/-- The levels of a ring carry the elements of the ring. -/
theorem value_ringShape (Φ : CompletedChordAlgebra R (Fin 3)) (a : Fin 5) :
    Level.Shape.value Φ (ringShape t p h.site.lt_leaves a.succ) =
      pull R (Level.Shape.cabling p 1 1 1) (ringFactor R Φ a) := by
  have hp := h.site.lt_leaves
  have hs := Level.Shape.length_splitLeaf t p
  have hw : p + 1 < (ringShape t p hp 2).width ∧ p + 1 < (ringShape t p hp 3).width := by
    simp only [Level.Shape.width, (Level.Shape.length_ringShape t p hp 2).1,
      (Level.Shape.length_ringShape t p hp 3).1]
    simp
    omega
  fin_cases a
  · rfl
  · show Level.Shape.value Φ (.crossing true (Level.Shape.splitLeaf t p) p (hi := _)) = _
    simp only [Level.Shape.value]
    exact (dif_pos hw.1).trans (pull_cabling_rMatrix hw.1).symm
  · show Level.Shape.value Φ (.crossing true (Level.Shape.splitLeaf t p) p (hi := _)) = _
    simp only [Level.Shape.value]
    exact (dif_pos hw.2).trans (pull_cabling_rMatrix hw.2).symm
  · rfl
  · exact (map_one _).symm

/-- The levels of a ring carry the elements of the ring, on its strands. -/
theorem pull_cutStrand_ring (Φ : CompletedChordAlgebra R (Fin 3)) (a : Fin 5) :
    pull R (D'.cutStrand (j + 1 + (a : ℕ)) (ringShape t p h.site.lt_leaves a.succ).width)
        (Level.Shape.value Φ (ringShape t p h.site.lt_leaves a.succ)) =
      pull R h.toRing (pull R (ringSlot a) (ringFactor R Φ a)) := by
  have hp := h.site.lt_leaves
  have hw : (ringShape t p hp a.succ).width = t.length + 2 := by
    rw [Level.Shape.width, (Level.Shape.length_ringShape t p hp a.succ).1,
      if_neg (Fin.succ_ne_zero a)]
  rw [h.value_ringShape, CompletedChordAlgebra.pull_pull, CompletedChordAlgebra.pull_pull]
  congr 2
  funext x
  refine Option.ext fun i => ?_
  simp only [Option.bind_eq_some_iff, toRing_eq_some_iff, cutStrand_eq_some_iff,
    cabling_one_eq_some_iff, ringSlot_eq_some_iff]
  constructor
  · rintro ⟨y, hy, hi⟩
    exact ⟨(a, i), Subtype.ext
      (hy.trans (Prod.ext (y := (j + 1 + (a : ℕ), p + (i : ℕ))) rfl hi)).symm, rfl⟩
  · rintro ⟨b, rfl, rfl⟩
    exact ⟨⟨p + (i : ℕ), by omega⟩, rfl, rfl⟩

/-- The product of the elements of the levels of a ring. -/
theorem prod_mapIdx_ringShapes (Φ : CompletedChordAlgebra R (Fin 3)) :
    ((ringShapes t p h.site.lt_leaves).mapIdx fun i (l : Level.Shape) =>
        pull R (D'.cutStrand (i + j) l.width) (Level.Shape.value Φ l)).prod =
      pull R h.toRing (List.ofFn fun a => pull R (ringSlot a) (ringFactor R Φ a)).prod := by
  have e0 : pull R (D'.cutStrand (0 + j) (ringShape t p h.site.lt_leaves 0).width)
    (Level.Shape.value Φ (ringShape t p h.site.lt_leaves 0)) = 1 := map_one _
  have e : ∀ (n : ℕ) (F : Fin n → Level.Shape) (G : ℕ → Level.Shape → CompletedChordAlgebra R D'.Strand),
      (List.ofFn F).mapIdx G = List.ofFn fun a : Fin n => G a (F a) := fun n F G =>
    List.ext_getElem (by simp) fun i _ _ => by simp
  have e1 : ∀ a : Fin 5, pull R (D'.cutStrand ((a : ℕ) + 1 + j)
      (ringShape t p h.site.lt_leaves a.succ).width)
      (Level.Shape.value Φ (ringShape t p h.site.lt_leaves a.succ)) =
      pull R h.toRing (pull R (ringSlot a) (ringFactor R Φ a)) := fun a => by
    rw [show (a : ℕ) + 1 + j = j + 1 + (a : ℕ) by omega]
    exact h.pull_cutStrand_ring Φ a
  rw [ringShapes, List.ofFn_succ, List.mapIdx_cons, e, List.prod_cons, e0, one_mul,
    map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext e1))

/-- The product of the elements of the levels. -/
theorem prod_levelValue (Φ : CompletedChordAlgebra R (Fin 3)) :
    (List.ofFn (D'.levelValue Φ)).prod =
      pull R h.toOld (List.ofFn (D.levelValue Φ)).prod *
        pull R h.toRing (List.ofFn fun a => pull R (ringSlot a) (ringFactor R Φ a)).prod := by
  classical
  have hlt := h.site.lt_length
  have hr6 := h.site.length_ringShapes
  set f' := fun (r : ℕ) (l : Level.Shape) =>
    pull R (D'.cutStrand r l.width) (Level.Shape.value Φ l) with hf'
  set f := fun (r : ℕ) (l : Level.Shape) =>
    pull R (D.cutStrand r l.width) (Level.Shape.value Φ l) with hf
  have hlen : (D.levels.take j).length = j := by rw [List.length_take]; omega
  have h1 : (D.levels.take j).mapIdx f' = ((D.levels.take j).mapIdx f).map (pull R h.toOld) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_mapIdx, List.length_take] at hi
    rw [List.getElem_mapIdx, List.getElem_map, List.getElem_mapIdx]
    exact h.pull_cutStrand_old Φ (by omega) List.getElem_take.symm (by rw [if_pos (by omega)])
  have h3 : (D.levels.drop j).mapIdx (fun i => f' (i + (j + 6))) =
      ((D.levels.drop j).mapIdx fun i => f (i + j)).map (pull R h.toOld) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_mapIdx, List.length_drop] at hi
    rw [List.getElem_mapIdx, List.getElem_map, List.getElem_mapIdx]
    exact h.pull_cutStrand_old Φ (r := i + j) (by omega)
      ((getElem_congr_idx (Nat.add_comm i j)).trans List.getElem_drop.symm)
      (by rw [if_neg (by omega)]; omega)
  have h2 := h.prod_mapIdx_ringShapes Φ
  have e' : D'.levels.mapIdx f' =
      (D.levels.take j).mapIdx f' ++ ((ringShapes t p h.site.lt_leaves).mapIdx fun i => f' (i + j)) ++
        (D.levels.drop j).mapIdx fun i => f' (i + (j + 6)) := by
    rw [congrArg (List.mapIdx f') h.levels_eq, insertLevels, List.mapIdx_append,
      List.mapIdx_append, List.length_append, hlen, hr6]
  have e : D.levels.mapIdx f =
      (D.levels.take j).mapIdx f ++ (D.levels.drop j).mapIdx fun i => f (i + j) := by
    conv_lhs => rw [congrArg (List.mapIdx f) (List.take_append_drop j D.levels).symm]
    rw [List.mapIdx_append, hlen]
  rw [ofFn_levelValue, ofFn_levelValue, ← hf', ← hf, e', e, List.prod_append, List.prod_append,
    List.prod_append, h1, h3, h2, ← map_list_prod (pull R h.toOld), ← map_list_prod (pull R h.toOld), map_mul]
  have hc : ∀ X Y, Commute (pull R h.toOld X) (pull R h.toRing Y) := fun X Y =>
    CompletedChordAlgebra.commute_of_supportedOn_of_disjoint (Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hx
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hx'
      exact h.oldStrand_ne_ringStrand s b
        (((h.toOld_eq_some_iff x s).1 hs).trans ((h.toRing_eq_some_iff x b).1 hb).symm))
      (CompletedChordAlgebra.supportedOn_pull _ X) (CompletedChordAlgebra.supportedOn_pull _ Y)
  rw [mul_assoc, mul_assoc]
  exact congrArg _ (hc _ _).symm.eq

/-- **The composed element of a diagram with a ring** is that of the diagram, moved, times that of
the ring. -/
theorem composite_eq (Φ : CompletedChordAlgebra R (Fin 3)) :
    D'.composite Φ = pull R h.toOld (D.composite Φ) * pull R h.toRing (ringComposite Φ) := by
  have hp0 : ∀ {ι : Type}, Function.Injective fun s : ι => (s, 0) :=
    fun {_} _ _ e => (Prod.mk.inj e).1
  have hup : (fun s => D'.isUp (h.oldStrand s).1) = fun s : D.Strand => D.isUp s.1 := by
    funext s
    show (D'.dirs.getD (shiftCut j s.1).1 []).getD (shiftCut j s.1).2 false = _
    rw [h.dirs_eq]
    exact h.site.getD_insertDirs_shiftCut
  have hturn : (fun b => D'.isUp (h.ringStrand b).1) = ringTurn := by
    funext b
    obtain ⟨a, b⟩ := b
    show (D'.dirs.getD (j + 1 + (a : ℕ)) []).getD (p + (b : ℕ)) false = _
    rw [h.dirs_eq, h.site.getD_insertDirs, if_neg (by omega), if_pos (by omega)]
    obtain ⟨h0, h1, h2⟩ := h.site.getD_ringDirs_ring
    fin_cases b <;> simp [ringTurn, h0, h1, h2, -List.getD_eq_getElem?_getD]
  unfold composite ringComposite
  rw [h.prod_levelValue, CompletedChordAlgebra.glue_mul_of_supportedOn hp0 ?_
      (CompletedChordAlgebra.supportedOn_pull _ _) (CompletedChordAlgebra.supportedOn_pull _ _),
    CompletedChordAlgebra.glue_pull_of_injective h.toOld_eq_some_iff hp0,
    CompletedChordAlgebra.glue_pull_of_injective h.toRing_eq_some_iff hp0, hup, hturn,
    ← CompletedChordAlgebra.pull_glue_of_injective h.toOld_eq_some_iff hp0,
    ← CompletedChordAlgebra.pull_glue_of_injective h.toRing_eq_some_iff hp0]
  intro x hx y hy hxy
  obtain rfl : x = y := hxy
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hy
  exact absurd (((h.toOld_eq_some_iff x s).1 hs).trans ((h.toRing_eq_some_iff x b).1 hb).symm)
    (h.oldStrand_ne_ringStrand s b)

end IsRingInsertion

end ParenthesizedDiagram

end Kontsevich

end
