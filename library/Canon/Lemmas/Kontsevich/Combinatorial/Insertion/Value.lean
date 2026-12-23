/-
The combinatorial integral of a diagram with a ring inserted.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Composite
import Canon.Lemmas.StrandChord.ClosuresBeads
import Canon.Lemmas.StrandChord.ClosuresDegreeOne
import Canon.Lemmas.StrandChord.ClosuresGraft

/-!
# The integral of a diagram with a ring inserted

The integral of a diagram with a ring put round a strand of its component `i` is the graft into
the circle `i` of one series on two circles, that of the ring put round the planar unknot.

* `Kontsevich.ParenthesizedDiagram.flatUnknot`: the planar unknot with one maximum.
* `Kontsevich.ParenthesizedDiagram.hopfRing`: a ring put round it.
* `Kontsevich.ParenthesizedDiagram.IsRingInsertion.combinatorialIntegral_eq`: the integral.
-/

open StrandChord
open StrandChord.CompletedChordAlgebra (pull)
open ChordDiagram (Space OnCircles)
open Kontsevich.Level.Shape (passPlace midPlace ringPath)

noncomputable section

namespace ChordDiagram

variable {R : Type*} [CommRing R]

/-- Grafting a diagram on two circles into the circle without chords gives the diagram back. -/
theorem Space.graft_ofWords_nil (a : Space R 2) :
    Space.graft (0 : Fin 1) a (Space.ofWords R fun _ => []) = a := by
  have key : (Space.graft (0 : Fin 1)).flip (Space.ofWords R fun _ => []) = LinearMap.id := by
    refine Space.hom_ext fun A => ?_
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    rw [LinearMap.flip_apply, Space.ofWords_of_isCode R isCode_empty, Space.graft_of_mk,
      LinearMap.id_apply, ← Space.ofWords_of_isCode R hu]
    have e : pairWords (0 : Fin 1) u (fun _ => []) = fun c => (u c).map fun a => 2 * a + 1 := by
      funext c
      refine Fin.lastCases ?_ (fun c => ?_) c
      · exact graftWords_last _ _ _ _ _
      · obtain rfl : c = 0 := Subsingleton.elim _ _
        exact (graftWords_self _ _ _ _ _).trans (List.append_nil _)
    rw [e, Space.ofWords_map_congr R u id (fun a => 2 * a + 1) (fun s t _ _ h => h)
      fun s t _ _ h => by simpa using h]
    simp
  exact DFunLike.congr_fun key a

end ChordDiagram

namespace Kontsevich

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The circle of a strand of a ring, `0` for the strand that the ring goes round. -/
def ringComponent (x : Fin 5 × Fin 3) : Fin 2 :=
  if (x.1 = 2 ∧ x.2 = 1) ∨ (x.1 ≠ 2 ∧ x.2 = 0) then 0 else 1

/-- The strands of a ring in their order along the two circles. -/
def ringAlong : Fin 2 → List (Fin 5 × Fin 3) :=
  ![[(0, 0), (1, 0), (2, 1), (3, 0), (4, 0)],
    [(0, 1), (1, 1), (2, 0), (3, 1), (4, 1), (4, 2), (3, 2), (2, 2), (1, 2), (0, 2)]]

/-- The strands along the circles of a ring are those on them. -/
theorem mem_ringAlong_iff : ∀ x c, x ∈ ringAlong c ↔ ringComponent x = c := by decide

/-- No strand is listed twice along a circle of a ring. -/
theorem nodup_ringAlong : ∀ c, (ringAlong c).Nodup := by decide

namespace ParenthesizedDiagram

variable {k : ℕ}

/-- The points of the walks, as strands, are the walks. -/
theorem map_val_strandsAlong (D : ParenthesizedDiagram k) (c : Fin k) :
    (D.strandsAlong c).map Subtype.val = D.walk c := by
  rw [strandsAlong, List.map_pmap, List.pmap_eq_map, List.map_id']

/-- The planar unknot with one maximum, directed downwards on its left side. -/
def flatUnknot : ParenthesizedDiagram 1 where
  slices :=
    let p : NonAssocWord Bool := .of false * .of true
    [⟨.cap (.of ()) 0 (hi := by decide), 1, p, rfl, rfl, by decide⟩,
      ⟨.cup (.of ()) 0 (hi := by decide), p, 1, rfl, rfl, by decide⟩]
  walk := fun _ => [(1, 0), (1, 1)]
  joins := rfl
  walk_follows := fun _ => ⟨(1, true, 0), by decide, by decide⟩
  exhausts := by decide
  walk_ne_nil := by decide
  walk_start := by decide

/-- A ring can be put round the left side of the planar unknot. -/
theorem isRingSite_flatUnknot : flatUnknot.IsRingSite 1 (.of () * .of ()) 0 where
  lt_length := by decide
  above_eq := rfl
  lt_leaves := by decide
  down := by decide

/-- The planar unknot with a ring round its left side. -/
def hopfRing : ParenthesizedDiagram 2 := isRingSite_flatUnknot.exists_isRingInsertion.choose

/-- It is a ring put in. -/
theorem isRingInsertion_hopfRing :
    flatUnknot.IsRingInsertion 1 (.of () * .of ()) 0 hopfRing :=
  isRingSite_flatUnknot.exists_isRingInsertion.choose_spec

/-- The planar unknot carries no chord. -/
theorem composite_flatUnknot (Φ : CompletedChordAlgebra R (Fin 3)) :
    flatUnknot.composite Φ = 1 := by
  have e : (List.ofFn (flatUnknot.levelValue Φ)).prod = 1 := by
    refine List.prod_eq_one fun X hX => ?_
    obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hX
    fin_cases r <;> exact map_one _
  rw [composite, e]
  exact CompletedChordAlgebra.glue_one (fun _ _ h => (Prod.mk.inj h).1) _

/-- With a ring put in at the point `p` of the cut `j`, whether a point can carry chords: it lies
on an old cut or is one of the three places of the ring on a new one. -/
def carriesChords (j p : ℕ) (z : ℕ × ℕ) : Bool :=
  decide (z.1 < j ∨ j + 6 ≤ z.1 ∨ (j < z.1 ∧ p ≤ z.2 ∧ z.2 < p + 3))

namespace IsRingInsertion

variable {D : ParenthesizedDiagram k} {D' : ParenthesizedDiagram (k + 1)} {j p : ℕ}
  {t : FreeMagma Unit} (h : D.IsRingInsertion j t p D')
include h

/-- Of the points that replace a point of a walk, those that can carry chords. -/
theorem filter_insertPoint {x : ℕ × ℕ} (hx : x ∈ Level.cutPoints D.dirs D.levels.length) :
    (D.insertPoint j p x).filter (carriesChords j p) =
      if x = (j, p) then
        ((ringAlong 0).map fun b => (h.ringStrand b).1) ++ [shiftCut j x]
      else [shiftCut j x] := by
  obtain ⟨r, b⟩ := x
  by_cases hxj : r = j
  swap
  · rw [if_neg fun e => hxj (congrArg Prod.fst e)]
    unfold insertPoint shiftCut
    simp only [hxj, if_false]
    split_ifs <;> simp [carriesChords] <;> omega
  subst hxj
  unfold insertPoint ringColumn
  rw [if_pos (show ((r, b) : ℕ × ℕ).1 = r from rfl)]
  have e7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  by_cases hbp : b = p
  · subst hbp
    rw [if_pos rfl]
    simp [h.site.down, e7, passPlace, midPlace, carriesChords, ringStrand, ringAlong, shiftCut,
      Nat.add_assoc]
  · rw [if_neg (show ¬ ((r, b) : ℕ × ℕ) = (r, p) by simp [hbp])]
    rcases Nat.lt_or_gt_of_ne hbp with hlt | hgt
    · split_ifs <;>
        simp [e7, passPlace, midPlace, carriesChords, shiftCut, hlt, Nat.not_le.2 hlt]
    · split_ifs <;>
        simp [e7, passPlace, midPlace, carriesChords, shiftCut, hbp, hgt.not_gt,
          show ¬ b + 2 < p + 3 by omega]

/-- The points of a walk that can carry chords. -/
theorem filter_walk (c : Fin k) :
    (D'.walk c.castSucc).filter (carriesChords j p) =
      (D.walk c).flatMap fun x => if x = (j, p) then
        ((ringAlong 0).map fun b => (h.ringStrand b).1) ++ [shiftCut j x]
      else [shiftCut j x] := by
  rw [h.walk_eq]
  simp only [insertWalk, Fin.snoc_castSucc, List.filter_flatMap]
  exact List.flatMap_congr fun x hx => h.filter_insertPoint (D.mem_cutPoints_of_mem_walk hx)

/-- The old strands and those near the ring are those at points that can carry chords. -/
theorem isSome_toOld_or_toRing (x : D'.Strand) :
    ((h.toOld x).isSome || (h.toRing x).isSome) = carriesChords j p x.1 := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Option.isSome_iff_exists, Option.isSome_iff_exists]
  simp only [h.toOld_eq_some_iff, h.toRing_eq_some_iff, carriesChords, decide_eq_true_eq]
  constructor
  · rintro (⟨s, rfl⟩ | ⟨b, rfl⟩)
    · simp only [oldStrand, shiftCut]
      split_ifs <;> omega
    · simp only [ringStrand]
      omega
  · have hxm : x.1 ∈ Level.cutPoints (D.insertDirs j p)
        (D.insertLevels j t p h.site.lt_leaves).length := h.cutPoints_eq.subst (motive := fun l =>
          x.1 ∈ l) x.2
    rintro (hlt | hge | ⟨h1, h2, h3⟩)
    · rcases h.site.mem_cutPoints_insert.1 hxm with ⟨-, hm⟩ | hm | hm
      · exact Or.inl ⟨⟨x.1, hm⟩, Subtype.ext (if_pos hlt)⟩
      · omega
      · omega
    · rcases h.site.mem_cutPoints_insert.1 hxm with ⟨hm, -⟩ | hm | ⟨-, hm⟩
      · omega
      · omega
      · refine Or.inl ⟨⟨_, hm⟩, Subtype.ext ?_⟩
        show shiftCut j (x.1.1 - 6, x.1.2) = x.1
        rw [shiftCut, if_neg (by simp only; omega)]
        exact Prod.ext (by simp only; omega) rfl
    · by_cases h6 : x.1.1 ≤ j + 5
      · refine Or.inr ⟨(⟨x.1.1 - (j + 1), by omega⟩, ⟨x.1.2 - p, by omega⟩), Subtype.ext ?_⟩
        exact Prod.ext (by simp only [ringStrand]; omega) (by simp only [ringStrand]; omega)
      · rcases h.site.mem_cutPoints_insert.1 hxm with ⟨hm, -⟩ | hm | ⟨-, hm⟩
        · omega
        · omega
        · refine Or.inl ⟨⟨_, hm⟩, Subtype.ext ?_⟩
          show shiftCut j (x.1.1 - 6, x.1.2) = x.1
          rw [shiftCut, if_neg (by simp only; omega)]
          exact Prod.ext (by simp only; omega) rfl

/-- The strands that can carry chords, in the order of the walks. -/
theorem map_filter_strandsAlong (c : Fin (k + 1)) :
    ((D'.strandsAlong c).filter fun x => (h.toOld x).isSome || (h.toRing x).isSome).map
        Subtype.val = (D'.walk c).filter (carriesChords j p) := by
  rw [← D'.map_val_strandsAlong c, List.filter_map]
  exact congrArg _ (List.filter_congr fun x _ => h.isSome_toOld_or_toRing x)

/-- **The closure.**  The closure of the composed element of a diagram with a ring is the graft
of the series of the ring and the integral of the diagram. -/
theorem combinatorialIntegral_eq_graft_series {Φ : CompletedChordAlgebra R (Fin 3)}
    {G : Space.Completed R 2}
    (hG : ∀ d, (G d : Space R 2) = ChordAlgebra.closures R ringComponent ringAlong
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 5 × Fin 3)) d
        (ringComposite Φ)))
    {i : Fin k} (hi : (j, p) ∈ D.walk i) :
    D'.combinatorialIntegral Φ =
      Space.Completed.graft i G (D.combinatorialIntegral Φ) := by
  let s₀ : D.Strand := ⟨(j, p), D.mem_cutPoints_of_mem_walk hi⟩
  have hs₀ : s₀ ∈ D.strandsAlong i :=
    (D.mem_strandsAlong_iff s₀ i).2 ((D.componentOf_eq_iff s₀ i).2 hi)
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hs₀
  set o := Function.update D.strandsAlong i (s₀ :: (L₂ ++ L₁)) with ho
  have hrot : ∀ c, D.strandsAlong c ~r o c := by
    intro c
    rw [ho]
    rcases eq_or_ne c i with rfl | hc
    · rw [Function.update_self, hL]
      exact ⟨L₁.length, List.rotate_append_length_eq _ _⟩
    · rw [Function.update_of_ne hc]
  have hmem : ∀ s c, s ∈ o c ↔ D.componentOf s = c := fun s c =>
    (hrot c).mem_iff.symm.trans (D.mem_strandsAlong_iff s c)
  have hnd : ∀ c, (o c).Nodup := fun c => (hrot c).nodup_iff.mp (D.nodup_strandsAlong c)
  have hinj : Function.Injective (List.map (Subtype.val : D'.Strand → ℕ × ℕ)) :=
    List.map_injective_iff.2 Subtype.val_injective
  -- the points of the first circle
  have hnot : ∀ {c : Fin k} {l : List D.Strand}, (∀ s ∈ l, s ≠ s₀) →
      (l.map Subtype.val).flatMap (fun x : ℕ × ℕ => if x = (j, p) then
        ((ringAlong 0).map fun b => (h.ringStrand b).1) ++ [shiftCut j x]
      else [shiftCut j x]) = (l.map h.oldStrand).map Subtype.val := by
    intro _ l hl
    induction l with
    | nil => rfl
    | cons s l ih =>
      rw [List.map_cons, List.flatMap_cons, if_neg fun e => hl s List.mem_cons_self (Subtype.ext e),
        ih fun r hr => hl r (List.mem_cons_of_mem _ hr)]
      rfl
  have hold : ∀ c ≠ i, ((D'.strandsAlong c.castSucc).filter fun x =>
      (h.toOld x).isSome || (h.toRing x).isSome) ~r (o c).map h.oldStrand := by
    intro c hc
    rw [ho, Function.update_of_ne hc]
    have e : ((D'.strandsAlong c.castSucc).filter fun x =>
        (h.toOld x).isSome || (h.toRing x).isSome) = (D.strandsAlong c).map h.oldStrand := by
      apply hinj
      rw [h.map_filter_strandsAlong, h.filter_walk, ← D.map_val_strandsAlong c]
      exact hnot (c := c) fun s hs e => hc (by
        rw [← (D.mem_strandsAlong_iff s c).1 hs, e, (D.componentOf_eq_iff s₀ i).2 hi])
    rw [e]
  have hi' : ((D'.strandsAlong i.castSucc).filter fun x =>
      (h.toOld x).isSome || (h.toRing x).isSome) ~r
        (ringAlong 0).map h.ringStrand ++ (o i).map h.oldStrand := by
    have e : ((D'.strandsAlong i.castSucc).filter fun x =>
        (h.toOld x).isSome || (h.toRing x).isSome) =
          L₁.map h.oldStrand ++ ((ringAlong 0).map h.ringStrand ++
            h.oldStrand s₀ :: L₂.map h.oldStrand) := by
      have hnd' := D.nodup_strandsAlong i
      rw [hL, List.nodup_append, List.nodup_cons] at hnd'
      apply hinj
      rw [h.map_filter_strandsAlong, h.filter_walk, ← D.map_val_strandsAlong i, hL,
        List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
        hnot (c := i) fun s hs e => hnd'.2.2 s hs s₀ List.mem_cons_self e,
        hnot (c := i) fun s hs e => hnd'.2.1.1 (e ▸ hs), if_pos rfl]
      simp [List.map_append, List.map_map, Function.comp_def, oldStrand, s₀]
    rw [e, ho, Function.update_self, List.map_cons, List.map_append]
    refine List.isRotated_append.trans ?_
    rw [List.append_assoc, List.cons_append]
  have hlast : ((D'.strandsAlong (Fin.last k)).filter fun x =>
      (h.toOld x).isSome || (h.toRing x).isSome) ~r (ringAlong 1).map h.ringStrand := by
    have e : D'.strandsAlong (Fin.last k) = (ringAlong 1).map h.ringStrand := by
      apply hinj
      rw [D'.map_val_strandsAlong, h.walk_eq]
      simp [insertWalk, ringPath, ringAlong, ringStrand]
    rw [e, List.filter_eq_self.2]
    intro x hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    rw [(h.toRing_eq_some_iff _ b).2 rfl, Option.isSome_some, Bool.or_true]
  funext d
  refine Subtype.ext ?_
  show ChordAlgebra.closures R D'.componentOf D'.strandsAlong _ = _
  rw [h.composite_eq]
  refine closures_component_pull_mul_pull_eq_graft R hmem hnd mem_ringAlong_iff nodup_ringAlong
    D'.mem_strandsAlong_iff D'.nodup_strandsAlong h.toOld_eq_some_iff h.toRing_eq_some_iff
    h.oldStrand_ne_ringStrand i hold hi' hlast _ _ _ _ (fun n => ?_) hG d
  rw [ChordAlgebra.closures_of_isRotated R D.mem_strandsAlong_iff D.nodup_strandsAlong hrot]
  rfl

end IsRingInsertion

/-- The integral of the ring round the planar unknot is the series of the ring. -/
theorem combinatorialIntegral_hopfRing {Φ : CompletedChordAlgebra R (Fin 3)}
    {G : Space.Completed R 2}
    (hG : ∀ d, (G d : Space R 2) = ChordAlgebra.closures R ringComponent ringAlong
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 5 × Fin 3)) d
        (ringComposite Φ))) :
    hopfRing.combinatorialIntegral Φ = G := by
  rw [isRingInsertion_hopfRing.combinatorialIntegral_eq_graft_series hG (i := 0) (by decide)]
  funext d
  refine Subtype.ext ?_
  rw [Space.Completed.graft_apply, Finset.sum_eq_single (d, 0)]
  · have e : (flatUnknot.combinatorialIntegral Φ 0 : Space R 1) = Space.ofWords R fun _ => [] := by
      show ChordAlgebra.closures R _ _ _ = _
      rw [composite_flatUnknot, GradedCompletion.component_one, if_pos rfl]
      exact ChordAlgebra.closures_one R flatUnknot.mem_strandsAlong_iff
        flatUnknot.nodup_strandsAlong
    rw [e, Space.graft_ofWords_nil]
  · intro q hq hne
    have hq2 : q.2 ≠ 0 := fun e => hne (by
      rw [Finset.mem_antidiagonal] at hq
      exact Prod.ext (by omega) e)
    have e : (flatUnknot.combinatorialIntegral Φ q.2 : Space R 1) = 0 := by
      show ChordAlgebra.closures R _ _ _ = _
      rw [composite_flatUnknot, GradedCompletion.component_one, if_neg hq2, map_zero]
    rw [e, map_zero]
  · intro hd
    exact absurd (Finset.mem_antidiagonal.2 (Nat.add_zero d)) hd

/-- **The integral of a diagram with a ring inserted** round a strand of the component `i` is the
graft into the circle `i` of the integral of the ring round the planar unknot. -/
theorem IsRingInsertion.combinatorialIntegral_eq {D : ParenthesizedDiagram k}
    {D' : ParenthesizedDiagram (k + 1)} {j p : ℕ} {t : FreeMagma Unit}
    (h : D.IsRingInsertion j t p D') (Φ : CompletedChordAlgebra R (Fin 3)) {i : Fin k}
    (hi : (j, p) ∈ D.walk i) :
    D'.combinatorialIntegral Φ = Space.Completed.graft i (hopfRing.combinatorialIntegral Φ)
      (D.combinatorialIntegral Φ) := by
  obtain ⟨G, hG⟩ := ChordAlgebra.exists_series_closures R ringComponent ringAlong (ringComposite Φ)
  rw [combinatorialIntegral_hopfRing hG, h.combinatorialIntegral_eq_graft_series hG hi]

end ParenthesizedDiagram

end Kontsevich

end
