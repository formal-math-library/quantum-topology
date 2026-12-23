/-
Markings on the two sides of a move, and the move to no layers.
-/
import Canon.Lemmas.FoamCategories.Kirby.CabledCurl
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkedAgreement
import Canon.Lemmas.FoamCategories.Kirby.Invariance.Passes
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionWindows
import Canon.Lemmas.FoamCategories.Kirby.RegionHoms

/-!
# Marks beside a region

Where the ways around a component on the two sides of a move begin with one segment outside the
region, the marks are one point moved between levels, with the same strands at them.  A diagram
that a move empties has no components, and its cable is isomorphic to straight strands.

## Main results

* `FoamCat.TangleMarking.point_outside`, `FoamCat.TangleMarking.point_moveLevel`,
  `FoamCat.TangleMarking.markedStrand_moveLevel`: the marks on the two sides.
* `FoamCat.TangleMarking.agree_of_step_nil`: markings across a move to no layers agree.
-/

open CategoryTheory Diagram.Layered BarNatan

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- The first terms of a flattened list, cut after whole parts. -/
theorem take_length_flatten {α : Type*} (ps : List (List α)) (n : ℕ) :
    ps.flatten.take (ps.take n).flatten.length = (ps.take n).flatten := by
  have h := congrArg List.flatten (List.take_append_drop n ps)
  rw [List.flatten_append] at h
  rw [← h, List.take_left]

/-- The word of a diagram at a level is that of its layers. -/
theorem levelWord_eq_regionWord (u : List Bool) (L : List (TangleLayer r)) : ∀ j : ℕ,
    levelWord u L j = regionWord (u.map fun b => (none, b)) L j
  | 0 => rfl
  | _ + 1 => rfl

/-- A point outside the inner levels has the same word on both sides. -/
theorem regionWord_movePoint {U P Q : List (TangleStrand r)}
    {B R R' C : List (TangleLayer r)} (hR : R ≠ []) (hR' : R' ≠ [])
    (hP : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P R Q)
    (hP' : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P R' Q) {X : ℕ × ℕ}
    (h : X.1 ≤ B.length ∨ B.length + R.length ≤ X.1) :
    regionWord U (B ++ R' ++ C) (movePoint B.length R.length R'.length X).1 =
      regionWord U (B ++ R ++ C) X.1 := by
  have low : ∀ {L : List (TangleLayer r)} {j : ℕ}, j ≤ B.length →
      regionWord U (B ++ L ++ C) j = regionWord U B j := by
    intro L j hj
    cases j with
    | zero => rfl
    | succ j => simp [regionWord, List.getElem?_append_left, Nat.lt_of_succ_le hj]
  have high : ∀ {L : List (TangleLayer r)},
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q → L ≠ [] → ∀ a : ℕ,
      regionWord U (B ++ L ++ C) (B.length + L.length + a) = regionWord Q C a := by
    intro L hL hne a
    cases a with
    | zero =>
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.1 hne)
      rw [← (regionWord_eq hL).2, Nat.add_zero, hd, Nat.add_succ]
      simp [regionWord, List.getElem?_append_left, List.getElem?_append_right, hd]
    | succ a =>
      simp only [regionWord]
      rw [List.getElem?_append_right (by simp +arith)]
      simp
  by_cases hX : X.1 ≤ B.length
  · simp only [movePoint, if_pos hX, low hX]
  · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (h.resolve_left hX)
    rw [show (movePoint B.length R.length R'.length X).1 = B.length + R'.length + a by
        simp only [movePoint, if_neg hX]; omega, ha, high hP' hR', high hP hR]

namespace TangleMarking

variable {T T' : FramedTangle r u v} {M : TangleMarking T} {M' : TangleMarking T'} {i : Fin r}
  {B R R' C : List (TangleLayer r)} {ps : List (List (ℕ × ℕ) × List (ℕ × ℕ))}

/-- The mark of a way that begins with a segment outside the region. -/
theorem exists_first_segment (eT : T.layers = B ++ R ++ C)
    (hM : M.path i = (ps.map Prod.fst).flatten)
    (hhead : ∀ p ∈ ps.head?, ∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ p.1 = [s]) :
    ∃ s σ, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ ps.head?.map Prod.fst = some [s] ∧
      segmentAt (B ++ R ++ C) s = some σ ∧ σ.strand.1 = some i ∧ M.point i = σ.tail := by
  obtain ⟨p, ps, rfl⟩ : ∃ p ps', ps = p :: ps' := List.exists_cons_of_ne_nil fun e => by
    exact (M.isCircuit i).1.1 (by rw [hM, e]; rfl)
  obtain ⟨s, hs, hp⟩ := hhead p rfl
  obtain ⟨σ, hσ, hi⟩ := (M.isCircuit i).1.2.2.1 s (by simp [hM, hp])
  rw [eT] at hσ
  exact ⟨s, σ, hs, by simp [hp], hσ, hi, by simp [point, hM, hp, eT, hσ, -List.append_assoc]⟩

/-- **The mark lies outside the inner levels of the region**, above the bottom. -/
theorem point_outside (eT : T.layers = B ++ R ++ C)
    (hM : M.path i = (ps.map Prod.fst).flatten)
    (hhead : ∀ p ∈ ps.head?, ∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ p.1 = [s]) :
    0 < (M.point i).1 ∧
      ((M.point i).1 ≤ B.length ∨ B.length + R.length ≤ (M.point i).1) := by
  obtain ⟨s, σ, hs, -, hσ, hi, e⟩ := exists_first_segment eT hM hhead
  rw [e]
  obtain ⟨-, ht, -, -⟩ := segmentAt_ends hσ
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, by omega⟩
  have h := regionWord_of_end (eT ▸ T.isPath) hσ (Or.inl rfl : σ.tail = σ.tail ∨ σ.head = σ.tail)
  rw [h0] at h
  obtain ⟨b, -, hb⟩ := List.mem_map.1 (List.mem_of_getElem? h)
  simp [hi] at hb

/-- **The mark on the other side** is the mark moved. -/
theorem point_moveLevel (hR : R ≠ []) (eT : T.layers = B ++ R ++ C)
    (eT' : T'.layers = B ++ R' ++ C) (hM : M.path i = (ps.map Prod.fst).flatten)
    (hM' : M'.path i = (ps.map Prod.snd).flatten)
    (hps : ∀ p ∈ ps, Corresponds B.length R.length R'.length p.1 p.2)
    (hhead : ∀ p ∈ ps.head?, ∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ p.1 = [s]) :
    M'.point i = movePoint B.length R.length R'.length (M.point i) := by
  obtain ⟨s, σ, hs, e₀, hσ, -, e⟩ := exists_first_segment eT hM hhead
  obtain ⟨p, hp, hp₁⟩ := Option.map_eq_some_iff.1 e₀
  obtain ⟨ps, rfl⟩ := List.head?_eq_some_iff.1 hp
  have hp₂ : p.2 = [moveLevel B.length R.length R'.length s] := by
    rcases hps p List.mem_cons_self with ⟨s', -, h₁, h₂⟩ | ⟨-, -, hin, -⟩
    · rw [hp₁, List.cons.injEq] at h₁
      rw [h₂, h₁.1]
    · have := hin s (by simp [hp₁])
      omega
  obtain ⟨σ', hσ', -, ht, -⟩ := moveSegment_spec (R' := R') hR hs hσ
  rw [e]
  simp [point, hM', hp₂, eT', hσ', ht, -List.append_assoc]

/-- **The strand at the mark** is the same on both sides. -/
theorem markedStrand_moveLevel {P Q : List (TangleStrand r)} (h : IsMoveRegion P R R' Q)
    (hR : R ≠ []) (hR' : R' ≠ []) (eT : T.layers = B ++ R ++ C)
    (eT' : T'.layers = B ++ R' ++ C) (hM : M.path i = (ps.map Prod.fst).flatten)
    (hM' : M'.path i = (ps.map Prod.snd).flatten)
    (hps : ∀ p ∈ ps, Corresponds B.length R.length R'.length p.1 p.2)
    (hhead : ∀ p ∈ ps.head?, ∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ p.1 = [s])
    (m : Fin r → ℕ) (a : ℕ) : M'.markedStrand m i a = M.markedStrand m i a := by
  obtain ⟨E, F, N, N', p, q, -, -, -, hP, hP', -⟩ := id h
  have hw := regionWord_movePoint (U := u.map fun b => (none, b)) hR hR' (B := B) (C := C) hP hP'
    (point_outside eT hM hhead).2
  simp only [markedStrand, point_moveLevel hR eT eT' hM hM' hps hhead, eT, eT',
    levelWord_eq_regionWord, hw]
  rfl

end TangleMarking

variable {k : Type} [Field k]

/-- **A move to no layers**: the markings agree. -/
theorem TangleMarking.agree_of_step_nil {T T' : FramedTangle r u v}
    (h : TangleStep T.layers T'.layers) (e : T'.layers = []) :
    ∃ (M : TangleMarking T) (M' : TangleMarking T'), M.Agree k M' := by
  have hr : IsEmpty (Fin r) := ⟨fun i => by
    obtain ⟨path, ⟨⟨hne, -, hmem, -⟩, -⟩⟩ := T'.exists_circuit i
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨σ, hσ, -⟩ := hmem s hs
    simp [segmentAt, e] at hσ⟩
  let M : TangleMarking T := ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  let M' : TangleMarking T' := ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  suffices key : ∀ t m, Nonempty (M.cableObj k t m ≅ M'.cableObj k t m) from
    ⟨M, M', fun t m => (key t m).some, fun i => isEmptyElim i, fun _ i => isEmptyElim i⟩
  intro t m
  have hw : ∀ c, cableBase m c = 1 := fun c => by
    cases c with
    | none => rfl
    | some i => exact isEmptyElim i
  have q0 : ∀ (N : List (TangleLayer r)) (q : ℕ → ℤ) (_ : ∀ j, q j = 0) (μ : ℕ × ℕ → ℕ) (j : ℕ),
      belowMultiplicities u N (cableBase m) μ j = (levelWord u N j).map (fun x => cableBase m x.1)
        → aboveMultiplicities u N (cableBase m) μ j = belowMultiplicities u N (cableBase m) μ j →
      junctionStage u N (cableBase m) μ 0 q j =
        (junctionBalance N (cableBase m) j, junctionBalance N (cableBase m) j, []) := by
    intro N q hq μ j hb ha
    simp [junctionStage, hq, ha, hb, junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz]
  have hq : ∀ (T₀ : FramedTangle r u v) (N : TangleMarking T₀) j,
      N.levelShift (fun i => -t i) j = 0 := fun T₀ N j => by
    simp [TangleMarking.levelShift, Finset.univ_eq_empty]
  have e' : M'.colourTower t m = [((0 : ℤ), (0 : ℤ), [])] := by
    rw [TangleMarking.colourTower_eq, levelTower_eq_stagePairs,
      q0 _ _ (hq T' M') _ _ rfl (by simp [e, aboveMultiplicities, belowMultiplicities])]
    simp [e, stagePairs, junctionBalance, oddCrossings]
  have hne : T.layers ≠ [] := fun e₀ => by
    rcases h with ⟨B, C, N, N', p, q, hm, h₁, -⟩ | ⟨B, C, N, N', p, q, hm, h₁, -⟩
    · simp [e₀, ne_nil_of_move (Or.inl hm)] at h₁
    · simp [e₀, ne_nil_of_move (Or.inr hm)] at h₁
  have hp := T.isPath
  obtain ⟨hpairs, habove, hbelow⟩ := stagePairs_region (u := u) (ls := T.layers)
    (base := cableBase m) (μ := segmentBase T.layers m) (a := 0)
    (q := M.levelShift fun i => -t i) (ρ := id) (w := cableBase m) (j := 0) hne hp
    (fun i _ => by
      rw [show renameLayer (id : _ → Option (Fin r)) = id from funext renameLayer_id]
      simp)
    (fun i s σ hσ => by simp [segmentBase, hσ]) (fun i _ _ => hq T M _)
  rw [Nat.zero_add] at hbelow hpairs
  have e₁ : M.colourTower t m = (-((oddCrossings (cableBase m) T.layers / 2 : ℕ) : ℤ),
      -((oddCrossings (cableBase m) T.layers / 2 : ℕ) : ℤ), []) ::
        (regionStages (cableBase m) T.layers ++ [((0 : ℤ), (0 : ℤ), [])]) := by
    rw [TangleMarking.colourTower_eq, levelTower_eq_stagePairs, hpairs,
      q0 _ _ (hq T M) _ 0 rfl (habove.trans rfl),
      q0 _ _ (hq T M) _ T.layers.length (by rw [hbelow, levelWord_eq_regionWord,
        (regionWord_eq hp).2]) (by
        rw [hbelow, aboveMultiplicities, List.getElem?_eq_none le_rfl, Option.elim_none,
          levelWord_eq_regionWord, (regionWord_eq hp).2])]
    simp [junctionBalance, List.length_pos_iff.2 hne |>.ne']
  have hmove := isotopyMove_cabledWord_tangleStep (cableBase m) h hp
  rw [e] at hmove
  rw [show cabledWidth (cableBase m) (u.map fun b => ((none : Option (Fin r)), b)) = u.length by
    simp [cabledWidth, hw, Function.comp_def]] at hmove
  obtain ⟨hword, hshift, hodd⟩ := shift_regionStages (cableBase m) T.layers
  have hS : stagesWord (M.colourTower t m) = cabledWord (cableBase m) T.layers := by
    rw [e₁, stagesWord_cons]
    simp [stagesWord, ← hword, TowerStage.word]
  obtain ⟨d, hd, -⟩ := hmove.exists_isShiftEquiv (k := k)
  simp only [cabledWord, wordCrossings_nil] at hd
  refine nonempty_iso_stages (k := k) ?_ (M.towerAfter_colourTower t m)
    (M'.towerAfter_colourTower t m) ?_ ?_
  · rwa [hS, e']
  · rw [hS, e', e₁]
    simp only [stagesHShift] at hodd
    simp [stagesHShift, TowerStage.hShift, stagesWord, TowerStage.word]
    omega
  · rw [e', e₁]
    simp only [stagesHShift, stagesQShift] at hshift
    simp [stagesHShift, stagesQShift, TowerStage.hShift, TowerStage.qShift, hshift]

end FoamCat

end
