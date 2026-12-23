/-
Homotopy equivalences of three stages that keep crossings and points.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.StraightDots
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.MarkedMoveSound

/-!
# Blocks of stages that keep crossings and points

In a step of a movie three consecutive stages of a tower change.  If their words are equivalent by
maps that keep marked crossings, so are the complexes of the three stages; and the points below the
last stage are points on top of it if their strands pass it straight.

## Main results

* `FoamCat.towerSpot_bottom`, `FoamCat.towerSpot_last`: points below the first and the last stage.
* `FoamCat.exists_blockEquiv_keeps`: the equivalence.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat
open PlanarPiece
open TemperleyLiebB (Diagram)
open MarkedWord (plain)
variable {k : Type} [CommRing k] {n b b' : ℕ}

theorem stageSpot_bottom (n : ℕ) (s : TowerStage) (y : ℕ) :
    stageSpot k n s (.inr (0, y)) = .inr (bottomDot _ y) := by
  obtain ⟨h, q, _ | ⟨p, w⟩⟩ := s
  · rfl
  · exact congrArg Sum.inr (bottomDot_shift _ y h q)

/-- The points below a tower. -/
theorem towerSpot_bottom (n : ℕ) (s : TowerStage) (S : List TowerStage) (y : ℕ) :
    towerSpot k n (s :: S) 0 (.inr (0, y)) = .inr (bottomDot _ y) := by
  rcases S with _ | ⟨t, S⟩
  · exact (towerSpot_singleton n s 0 _).trans (stageSpot_bottom n s y)
  · exact (towerSpot_cons_zero n s t S _).trans
      ((congrArg (Spot.lower _) (stageSpot_bottom n s y)).trans (lower_bottomDot _ _ y))

/-- A strand that passes a stage straight. -/
theorem stageSpot_straight {s : TowerStage} {x y : ℕ} (h : RunsStraight s.word x y)
    (hf : Fits n s.word) (hc : ∀ t ∈ s.word, t.crossings = 0) (hx : x < n) :
    stageSpot k n s (.inr (0, x)) = .inr (topRimDot _ y) := by
  refine (stageSpot_bottom n s x).trans (congrArg Sum.inr ?_)
  obtain ⟨r, q, _ | ⟨p, w⟩⟩ := s
  · obtain rfl : x = y := h
    exact (topDot_single (hx := hx) (hy := hx) (ofDiagram_id_pair n (.inl ⟨x, hx⟩)) r q).symm
  · exact ((bottomDot_shift _ x r q).symm.trans ((congrArg (SpotDot.shift · r q)
      (h.topDot_eq (k := k) hf hc hx)).symm.trans (topDot_shift _ y r q)))

/-- The points below the last of three stages, on strands that pass it straight. -/
theorem towerSpot_last {x y z : TowerStage} {p q : ℕ} (h : RunsStraight z.word p q)
    (hf : Fits (wordAfter (wordAfter n x.word) y.word) z.word)
    (hc : ∀ t ∈ z.word, t.crossings = 0) (hp : p < wordAfter (wordAfter n x.word) y.word) :
    towerSpot k n [x, y, z] 2 (.inr (0, p)) = .inr (topRimDot _ q) := by
  refine (towerSpot_cons_succ n x y [z] 1 _).trans ((congrArg (Spot.upper · _)
    ((towerSpot_cons_succ _ y z [] 0 _).trans ((congrArg (Spot.upper · _)
      ((towerSpot_singleton _ z 0 _).trans (stageSpot_straight h hf hc hp))).trans
        (upper_topDot _ _ q)))).trans (upper_topDot _ _ q))

/-- **Blocks of three stages that keep marked crossings**: if the words of the blocks are equivalent
by maps that keep the marked crossings of the middle stages, so are the complexes of the blocks. -/
theorem exists_blockEquiv_keeps {x y z x' y' z' : TowerStage} {V V' : MarkedWord}
    (hV : V.word = y.word) (hV' : V'.word = y'.word)
    (hB : towerAfter n [x', y', z'] = towerAfter n [x, y, z])
    (h : ∃ d : ℤ, (wordCrossings (plain x.word ++ V ++ plain z.word).word : ℤ) =
        wordCrossings (plain x'.word ++ V' ++ plain z'.word).word + 2 * d ∧ ∀ r q : ℤ,
      SpotEquiv False
        (fun s => (markSpot k n (plain x.word ++ V ++ plain z.word).word
          (plain x.word ++ V ++ plain z.word).marks s).shift r q)
        fun s => (markSpot k n (plain x'.word ++ V' ++ plain z'.word).word
          (plain x'.word ++ V' ++ plain z'.word).marks s).shift (r + d) (q + d))
    (hh : z.hShift + y.hShift + x.hShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ) =
      z'.hShift + y'.hShift + x'.hShift + (wordCrossings (x'.word ++ y'.word ++ z'.word) / 2 : ℕ))
    (hq : z.qShift + y.qShift + x.qShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ) =
      z'.qShift + y'.qShift + x'.qShift +
        (wordCrossings (x'.word ++ y'.word ++ z'.word) / 2 : ℕ)) :
    ∃ Ψ : HomotopyEquiv (towerComplex k n [x, y, z]).1
        (castTop hB (towerComplex k n [x', y', z'])).1,
      ∀ s s', ((∃ (J : ℕ) (c : Corner) (m m' : ℕ × ℕ), V.marks[J]? = some m ∧
          V'.marks[J]? = some m' ∧ s = towerSpot k n [x, y, z] 1 (c.spot m) ∧
            s' = towerSpot k n [x', y', z'] 1 (c.spot m')) ∨ IsRimPair _ _ s s') →
        Keeps Ψ.hom s (s'.castTop hB) ∧ Keeps Ψ.inv (s'.castTop hB) s := by
  let κ : Type := {t : (ℕ × Corner) × (ℕ × ℕ) × (ℕ × ℕ) //
    V.marks[t.1.1]? = some t.2.1 ∧ V'.marks[t.1.1]? = some t.2.2}
  have hw : ∀ (x y z : TowerStage) (V : MarkedWord), V.word = y.word →
      (plain x.word ++ V ++ plain z.word).word = x.word ++ y.word ++ z.word := fun x y z V hV => by
    simp [MarkedWord.word, ← hV, Function.comp_def]
  obtain ⟨d, hd, E⟩ := h
  have one : ∀ (x y z : TowerStage) (V : MarkedWord) (_ : V.word = y.word) (f : κ → ℕ × ℕ)
      (_ : ∀ t : κ, V.marks[t.1.1.1]? = some (f t)),
      SpotEquiv False (fun t : κ => towerSpot k n [x, y, z] 1 (t.1.1.2.spot (f t)))
        fun t : κ => (markSpot k n (plain x.word ++ V ++ plain z.word).word
          (plain x.word ++ V ++ plain z.word).marks t.1.1).shift
            (stagesHShift [x, y, z]) (stagesQShift [x, y, z]) := by
    intro x y z V hV f hf
    refine ((spotEquiv_tower k (n := n) (S := [x, y, z]) (by simp)
      ((hw x y z V hV).trans (by simp [stagesWord]))).of_strict (strict := False)).extend
        fun t => Or.inl ⟨⟨(1, t.1.1.2.spot (f t)), y, rfl, ?_⟩, rfl, ?_⟩
    · have hl : V.length = y.word.length := by rw [← hV, MarkedWord.word, List.length_map]
      exact t.1.1.2.isIn_spot (hl ▸ MarkedWord.lt_of_mem_marks _ (List.mem_of_getElem? (hf t)))
    · have hm : (plain x.word ++ V ++ plain z.word).marks[t.1.1.1]? =
          some ((f t).1 + x.word.length, (f t).2) := by
        simp [MarkedWord.marks_append, MarkedWord.marks_plain, hf t]
        rfl
      have ho : stageOffset [x, y, z] 1 = x.word.length := by simp [stageOffset, stagesWord]
      rw [markSpot, hm, ho]
      exact congrArg (fun w => (wordSpot k n _ w).shift _ _) (t.1.1.2.spot_up (f t) _).symm
  have h₁ := one x y z V hV (fun t => t.1.2.1) fun t => t.2.1
  have h₂ := one x' y' z' V' hV' (fun t => t.1.2.2) fun t => t.2.2
  have sum : ∀ (f : TowerStage → ℤ) (x y z : TowerStage), ([x, y, z].map f).sum =
      f z + f y + f x := fun f x y z => by simp; ring
  rw [hw x y z V hV, hw x' y' z' V' hV'] at hd
  have eh : stagesHShift [x, y, z] + d = stagesHShift [x', y', z'] := by
    rw [stagesHShift, stagesHShift, sum, sum]
    omega
  have eq : stagesQShift [x, y, z] + d = stagesQShift [x', y', z'] := by
    rw [stagesQShift, stagesQShift, sum, sum]
    omega
  have h₃ := E (stagesHShift [x, y, z]) (stagesQShift [x, y, z])
  rw [eh, eq] at h₃
  let R (p : Spot (towerComplex k n [x, y, z]) × Spot (towerComplex k n [x', y', z'])) : Prop :=
    (∃ t : κ, towerSpot k n [x, y, z] 1 (t.1.1.2.spot t.1.2.1) = p.1 ∧
      towerSpot k n [x', y', z'] 1 (t.1.1.2.spot t.1.2.2) = p.2) ∨ IsRimPair _ _ p.1 p.2
  obtain ⟨_, f, g, H⟩ := ((h₁.trans (h₃.extend fun t : κ => Or.inl ⟨t.1.1, rfl, rfl⟩)).trans
    h₂.symm).extend (κ := {p // R p}) (T := fun p => p.1.1) (T' := fun p => p.1.2) fun p => p.2
  refine ⟨⟨f, g, HomotopyCategory.homotopyOfEq _ _ H.hom_inv.1,
    HomotopyCategory.homotopyOfEq _ _ H.inv_hom.1⟩, fun s s' h => ?_⟩
  have h' : R (s, s') := h.imp_left fun ⟨J, c, m, m', hm, hm', e, e'⟩ =>
    ⟨⟨((J, c), m, m'), hm, hm'⟩, e.symm, e'.symm⟩
  exact ⟨H.keeps ⟨(s, s'), h'⟩, H.keeps_inv ⟨(s, s'), h'⟩⟩

end FoamCat

end
