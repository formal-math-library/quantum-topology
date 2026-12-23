/-
The steps of the movie of an annulus are isotopies of directed diagrams.
-/
import Canon.Lemmas.FoamCategories.Kirby.DirectedCable
import Canon.Lemmas.FoamCategories.Kirby.Moves.MarkedWindows
import Canon.Lemmas.FoamCategories.Kirby.WordIsotopy

/-!
# The steps of an annulus are isotopies

A step of the movie of an annulus changes three stages of the tower: a segment of a component and
the junctions at its ends.  Both diagrams are diagrams of directed strands, the parallels being
directed alternately, and the one is isotopic to the other.

## Main results

* `FoamCat.exists_isPath_window`: three stages of a cable tower are a directed diagram.
* `FoamCat.exists_regularIsotopic_window`: **every step of the movie is an isotopy**.
-/

open Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {r : ℕ} {u v : List Bool}

/-- **Three stages of a cable tower**, a layer and the junctions at its ends, are a directed
diagram. -/
theorem exists_isPath_window {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
    {μ : ℕ × ℕ → ℕ}
    (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b)))
    (hμ : ∀ s σ, segmentAt ls s = some σ → μ s = base σ.strand.1 ∨ μ s = base σ.strand.1 + 2)
    (a : ℕ) {j : ℕ} (hj : j < ls.length) :
    ∃ (e₁ : List (TangleStrand r)) (D : List (TangleLayer r)),
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
        (directedStrands (levelWord u ls j) (belowMultiplicities u ls base μ j)) D e₁ ∧
      D.map ofLayer = (junctionStage u ls base μ a 0 j).word ++ (layerStage μ ls[j] j).word ++
        (junctionStage u ls base μ a 0 (j + 1)).word := by
  obtain ⟨pre, post, hpre, e, -⟩ := levelTower_surgery (u := u) (base := base) (μ := μ) (μ' := μ)
    (a := a) (q := 0) (q' := 0) hj (fun _ _ _ => rfl) fun _ _ _ => rfl
  have hx : ∀ k x, [junctionStage u ls base μ a 0 j, layerStage μ ls[j] j,
      junctionStage u ls base μ a 0 (j + 1)][k]? = some x →
      (levelTower u ls base μ a 0)[2 * j + k]? = some x := fun k x hk => by
    have hk' := (List.getElem?_eq_some_iff.1 hk).1
    rw [e, List.append_assoc, List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left,
      List.getElem?_append_left hk', hk]
  obtain ⟨D₀, e₀, h₀⟩ := exists_isPath_stage h hμ a 0 (hx 0 _ rfl)
  obtain ⟨D₁, e₁, h₁⟩ := exists_isPath_stage h hμ a 0 (hx 1 _ rfl)
  obtain ⟨D₂, e₂, h₂⟩ := exists_isPath_stage h hμ a 0 (hx 2 _ rfl)
  refine ⟨_, D₀ ++ D₁ ++ D₂, isPath_append_layers (isPath_append_layers ?_ h₁) h₂, ?_⟩
  · simpa [stageMultiplicities] using h₀
  · rw [List.map_append, List.map_append, e₀, e₁, e₂]

/-- The strands of a cable are counted by the multiplicities. -/
theorem length_directedStrands {w : List (TangleStrand r)} {A : List ℕ} (h : A.length = w.length) :
    (directedStrands w A).length = A.sum := by
  simp only [directedStrands, List.length_flatMap, length_parallelStrands]
  exact congrArg List.sum (List.map_snd_zip h.le)

/-- **Every step of the movie is an isotopy** of directed diagrams. -/
theorem exists_regularIsotopic_window {T : FramedTangle r u v} (M : TangleMarking T)
    (m : Fin r → ℕ) (i : Fin r) {a : ℕ} (ha : a ≤ m i) {p : ℕ} (hp : p < (M.path i).length)
    {j : ℕ} (hj : j = ((M.path i)[p]).1) {l : TangleLayer r} (hl : T.layers[j]? = some l) :
    let w (q : ℕ) := annulusRow M m i a q j ++
      (layerStage (M.reachedMultiplicity m i q) l j).word ++ annulusRow M m i a q (j + 1)
    ∃ (e e₁ : List (TangleStrand r)) (D D' : {ls : List (TangleLayer r) //
        IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim e ls e₁}),
      e.length =
          (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i p) j).sum ∧
        D.1.map ofLayer = w p ∧ D'.1.map ofLayer = w (p + 1) ∧ RegularIsotopic D D' := by
  intro w
  have hm := wordMove_window M m i ha hp hj hl
  have h2 := M.one_lt_length_path i
  obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  have key : ∀ q, 0 < q → q < (M.path i).length → ∃ (e₁ : List (TangleStrand r))
      (D : List (TangleLayer r)), IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
        (directedStrands (levelWord u T.layers j)
          (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j)) D e₁ ∧
      D.map ofLayer = w q := fun q h₀ h₁ => by
    obtain ⟨e₁, D, hD, e⟩ := exists_isPath_window (base := cableBase m) T.isPath (fun s σ hs =>
      (M.isGrown_reached m i q s σ hs).imp_right And.right) a hjl
    refine ⟨e₁, D, hD, e.trans ?_⟩
    simp only [w, annulusRow, markedWord, if_neg h₀.ne', if_neg (Nat.not_le.2 h₁), ite_self]
    rfl
  have hlen : ∀ q, (directedStrands (levelWord u T.layers j)
      (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j)).length =
      (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j).sum := by
    refine fun q => length_directedStrands ?_
    have h := (forall₂_stageMultiplicities (base := cableBase m) (s := 2 * j) T.isPath
      (fun s σ hs => (M.isGrown_reached m i q s σ hs).imp_right And.right) (by omega)).length_eq
    simpa [stageMultiplicities] using h.symm
  rcases p.eq_zero_or_pos with rfl | h₀
  · obtain ⟨e₁, D, hD, e⟩ := key 1 Nat.one_pos h2
    have hn := (hlen 1).trans (congrArg List.sum (M.isStepWord_level m i ℤ ha hp hj hl).1)
    obtain ⟨D', e', h⟩ := WordMove.exists_regularIsotopic ⟨D, hD⟩
      (w := w 0) (by rw [hn, e]; exact hm.symm)
    exact ⟨_, e₁, D', ⟨D, hD⟩, hn, e', e, h.symm⟩
  · obtain ⟨e₁, D, hD, e⟩ := key p h₀ hp
    obtain ⟨D', e', h⟩ := WordMove.exists_regularIsotopic ⟨D, hD⟩
      (w := w (p + 1)) (by rw [hlen, e]; exact hm)
    exact ⟨_, e₁, ⟨D, hD⟩, D', hlen p, e, e', h⟩

end FoamCat

end
