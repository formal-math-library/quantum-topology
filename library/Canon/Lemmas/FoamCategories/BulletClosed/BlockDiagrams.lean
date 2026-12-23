/-
The foams of a block of upward strands that come from diagrams.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.FromDiagram
import Canon.Lemmas.FoamCategories.Bending.RungPass
import Canon.Lemmas.FoamCategories.Invariance.LadderHecke

/-!
# A block of rungs

On the ladder of a block of letters `E_i` the staircase of dots and the crossings along a longest
word come from diagrams, so the idempotent of the thick rung does.

* `FoamCat.fromDiagram_ladderStair`, `FoamCat.fromDiagram_longCross`: the two foams.
* `FoamCat.fromDiagram_thickIdempotent`: merging, splitting and the staircase.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ} {i : Fin (m - 1)} {L R : List ℕ} {A : ℕ}
  {lam : Fin m → ℤ}

/-- A foam on the lower rungs of a block that comes from a diagram does so on the whole block. -/
theorem FromDiagram.under_top (hi : L.length = i) {r f : ℕ} (h : IsBounded n lam)
    (hd : labels lam = L ++ A :: (r + 1 + f) :: R) (hA : A + (r + 1) ≤ n) {ρ : FoamCell k}
    (hρ : FromDiagram k n lam (List.replicate r (1, i)) (List.replicate r (1, i)) ρ) :
    FromDiagram k n lam (List.replicate (r + 1) (1, i)) (List.replicate (r + 1) (1, i))
      (PresentedBicategory.whisk k (eRung L (A + r) f 1) [] ρ) := by
  obtain ⟨-, hb, hl, -⟩ := rungWord_replicate_of_cut hi (r := r) (f := 1 + f) h
    (by rw [hd, Nat.add_assoc]) (by omega)
  obtain ⟨hw', -, -, -⟩ := rungWord_replicate_of_cut hi (r := r + 1) (f := f) h hd hA
  rw [List.replicate_succ] at hw'
  have hw := (rungWord_of_cut hi (b := f) (by rw [hl, Nat.add_comm 1 f]) hb hw'.2).1
  have e := hρ.whisk [(1, i)] [] h rfl
  simp only [List.append_nil, show rungWord n [] lam = [] from rfl, hw] at e
  simpa [← List.replicate_succ] using e

/-- A dot on the top rung of a block. -/
theorem fromDiagram_topDot (hi : L.length = i) {r f : ℕ} (h : IsBounded n lam)
    (hd : labels lam = L ++ A :: (r + 1 + f) :: R) (hA : A + (r + 1) ≤ n) :
    FromDiagram k n lam (List.replicate (r + 1) (1, i)) (List.replicate (r + 1) (1, i))
      (topDot k L A R r f) := by
  have e := diagramFoam_blockDot (k := k) hi (r := r + 1) (f := f) (j := 0) h hd hA (by omega)
  have hm := strandDot_block_mem (k := k) (α := glRoot m) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) lam 1 i ([] : List _) [] 0 r
  simp only [List.nil_append, List.append_nil, zero_add, Nat.add_sub_cancel, Nat.sub_zero] at e hm
  rw [ladderDot] at e
  rw [← e]
  refine FromDiagram.of_mem ?_
  simpa [Nat.add_comm 1 r] using hm

/-- The crossing of the two top rungs of a block. -/
theorem fromDiagram_topCross (hi : L.length = i) {r f : ℕ} (h : IsBounded n lam)
    (hd : labels lam = L ++ A :: (r + 2 + f) :: R) (hA : A + (r + 2) ≤ n) :
    FromDiagram k n lam (List.replicate (r + 2) (1, i)) (List.replicate (r + 2) (1, i))
      (topCross k L A R r f) := by
  have e := diagramFoam_blockCross (k := k) hi (r := r + 2) (f := f) (j := 0) h hd hA (by omega)
  have hm := strandCross_block_mem (k := k) (α := glRoot m) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) lam 1 i ([] : List _) [] 0 r
  simp only [List.nil_append, List.append_nil, zero_add, Nat.add_sub_cancel, Nat.sub_zero] at e hm
  rw [ladderCross] at e
  rw [← e]
  refine FromDiagram.of_mem ?_
  simpa [Nat.add_comm 2 r] using hm

/-- The staircase of dots comes from a diagram. -/
theorem fromDiagram_ladderStair (hi : L.length = i) : ∀ {r f : ℕ}, IsBounded n lam →
    labels lam = L ++ A :: (r + f) :: R → A + r ≤ n →
    FromDiagram k n lam (List.replicate r (1, i)) (List.replicate r (1, i))
      (ladderStair k L A R r f)
  | 0, _, _, _, _ => .one
  | r + 1, f, h, hd, hA => by
    rw [ladderStair]
    exact ((fromDiagram_topDot hi h hd hA).pow r).mul ((fromDiagram_ladderStair hi h
      (by rw [hd, Nat.add_assoc]) (by omega)).under_top hi h hd hA)

/-- Moving the bottom rung to the top comes from a diagram. -/
theorem fromDiagram_passUp (hi : L.length = i) : ∀ {r f : ℕ}, IsBounded n lam →
    labels lam = L ++ A :: (r + 1 + f) :: R → A + (r + 1) ≤ n →
    FromDiagram k n lam (List.replicate (r + 1) (1, i)) (List.replicate (r + 1) (1, i))
      (passUp k L A R r f)
  | 0, _, _, _, _ => .one
  | r + 1, f, h, hd, hA => by
    rw [passUp]
    exact ((fromDiagram_passUp hi h (by rw [hd, Nat.add_assoc _ 1 f]) (by omega)).under_top hi h
      hd hA).mul (fromDiagram_topCross hi h hd hA)

/-- The crossings along a longest word come from a diagram. -/
theorem fromDiagram_longCross (hi : L.length = i) : ∀ {r f : ℕ}, IsBounded n lam →
    labels lam = L ++ A :: (r + f) :: R → A + r ≤ n →
    FromDiagram k n lam (List.replicate r (1, i)) (List.replicate r (1, i))
      (longCross k L A R r f)
  | 0, _, _, _, _ => .one
  | r + 1, f, h, hd, hA => by
    rw [longCross]
    exact (fromDiagram_passUp hi h hd hA).mul ((fromDiagram_longCross hi h
      (by rw [hd, Nat.add_assoc]) (by omega)).under_top hi h hd hA)

/-- **The idempotent of the thick rung comes from a diagram.** -/
theorem fromDiagram_thickIdempotent (hi : L.length = i) {r f : ℕ} (h : IsBounded n lam)
    (hd : labels lam = L ++ A :: (r + f) :: R) (hA : A + r ≤ n) (hf : r + f ≤ n) :
    FromDiagram k n lam (List.replicate r (1, i)) (List.replicate r (1, i))
      (thickMerge k L A R r f * (thickSplit k L A R r f * ladderStair k L A R r f)) := by
  obtain ⟨-, -, -, hw⟩ := rungWord_replicate_of_cut hi h hd hA
  refine ((fromDiagram_longCross hi h hd hA).mul (fromDiagram_ladderStair hi h hd hA)).congr ?_
  rw [weightLabels_of_cut h hd, hw, ← mul_assoc]
  exact (thickMerge_mul_thickSplit hA hf).mul_right (ladderStair_mem hA)

end FoamCat
