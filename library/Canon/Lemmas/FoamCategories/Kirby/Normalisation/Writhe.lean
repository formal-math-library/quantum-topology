/-
The towers of a cable in different normalisations.
-/
import Canon.Lemmas.FoamCategories.Kirby.CableShift
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.HeadDegrees

/-!
# The towers of a cable in different normalisations

The towers of two normalisations differ in the degrees of their lowest stage.  The difference is a
function of the writhe of the directed cable, which sees only the parities of the multiplicities; so
it is the same for all the towers in the movie of an annulus.

## Main definitions

* `FoamCat.cableWrithe`: the writhe of a directed cable.
* `FoamCat.degreeGap`: the degrees between two normalisations.

## Main results

* `FoamCat.crossingSum_cabledLayers`: this is its writhe.
* `FoamCat.TangleMarking.isHeadShift_colourTower`, `FoamCat.TangleMarking.isHeadShift_movieTower`:
  **another normalisation** adds degrees to the lowest stage.
-/

namespace FoamCat

open Diagram.Layered

variable {r : ℕ} {u v : List Bool}

/-- The signed crossings of several parts of a diagram. -/
theorem crossingSum_flatten (P : Option (Fin r) → Option (Fin r) → Prop) [DecidableRel P] :
    ∀ D : List (List (TangleLayer r)), crossingSum P D.flatten = (D.map (crossingSum P)).sum
  | [] => rfl
  | ls :: D => by
    rw [List.flatten_cons, crossingSum_append, crossingSum_flatten P D, List.map_cons,
      List.sum_cons]

/-- The writhe of a cable with the multiplicities `m`, the signed crossings of its odd strands. -/
def cableWrithe (ls : List (TangleLayer r)) (m : Fin r → ℕ) : ℤ :=
  crossingSum (fun a b => Odd (cableBase m a) ∧ Odd (cableBase m b)) ls

/-- It sees only the parities of the multiplicities. -/
theorem cableWrithe_congr (ls : List (TangleLayer r)) {m m' : Fin r → ℕ}
    (h : ∀ i, Odd (m i) ↔ Odd (m' i)) : cableWrithe ls m = cableWrithe ls m' := by
  have hb : ∀ a, Odd (cableBase m a) ↔ Odd (cableBase m' a) := fun a => by
    cases a with
    | none => rfl
    | some i => exact h i
  simp only [cableWrithe, crossingSum, hb]

/-- **The writhe of a cable** whose segments have multiplicities of these parities. -/
theorem crossingSum_cabledLayers {ls : List (TangleLayer r)} {m : Fin r → ℕ} {μ : ℕ × ℕ → ℕ}
    (hμ : ∀ s σ, segmentAt ls s = some σ → (Odd (μ s) ↔ Odd (cableBase m σ.strand.1))) :
    crossingSum (fun _ _ => True) (cabledLayers ls μ).flatten = cableWrithe ls m := by
  rw [crossingSum_flatten]
  refine congrArg List.sum (List.ext_getElem (by simp) fun j hj hj' => ?_)
  have hl := List.getElem?_eq_getElem (l := ls) (i := j) (by simpa using hj')
  simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range, cabledLayer,
    crossingSum_cableLayer]
  generalize ls[j]'(by simpa using hj') = l at hl ⊢
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  · rfl
  · rfl
  · obtain ⟨⟨σ, h₁, h₂⟩, τ, h₃, h₄⟩ := segmentAt_cross hl
    have h₅ := hμ _ _ h₁
    have h₆ := hμ _ _ h₃
    rw [h₂] at h₅
    rw [h₄] at h₆
    have key : ∀ s n, (((layerSegments ((p, .inr (.inr (.inr (x, y, o))), q) : TangleLayer r)
        0)[s]?).elim [] fun σ : Segment r => parallelStrands n σ.strand) =
          ((p ++ [x, y] ++ q)[s]?).elim [] (parallelStrands n) := fun s n => by
      rw [← map_strand_layerSegments ((p, .inr (.inr (.inr (x, y, o))), q) : TangleLayer r) 0,
        List.getElem?_map]
      cases (layerSegments _ 0)[s]? <;> rfl
    simp [key, sum_crossingSign_parallelStrands, h₅, h₆]

/-- The degrees that the normalisation `ν` takes off at the writhe `w`, less those of `ν'`. -/
def degreeGap (ν ν' : Option (ℤ → ℤ × ℤ)) (w : ℤ) : ℤ × ℤ :=
  (ν.elim (w / 2, 3 * w / 2) fun ν => ν w) - ν'.elim (w / 2, 3 * w / 2) fun ν => ν w

variable (ν ν' : Option (ℤ → ℤ × ℤ)) {h q w : ℤ}

/-- The tower of a diagram cut into blocks, in two normalisations. -/
theorem isHeadShift_normalizedTower (D : List (List (TangleLayer r))) (J : ℕ → List PlanarPiece)
    (hw : crossingSum (fun _ _ => True) D.flatten = w) :
    IsHeadShift (degreeGap ν ν' w).1 (degreeGap ν ν' w).2 (normalizedTower ν (blockTower D J))
      (normalizedTower ν' (blockTower D J)) := by
  have key : ((blockTower D J).map TowerStage.qShift).sum -
      ((blockTower D J).map TowerStage.hShift).sum = w := by
    rw [← hw, crossingSum_eq_sub, blockTower,
      ← List.length_map fun ls => TowerStage.balanced (ls.map PlanarPiece.ofLayer),
      sum_map_flatMap_range _ _ _ fun j hj => if_neg hj,
      sum_map_flatMap_range _ _ _ fun j hj => if_neg hj]
    simp only [TowerStage.hShift, TowerStage.qShift, if_true]
    ring
  constructor
  · simp [normalizedTower, blockTower, List.range_succ_eq_map]
  · simp only [normalizedTower, key, List.modifyHead_modifyHead]
    refine congrArg (fun f => List.modifyHead f _) (funext fun x => ?_)
    simp only [Function.comp_apply, TowerStage.addShift, degreeGap, Prod.mk.injEq, and_true,
      Prod.fst_sub, Prod.snd_sub]
    constructor <;> ring

variable {S S₁ : List TowerStage}

/-- Shifts at marked points. -/
theorem IsHeadShift.addShifts {T : FramedTangle r u v} (M : TangleMarking T) (t : Fin r → ℤ)
    (H : IsHeadShift h q S S₁) : IsHeadShift h q (M.addShifts t S) (M.addShifts t S₁) := by
  obtain ⟨hS, rfl⟩ := H
  obtain ⟨x, S, rfl⟩ := List.exists_cons_of_ne_nil hS
  refine ⟨by simp [TangleMarking.addShifts], ?_⟩
  simp only [TangleMarking.addShifts, List.modifyHead_cons, List.mapIdx_cons, TowerStage.addShift]
  refine congrArg (· :: _) ?_
  simp only [Prod.mk.injEq, and_true, true_and]
  ring

namespace TangleMarking

variable {T : FramedTangle r u v} (M : TangleMarking T) (t : Fin r → ℤ) {m : Fin r → ℕ}
  (hw : cableWrithe T.layers m = w)

include hw

/-- **The tower of colours in another normalisation** has more degrees on its lowest stage. -/
theorem isHeadShift_colourTower :
    IsHeadShift (degreeGap ν ν' w).1 (degreeGap ν ν' w).2 (M.colourTower t m ν)
      (M.colourTower t m ν') := by
  refine (isHeadShift_normalizedTower ν ν' _ _ ?_).addShifts M _
  exact (crossingSum_cabledLayers fun s σ hs => by simp [segmentBase, hs]).trans hw

/-- So have all the towers in the movie of an annulus. -/
theorem isHeadShift_movieTower (i : Fin r) (a : ℕ) (δ : ℤ) (p : ℕ) :
    IsHeadShift (degreeGap ν ν' w).1 (degreeGap ν ν' w).2 (M.movieTower t m i a δ p ν)
      (M.movieTower t m i a δ p ν') := by
  refine (isHeadShift_normalizedTower ν ν' _ _ ?_).addShifts M _
  refine (crossingSum_cabledLayers fun s σ hs => ?_).trans hw
  rw [grownMultiplicity, segmentBase, hs]
  split_ifs <;> simp [Nat.odd_add]

end TangleMarking

end FoamCat
