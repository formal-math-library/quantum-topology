/-
The word of the cable of a framed tangle.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionTowers

/-!
# The word of a cable

The stages of the cable of a framed tangle together are its diagram with every layer cabled: a cup
becomes nested cups, a cap nested caps and a crossing a grid of crossings.

* `FoamCat.flatMap_word_cableTower`
-/

namespace FoamCat

/-- **The word of a cable**: each cup becomes nested cups, each cap nested caps and each crossing a
grid of crossings, with `m i` parallels of the component `i`. -/
theorem flatMap_word_cableTower {r : ℕ} {u v : List Bool} (T : FramedTangle r u v)
    (m : Fin r → ℕ) :
    (cableTower T m).flatMap TowerStage.word = cabledWord (cableBase m) T.layers := by
  have hf (ls : List (TangleLayer r)) (f : TangleLayer r → List PlanarPiece) :
      ((List.range (ls.length + 1)).flatMap fun j => (ls[j]?).elim [] f) = ls.flatMap f := by
    have e : ((List.range ls.length).map fun j => (ls[j]?).elim [] f) = ls.map f :=
      List.ext_getElem (by simp) fun i h _ => by
        simp [List.getElem?_eq_getElem (show i < ls.length by simpa using h)]
    rw [List.range_succ, List.flatMap_append, List.flatMap_def, e, ← List.flatMap_def]
    simp
  have hc (ls : List (TangleLayer r)) : cabledWord (cableBase m) ls =
      ls.flatMap fun l => cabledWord (cableBase m) [l] := by
    induction ls with
    | nil => rfl
    | cons l ls ih => rw [List.flatMap_cons, ← ih, ← cabledWord_append, List.singleton_append]
  have hw (S : List TowerStage) :
      (normalizedTower none S).map TowerStage.word = S.map TowerStage.word := by
    cases S <;> rfl
  rw [List.flatMap_def, ← hw, normalizedTower_cableTower, ← List.flatMap_def, levelTower,
    List.flatMap_assoc, hc, ← hf]
  refine List.flatMap_congr fun j hj => ?_
  obtain ⟨hb, ha⟩ := multiplicities_straight T (base := cableBase m) rfl m
    (Nat.lt_succ_iff.1 (List.mem_range.1 hj))
  have h₀ : (junctionStage u T.layers (cableBase m) (segmentBase T.layers m) 0 0 j).word = [] := by
    rw [junctionStage, hb, ha]
    exact junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz
  rw [levelStages, List.flatMap_cons, h₀, List.nil_append]
  cases hl : T.layers[j]? with
  | none => rfl
  | some l =>
    simp only [Option.elim_some, List.flatMap_singleton]
    rw [layerStage_eq_balanced (cableBase m) _ l j fun s σ hs => by
      simp [segmentBase, segmentAt, hl, hs]]
    rfl

end FoamCat
