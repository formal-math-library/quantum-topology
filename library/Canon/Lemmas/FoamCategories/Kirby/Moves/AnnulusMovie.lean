/-
The diagrams of the movie of an annulus.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.AnnulusSteps

/-!
# The movie of an annulus

An annulus between two parallels of a component is given by the diagrams of its movie: a small
circle next to the cable, which regular isotopies stretch along the component, until it has become
two further parallels, cut at the marked point.

## Main results

* `FoamCat.TangleMarking.annulusTower_movie`: the diagrams of the movie.
-/

namespace FoamCat.TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  (m : Fin r → ℕ) (i : Fin r)

/-- Without shifts, the towers of the movie are its diagrams. -/
theorem movieTower_zero_shift (a p : ℕ) :
    M.movieTower 0 m i a 0 p (some fun _ => (0, 0)) = M.annulusTower m i a p := by
  have h : normalizedTower (some fun _ => (0, 0)) (M.annulusTower m i a p) =
      M.annulusTower m i a p := by
    rw [normalizedTower]
    cases M.annulusTower m i a p <;> simp [TowerStage.addShift]
  rw [movieTower, h, addShifts]
  exact List.ext_getElem (by simp) fun _ _ _ => by simp

/-- **The movie of an annulus** between the parallels `a` and `a + 1` of the component `i`.  It
begins with the cable and a small circle at the marked point between these two.  A regular isotopy
of the next segment of the component and of the junctions at its ends leads from one diagram to the
next.  It ends with the cable that has two parallels more, which are cut at the marked point. -/
theorem annulusTower_movie {a : ℕ} (ha : a ≤ m i) :
    M.annulusTower m i a 0 = (cableTower T m).modify (junctionPosition (M.point i).1)
        (withWord · [.cup (markedPlace M m i a (m i)), .cap (markedPlace M m i a (m i))]) ∧
      (∀ (p : ℕ) (hp : p < (M.path i).length), ∃ (pre post : List TowerStage)
        (x y z x' y' z' : TowerStage), pre.length = junctionPosition ((M.path i)[p]).1 ∧
          M.annulusTower m i a p = pre ++ x :: y :: z :: post ∧
          M.annulusTower m i a (p + 1) = pre ++ x' :: y' :: z' :: post ∧
          AreIsotopic (towerAfter u.length pre) [x, y, z] [x', y', z']) ∧
      ∀ p ≥ (M.path i).length, M.annulusTower m i a p =
        (cableTower T (addTwo m i)).modify (junctionPosition (M.point i).1)
          (withWord · [.cap (markedPlace M (addTwo m i) i a (m i)),
            .cup (markedPlace M (addTwo m i) i a (m i))]) := by
  refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
  · have h : grownMultiplicity T.layers m [] = segmentBase T.layers m := funext fun s => by
      simp [grownMultiplicity]
    rw [annulusTower, cableTower, ← blockTower_single]
    simp only [List.take_zero, h, true_or, and_true, if_true]
    exact congrArg _ (funext (annulus_junction M m fun _ => rowWord_circle M))
  · obtain ⟨pre, post, x, y, z, x', y', z', e, e', -, ⟨h, -⟩, hi, -⟩ :=
      exists_annulus_stages M 0 m i ha hp 0 (some fun _ => (0, 0)) rfl
        (List.getElem?_eq_getElem (M.path_layer i hp).1)
    rw [movieTower_zero_shift] at e e'
    exact ⟨pre, post, x, y, z, x', y', z', h, e, e', hi⟩
  · have h2 := M.one_lt_length_path i
    have h : grownMultiplicity T.layers m (M.path i) = segmentBase T.layers (addTwo m i) :=
      funext (M.segmentBase_path i (by simp [addTwo]) fun c hc => by simp [addTwo, hc])
    rw [annulusTower, cableTower, ← blockTower_single]
    simp only [if_neg (show p ≠ 0 by omega), hp.le, or_true, and_true, List.take_of_length_le hp, h]
    exact congrArg _ (funext (annulus_junction M (addTwo m i) fun _ => rowWord_gap M))

end FoamCat.TangleMarking
