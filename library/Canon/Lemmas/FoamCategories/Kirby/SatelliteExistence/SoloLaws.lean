/-
The family of turns alone keeps the laws up to units.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloPairs
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloZigzagUnits

/-!
# The laws of the family of turns alone

The squares of births of two turns and the agreement of the births at the ends of a zigzag give
all laws up to units.

## Main results

* `FoamCat.TangleMarking.isExactUpToUnits_soloFamily`: the laws.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (k : Type)
  [Field k]

/-- **The laws hold up to units.** -/
theorem isExactUpToUnits_soloFamily
    (hsq : ∀ {i j : Fin r} {a c c' : ℕ} {m m₁ m₂ m₃ : Fin r → ℕ}
      (P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃),
      ∃ S : M.PairMoves k P, S.HasBirthSquares)
    (hι : ∀ {i : Fin r} {a : ℕ} {m : Fin r → ℕ} (hb : a + 1 ≤ m i) (t : Fin r → ℤ)
      (G : M.fullObj k (Nat.le_of_succ_le hb) (t + Pi.single i 1) ⟶ M.mixedObj k hb t)
      (H : M.fullObj k hb (t + Pi.single i 1) ⟶ M.mixedObj k hb t),
      IsTopMove (2 * (M.point i).1) G → IsTopMove (2 * (M.point i).1) H →
      EqUpToUnit k
          (eqToHom (by rw [add_sub_cancel_right, M.turnObj_soloPairs_zero (by omega)]) ≫
            (M.soloChoice k m i a (Nat.le_of_succ_le hb)).run.cupPart (t + Pi.single i 1) ≫ G :
            M.colourArrow k t m ⟶ _)
          (eqToHom (by rw [add_sub_cancel_right, M.turnObj_soloPairs_zero (by omega)]) ≫
            (M.soloChoice k m i (a + 1) hb).run.cupPart (t + Pi.single i 1) ≫ H) ∧
        IsIso (eqToHom (by rw [add_sub_cancel_right, M.turnObj_soloPairs_zero (by omega)]) ≫
          (M.soloChoice k m i (a + 1) hb).run.cupPart (t + Pi.single i 1) ≫ H :
          M.colourArrow k t m ⟶ _)) :
    (M.soloFamily k).IsExactUpToUnits k := by
  have hP := hasPairLaws_soloFamily M hsq
  refine ⟨hP.interchange, hP.comm, fun i a _ _ _ h hs => M.soloFamily_circle k h hs,
    fun i a t m m' h hs => M.soloFamily_zigzags k h hs (hι h t),
    fun i a _ _ _ _ h hs hd => M.soloFamily_dotCap k h hs hd _ _,
    fun i a _ _ _ _ h hs hd => M.soloFamily_dotCup k h hs hd _ _,
    fun i p _ _ _ _ h hd hd' => M.soloFamily_dotSq k h hd hd',
    fun i a _ _ _ _ h hs hd => M.soloFamily_neck k h hs hd _ _⟩

end TangleMarking

end FoamCat

end
