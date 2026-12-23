/-
The circles of lines are decorated spheres.
-/
import Canon.DefectTQFT.RTDefect.Labels
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres

/-!
# The circle of a line

The circle of the walls and regions of a line is decorated as the walls ask for.

* `FurtherTheory.RTDefect.isDefectSphere_lineCircle`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open DefectTQFT.RTDefect

noncomputable section

universe v

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The sides of the walls are the regions before and behind them on the loop. -/
theorem regions_wall (x : LineLabel P E) (a : Fin x.size) :
    x.region (Fin.ofNat _ ((a + x.size - 1) % x.size + 1)) =
        (if x.sign a = 1 then (x.wall a).1.source else (x.wall a).1.target) ∧
      x.region (Fin.ofNat _ (a + 1)) =
        if x.sign a = 1 then (x.wall a).1.target else (x.wall a).1.source := by
  have hc : x.region (Fin.ofNat _ (a + 1)) = x.region a.succ :=
    congrArg x.region (Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ a.isLt)))
  have hp : x.region (Fin.ofNat _ ((a + x.size - 1) % x.size + 1)) = x.region a.castSucc := by
    rcases Nat.eq_zero_or_pos (a : ℕ) with h | h
    · have h₁ : (a + x.size - 1) % x.size + 1 = x.size := by
        rw [h, Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt a.pos Nat.one_pos),
          Nat.sub_add_cancel a.pos]
      have h₂ : Fin.ofNat (x.size + 1) x.size = Fin.last x.size :=
        Fin.ext (Nat.mod_eq_of_lt x.size.lt_succ_self)
      rw [h₁, h₂, x.region_last]
      exact congrArg x.region (Fin.ext h.symm)
    · have h₁ : (a + x.size - 1) % x.size + 1 = a := by
        rw [show a + x.size - 1 = a - 1 + x.size by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h]
      exact congrArg x.region (Fin.ext ((congrArg (· % (x.size + 1)) h₁).trans
        (Nat.mod_eq_of_lt (a.isLt.trans x.size.lt_succ_self))))
  rw [hp, hc, x.source_wall a, x.target_wall a]
  split <;> exact ⟨rfl, rfl⟩

/-- The circle of a line is a decorated sphere for every choice of point labels. -/
theorem isDefectSphere_lineCircle {Q : Type (v + 1)}
    (f : Q → ℤˣ → Class (rtLabels P E Q) 1) (x : LineLabel P E) :
    IsDefectSphere (rtAdjacency P E f) (i := 1)
      (circleSphere (L := rtLabels P E Q) (fun a => ((x.wall a).1, x.sign a))
        fun j => x.region (Fin.ofNat _ (j + 1))) :=
  isDefectSphere_circleSphere (L := rtLabels P E Q) (rtAdjacency P E f)
    WallLabel.source WallLabel.target (fun _ => rfl) (regions_wall P E x)

end FurtherTheory.RTDefect

end
