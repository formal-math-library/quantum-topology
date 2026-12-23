/-
Lines numbered from their second wall.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.RegionLine

/-!
# Lines numbered from their second wall

The walls of a line are numbered along a loop around it, and any of them may be the first.

* `FurtherTheory.RTDefect.exists_shifted`: every line has a label that starts at its second wall.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect

noncomputable section

universe v

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

attribute [local instance] regionPivotal

/-- The place after `j` of a loop of `n` steps. -/
def nextPlace {n : ℕ} (j : Fin (n + 1)) : Fin (n + 1) :=
  Fin.ofNat (n + 1) ((j + 1) % n)

/-- The regions of a loop, from the second one on. -/
abbrev nextRegion {n : ℕ} (region : Fin (n + 1) → ι) (j : Fin (n + 1)) : ι :=
  region (nextPlace j)

theorem val_nextPlace {n : ℕ} (hn : 0 < n) (j : Fin (n + 1)) :
    (nextPlace j : ℕ) = (j + 1) % n :=
  Nat.mod_eq_of_lt ((Nat.mod_lt _ hn).trans (Nat.lt_succ_self n))

theorem nextRegion_castSucc {n : ℕ} (region : Fin (n + 1) → ι) (i : Fin n) :
    nextRegion region i.castSucc = region (finRotate n i).castSucc :=
  congrArg region (Fin.ext ((val_nextPlace i.pos _).trans (val_finRotate_pow 1 i).symm))

theorem nextRegion_succ {n : ℕ} (region : Fin (n + 1) → ι) (h0 : region (Fin.last n) = region 0)
    (i : Fin n) : nextRegion region i.succ = region (finRotate n i).succ := by
  have h₁ : ((finRotate n i : Fin n) : ℕ) = (i + 1) % n := val_finRotate_pow 1 i
  have h₂ : (nextPlace i.succ : ℕ) = (i + 1 + 1) % n := val_nextPlace i.pos _
  have h₃ : (i + 1 + 1) % n = ((finRotate n i : Fin n) + 1) % n := by rw [h₁, Nat.mod_add_mod]
  rcases Nat.lt_or_ge ((finRotate n i : Fin n) + 1) n with h | h
  · exact congrArg region (Fin.ext (h₂.trans (h₃.trans (Nat.mod_eq_of_lt h))))
  · have h₄ : ((finRotate n i : Fin n) : ℕ) + 1 = n := le_antisymm (finRotate n i).isLt h
    have h₅ : (finRotate n i).succ = Fin.last n := Fin.ext h₄
    rw [h₅, h0]
    exact congrArg region (Fin.ext (h₂.trans (h₃.trans ((congrArg (· % n) h₄).trans
      (Nat.mod_self n)))))

theorem nextRegion_last {n : ℕ} (region : Fin (n + 1) → ι) :
    nextRegion region (Fin.last n) = nextRegion region 0 := by
  have h : (n + 1) % n = (0 + 1) % n := by rw [Nat.add_mod_left, zero_add]
  exact congrArg (fun m => region (Fin.ofNat (n + 1) m)) h

theorem loopRegions_nextRegion {n : ℕ} (region : Fin (n + 1) → ι)
    (h0 : region (Fin.last n) = region 0) :
    loopRegions (nextRegion region) = loopRegions region := by
  classical
  refine Finset.Subset.antisymm ?_ ?_
  · rw [Finset.image_subset_iff]
    exact fun j _ => mem_loopRegions region _
  · have key : ∀ i : Fin n, region i.castSucc ∈ loopRegions (nextRegion region) := fun i => by
      obtain ⟨i, rfl⟩ := (finRotate n).surjective i
      exact nextRegion_castSucc region i ▸ mem_loopRegions _ _
    rw [Finset.image_subset_iff]
    refine fun j _ => Fin.lastCases ?_ key j
    rw [h0]
    rcases n with _ | n
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, congrArg region (Fin.eq_zero _)⟩
    · exact key 0

/-- Every line has a label that starts at its second wall. -/
theorem exists_shifted (x : LineLabel P E) :
    ∃ (y : LineLabel P E) (hn : y.size = x.size), HEq y.obj x.obj ∧
      ∀ i, (y.wall i).1 = (x.wall (finRotate x.size (i.cast hn))).1 ∧
        y.sign i = x.sign (finRotate x.size (i.cast hn)) := by
  classical
  have h (s : ℤˣ) (i : Fin x.size) :
      x.region (if s = 1 then (finRotate x.size i).castSucc else (finRotate x.size i).succ) =
        nextRegion x.region (if s = 1 then i.castSucc else i.succ) ∧
      x.region (if s = 1 then (finRotate x.size i).succ else (finRotate x.size i).castSucc) =
        nextRegion x.region (if s = 1 then i.succ else i.castSucc) := by
    split
    · exact ⟨(nextRegion_castSucc _ i).symm, (nextRegion_succ _ x.region_last i).symm⟩
    · exact ⟨(nextRegion_succ _ x.region_last i).symm, (nextRegion_castSucc _ i).symm⟩
  obtain ⟨y, hn, ho, -, hw⟩ := exists_line_on (nextRegion x.region) (nextRegion_last x.region)
    (fun i => x.sign (finRotate x.size i)) (loopRegions_nextRegion x.region x.region_last)
    (fun i => x.wall (finRotate x.size i)) (fun i => (x.source_wall _).trans (h _ i).1)
    (fun i => (x.target_wall _).trans (h _ i).2) x.isRibbon x.multimodule.shift
  exact ⟨y, hn, ho, hw⟩

end FurtherTheory.RTDefect

end
