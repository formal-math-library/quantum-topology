/-
Places of blocks of handles which may pass in front of one another.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.UnitInterval

/-!
# Places of blocks of handles

The handles of a surface stand in a row and are divided into blocks, numbered from the left.  While
they move, each handle stays to the left of a later one of its block, and is beside or in front of
the handles of later blocks.  Such motions with given ends are homotopic.

## Main definitions

* `FurtherTheory.blockPlaces b`: the places in which no handle is behind one of a later block.

## Main results

* `FurtherTheory.contractibleSpace_blockPlaces`.
-/

open Set
open scoped unitInterval

noncomputable section

namespace FurtherTheory

variable {n : ℕ}

/-- The places of `n` handles in blocks, the handle `i` being in the block `b i`: the handles stand
apart, and of two handles in the wrong order or overlapping in the first coordinate, the one in the
earlier block was the left one, and it is in front when they overlap. -/
def blockPlaces (b : Fin n → ℤ) : Set (Fin n → ℝ × ℝ) :=
  {P | (∀ i, (P i).1 ∈ Icc 0 ((n : ℝ) - 1) ∧ |(P i).2| ≤ 1 / 2) ∧
    ∀ i j, i < j → 5 / 6 < (P j).1 - (P i).1 ∨
      b i < b j ∧ (5 / 6 < (P i).1 - (P j).1 ∨ 1 / 3 < (P j).2 - (P i).2)}

variable {b : Fin n → ℤ}

/-- The handles in a row, at their standard places. -/
theorem row_mem_blockPlaces : (fun i : Fin n => (((i : ℕ) : ℝ), (0 : ℝ))) ∈ blockPlaces b :=
  ⟨fun i => ⟨⟨Nat.cast_nonneg _, by
    have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    linarith⟩, by norm_num⟩, fun i j h => Or.inl (by
    have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    show 5 / 6 < ((j : ℕ) : ℝ) - (i : ℕ)
    linarith)⟩

/-- The blocks can be moved to different heights. -/
theorem lift_mem_blockPlaces (hb : ∀ i, |b i| ≤ 1) {P : Fin n → ℝ × ℝ} (hP : P ∈ blockPlaces b)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (fun i => ((P i).1, (1 - s) * (P i).2 + s * (b i / 2))) ∈ blockPlaces b := by
  refine ⟨fun i => ⟨(hP.1 i).1, ?_⟩, fun i j hij => (hP.2 i j hij).imp_right fun h =>
    ⟨h.1, h.2.imp_right fun h' => ?_⟩⟩
  · have hi : |(b i : ℝ)| ≤ 1 := by exact_mod_cast hb i
    have hy := abs_le.1 (hP.1 i).2
    rw [abs_le] at hi
    show |(1 - s) * (P i).2 + s * (b i / 2)| ≤ 1 / 2
    rw [abs_le]
    constructor <;> nlinarith
  · have hbb : (b i : ℝ) + 1 ≤ b j := by exact_mod_cast h.1
    show 1 / 3 < (1 - s) * (P j).2 + s * (b j / 2) - ((1 - s) * (P i).2 + s * (b i / 2))
    rcases h1.eq_or_lt with rfl | hs
    · linarith
    · nlinarith

/-- At different heights the blocks move freely. -/
theorem slide_mem_blockPlaces (hb : ∀ i, |b i| ≤ 1) {P : Fin n → ℝ × ℝ} (hP : P ∈ blockPlaces b)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (fun i : Fin n => ((1 - s) * (P i).1 + s * (i : ℕ), (b i / 2 : ℝ))) ∈ blockPlaces b := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · exact convex_Icc (0 : ℝ) ((n : ℝ) - 1) (hP.1 i).1 (row_mem_blockPlaces (b := b) |>.1 i).1
      (sub_nonneg.2 h1) h0 (sub_add_cancel 1 s)
  · have hi : |(b i : ℝ)| ≤ 1 := by exact_mod_cast hb i
    show |(b i / 2 : ℝ)| ≤ 1 / 2
    rw [abs_div, abs_two]
    linarith
  · by_cases h : b i < b j
    · have hbb : (b i : ℝ) + 1 ≤ b j := by exact_mod_cast h
      exact Or.inr ⟨h, Or.inr (by show (1 : ℝ) / 3 < b j / 2 - b i / 2; linarith)⟩
    · have hP' := (hP.2 i j hij).resolve_right fun h' => h h'.1
      have hc : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
      refine Or.inl ?_
      show 5 / 6 < (1 - s) * (P j).1 + s * (j : ℕ) - ((1 - s) * (P i).1 + s * (i : ℕ))
      rcases h1.eq_or_lt with rfl | hs
      · linarith
      · nlinarith

/-- **The places of blocks form a contractible space.** -/
theorem contractibleSpace_blockPlaces (hb : ∀ i, |b i| ≤ 1) :
    ContractibleSpace (blockPlaces b) := by
  have hs : Continuous fun z : I × blockPlaces b => (z.1 : ℝ) := by fun_prop
  have hP : ∀ i, Continuous fun z : I × blockPlaces b => (z.2 : Fin n → ℝ × ℝ) i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  let lift : C(I × blockPlaces b, blockPlaces b) :=
    ⟨fun z => ⟨_, lift_mem_blockPlaces hb z.2.2 z.1.2.1 z.1.2.2⟩,
      (continuous_pi fun i => (hP i).fst.prodMk (((continuous_const.sub hs).mul (hP i).snd).add
        (hs.mul continuous_const))).subtype_mk _⟩
  let slide : C(I × blockPlaces b, blockPlaces b) :=
    ⟨fun z => ⟨_, slide_mem_blockPlaces hb z.2.2 z.1.2.1 z.1.2.2⟩,
      (continuous_pi fun i => (((continuous_const.sub hs).mul (hP i).fst).add
        (hs.mul continuous_const)).prodMk continuous_const).subtype_mk _⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨slide (1, ⟨_, row_mem_blockPlaces⟩),
    ContinuousMap.Homotopic.trans
      (g := ⟨fun P => slide (0, P), by fun_prop⟩) ⟨lift, fun P => ?_, fun P => ?_⟩
      ⟨slide, fun P => rfl, fun P => ?_⟩⟩ <;>
  refine Subtype.ext (funext fun i => ?_)
  · simp [lift]
  · simp [lift, slide]
  · simp [slide]

end FurtherTheory

end
