/-
The words and the framing of the sporadic doubly primitive knots.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Arith.Basic
import Canon.Lemmas.Greene.BergeList
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Words of the sporadic knots

The knots of types IX and X are the images of a closed line on the torus of the genus two
splitting under the powers of the Dehn twist along a one bridge braid `b`, a torus knot of type
`(2, 11)`, that meets the line once.  Based at the crossing, a knot of the family reads
`line * twist ^ j` on either side, in the loops `x = of 0`, `y = of 1` around one and around both
points of the plane.  On the first side `y` is the core of the tube and `x⁻¹ y` the tunnel; on the
second `x` is the pass inside the tunnel and `y` the pass outside.  Two loops that miss the line
and the braid miss the whole family.

## Main definitions

* `SporadicData`: the words of the line, the braid and the two loops on one side.
* `innerIX`, `outerIX`, `innerX`, `outerX`: those words.

## Main results

* `SporadicData.IsGood`: the knots are primitive and with the loops generate.
* `exists_sporadicIX`, `exists_sporadicX`: the parameters of the list are framing and linking
  numbers of the family.
-/

namespace FloerLinks.Greene.Sporadic

/-- The words of the line, the braid and two loops that miss both, on one side. -/
structure SporadicData where
  /-- The word of the line. -/
  line : FreeGroup (Fin 2)
  /-- The word of the braid along which the line is twisted. -/
  twist : FreeGroup (Fin 2)
  /-- The word of the first loop. -/
  loop₁ : FreeGroup (Fin 2)
  /-- The word of the second loop. -/
  loop₂ : FreeGroup (Fin 2)

/-- The word of the knot with `j` twists. -/
def SporadicData.knotWord (S : SporadicData) (j : ℤ) : FreeGroup (Fin 2) :=
  S.line * S.twist ^ j

/-- Every knot of the family is primitive and generates together with the loops. -/
structure SporadicData.IsGood (S : SporadicData) : Prop where
  primitive : ∀ j, ∃ v, Subgroup.closure {S.knotWord j, v} = ⊤
  generates : ∀ i j : ℤ, Subgroup.closure {S.twist ^ i * S.knotWord j, S.loop₁, S.loop₂} = ⊤

/-- Type IX on the first side. -/
def innerIX : SporadicData where
  line := FreeGroup.of 1
  twist := FreeGroup.of 1 ^ 5 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1
  loop₁ := FreeGroup.of 1 ^ 2 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1
  loop₂ := FreeGroup.of 0 * (FreeGroup.of 1 ^ 2)⁻¹

/-- Type IX on the second side. -/
def outerIX : SporadicData where
  line := FreeGroup.of 0
  twist := (FreeGroup.of 1 * FreeGroup.of 0) ^ 2
  loop₁ := (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0
  loop₂ := (FreeGroup.of 1)⁻¹

/-- Type X on the first side. -/
def innerX : SporadicData where
  line := FreeGroup.of 1
  twist := FreeGroup.of 1 ^ 3 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1
  loop₁ := FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1
  loop₂ := FreeGroup.of 0 * (FreeGroup.of 1)⁻¹

/-- Type X on the second side. -/
def outerX : SporadicData where
  line := FreeGroup.of 0 * FreeGroup.of 1
  twist := (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1) ^ 2
  loop₁ := FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1
  loop₂ := FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹

/-- If the twist is a power of `v`, a subgroup with a knot word and `v` has the line. -/
theorem line_mem {S : SporadicData} {j : ℤ} {H : Subgroup (FreeGroup (Fin 2))}
    (hk : S.knotWord j ∈ H) (ht : S.twist ∈ H) : S.line ∈ H := by
  have := H.mul_mem hk (H.inv_mem (H.zpow_mem ht j))
  rwa [SporadicData.knotWord, mul_inv_cancel_right] at this

/-- The data of type IX on the first side are good. -/
theorem isGood_innerIX : innerIX.IsGood where
  primitive j := by
    refine ⟨innerIX.twist, ?_⟩
    set H := Subgroup.closure {innerIX.knotWord j, innerIX.twist}
    have ht : innerIX.twist ∈ H := Subgroup.subset_closure (by simp)
    have h1 : FreeGroup.of 1 ∈ H :=
      line_mem (j := j) (Subgroup.subset_closure (Set.mem_insert _ _)) ht
    refine SolidTorusBraid.eq_top_of_of_mem ?_ h1
    simpa [innerIX, mul_assoc] using H.mul_mem (H.mul_mem h1 (H.inv_mem ht)) (H.pow_mem h1 5)
  generates i j := by
    set H := Subgroup.closure {innerIX.twist ^ i * innerIX.knotWord j, innerIX.loop₁, innerIX.loop₂}
    have ha : innerIX.loop₁ ∈ H := Subgroup.subset_closure (by simp)
    have hc : innerIX.loop₂ ∈ H := Subgroup.subset_closure (by simp)
    have h1 : FreeGroup.of 1 ∈ H := by
      simpa [innerIX, mul_assoc] using H.mul_mem hc ha
    refine SolidTorusBraid.eq_top_of_of_mem ?_ h1
    simpa [innerIX, mul_assoc] using H.mul_mem hc (H.pow_mem h1 2)

/-- The data of type IX on the second side are good. -/
theorem isGood_outerIX : outerIX.IsGood where
  primitive j := by
    refine ⟨FreeGroup.of 1 * FreeGroup.of 0, ?_⟩
    set H := Subgroup.closure {outerIX.knotWord j, FreeGroup.of 1 * FreeGroup.of 0}
    have hz : FreeGroup.of 1 * FreeGroup.of 0 ∈ H := Subgroup.subset_closure (by simp)
    have h0 : FreeGroup.of 0 ∈ H :=
      line_mem (j := j) (Subgroup.subset_closure (Set.mem_insert _ _)) (H.pow_mem hz 2)
    refine SolidTorusBraid.eq_top_of_of_mem h0 ?_
    simpa [mul_assoc] using H.mul_mem hz (H.inv_mem h0)
  generates i j := by
    set H := Subgroup.closure {outerIX.twist ^ i * outerIX.knotWord j, outerIX.loop₁, outerIX.loop₂}
    have ha : outerIX.loop₁ ∈ H := Subgroup.subset_closure (by simp)
    have hc : outerIX.loop₂ ∈ H := Subgroup.subset_closure (by simp)
    have h1 : FreeGroup.of 1 ∈ H := by simpa [outerIX] using H.inv_mem hc
    have ht : outerIX.twist ∈ H := by
      simpa [outerIX, pow_two, mul_assoc] using H.mul_mem (H.mul_mem h1 h1) ha
    have h0 : FreeGroup.of 0 ∈ H := line_mem (j := j) (by
      simpa using H.mul_mem (H.inv_mem (H.zpow_mem ht i))
        (Subgroup.subset_closure (Set.mem_insert (outerIX.twist ^ i * outerIX.knotWord j) _))) ht
    exact SolidTorusBraid.eq_top_of_of_mem h0 h1

/-- The data of type X on the first side are good. -/
theorem isGood_innerX : innerX.IsGood where
  primitive j := by
    refine ⟨innerX.twist, ?_⟩
    set H := Subgroup.closure {innerX.knotWord j, innerX.twist}
    have ht : innerX.twist ∈ H := Subgroup.subset_closure (by simp)
    have h1 : FreeGroup.of 1 ∈ H :=
      line_mem (j := j) (Subgroup.subset_closure (Set.mem_insert _ _)) ht
    refine SolidTorusBraid.eq_top_of_of_mem ?_ h1
    simpa [innerX, mul_assoc] using H.mul_mem (H.mul_mem h1 (H.inv_mem ht)) (H.pow_mem h1 3)
  generates i j := by
    set H := Subgroup.closure {innerX.twist ^ i * innerX.knotWord j, innerX.loop₁, innerX.loop₂}
    have ha : innerX.loop₁ ∈ H := Subgroup.subset_closure (by simp)
    have hc : innerX.loop₂ ∈ H := Subgroup.subset_closure (by simp)
    have h1 : FreeGroup.of 1 ∈ H := by simpa [innerX, mul_assoc] using H.mul_mem hc ha
    refine SolidTorusBraid.eq_top_of_of_mem ?_ h1
    simpa [innerX, mul_assoc] using H.mul_mem hc h1

/-- The data of type X on the second side are good. -/
theorem isGood_outerX : outerX.IsGood where
  primitive j := by
    refine ⟨FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1, ?_⟩
    set H := Subgroup.closure
      {outerX.knotWord j, FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1}
    have hz : FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1 ∈ H :=
      Subgroup.subset_closure (by simp)
    have hl : outerX.line ∈ H :=
      line_mem (j := j) (Subgroup.subset_closure (Set.mem_insert _ _)) (H.pow_mem hz 2)
    have h1 : FreeGroup.of 1 ∈ H := by
      simpa [outerX, mul_assoc] using H.mul_mem (H.inv_mem hl) hz
    refine SolidTorusBraid.eq_top_of_of_mem ?_ h1
    simpa [outerX, mul_assoc] using H.mul_mem hl (H.inv_mem h1)
  generates i j := by
    set H := Subgroup.closure {outerX.twist ^ i * outerX.knotWord j, outerX.loop₁, outerX.loop₂}
    have ha : outerX.loop₁ ∈ H := Subgroup.subset_closure (by simp)
    have hc : outerX.loop₂ ∈ H := Subgroup.subset_closure (by simp)
    have hc' : FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ ∈ H := by
      simpa [outerX, mul_assoc] using H.inv_mem hc
    have ht : outerX.twist ∈ H := by
      simpa [outerX, pow_two, mul_assoc] using
        H.mul_mem (H.mul_mem (H.mul_mem hc' hc') hc') ha
    have hl : outerX.line ∈ H := line_mem (j := j) (by
      simpa using H.mul_mem (H.inv_mem (H.zpow_mem ht i))
        (Subgroup.subset_closure (Set.mem_insert (outerX.twist ^ i * outerX.knotWord j) _))) ht
    have h0 : FreeGroup.of 0 ∈ H := by
      simpa [outerX, mul_assoc] using H.mul_mem (H.inv_mem hc') hl
    refine SolidTorusBraid.eq_top_of_of_mem h0 ?_
    simpa [outerX] using H.mul_mem (H.inv_mem h0) hl

/-- **Type IX.**  The turns of the knot are `(1 + 5 j, j)` on the first side and `(1 + 4 j, 2 j)`
on the second, those of the braid `(5, 1)` on the first: the pairings are `± p` and a number whose
product with `k` is `-1` modulo `p`. -/
theorem exists_sporadicIX {p k : ℤ} (h : _root_.Greene.IsBergeIX p k) :
    ∃ j : ℤ, p = (1 + 5 * j) * (1 + 4 * j) + j * (2 * j) ∧
      p ∣ (5 * (1 + 4 * j) + 2 * j) * k + 1 := by
  obtain ⟨hp, j, hj⟩ := h
  obtain rfl : k = 11 * j + 2 := by linear_combination hj
  have e : p = 22 * j ^ 2 + 9 * j + 1 := by linarith
  exact ⟨j, by rw [e]; ring, 11, by rw [e]; ring⟩

/-- **Type X.**  The turns of the knot are `(1 + 3 j, j)` on the first side and
`(2 + 6 j, 1 + 4 j)` on the second, those of the braid `(3, 1)` on the first. -/
theorem exists_sporadicX {p k : ℤ} (h : _root_.Greene.IsBergeX p k) :
    ∃ j : ℤ, p = (1 + 3 * j) * (2 + 6 * j) + j * (1 + 4 * j) ∧
      p ∣ (3 * (2 + 6 * j) + (1 + 4 * j)) * k + 1 := by
  obtain ⟨hp, j, hj⟩ := h
  obtain rfl : k = 11 * j + 3 := by linear_combination hj
  have e : p = 22 * j ^ 2 + 13 * j + 2 := by linarith
  exact ⟨j, by rw [e]; ring, 11, by rw [e]; ring⟩

end FloerLinks.Greene.Sporadic
