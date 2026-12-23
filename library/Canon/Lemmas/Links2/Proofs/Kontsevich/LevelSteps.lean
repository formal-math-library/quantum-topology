/-
The values of the levels of a parenthesised tangle diagram in the proofs and the official ones.
-/
import Canon.Lemmas.Algebra.SkewMonoidAlgebraTensor
import Canon.Lemmas.Kontsevich.Combinatorial.LevelSteps
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.Hexagon
import Canon.Lemmas.StrandChord.PermuteChord
import Canon.Published2.LevelValue
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# The values of elementary levels

The official value of a level of a parenthesised tangle diagram is an element of the crossed product
of the chord diagrams on the strands through its upper cut with the permutations of these strands.
The proofs put the value of a level on `N` strands, at the places from `2 * d` on.  There it is a
unit with a permutation, an element of a semidirect product, which lies in the crossed product.

The elements of the algebra of chord diagrams agree for all levels.  The values with the
permutations agree for the levels of braids, the crossings and the moves of brackets.  At a maximum
or a minimum the official value is the unit, and the one of the proofs is a permutation that carries
the two strands to other places.

## Main statements

* `Published2.Links.LevelSteps.toCrossed`: the semidirect product in the crossed product.
* `Published2.Links.LevelSteps.crossElement_eq`: the element of a crossing of two strands.
* `Published2.Links.LevelSteps.toCrossed_crossingEl`: a crossing with its transposition.
* `Published2.Links.LevelSteps.chordsEl_eq`: the element of any level.
* `Published2.Links.LevelSteps.toCrossed_stepEl`, `Published2.Links.LevelSteps.stepEl_eq_shift`: the
  value of a level of a braid.
* `Published2.Links.LevelSteps.stepEl_of_ne`: the values of a maximum and of a minimum.
-/

open StrandChord StrandChord.CompletedChordAlgebra StrandChord.SlicedPlat Kontsevich
open SemidirectProduct (inl inr)
open StrandChord.MonomialCoherence (assocAt cable)

namespace Published2.Links.LevelSteps

section Crossed

variable (R : Type*) [CommRing R]

attribute [local instance] CompletedChordAlgebra.permAction in
/-- A unit of the completed algebra of chord diagrams with a permutation of the strands, as an
element of the crossed product. -/
noncomputable def toCrossed (N : ℕ) : Strands R N →* crossedProduct R N where
  toFun g := crossedProduct.pair R g.left.val g.right
  map_one' := rfl
  map_mul' _ _ := SkewMonoidAlgebra.single_mul_single.symm

/-- Different elements are different in the crossed product. -/
theorem toCrossed_injective [Nontrivial R] (N : ℕ) : Function.Injective (toCrossed R N) := by
  intro g g' h
  have hr : g.right = g'.right := by
    by_contra hne
    refine one_ne_zero_of_nontrivial (R := R) (Fin N) ?_
    rw [← g.left.mul_inv, SkewMonoidAlgebra.eq_zero_of_single_eq_single h hne, zero_mul]
  refine SemidirectProduct.ext (Units.ext (SkewMonoidAlgebra.single_injective g'.right ?_)) hr
  rw [← hr]
  exact h.trans (congrArg (crossedProduct.pair R _) hr.symm)

variable {N n : ℕ}

/-- The `N` strands over `n` strands: those at the places from `s` on, in their order. -/
def place (N s n : ℕ) (c : Fin N) : Option (Fin n) :=
  if h : s ≤ c.val ∧ c.val - s < n then some ⟨c.val - s, h.2⟩ else none

/-- The places from `s` on. -/
def places {s : ℕ} (h : s + n ≤ N) : Fin n ↪ Fin N where
  toFun c := ⟨s + c, by omega⟩
  inj' c c' h := Fin.ext (by simpa using h)

theorem place_places {s : ℕ} (h : s + n ≤ N) (c : Fin n) : place N s n (places h c) = some c := by
  have hc : (places h c).val - s = c := Nat.add_sub_cancel_left _ _
  rw [place, dif_pos ⟨Nat.le_add_right _ _, hc.trans_lt c.2⟩]
  exact congrArg some (Fin.ext hc)

theorem place_of_notMem {s : ℕ} (h : s + n ≤ N) {c : Fin N} (hc : c ∉ Set.range (places h)) :
    place N s n c = none :=
  dif_neg fun h₁ => hc ⟨⟨c.val - s, h₁.2⟩, Fin.ext (Nat.add_sub_cancel' h₁.1)⟩

/-- Diagrams and permutations of `n` strands on the places from `s` on of `N` strands. -/
noncomputable def shift {s : ℕ} (h : s + n ≤ N) : Strands R n →* Strands R N :=
  SemidirectProduct.map (pullU R (place N s n)) (Equiv.Perm.viaEmbeddingHom (places h)) fun g => by
    ext1 x
    refine (permAut_pullU_of_comp _ _ g (fun c => ?_) x).symm
    rw [← Equiv.Perm.inv_def, ← map_inv, Equiv.Perm.viaEmbeddingHom_apply]
    by_cases hc : c ∈ Set.range (places h)
    · obtain ⟨c, rfl⟩ := hc
      rw [Equiv.Perm.viaEmbedding_apply, place_places, place_places]
      rfl
    · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hc, place_of_notMem h hc]
      rfl

end Crossed

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The element of a crossing of two strands is the official one. -/
theorem crossElement_eq (positive : Bool) :
    SkeinStructure.LoopExpansion.crossElement R positive =
      Published2.LevelValue.crossing R (0 : Fin 2) 1 positive :=
  rfl

/-- The element of a positive crossing of the strands `i` and `i + 1`. -/
theorem rPair_eq {N i : ℕ} (hi : i + 1 < N) :
    rPair N i = rMatrix R (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin N) ⟨i + 1, hi⟩ := by
  refine pullU_rMatrix_of_filter R _ (by decide) ?_ ?_ <;> ext c <;>
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] <;>
    simp only [Finset.mem_univ, true_and, BraidRep.pair] <;> split_ifs <;> simp_all

/-- **A crossing** of the strands `i` and `i + 1` has the official value. -/
theorem toCrossed_crossingEl {N i : ℕ} (hi : i + 1 < N) (positive : Bool) :
    toCrossed R N (crossingEl i positive) =
      Published2.LevelValue.crossingStep R ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ positive := by
  have hs : sw N i = Equiv.swap (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin N) ⟨i + 1, hi⟩ :=
    dif_pos (Nat.lt_sub_of_add_lt hi)
  have he : crossingEl i positive =
      (inl (Published2.LevelValue.crossing R (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin N) ⟨i + 1, hi⟩
        positive) * inr (Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩) : Strands R N) := by
    rw [crossingEl, rPair_eq hi, hs]
    rfl
  rw [he, ← SemidirectProduct.mk_eq_inl_mul_inr]
  rfl

/-- Without the strand `i + 1` there is no crossing, and the proofs take the unit. -/
theorem crossingEl_of_le {N i : ℕ} (hi : N ≤ i + 1) (positive : Bool) :
    (crossingEl i positive : Strands R N) = 1 := by
  have hs : sw N i = 1 := dif_neg (by omega)
  have hc : ∀ c : Fin N, BraidRep.pair N i c ≠ some 1 := fun c hc => by
    have h₁ : c.val ≠ i + 1 := by omega
    rw [BraidRep.pair, if_neg h₁] at hc
    split_ifs at hc
    exact absurd (Option.some_inj.1 hc) (by decide)
  have hr : (rPair N i : (CompletedChordAlgebra R (Fin N))ˣ) = 1 := by
    unfold rPair
    exact StrandChord.pullU_rMatrix_eq_one (BraidRep.pair N i) 1 hc
  rw [crossingEl, hr, hs, inv_one, ite_self, map_one, map_one, one_mul]

variable {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ)

/-- The two strands of a crossing among those from `s` on. -/
theorem place_bind_pair {N s n i : ℕ} (hi : i + 1 < n) (c : Fin N) :
    (place N s n c).bind (BraidRep.pair n i) = BraidRep.pair N (s + i) c := by
  by_cases hc : s ≤ c.val ∧ c.val - s < n
  · rw [place, dif_pos hc, Option.bind_some]
    unfold BraidRep.pair
    dsimp only
    split_ifs <;> first | rfl | omega
  · rw [place, dif_neg hc, Option.bind_none]
    unfold BraidRep.pair
    split_ifs <;> first | rfl | omega

/-- Three consecutive words among the strands from `s` on. -/
theorem place_bind_cabling {N s n i a b k : ℕ} (hi : i + a + b + k ≤ n) (c : Fin N) :
    (place N s n c).bind (Level.Shape.cabling i a b k) =
      cable N (s + i) (s + i + a) (s + i + a + b) (s + i + a + b + k) c := by
  by_cases hc : s ≤ c.val ∧ c.val - s < n
  · rw [place, dif_pos hc, Option.bind_some]
    unfold Level.Shape.cabling cable
    dsimp only
    split_ifs <;> first | rfl | omega
  · rw [place, dif_neg hc, Option.bind_none]
    unfold cable
    split_ifs <;> first | rfl | omega

/-- **The element of any level** in the algebra of chord diagrams is the official one, on the
strands at the places from `2 * d` on. -/
theorem chordsEl_eq (N d : ℕ) (l : Level.Shape) :
    (l.chordsEl h N d).val =
      pull R (place N (2 * d) l.width) (Published2.LevelValue.chords Φ l) := by
  cases l with
  | @crossing positive t i hi =>
    have hw := Published2.LevelValue.succ_lt_width positive t i hi
    have hr : rPair N (2 * d + i) = pullU R (place N (2 * d) _) (rMatrix R
        (⟨i, Nat.lt_of_succ_lt hw⟩ : Fin (@Level.Shape.crossing positive t i hi).width)
        ⟨i + 1, hw⟩) := by
      rw [← rPair_eq hw, rPair, rPair, pullU_pullU]
      exact congrArg (pullU R · _) (funext fun c => (place_bind_pair hw c).symm)
    have e : Published2.LevelValue.chords Φ (@Level.Shape.crossing positive t i hi) = _ :=
      dif_pos hw
    rw [e, ← val_pullU]
    refine congrArg Units.val ?_
    change (if positive then rPair N (2 * d + i) else (rPair N (2 * d + i))⁻¹) = _
    rw [hr]
    cases positive
    · exact (map_inv _ _).symm
    · rfl
  | cap => exact (map_one _).symm
  | cup => exact (map_one _).symm
  | @move rev t i A B C hi =>
    have hw : i + A.length + B.length + C.length ≤ (@Level.Shape.move rev t i A B C hi).width := by
      have := (Level.Shape.width_move rev t i A B C hi).1
      change _ ≤ NonAssocWord.length _
      omega
    have ha : assocAt h N (2 * d + i) A.length B.length C.length =
        pullU R (place N (2 * d) (@Level.Shape.move rev t i A B C hi).width)
          (pullU R (Level.Shape.cabling i A.length B.length C.length) h.unit) := by
      rw [pullU_pullU]
      exact congrArg (pullU R · _) (funext fun c => (place_bind_cabling hw c).symm)
    cases rev
    · exact congrArg Units.val ha
    · refine (congrArg (fun u => (u⁻¹).val) ha).trans ?_
      rw [← map_inv, ← map_inv, val_pullU, val_pullU, ← Ring.inverse_unit]
      rfl

/-- The transposition of two neighbours among the strands from `s` on. -/
theorem viaEmbedding_sw {N s n i : ℕ} (hN : s + n ≤ N) (hi : i + 1 < n) :
    (sw n i).viaEmbedding (places hN) = sw N (s + i) := by
  have hv : ∀ c : Fin n, (places hN c).val = s + c := fun _ => rfl
  ext c
  rw [sw_apply (by omega)]
  by_cases hc : c ∈ Set.range (places hN)
  · obtain ⟨c, rfl⟩ := hc
    rw [Equiv.Perm.viaEmbedding_apply, hv, hv, sw_apply hi]
    split_ifs <;> omega
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hc,
      if_neg fun h => hc ⟨⟨i, Nat.lt_of_succ_lt hi⟩, Fin.ext h.symm⟩,
      if_neg fun h => hc ⟨⟨i + 1, hi⟩, Fin.ext h.symm⟩]

/-- The proofs put the element of a level at the first places if there are no other strands. -/
theorem chordsEl_width (l : Level.Shape) :
    (l.chordsEl h l.width 0).val = Published2.LevelValue.chords Φ l := by
  have hp : place l.width (2 * 0) l.width = some := funext fun c => by
    rw [place, dif_pos (by omega)]
    exact congrArg some (Fin.ext (by simp))
  rw [chordsEl_eq, hp, pull_some]

/-- **A level of a braid**, that is one with as many points below as above, has the official value
on the strands through its upper cut. -/
theorem toCrossed_stepEl (l : Level.Shape)
    (hl : NonAssocWord.length l.above = NonAssocWord.length l.below) (t b : List Bool) :
    toCrossed R l.width (l.stepEl h l.width t b 0) = Published2.LevelValue.step Φ l := by
  rw [Level.Shape.stepEl, ← SemidirectProduct.mk_eq_inl_mul_inr]
  change crossedProduct.pair R (l.chordsEl h l.width 0).val _ = _
  rw [chordsEl_width]
  cases l with
  | @crossing positive u i hi =>
    refine congrArg (crossedProduct.pair R _) ?_
    change sw _ (2 * 0 + i) = _
    rw [mul_zero, zero_add]
    exact dif_pos (Nat.lt_sub_of_add_lt (Published2.LevelValue.succ_lt_width positive u i hi))
  | @cap u i hi =>
    have := Level.Shape.width_cap u i hi
    omega
  | @cup u i hi =>
    have := Level.Shape.width_cup u i hi
    omega
  | move => rfl

/-- On more strands the proofs put the value of a level of a braid at the places from `2 * d`
on. -/
theorem stepEl_eq_shift {N d : ℕ} (l : Level.Shape)
    (hl : NonAssocWord.length l.above = NonAssocWord.length l.below) (hN : 2 * d + l.width ≤ N)
    (t b : List Bool) :
    l.stepEl h N t b d = shift R hN (l.stepEl h l.width t b 0) := by
  have hc : l.chordsEl h N d = pullU R (place N (2 * d) l.width) (l.chordsEl h l.width 0) :=
    Units.ext (by rw [chordsEl_eq, val_pullU, chordsEl_width])
  rw [Level.Shape.stepEl, Level.Shape.stepEl, map_mul, shift, SemidirectProduct.map_inl,
    SemidirectProduct.map_inr, hc, Equiv.Perm.viaEmbeddingHom_apply]
  refine congrArg (fun s => _ * inr s) ?_
  cases l with
  | @crossing positive u i hi =>
    change sw _ (2 * d + i) = (sw _ (2 * 0 + i)).viaEmbedding _
    rw [mul_zero, zero_add,
      viaEmbedding_sw hN (Published2.LevelValue.succ_lt_width positive u i hi)]
  | @cap u i hi =>
    have := Level.Shape.width_cap u i hi
    omega
  | @cup u i hi =>
    have := Level.Shape.width_cup u i hi
    omega
  | move => exact (map_one (Equiv.Perm.viaEmbeddingHom (places hN))).symm

/-- At a maximum or a minimum the official value is the unit, and that of the proofs is the
permutation that carries the two strands of the level to their places. -/
theorem stepEl_of_ne {N d : ℕ} (l : Level.Shape)
    (hl : NonAssocWord.length l.above ≠ NonAssocWord.length l.below) (t b : List Bool) :
    Published2.LevelValue.step Φ l = 1 ∧ l.stepEl h N t b d = inr (l.stepPerm N t b d) := by
  cases l with
  | @crossing positive u i hi =>
    have := Level.Shape.width_crossing positive u i hi
    omega
  | cap => exact ⟨rfl, by rw [Level.Shape.stepEl]; exact one_mul _⟩
  | cup => exact ⟨rfl, by rw [Level.Shape.stepEl]; exact one_mul _⟩
  | @move rev u i A B C hi =>
    have := Level.Shape.width_move rev u i A B C hi
    omega

end Published2.Links.LevelSteps
