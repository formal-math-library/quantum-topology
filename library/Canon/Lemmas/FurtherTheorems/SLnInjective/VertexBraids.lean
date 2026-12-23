/-
Crossings of strands that end at a vertex next to a second vertex of either kind.
-/
import Canon.Lemmas.Garside.Inversion
import Canon.Lemmas.FurtherTheorems.SLnInjective.ClosedBraids
import Canon.Lemmas.FurtherTheorems.SLnInjective.NestedCups

/-!
# Three vertices in a row

In a row of three vertices of alternating kinds and valency `2` or `3` the vertex in the middle and
one of its neighbours may be replaced by a combination of framed tangles.  This can be done in two
ways.  A function on framed tangles for which the two ways agree, and which satisfies the relations
of a skein theory, is multiplied by a unit when two neighbouring strands are crossed.

## Main results

* `FurtherTheorems.SLnInjective.sum_permBraid_two`, `FurtherTheorems.SLnInjective.sum_permBraid_three`:
  the combinations of the braids of permutations, written out.
* `FurtherTheorems.SLnInjective.crossing_two`, `FurtherTheorems.SLnInjective.crossing_three`: the values
  of a crossing.
-/

open CategoryTheory MonoidalCategory TangleB Pivotal

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]

/-! ### The combinations of the braids of permutations -/

/-- The sum over the braids of the two permutations of two strands. -/
theorem sum_permBraid_two (s : Bool) (p : Rˣ) (m : (FT.of [s, s] ⟶ FT.of [s, s]) → Q) :
    ∑ σ : Equiv.Perm (Fin 2), ((-((p ^ 2 : Rˣ) : R)) ^ Nat.choose 2 2 *
      (-((p ^ (1 - ((2 : ℕ) : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) • m (permBraid s σ) =
        pairSum (p : R) (fanCrossing s) m := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h0 : Garside.Perm.invCount (1 : Equiv.Perm (Fin 2)) = 0 := by decide
  have h1 : Garside.Perm.invCount (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = 1 := by decide
  have b0 : permBraid s (1 : Equiv.Perm (Fin 2)) = 𝟙 (FT.of [s, s]) := by
    rw [permBraid, if_pos (by decide)]
    rfl
  have b1 : permBraid s (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = fanCrossing s := by
    rw [permBraid, if_neg (by decide)]
  have e : ((p ^ (1 - ((2 : ℕ) : ℤ)) : Rˣ) : R) = ((p⁻¹ : Rˣ) : R) := by norm_num
  have hp : (p : R) * ((p⁻¹ : Rˣ) : R) = 1 := p.mul_inv
  rw [hu, Finset.sum_pair (by decide), h0, h1, b0, b1, pairSum, e, Units.val_pow_eq_pow_val,
    Nat.choose_self]
  match_scalars
  · ring
  · linear_combination (p : R) * hp

/-- The sum over the braids of the six permutations of three strands. -/
theorem sum_permBraid_three (s : Bool) (p : Rˣ) (m : (FT.of [s, s, s] ⟶ FT.of [s, s, s]) → Q) :
    ∑ σ : Equiv.Perm (Fin 3), ((-((p ^ 3 : Rˣ) : R)) ^ Nat.choose 3 2 *
      (-((p ^ (1 - ((3 : ℕ) : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) • m (permBraid s σ) =
        braidSum (T := FT.of [s, s, s]) (p : R) (fanCrossing s ▷ FT.of [s])
          (FT.of [s] ◁ fanCrossing s) m := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2} := by decide
  have h (σ : Equiv.Perm (Fin 3)) : permBraid s σ =
      (if σ 0 < σ 1 then 𝟙 (FT.of [s, s, s]) else fanCrossing s ▷ FT.of [s]) ≫
      (if max (σ 0) (σ 1) < σ 2 then 𝟙 (FT.of [s, s, s]) else FT.of [s] ◁ fanCrossing s) ≫
        if min (σ 0) (σ 1) < σ 2 then 𝟙 (FT.of [s, s, s]) else fanCrossing s ▷ FT.of [s] :=
    rfl
  have i0 : Garside.Perm.invCount (1 : Equiv.Perm (Fin 3)) = 0 := by decide
  have i1 : Garside.Perm.invCount (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 1 := by decide
  have i2 : Garside.Perm.invCount (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) = 1 := by decide
  have i3 : Garside.Perm.invCount (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 2 := by
    decide
  have i4 : Garside.Perm.invCount (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) = 2 := by
    decide
  have i5 : Garside.Perm.invCount (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) = 3 := by decide
  have e : ((p ^ (1 - ((3 : ℕ) : ℤ)) : Rˣ) : R) = ((p⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← Units.val_pow_eq_pow_val]
    congr 1
  have hp (k : ℕ) : (p : R) ^ k * ((p⁻¹ : Rˣ) : R) ^ k = 1 := by rw [← mul_pow, p.mul_inv, one_pow]
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    i0, i1, i2, i3, i4, i5, e, Units.val_pow_eq_pow_val, show Nat.choose 3 2 = 3 from rfl,
    h 1, if_pos (by decide), if_pos (by decide), if_pos (by decide),
    h (Equiv.swap 0 1), if_neg (by decide), if_pos (by decide), if_pos (by decide),
    h (Equiv.swap 1 2), if_pos (by decide), if_neg (by decide), if_pos (by decide),
    h (Equiv.swap 1 2 * Equiv.swap 0 1), if_neg (by decide), if_neg (by decide), if_pos (by decide),
    h (Equiv.swap 0 1 * Equiv.swap 1 2), if_pos (by decide), if_neg (by decide), if_neg (by decide),
    h (Equiv.swap 0 2), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  simp only [Category.id_comp, Category.comp_id, braidSum]
  match_scalars
  · ring
  · linear_combination (p : R) ^ 7 * hp 2
  · linear_combination (p : R) ^ 7 * hp 2
  · linear_combination -(p : R) ^ 5 * hp 4
  · linear_combination -(p : R) ^ 5 * hp 4
  · linear_combination (p : R) ^ 3 * hp 6

/-! ### Nested cups and the pairings of products -/

section Coevaluation

variable {C : Type*} [Category C] [MonoidalCategory C] (X Y Z X' Y' Z' : C) [ExactPairing X X']
  [ExactPairing Y Y'] [ExactPairing Z Z']

/-- The coevaluation of a product is a coevaluation inside another one. -/
theorem tensor_coevaluation_eq : η_ (X ⊗ Y) (Y' ⊗ X') =
    η_ X X' ≫ X ◁ ((λ_ X').inv ≫ η_ Y Y' ▷ X' ≫ (α_ Y Y' X').hom) ≫ (α_ X Y (Y' ⊗ X')).inv := by
  rw [ExactPairing.tensor_coevaluation]
  monoidal

/-- The coevaluations of a product of three objects for the two ways to bracket it. -/
theorem tensor_coevaluation_assoc : η_ ((X ⊗ Y) ⊗ Z) (Z' ⊗ (Y' ⊗ X')) =
    η_ (X ⊗ (Y ⊗ Z)) ((Z' ⊗ Y') ⊗ X') ≫ (α_ X Y Z).inv ▷ ((Z' ⊗ Y') ⊗ X') ≫
      ((X ⊗ Y) ⊗ Z) ◁ (α_ Z' Y' X').hom := by
  simp only [ExactPairing.tensor_coevaluation]
  monoidal

end Coevaluation

section Strands

variable {s t : Bool} [ExactPairing (FT.of [s]) (FT.of [t])]

variable (s t) in
/-- Two nested cups of strands of the signs `s` and `t`. -/
abbrev cupsTwo : FT.of [] ⟶ FT.of [s, s, t, t] :=
  η_ (FT.of [s]) (FT.of [t]) ≫ FT.of [s] ◁ (η_ (FT.of [s]) (FT.of [t]) ▷ FT.of [t])

variable (s t) in
/-- Three nested cups of strands of the signs `s` and `t`. -/
abbrev cupsThree : FT.of [] ⟶ FT.of [s, s, s, t, t, t] :=
  η_ (FT.of [s]) (FT.of [t]) ≫ FT.of [s] ◁ (cupsTwo s t ▷ FT.of [t])

/-- Two nested cups are the coevaluation of two strands. -/
theorem coevaluation_two :
    η_ (FT.of [s] ⊗ FT.of [s]) (FT.of [t] ⊗ FT.of [t]) = cupsTwo s t :=
  (tensor_coevaluation_eq _ _ _ _).trans (congrArg (_ ≫ ·) ((Category.comp_id _).trans
    (congrArg (_ ◁ ·) ((Category.id_comp _).trans (Category.comp_id _)))))

/-- Three nested cups are the coevaluation of one strand and two strands. -/
theorem coevaluation_one_two :
    η_ (FT.of [s] ⊗ (FT.of [s] ⊗ FT.of [s])) ((FT.of [t] ⊗ FT.of [t]) ⊗ FT.of [t]) =
      cupsThree s t :=
  ((tensor_coevaluation_eq _ _ _ _).trans (congrArg (_ ≫ ·) ((Category.comp_id _).trans
    (congrArg (_ ◁ ·) ((Category.id_comp _).trans (Category.comp_id _)))))).trans
      (congrArg (fun f => η_ (FT.of [s]) (FT.of [t]) ≫ FT.of [s] ◁ (f ▷ FT.of [t]))
        coevaluation_two)

/-- Three nested cups are the coevaluation of two strands and one strand. -/
theorem coevaluation_two_one :
    η_ ((FT.of [s] ⊗ FT.of [s]) ⊗ FT.of [s]) (FT.of [t] ⊗ (FT.of [t] ⊗ FT.of [t])) =
      cupsThree s t := by
  have h1 : (α_ (FT.of [s]) (FT.of [s]) (FT.of [s])).inv ▷ ((FT.of [t] ⊗ FT.of [t]) ⊗ FT.of [t]) =
      𝟙 (FT.of [s, s, s, t, t, t]) := id_whiskerRight _ _
  have h2 : ((FT.of [s] ⊗ FT.of [s]) ⊗ FT.of [s]) ◁ (α_ (FT.of [t]) (FT.of [t]) (FT.of [t])).hom =
      𝟙 (FT.of [s, s, s, t, t, t]) := whiskerLeft_id _ _
  rw [tensor_coevaluation_assoc, h1, h2]
  exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).trans
    coevaluation_one_two

end Strands

/-! ### Nested cups under caps -/

section Caps

variable {s t : Bool} [ExactPairing (FT.of [s]) (FT.of [t])] [ExactPairing (FT.of [t]) (FT.of [s])]

variable (t) in
/-- Two strands with the last one closed. -/
abbrev closeSecond (b : FT.of [s, s] ⟶ FT.of [s, s]) : FT.of [s] ⟶ FT.of [s] :=
  rightPartialTrace (FT.of [s]) (FT.of [t]) b

variable (t) in
/-- Three strands with the last one closed. -/
abbrev closeThird (b : FT.of [s, s, s] ⟶ FT.of [s, s, s]) : FT.of [s, s] ⟶ FT.of [s, s] :=
  rightPartialTrace (FT.of [s]) (FT.of [t]) b

variable (s t) in
/-- The caps that close, of two strands, the last one on the left and the first one on the right. -/
abbrev capsOneOne : FT.of [s, s] ⊗ (FT.of [t, t] ⊗ FT.of [s, s]) ⟶ FT.of [s, s] :=
  joinCaps (FT.of [s]) (FT.of [t]) (FT.of [s]) (FT.of [t])

variable (s t) in
/-- The caps that close, of three strands, the last one on the left and the first two on the
right. -/
abbrev capsOneTwo : FT.of [s, s, s] ⊗ (FT.of [t, t, t] ⊗ FT.of [s, s, s]) ⟶ FT.of [s, s, s] :=
  joinCaps (FT.of [s] ⊗ FT.of [s]) (FT.of [t] ⊗ FT.of [t]) (FT.of [s]) (FT.of [t])

variable (s t) in
/-- The caps that close, of three strands, the last two on the left and the first one on the
right. -/
abbrev capsTwoOne : FT.of [s, s, s] ⊗ (FT.of [t, t, t] ⊗ FT.of [s, s, s]) ⟶ FT.of [s, s, s] :=
  joinCaps (FT.of [s]) (FT.of [t]) (FT.of [s] ⊗ FT.of [s]) (FT.of [t] ⊗ FT.of [t])

/-- Two cups on the left under the caps. -/
theorem left_capsOneOne (b : FT.of [s, s] ⟶ FT.of [s, s]) :
    (cupsTwo s t ≫ b ▷ FT.of [t, t]) ▷ FT.of [s, s] ≫ capsOneOne s t =
      closeSecond t b ▷ FT.of [s] := by
  have h := cups_left_joinCaps (FT.of [s]) (FT.of [t]) (FT.of [s]) (FT.of [t]) b
  rw [coevaluation_two] at h
  exact ((Category.id_comp _).trans (congrArg _ (Category.id_comp _))).symm.trans h

/-- Two cups on the right under the caps. -/
theorem right_capsOneOne (b : FT.of [t, t] ⟶ FT.of [t, t]) :
    FT.of [s, s] ◁ (cupsTwo t s ≫ b ▷ FT.of [s, s]) ≫ capsOneOne s t =
      FT.of [s] ◁ rightMate (FT.of [t]) (FT.of [s]) (FT.of [t]) (FT.of [s]) (closeSecond s b) := by
  have h := cups_right_joinCaps (FT.of [s]) (FT.of [t]) (FT.of [s]) (FT.of [t]) b
  rw [coevaluation_two] at h
  exact (Category.id_comp _).symm.trans h

/-- Three cups on the left under the caps, the last strand closed. -/
theorem left_capsOneTwo (b : FT.of [s, s, s] ⟶ FT.of [s, s, s]) :
    (cupsThree s t ≫ b ▷ FT.of [t, t, t]) ▷ FT.of [s, s, s] ≫ capsOneTwo s t =
      closeThird t b ▷ FT.of [s] := by
  have h := cups_left_joinCaps (FT.of [s] ⊗ FT.of [s]) (FT.of [t] ⊗ FT.of [t]) (FT.of [s])
    (FT.of [t]) b
  rw [coevaluation_two_one] at h
  exact ((Category.id_comp _).trans (congrArg _ (Category.id_comp _))).symm.trans h

/-- Three cups on the right under the caps, the last two strands closed. -/
theorem right_capsOneTwo (b : FT.of [t, t, t] ⟶ FT.of [t, t, t]) :
    FT.of [s, s, s] ◁ (cupsThree t s ≫ b ▷ FT.of [s, s, s]) ≫ capsOneTwo s t =
      FT.of [s, s] ◁ rightMate (FT.of [t]) (FT.of [s]) (FT.of [t]) (FT.of [s])
        (closeSecond s (closeThird s b)) := by
  have h := cups_right_joinCaps (FT.of [s] ⊗ FT.of [s]) (FT.of [t] ⊗ FT.of [t]) (FT.of [s])
    (FT.of [t]) b
  rw [rightPartialTrace_tensor, coevaluation_one_two] at h
  exact (Category.id_comp _).symm.trans (h.trans (congrArg (fun c => FT.of [s, s] ◁
    rightMate (FT.of [t]) (FT.of [s]) (FT.of [t]) (FT.of [s]) (closeSecond s (closeThird s c)))
      ((Category.id_comp _).trans (Category.comp_id _))))

/-- Three cups on the left under the caps, the last two strands closed. -/
theorem left_capsTwoOne (b : FT.of [s, s, s] ⟶ FT.of [s, s, s]) :
    (cupsThree s t ≫ b ▷ FT.of [t, t, t]) ▷ FT.of [s, s, s] ≫ capsTwoOne s t =
      closeSecond t (closeThird t b) ▷ FT.of [s, s] := by
  have h := cups_left_joinCaps (FT.of [s]) (FT.of [t]) (FT.of [s] ⊗ FT.of [s])
    (FT.of [t] ⊗ FT.of [t]) b
  rw [rightPartialTrace_tensor, coevaluation_one_two] at h
  exact ((Category.id_comp _).trans (congrArg _ (Category.id_comp _))).symm.trans (h.trans
    (congrArg (fun c => closeSecond t (closeThird t c) ▷ FT.of [s, s])
      ((Category.id_comp _).trans (Category.comp_id _))))

/-- Three cups on the right under the caps, the last strand closed. -/
theorem right_capsTwoOne (b : FT.of [t, t, t] ⟶ FT.of [t, t, t]) :
    FT.of [s, s, s] ◁ (cupsThree t s ≫ b ▷ FT.of [s, s, s]) ≫ capsTwoOne s t =
      FT.of [s] ◁ rightMate (FT.of [t] ⊗ FT.of [t]) (FT.of [s] ⊗ FT.of [s]) (FT.of [t] ⊗ FT.of [t])
        (FT.of [s] ⊗ FT.of [s]) (closeThird s b) := by
  have h := cups_right_joinCaps (FT.of [s]) (FT.of [t]) (FT.of [s] ⊗ FT.of [s])
    (FT.of [t] ⊗ FT.of [t]) b
  rw [coevaluation_two_one] at h
  exact (Category.id_comp _).symm.trans h

/-- A crossing on the strands under the caps may be moved to the other side of nested cups. -/
theorem right_crossing_capsOneOne (b : FT.of [t, t] ⟶ FT.of [t, t]) :
    FT.of [s, s] ◁ (cupsTwo t s ≫ b ▷ FT.of [s, s]) ≫ FT.of [s, s, t, t] ◁ fanCrossing s ≫
      capsOneOne s t =
        FT.of [s, s] ◁ (cupsTwo t s ≫ (fanCrossing t ≫ b) ▷ FT.of [s, s]) ≫ capsOneOne s t := by
  have h1 := coevaluation_rightMate (FT.of [t] ⊗ FT.of [t]) (FT.of [s] ⊗ FT.of [s])
    (FT.of [t] ⊗ FT.of [t]) (FT.of [s] ⊗ FT.of [s]) (fanCrossing t)
  rw [rightMate_braiding, coevaluation_two] at h1
  have h2 : (cupsTwo t s ≫ b ▷ FT.of [s, s]) ≫ FT.of [t, t] ◁ fanCrossing s =
      cupsTwo t s ≫ (fanCrossing t ≫ b) ▷ FT.of [s, s] := by
    rw [Category.assoc, ← whisker_exchange, comp_whiskerRight]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b ▷ FT.of [s, s]) h1).trans
      (Category.assoc _ _ _))
  have h3 : FT.of [s, s, t, t] ◁ fanCrossing s = FT.of [s, s] ◁ (FT.of [t, t] ◁ fanCrossing s) :=
    (tensor_whiskerLeft (FT.of [s, s]) (FT.of [t, t]) (fanCrossing s)).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  rw [← h2, h3]
  exact (MonoidalCategory.whiskerLeft_comp_assoc (FT.of [s, s])
    (cupsTwo t s ≫ b ▷ FT.of [s, s]) (FT.of [t, t] ◁ fanCrossing s) (capsOneOne s t)).symm

/-- A crossing on the strands under the caps may be moved above nested cups on its left. -/
theorem left_crossing_capsOneOne (b : FT.of [s, s] ⟶ FT.of [s, s]) :
    (cupsTwo s t ≫ b ▷ FT.of [t, t]) ▷ FT.of [s, s] ≫ FT.of [s, s, t, t] ◁ fanCrossing s ≫
      capsOneOne s t =
        fanCrossing s ≫ (cupsTwo s t ≫ b ▷ FT.of [t, t]) ▷ FT.of [s, s] ≫ capsOneOne s t :=
  (whisker_exchange_assoc (cupsTwo s t ≫ b ▷ FT.of [t, t]) (fanCrossing s)
    (capsOneOne s t)).symm.trans (congrArg (· ≫ (cupsTwo s t ≫ b ▷ FT.of [t, t]) ▷ FT.of [s, s] ≫
      capsOneOne s t) ((id_whiskerLeft (fanCrossing s)).trans
        ((Category.id_comp _).trans (Category.comp_id _))))

end Caps

/-! ### The value of a crossing -/

section Crossing

variable {s t : Bool} [ExactPairing (FT.of [s]) (FT.of [t])] [ExactPairing (FT.of [t]) (FT.of [s])]
  {p : Rˣ}

/-- **Crossing of two strands.**  If the two ways to replace nested cups next to two strands by
braids have equal values, the value of a crossing is `-p⁻³` times that of two parallel strands. -/
theorem crossing_two {ℓ : (FT.of [s, s] ⟶ FT.of [s, s]) → Q}
    (hs : IsSkeinFunctional (FT.of [s]) (FT.of [t]) p ((p : R) ^ 2 - ((p⁻¹ : Rˣ) : R) ^ 2)
      (-(p : R) ^ 3) (-((p : R) ^ 2 + ((p⁻¹ : Rˣ) : R) ^ 2)) ℓ)
    (ht : IsSkeinFunctional (FT.of [t]) (FT.of [s]) p ((p : R) ^ 2 - ((p⁻¹ : Rˣ) : R) ^ 2)
      (-(p : R) ^ 3) (-((p : R) ^ 2 + ((p⁻¹ : Rˣ) : R) ^ 2)) ℓ)
    (h : ∀ g : FT.of [s, s] ⊗ (FT.of [t, t] ⊗ FT.of [s, s]) ⟶ FT.of [s, s],
      pairSum (p : R) (fanCrossing s)
          (fun b => ℓ ((cupsTwo s t ≫ b ▷ FT.of [t, t]) ▷ FT.of [s, s] ≫ g)) =
        pairSum (p : R) (fanCrossing t)
          (fun b => ℓ (FT.of [s, s] ◁ (cupsTwo t s ≫ b ▷ FT.of [s, s]) ≫ g))) :
    ℓ (fanCrossing s) = -((p⁻¹ : Rˣ) : R) ^ 3 • ℓ (𝟙 _) := by
  have h1 := h (FT.of [s, s, t, t] ◁ fanCrossing s ≫ capsOneOne s t)
  simp only [left_crossing_capsOneOne, left_capsOneOne, right_crossing_capsOneOne,
    right_capsOneOne] at h1
  have h2 := ((hs.comp (fanCrossing s) (𝟙 _)).whiskerRight (v := FT.of [s]) (w := FT.of [s])
    (y := FT.of [s])).pairSum_closed
  have h3 := ((ht.whiskerLeft (v := FT.of [s]) (w := FT.of [s]) (x := FT.of [s])).rightMate
    (FT.of [t]) (FT.of [s]) (FT.of [t]) (FT.of [s])).pairSum_crossing_closed
  simp only [Category.comp_id] at h2
  have h4 := h2.symm.trans (h1.trans h3)
  have e1 : fanCrossing s ≫ 𝟙 (FT.of [s]) ▷ FT.of [s] = fanCrossing s :=
    (congrArg _ (id_whiskerRight _ _)).trans (Category.comp_id _)
  have e2 : FT.of [s] ◁ 𝟙 (FT.of [s]) = 𝟙 (FT.of [s, s]) := whiskerLeft_id _ _
  rwa [CenterInduction.rightMate_id, e1, e2] at h4

/-- **Crossings of three strands.**  If the two ways to replace nested cups next to three strands by
braids have equal values, the value of each of the two crossings of neighbours is `-p⁻⁴` times that
of three parallel strands. -/
theorem crossing_three {ℓ : (FT.of [s, s, s] ⟶ FT.of [s, s, s]) → Q}
    (hs : IsSkeinFunctional (FT.of [s]) (FT.of [t]) p ((p : R) ^ 3 - ((p⁻¹ : Rˣ) : R) ^ 3)
      ((p : R) ^ 8) ((p : R) ^ 6 + 1 + ((p⁻¹ : Rˣ) : R) ^ 6) ℓ)
    (ht : IsSkeinFunctional (FT.of [t]) (FT.of [s]) p ((p : R) ^ 3 - ((p⁻¹ : Rˣ) : R) ^ 3)
      ((p : R) ^ 8) ((p : R) ^ 6 + 1 + ((p⁻¹ : Rˣ) : R) ^ 6) ℓ)
    (h : ∀ g : FT.of [s, s, s] ⊗ (FT.of [t, t, t] ⊗ FT.of [s, s, s]) ⟶ FT.of [s, s, s],
      braidSum (T := FT.of [s, s, s]) (p : R) (fanCrossing s ▷ FT.of [s])
          (FT.of [s] ◁ fanCrossing s)
          (fun b => ℓ ((cupsThree s t ≫ b ▷ FT.of [t, t, t]) ▷ FT.of [s, s, s] ≫ g)) =
        braidSum (T := FT.of [t, t, t]) (p : R) (fanCrossing t ▷ FT.of [t])
          (FT.of [t] ◁ fanCrossing t)
          (fun b => ℓ (FT.of [s, s, s] ◁ (cupsThree t s ≫ b ▷ FT.of [s, s, s]) ≫ g))) :
    ℓ (fanCrossing s ▷ FT.of [s]) = -((p⁻¹ : Rˣ) : R) ^ 4 • ℓ (𝟙 _) ∧
      ℓ (FT.of [s] ◁ fanCrossing s) = -((p⁻¹ : Rˣ) : R) ^ 4 • ℓ (𝟙 _) := by
  have e (s : Bool) : lastCrossing (FT.of [s]) = FT.of [s] ◁ fanCrossing s :=
    (Category.id_comp _).trans (Category.comp_id _)
  have key (x y : Q)
      (hxy : (p : R) • x - (p : R) ^ 3 • y = -((p : R) ^ 3 + ((p⁻¹ : Rˣ) : R) ^ 3) • y) :
      x = -((p⁻¹ : Rˣ) : R) ^ 4 • y := by
    have h1 : (p : R) • x = -((p⁻¹ : Rˣ) : R) ^ 3 • y := by
      rw [sub_eq_iff_eq_add.1 hxy]
      module
    rw [← one_smul R x, ← p.inv_mul, mul_smul, h1, smul_smul]
    ring_nf
  constructor
  · have h1 := h (capsOneTwo s t)
    simp only [left_capsOneTwo, right_capsOneTwo] at h1
    have h2 := (hs.whiskerRight (v := FT.of [s, s]) (w := FT.of [s, s])
      (y := FT.of [s])).braidSum_closed
    have h3 := ((ht.whiskerLeft (v := FT.of [s]) (w := FT.of [s]) (x := FT.of [s, s])).rightMate
      (FT.of [t]) (FT.of [s]) (FT.of [t]) (FT.of [s])).braidSum_closed_closed
    rw [e] at h2 h3
    have h4 := h2.symm.trans (h1.trans h3)
    rw [CenterInduction.rightMate_id, whiskerLeft_id] at h4
    exact key _ _ ((congrArg (fun c => (p : R) • ℓ (fanCrossing s ▷ FT.of [s]) - (p : R) ^ 3 • ℓ c)
      (id_whiskerRight (FT.of [s] ⊗ FT.of [s]) (FT.of [s])).symm).trans h4)
  · have h1 := h (capsTwoOne s t)
    simp only [left_capsTwoOne, right_capsTwoOne] at h1
    have h2 := (hs.whiskerRight (v := FT.of [s]) (w := FT.of [s])
      (y := FT.of [s, s])).braidSum_closed_closed
    have h3 := ((ht.whiskerLeft (v := FT.of [s, s]) (w := FT.of [s, s]) (x := FT.of [s])).rightMate
      (FT.of [t] ⊗ FT.of [t]) (FT.of [s] ⊗ FT.of [s]) (FT.of [t] ⊗ FT.of [t])
      (FT.of [s] ⊗ FT.of [s])).braidSum_closed
    rw [e] at h2 h3
    have h4 := h3.symm.trans (h1.symm.trans h2)
    rw [rightMate_braiding, CenterInduction.rightMate_id] at h4
    exact key _ _ ((congrArg (fun c => (p : R) • ℓ (FT.of [s] ◁ fanCrossing s) - (p : R) ^ 3 • ℓ c)
      (whiskerLeft_id (FT.of [s]) (FT.of [s] ⊗ FT.of [s])).symm).trans (h4.trans
        (congrArg (fun c => -((p : R) ^ 3 + ((p⁻¹ : Rˣ) : R) ^ 3) • ℓ c) (id_whiskerRight _ _))))

end Crossing

end FurtherTheorems.SLnInjective
