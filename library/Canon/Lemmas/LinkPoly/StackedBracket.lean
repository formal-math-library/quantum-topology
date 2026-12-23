/-
The Kauffman bracket of a diagram that is stacked.
-/
import Canon.Lemmas.LinkPoly.KauffmanExistence
import Canon.Lemmas.LinkPoly.DubrovnikUnique
import Canon.Lemmas.LinkPoly.NormalisedBracket

/-!
# The bracket of a stacked diagram

The normalised Kauffman bracket is the Dubrovnik form of Kauffman's invariant of regular isotopy
at `a = -A³`, `z = A - A⁻¹` (`LinkPoly.isDubrovnik_normBracket`).  A diagram that agrees with the
target of a stacking draws the unknotted and unlinked circles with the framing of its
self-crossings, so its bracket is `δ ^ (components) * (-A³) ^ (self writhe)`
(`LinkPoly.bracketAt_of_isStacking`).
-/

namespace LinkPoly

open Diagram LaurentPolynomial KauffmanDescent

variable {R : Type*} [CommRing R]

/-- The normalised bracket is the Dubrovnik form at `a = -A³`, `z = A - A⁻¹`. -/
theorem isDubrovnik_normBracket (A : Rˣ) :
    IsDubrovnik (-A ^ 3) ((A : R) - ((A⁻¹ : Rˣ) : R)) (normBracket A) := by
  refine IsDubrovnik.of_planarForm ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro D D' - - (h | h | h)
    · exact normBracket_eq_of_iso A h
    · exact (normBracket_of_isOmega2 A h).symm
    · exact (normBracket_of_isOmega3 A h).symm
  · intro D h0 h1
    rw [normBracket_of_numCrossings_eq_zero A D h0, h1, Nat.sub_self, pow_zero]
  · intro D _ hne
    have e : normBracket A D.addLoop =
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * normBracket A D :=
      normBracket_loops_succ A D (by omega)
    rw [e, Units.val_neg, Units.val_pow_eq_pow_val, inv_neg, Units.val_neg, ← inv_pow,
      Units.val_pow_eq_pow_val]
    have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    linear_combination (normBracket A D) * (((A : R) - ((A⁻¹ : Rˣ) : R))) * h
  · intro D D' _ _ h
    rw [normBracket_of_addsCurl_true A h, Units.val_neg, Units.val_pow_eq_pow_val]
  · intro D D' _ _ h
    rw [normBracket_of_addsCurl_false A h, inv_neg, Units.val_neg, ← inv_pow,
      Units.val_pow_eq_pow_val]
  · intro Dp Dm D0 Di _ _ _ _ h
    exact normBracket_sub_of_isKauffmanQuadruple A h

/-- **The bracket of a stacked diagram.**  A planar diagram that agrees with the target of a
stacking has the bracket of circles with the framing of its self-crossings. -/
theorem bracketAt_of_isStacking (A : Rˣ) {D : PD} {h : D.Dart → ℕ} (hh : IsStacking D h)
    (hbad : badSet D (target D h) = ∅) :
    bracketAt A D = (((-A ^ 3) ^ selfWrithe D : Rˣ) : R) *
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numComponentsB := by
  rcases Nat.eq_zero_or_pos (D.numCrossings + D.loops) with h0 | hpos
  · have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
    have hw : selfWrithe D = 0 := Finset.sum_of_isEmpty _
    have hn : D.numComponentsB = 0 :=
      (PD.numComponents_eq_zero_iff D).2 ⟨by omega, by omega⟩
    have hU : Unique D.State := Pi.uniqueOfIsEmpty _
    have hc : ∀ s : D.State, D.numCircles s = 0 := fun s => by
      have hH : IsEmpty D.Dart := ⟨fun d => hE.false d.1⟩
      rw [PD.numCircles_eq]
      unfold StateCircles.numCircles
      rw [Nat.card_of_isEmpty]
      omega
    rw [hw, hn, zpow_zero, Units.val_one, pow_zero, one_mul]
    unfold bracketAt
    rw [Fintype.sum_unique, hc, Finset.filter_eq_empty_iff.2 fun c _ => isEmptyElim c,
      Finset.filter_eq_empty_iff.2 fun c _ => isEmptyElim c]
    simp
  -- the universal ring, where `A - A⁻¹` is regular
  let U : (ℤ[T;T⁻¹])ˣ := (isUnit_T 1).unit
  have hU : ((U⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [unit_T_inv, IsUnit.unit_spec]
  set zU : ℤ[T;T⁻¹] := (U : ℤ[T;T⁻¹]) - ((U⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) with hzU
  set dU : ℤ[T;T⁻¹] := -(U : ℤ[T;T⁻¹]) ^ 2 - ((U⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) ^ 2 with hdU
  have hrel : zU * (dU - 1) =
      ((-U ^ 3 : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) - (((-U ^ 3)⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) := by
    rw [hzU, hdU, Units.val_neg, Units.val_pow_eq_pow_val, inv_neg, Units.val_neg, ← inv_pow,
      Units.val_pow_eq_pow_val]
    have h : (U : ℤ[T;T⁻¹]) * ((U⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    linear_combination ((U : ℤ[T;T⁻¹]) - ((U⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹])) * h
  have hzne : zU ≠ 0 := by
    intro e
    have h1 : (T 1 : ℤ[T;T⁻¹]) = T (-1) := by
      rw [← hU]
      exact sub_eq_zero.1 e
    have h2 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 1) h1
    simp [T_apply] at h2
  have hΛ := isDubrovnik_value (-U ^ 3) zU (dU - 1) hrel
  have huniq := IsDubrovnik.eq_of_isPlanar (IsRegular.of_ne_zero hzne).left
    (isDubrovnik_normBracket U) hΛ D D.isPlanar hpos
  rw [sub_add_cancel] at huniq
  have hG := good (κ := 1) (by ring) (a := -U ^ 3) (z := zU) (d := dU)
    (by linear_combination hrel) D.numCrossings
  have hval := hG.indep D D.isPlanar le_rfl h hh
  rw [descent_of_empty _ _ _ _ _ D _ hbad] at hval
  have hnc : D.numComponentsB - 1 + 1 = D.numComponentsB := by
    have : D.numComponentsB ≠ 0 := fun e => by
      have := (PD.numComponents_eq_zero_iff D).1 e
      omega
    omega
  have key : bracketAt U D = (((-U ^ 3) ^ selfWrithe D : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) *
      dU ^ D.numComponentsB := by
    rw [← delta_mul_normBracket U D (by omega), ← hdU, huniq, ← hval, ← hnc, pow_succ']
    rw [Nat.add_sub_cancel]
    ring
  -- back to the given ring
  let f : ℤ[T;T⁻¹] →+* R := eval₂ (Int.castRingHom R) A
  have hf : Units.map (f : ℤ[T;T⁻¹] →* R) U = A := by
    ext
    simp [f, U, eval₂_T]
  have key' := congrArg f key
  rw [map_bracketAt, hf, map_mul, map_pow] at key'
  rw [key']
  congr 1
  · have e : Units.map (f : ℤ[T;T⁻¹] →* R) ((-U ^ 3) ^ selfWrithe D) =
        (-A ^ 3) ^ selfWrithe D := by
      rw [map_zpow]
      congr 1
      ext
      have := congrArg (fun u : Rˣ => (u : R)) hf
      simp only [Units.coe_map, MonoidHom.coe_coe] at this ⊢
      simp [this]
    exact congrArg Units.val e
  · have e1 := congrArg (fun u : Rˣ => (u : R)) hf
    have e2 := congrArg (fun u : Rˣ => ((u⁻¹ : Rˣ) : R)) hf
    simp only [Units.coe_map, MonoidHom.coe_coe, ← map_inv] at e1 e2
    rw [hdU, map_sub, map_neg, map_pow, map_pow, e1, e2]

end LinkPoly
