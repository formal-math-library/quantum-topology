/-
The two regular ideal octahedra of the Borromean group: their placing in hyperbolic 3-space and
their corners in the chamber.
-/
import Canon.Lemmas.Hyperbolic.Borromean.KleinCoord
import Canon.Lemmas.Hyperbolic.Borromean.Strict
import Canon.Lemmas.Hyperbolic.Borromean.Reduction

/-!
# Two regular ideal octahedra and the chamber of the Borromean group

The chamber of the reflection group `Hyperbolic.Borromean.labelled` is cut by the plane of the
face of the regular ideal octahedron with the ideal vertices `1`, `i`, `∞` into two pieces: the
corner of the octahedron at this face, and the image of the same corner under an isometry
`Hyperbolic.Borromean.place 1`.  The changes of sign of the Klein coordinates, which move the
corner over the octahedron, are products of reflections of the group, and so are their
conjugates by `place 1`.

* `Hyperbolic.Borromean.signFlip`: the change of signs of the Klein coordinates.
* `Hyperbolic.Borromean.place`: the isometries that place the two octahedra.
* `Hyperbolic.Borromean.place_mul_signFlip_mem_labelled`: the changes of sign of each placed
  octahedron lie in the labelled group.
* `Hyperbolic.Borromean.corner`, `mem_chamber_of_mem_corner`, `place_one_mem_chamber`: the corner
  of each placed octahedron lies in the chamber.
-/

open Complex ComplexConjugate Matrix

noncomputable section

namespace Hyperbolic

namespace Borromean

open UpperHalfSpace IsBorromeanStructure

/-! ### Changes of sign -/

/-- The product of the reflections `refl (f j)` over the places `j` where the sign `ε j` is
`-1`. -/
def flips (f : Fin 3 → Fin 6) (ε : Fin 3 → ℤˣ) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  (if ε 0 = 1 then 1 else refl (f 0)) * (if ε 1 = 1 then 1 else refl (f 1)) *
    (if ε 2 = 1 then 1 else refl (f 2))

/-- The isometry of hyperbolic 3-space that multiplies the Klein coordinates by the signs `ε`. -/
def signFlip (ε : Fin 3 → ℤˣ) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  flips ![0, 2, 4] ε

/-- The isometry `signFlip ε` multiplies the Klein coordinate of index `j` of a point by the sign `ε
j`. -/
theorem kleinCoord_signFlip (ε : Fin 3 → ℤˣ) (p : UpperHalfSpace) (j : Fin 3) :
    kleinCoord (signFlip ε p) j = ((ε j : ℤ) : ℝ) * kleinCoord p j := by
  have e0 : ∀ q, kleinCoord ((if ε 0 = 1 then 1 else refl 0) q) =
      ![((ε 0 : ℤ) : ℝ) * kleinCoord q 0, kleinCoord q 1, kleinCoord q 2] := by
    intro q
    rcases Int.units_eq_one_or (ε 0) with h | h
    · rw [if_pos h, h]
      funext i
      fin_cases i <;> simp
    · rw [if_neg (by rw [h]; decide), h]
      rw [kleinCoord_refl_zero]
      funext i
      fin_cases i <;> simp
  have e1 : ∀ q, kleinCoord ((if ε 1 = 1 then 1 else refl 2) q) =
      ![kleinCoord q 0, ((ε 1 : ℤ) : ℝ) * kleinCoord q 1, kleinCoord q 2] := by
    intro q
    rcases Int.units_eq_one_or (ε 1) with h | h
    · rw [if_pos h, h]
      funext i
      fin_cases i <;> simp
    · rw [if_neg (by rw [h]; decide), h]
      rw [kleinCoord_refl_two]
      funext i
      fin_cases i <;> simp
  have e2 : ∀ q, kleinCoord ((if ε 2 = 1 then 1 else refl 4) q) =
      ![kleinCoord q 0, kleinCoord q 1, ((ε 2 : ℤ) : ℝ) * kleinCoord q 2] := by
    intro q
    rcases Int.units_eq_one_or (ε 2) with h | h
    · rw [if_pos h, h]
      funext i
      fin_cases i <;> simp
    · rw [if_neg (by rw [h]; decide), h]
      rw [kleinCoord_refl_four]
      funext i
      fin_cases i <;> simp
  change kleinCoord ((if ε 0 = 1 then 1 else refl 0) ((if ε 1 = 1 then 1 else refl 2)
    ((if ε 2 = 1 then 1 else refl 4) p))) j = _
  rw [e0]
  have h1 := e1 ((if ε 2 = 1 then 1 else refl 4) p)
  have h2 := e2 p
  have a0 := congrFun h1 0
  have a1 := congrFun h1 1
  have a2 := congrFun h1 2
  have b0 := congrFun h2 0
  have b1 := congrFun h2 1
  have b2 := congrFun h2 2
  fin_cases j
  · change ((ε 0 : ℤ) : ℝ) * kleinCoord _ 0 = ((ε 0 : ℤ) : ℝ) * kleinCoord p 0
    rw [a0, b0]
    rfl
  · change kleinCoord _ 1 = ((ε 1 : ℤ) : ℝ) * kleinCoord p 1
    rw [a1, b1]
    rfl
  · change kleinCoord _ 2 = ((ε 2 : ℤ) : ℝ) * kleinCoord p 2
    rw [a2, b2]
    rfl

/-- A product of reflections in three faces of the colours `2`, `1`, `0`, one for each place
where `ε` is `-1`, lies in the labelled group with the sign vector `ε` read backwards. -/
theorem flips_mem_labelled {f : Fin 3 → Fin 6} (hf : ∀ j, colour (f j) = Fin.rev j)
    (ε : Fin 3 → ℤˣ) : (flips f ε, ε ∘ Fin.rev) ∈ labelled := by
  have key : ∀ j : Fin 3, ((if ε j = 1 then 1 else refl (f j)),
      (if ε j = 1 then 1 else sign (Fin.rev j))) ∈ labelled := by
    intro j
    by_cases h : ε j = 1
    · rw [if_pos h, if_pos h]
      exact labelled.one_mem
    · rw [if_neg h, if_neg h, ← hf j]
      exact Subgroup.subset_closure ⟨f j, rfl⟩
  have h := labelled.mul_mem (labelled.mul_mem (key 0) (key 1)) (key 2)
  have e : ε ∘ Fin.rev = (if ε 0 = 1 then 1 else sign (Fin.rev 0)) *
      (if ε 1 = 1 then 1 else sign (Fin.rev 1)) * (if ε 2 = 1 then 1 else sign (Fin.rev 2)) := by
    funext c
    rcases Int.units_eq_one_or (ε 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (ε 1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (ε 2) with h2 | h2 <;>
      fin_cases c <;> simp [sign, h0, h1, h2, Fin.rev]
  rw [e]
  exact h

/-! ### The second octahedron -/

/-- The inverse of the turn permutes the Klein coordinates cyclically the other way. -/
theorem kleinCoord_turn_inv (p : UpperHalfSpace) (j : Fin 3) :
    kleinCoord (turn⁻¹ p) j = kleinCoord p (j + 2) := by
  have h := kleinCoord_turn (turn⁻¹ p) (j + 2)
  have e : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  rw [IsometryEquiv.apply_inv_self, e] at h
  exact h.symm

/-- The turn carries the reflection that changes the sign of a Klein coordinate to the one that
changes the sign of the next coordinate. -/
theorem turn_inv_refl_turn (q : UpperHalfSpace) :
    turn⁻¹ (refl 0 (turn q)) = refl 2 q ∧ turn⁻¹ (refl 2 (turn q)) = refl 4 q ∧
      turn⁻¹ (refl 4 (turn q)) = refl 0 q := by
  have h0 : refl 0 (turn q) = turn (refl 2 q) := by
    refine kleinCoord_injective (funext fun j => ?_)
    rw [kleinCoord_turn, kleinCoord_refl_zero, kleinCoord_refl_two]
    fin_cases j
    · exact congrArg Neg.neg (kleinCoord_turn q 0)
    · exact kleinCoord_turn q 1
    · exact kleinCoord_turn q 2
  have h2 : refl 2 (turn q) = turn (refl 4 q) := by
    refine kleinCoord_injective (funext fun j => ?_)
    rw [kleinCoord_turn, kleinCoord_refl_two, kleinCoord_refl_four]
    fin_cases j
    · exact kleinCoord_turn q 0
    · exact congrArg Neg.neg (kleinCoord_turn q 1)
    · exact kleinCoord_turn q 2
  have h4 : refl 4 (turn q) = turn (refl 0 q) := by
    refine kleinCoord_injective (funext fun j => ?_)
    rw [kleinCoord_turn, kleinCoord_refl_four, kleinCoord_refl_zero]
    fin_cases j
    · exact kleinCoord_turn q 0
    · exact kleinCoord_turn q 1
    · exact congrArg Neg.neg (kleinCoord_turn q 2)
  rw [h0, h2, h4, IsometryEquiv.inv_apply_self, IsometryEquiv.inv_apply_self,
    IsometryEquiv.inv_apply_self]
  exact ⟨rfl, rfl, rfl⟩

/-- The isometries that place the two octahedra in hyperbolic 3-space: the identity for the
first, and for the second the inverse of the turn followed by the reflection in the plane of the
face with the ideal vertices `1`, `i`, `∞`. -/
def place : Fin 2 → UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  ![1, faceRefl * turn⁻¹]

/-- The first octahedron is placed by the identity. -/
theorem place_zero_apply (p : UpperHalfSpace) : place 0 p = p := rfl

/-- The second octahedron is placed by the inverse of the turn followed by the reflection in the
face plane. -/
theorem place_one_apply (p : UpperHalfSpace) : place 1 p = faceRefl (turn⁻¹ p) := rfl

/-- The Klein coordinates of a point of the second octahedron in its place: with `s` the sum of
the coordinates `k` of the point, they are `(1 - s + k (j + 2)) / (2 - s)`. -/
theorem kleinCoord_place_one (q : UpperHalfSpace) (j : Fin 3) :
    kleinCoord (place 1 q) j =
      (1 - ∑ i, kleinCoord q i + kleinCoord q (j + 2)) / (2 - ∑ i, kleinCoord q i) := by
  have hs : ∑ i, kleinCoord (turn⁻¹ q) i = ∑ i, kleinCoord q i := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, kleinCoord_turn_inv, kleinCoord_turn_inv,
      kleinCoord_turn_inv]
    change kleinCoord q 2 + kleinCoord q 0 + kleinCoord q 1 = _
    ring
  rw [place_one_apply, kleinCoord_faceRefl, hs, kleinCoord_turn_inv]

/-- The placing of the second octahedron carries the three reflections that change the signs of
the Klein coordinates to the reflections in the planes `Re z = 1`, in the unit hemisphere centred
at `1 + i`, and in the plane `Im z = 1`. -/
theorem place_one_refl (p : UpperHalfSpace) :
    place 1 (refl 0 p) = refl 1 (place 1 p) ∧ place 1 (refl 2 p) = refl 5 (place 1 p) ∧
      place 1 (refl 4 p) = refl 3 (place 1 p) := by
  obtain ⟨h0, h2, h4⟩ := turn_inv_refl_turn (turn⁻¹ p)
  rw [IsometryEquiv.apply_inv_self] at h0 h2 h4
  simp only [place_one_apply]
  rw [h0, h2, h4]
  refine ⟨?_, ?_, ?_⟩
  · have := faceRefl_refl_two (faceRefl (turn⁻¹ p))
    rwa [faceRefl_faceRefl] at this
  · have := faceRefl_refl_four (faceRefl (turn⁻¹ p))
    rwa [faceRefl_faceRefl] at this
  · have := faceRefl_refl_zero (faceRefl (turn⁻¹ p))
    rwa [faceRefl_faceRefl] at this

/-- Conjugation by an isometry that carries the reflections `refl (f j)` to the reflections
`refl (f' j)` carries the products `flips f ε` to the products `flips f' ε`. -/
theorem conj_flips {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} {f f' : Fin 3 → Fin 6}
    (h : ∀ j, g * refl (f j) * g⁻¹ = refl (f' j)) (ε : Fin 3 → ℤˣ) :
    g * flips f ε * g⁻¹ = flips f' ε := by
  have key : ∀ j, g * (if ε j = 1 then 1 else refl (f j)) * g⁻¹ =
      if ε j = 1 then 1 else refl (f' j) := by
    intro j
    split_ifs
    · rw [mul_one, mul_inv_cancel]
    · exact h j
  unfold flips
  rw [← key 0, ← key 1, ← key 2]
  group

/-- The conjugate of a change of signs of the Klein coordinates by the placing of either
octahedron lies in the labelled group, with the sign vector read backwards. -/
theorem place_mul_signFlip_mem_labelled (i : Fin 2) (ε : Fin 3 → ℤˣ) :
    (place i * signFlip ε * (place i)⁻¹, ε ∘ Fin.rev) ∈ labelled := by
  fin_cases i
  · have e : place 0 * signFlip ε * (place 0)⁻¹ = flips ![0, 2, 4] ε := by
      change 1 * signFlip ε * 1⁻¹ = _
      rw [one_mul, inv_one, mul_one]
      rfl
    change (place 0 * signFlip ε * (place 0)⁻¹, ε ∘ Fin.rev) ∈ labelled
    rw [e]
    exact flips_mem_labelled (by decide) ε
  · have e : place 1 * signFlip ε * (place 1)⁻¹ = flips ![1, 5, 3] ε := by
      refine conj_flips (fun j => ?_) ε
      have aux : ∀ {r r' : UpperHalfSpace ≃ᵢ UpperHalfSpace},
          (∀ p, place 1 (r p) = r' (place 1 p)) → place 1 * r * (place 1)⁻¹ = r' := by
        intro r r' h
        refine IsometryEquiv.ext fun p => ?_
        change place 1 (r ((place 1)⁻¹ p)) = r' p
        rw [h, IsometryEquiv.apply_inv_self]
      fin_cases j
      · exact aux fun p => (place_one_refl p).1
      · exact aux fun p => (place_one_refl p).2.1
      · exact aux fun p => (place_one_refl p).2.2
    change (place 1 * signFlip ε * (place 1)⁻¹, ε ∘ Fin.rev) ∈ labelled
    rw [e]
    exact flips_mem_labelled (by decide) ε

/-! ### The corner of the octahedron and the chamber -/

/-- A sum over the three coordinates, starting from any of them. -/
theorem sum_eq_add_add (a : Fin 3 → ℝ) (m : Fin 3) : ∑ i, a i = a m + a (m + 1) + a (m + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases m
  · rfl
  · change a 0 + a 1 + a 2 = a 1 + a 2 + a 0
    ring
  · change a 0 + a 1 + a 2 = a 2 + a 0 + a 1
    ring

/-- The corner of the regular ideal octahedron: the points none of whose Klein coordinates is
negative and whose Klein coordinates add up to at most `1`. -/
def corner : Set UpperHalfSpace :=
  {q | (∀ j, 0 ≤ kleinCoord q j) ∧ ∑ j, kleinCoord q j ≤ 1}

/-- A point lies on one of the two planes of the colour `Fin.rev m` exactly when its Klein
coordinate `m` vanishes or adds up to `1` with the coordinate `m + 2`. -/
theorem mem_wall_rev_iff (p : UpperHalfSpace) (m : Fin 3) :
    p ∈ wall (Fin.rev m) ↔
      kleinCoord p m = 0 ∨ kleinCoord p m + kleinCoord p (m + 2) = 1 := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := mem_wallOf_iff_kleinCoord p
  fin_cases m
  · change p ∈ wall 2 ↔ kleinCoord p 0 = 0 ∨ kleinCoord p 0 + kleinCoord p 2 = 1
    rw [← w0, ← w1]
    constructor
    · rintro ⟨f, hf, hp⟩
      fin_cases f
      · exact Or.inl hp
      · exact Or.inr hp
      all_goals exact absurd hf (by decide)
    · rintro (h | h)
      · exact ⟨0, rfl, h⟩
      · exact ⟨1, rfl, h⟩
  · change p ∈ wall 1 ↔ kleinCoord p 1 = 0 ∨ kleinCoord p 1 + kleinCoord p 0 = 1
    rw [add_comm (kleinCoord p 1) (kleinCoord p 0), ← w2, ← w5]
    constructor
    · rintro ⟨f, hf, hp⟩
      fin_cases f
      · exact absurd hf (by decide)
      · exact absurd hf (by decide)
      · exact Or.inl hp
      · exact absurd hf (by decide)
      · exact absurd hf (by decide)
      · exact Or.inr hp
    · rintro (h | h)
      · exact ⟨2, rfl, h⟩
      · exact ⟨5, rfl, h⟩
  · change p ∈ wall 0 ↔ kleinCoord p 2 = 0 ∨ kleinCoord p 2 + kleinCoord p 1 = 1
    rw [add_comm (kleinCoord p 2) (kleinCoord p 1), ← w4, ← w3]
    constructor
    · rintro ⟨f, hf, hp⟩
      fin_cases f
      · exact absurd hf (by decide)
      · exact absurd hf (by decide)
      · exact absurd hf (by decide)
      · exact Or.inr hp
      · exact Or.inl hp
      · exact absurd hf (by decide)
    · rintro (h | h)
      · exact ⟨4, rfl, h⟩
      · exact ⟨3, rfl, h⟩

/-- The corner of the first octahedron lies in the chamber. -/
theorem mem_chamber_of_mem_corner {q : UpperHalfSpace} (hq : q ∈ corner) : q ∈ chamber := by
  obtain ⟨h0, hs⟩ := hq
  rw [Fin.sum_univ_three] at hs
  have a0 := h0 0
  have a1 := h0 1
  have a2 := h0 2
  rw [mem_chamber_iff_kleinCoord]
  exact ⟨a0, a1, a2, by linarith, by linarith, by linarith⟩

/-- The corner of the second octahedron, in its place, lies in the chamber. -/
theorem place_one_mem_chamber {q : UpperHalfSpace} (hq : q ∈ corner) : place 1 q ∈ chamber := by
  obtain ⟨h0, hs⟩ := hq
  have hpos := two_sub_sum_kleinCoord_pos q
  have a0 := h0 0
  have a1 := h0 1
  have a2 := h0 2
  rw [mem_chamber_iff_kleinCoord, kleinCoord_place_one, kleinCoord_place_one,
    kleinCoord_place_one, ← add_div, ← add_div, ← add_div, div_le_one hpos, div_le_one hpos,
    div_le_one hpos]
  change 0 ≤ (1 - ∑ i, kleinCoord q i + kleinCoord q 2) / _ ∧
    0 ≤ (1 - ∑ i, kleinCoord q i + kleinCoord q 0) / _ ∧
    0 ≤ (1 - ∑ i, kleinCoord q i + kleinCoord q 1) / _ ∧
    (1 - ∑ i, kleinCoord q i + kleinCoord q 2) + (1 - ∑ i, kleinCoord q i + kleinCoord q 1) ≤ _ ∧
    (1 - ∑ i, kleinCoord q i + kleinCoord q 0) + (1 - ∑ i, kleinCoord q i + kleinCoord q 1) ≤ _ ∧
    (1 - ∑ i, kleinCoord q i + kleinCoord q 2) + (1 - ∑ i, kleinCoord q i + kleinCoord q 0) ≤ _
  rw [Fin.sum_univ_three] at hs hpos ⊢
  refine ⟨div_nonneg (by linarith) hpos.le, div_nonneg (by linarith) hpos.le,
    div_nonneg (by linarith) hpos.le, by linarith, by linarith, by linarith⟩

end Borromean

end Hyperbolic
