/-
The chords of a thin knot and a point through one block.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ProductFields

/-!
# Through one block

The relations of one block are put together, with values in a field.  A chord from the point goes
along its strand, the outer strand of a letter takes a multiple of the inner one, and the short
chords between the two strands of the letter go along both.

## Main results

* `KnotContact.Thin.IsAxisTriple.exists_left_way`: strands that are not the outer one of a letter.
* `KnotContact.Thin.IsAxisTriple.exists_steps`: the strands of a letter.
-/

open Braid NgDGA Multiplicative

noncomputable section

namespace KnotContact.Thin

variable {n M q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n (M * q) A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n (M * q)} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}
  {F : Type} [Field F] {φ : ChordAlgebra A₀ →+* F}

variable (N C) in
/-- The value of a short chord with the turn of its capping paths. -/
def turned (φ : ChordAlgebra A₀ →+* F) (s : ZMod (2 * (M * q))) (p : OffDiag (Fin n)) : F :=
  φ (wordElement (chordLetter (N.short (s, p)))) * φ (classElement (ofAdd (0, -C.down s p)))

variable (C) in
/-- The value of the way along the strand `i` through the first `t` steps of the block `j`. -/
def way (φ : ChordAlgebra A₀ →+* F) (j t : ℕ) (i : Fin n) : F :=
  φ (classElement (∏ u ∈ Finset.range t, C.passage (j * q + u : ℕ) i))

theorem way_zero (j : ℕ) (i : Fin n) : way C φ j 0 i = 1 := map_classElement_one

theorem way_succ (j t : ℕ) (i : Fin n) : way C φ j (t + 1) i =
    way C φ j t i * φ (classElement (C.passage (j * q + t : ℕ) i)) := by
  rw [way, Finset.prod_range_succ, map_classElement_mul, way]

theorem way_ne_zero (j t : ℕ) (i : Fin n) : way C φ j t i ≠ 0 :=
  (isUnit_map_classElement _).ne_zero

section Steps

variable {j t : ℕ} (hj : j < 2 * M) (ht : t < q)
include hj ht

private theorem lt_steps : j * q + t < 2 * (M * q) := by
  calc j * q + t < (j + 1) * q := by rw [add_mul]; omega
    _ ≤ 2 * M * q := Nat.mul_le_mul_right _ hj
    _ = _ := mul_assoc ..

omit hj in
private theorem div_steps : (j * q + t) / q = j := by
  rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]

private theorem letter_steps :
    β.letter q ((j * q + t : ℕ) : ZMod (2 * (M * q))) = β.getD j none := by
  rw [Blocks.letter, ZMod.val_natCast_of_lt (lt_steps hj ht), div_steps ht]

private theorem renumber_steps (i : Fin n) :
    β.renumber q ((j * q + t : ℕ) : ZMod (2 * (M * q))) i =
      β.slot ((j * q + (t + 1)) / q) ((β.slot j).symm i) := by
  have h1 := β.renumber_slot (q := q) (lt_steps hj ht) ((β.slot j).symm i)
  rwa [div_steps ht, Equiv.apply_symm_apply] at h1

end Steps

/-- A chord from the point to a strand that is not the outer one of a letter, through the first
steps of a block. -/
theorem IsAxisTriple.exists_left_way (h : IsAxisTriple N C β q T) (hφ : T.IsPoint φ) {j : ℕ}
    (hj : j < 2 * M) {i : Fin n} (hi : ∀ g, β.getD j none = some g → i ≠ outer g) {t : ℕ}
    (hq : 0 < q) (ht : t ≤ q) : ∃ a : ℤˣ, ∀ y, evalProduct T.product φ (N.left (j * q : ℕ) i) y =
      (a : ℤ) * way C φ j t i * evalProduct T.product φ
        (N.left (j * q + t : ℕ) (β.slot ((j * q + t) / q) ((β.slot j).symm i))) y := by
  induction t with
  | zero => exact ⟨1, fun y => by simp [way_zero, Nat.mul_div_cancel _ hq]⟩
  | succ t ih =>
    obtain ⟨a, ha⟩ := ih (by omega)
    refine ⟨a * C.sign (j * q + t : ℕ) i, fun y => ?_⟩
    have h1 := h.left_eq (φ := φ) (fun g hg => hi g ((letter_steps hj ht).symm.trans hg))
      (hφ.map_left (N.toWide ((j * q + t : ℕ), i)) y)
    rw [ha, div_steps ht, Equiv.apply_symm_apply, h1, renumber_steps hj ht, way_succ, zsmul_eq_mul,
      show ((j * q + (t + 1) : ℕ) : ZMod (2 * (M * q))) = (j * q + t : ℕ) + 1 from Nat.cast_succ _,
      Units.val_mul, Int.cast_mul]
    ring

/-- The chords at the two strands of a letter through the first steps of its block. -/
theorem IsAxisTriple.exists_steps (h : IsAxisTriple N C β q T) (hφ : T.IsPoint φ) (hq : 0 < q)
    {j : ℕ} (hj : j < 2 * M) {g : Fin (n - 1) × Bool} (hg : β.getD j none = some g) {t : ℕ}
    (ht : t ≤ q) :
    let s : ZMod (2 * (M * q)) := (j * q : ℕ)
    let s' : ZMod (2 * (M * q)) := (j * q + t : ℕ)
    let p := pairMap (β.slot ((j * q + t) / q)) (pairMap (β.slot j).symm (outward g))
    ∃ (b c d : ℤˣ) (ν : ℤ),
      (∀ y, evalProduct T.product φ (N.left s (outer g)) y =
        (b : ℤ) * way C φ j t (outer g) * evalProduct T.product φ (N.left s' p.1.1) y +
          ν * (turned N C φ s (outward g) * evalProduct T.product φ (N.left s (inner g)) y)) ∧
      turned N C φ s (outward g) * way C φ j t (inner g) =
        (c : ℤ) * way C φ j t (outer g) * turned N C φ s' p ∧
      ∀ x, evalProduct T.product φ x (N.right s (inner g)) * way C φ j t (inner g) =
        (d : ℤ) * evalProduct T.product φ x (N.right s' p.1.2) := by
  intro s
  induction t with
  | zero =>
    have h0 : pairMap (β.slot (j * q / q)) (pairMap (β.slot j).symm (outward g)) = outward g := by
      rw [Nat.mul_div_cancel _ hq]
      exact Subtype.ext (Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _))
    simp only [add_zero, h0, way_zero]
    exact ⟨1, 1, 1, 0, by simp [outward, s], by simp [s], by simp [outward, s]⟩
  | succ t ih =>
    obtain ⟨b, c, d, ν, h2, h3, h4⟩ := ih (by omega)
    obtain ⟨a, h1⟩ := h.exists_left_way hφ hj (i := inner g) (fun g' hg' => by
      obtain rfl := Option.some.inj (hg.symm.trans hg')
      exact (outer_ne_inner g).symm) hq (Nat.le_of_succ_le ht)
    have hp : pairMap (β.slot ((j * q + t) / q)) (pairMap (β.slot j).symm (outward g)) =
        outward g := by
      rw [div_steps ht]
      exact Subtype.ext (Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _))
    have hp' : pairMap (β.renumber q ((j * q + t : ℕ) : ZMod (2 * (M * q)))) (outward g) =
        pairMap (β.slot ((j * q + (t + 1)) / q)) (pairMap (β.slot j).symm (outward g)) :=
      Subtype.ext (Prod.ext (renumber_steps hj ht _) (renumber_steps hj ht _))
    have hs' : ((j * q + (t + 1) : ℕ) : ZMod (2 * (M * q))) = (j * q + t : ℕ) + 1 :=
      Nat.cast_succ _
    have hg' := (letter_steps (β := β) (M := M) hj ht).trans hg
    rw [div_steps ht, Equiv.apply_symm_apply] at h1
    simp only [hp] at h2 h3 h4
    simp only [hs', ← hp', way_succ]
    generalize ((j * q + t : ℕ) : ZMod (2 * (M * q))) = u at *
    obtain ⟨σ, hσ⟩ := h.exists_right_eq (φ := φ) (inner_ne_outer_of hg')
    obtain ⟨ν', hν⟩ := h.exists_left_outer_eq hφ.map_pure hg'
    obtain ⟨x, γ, hx⟩ := h.short_outward u g hg'
    have h5 := hφ.map_pure (N.pure (.inl (u, outward g)))
    rw [hx, map_mul, (isUnit_map_classElement (φ := φ) γ).mul_left_eq_zero, Fintype.sum_bool,
      map_add, map_zsmul, map_zsmul] at h5
    have h7 := map_classElement_mul_inv (φ := φ) (C.passage u (inner g))
    have hsq (σ : ℤˣ) := cast_mul_self (F := F) σ
    simp only [zsmul_eq_mul] at h5 hσ hν
    have e1 : (outward g).1.1 = outer g := rfl
    have e2 : (outward g).1.2 = inner g := rfl
    have e3 : (pairMap (β.renumber q u) (outward g)).1.1 = β.renumber q u (outer g) := rfl
    have e4 : (pairMap (β.renumber q u) (outward g)).1.2 = β.renumber q u (inner g) := rfl
    simp only [e1, e2] at h2 h4
    simp only [e3, e4]
    have h8 : turned N C φ u (outward g) * φ (classElement (C.passage u (inner g))) =
        -(((x false : ℤ) : F) * (x true : ℤ)) * φ (classElement (C.passage u (outer g))) *
          turned N C φ (u + 1) (pairMap (β.renumber q u) (outward g)) := by
      simp only [AxisNames.shortAt, AxisChoice.turnAt, map_mul, e1, e2] at h5
      simp only [turned]
      linear_combination ((x false : ℤ) : F) * φ (classElement (C.passage u (inner g))) * h5 -
        φ (wordElement (chordLetter (N.short (u, outward g)))) *
          φ (classElement (ofAdd (0, -C.down u (outward g)))) *
            φ (classElement (C.passage u (inner g))) * hsq (x false) -
        ((x false : ℤ) : F) * (x true : ℤ) * φ (classElement (C.passage u (outer g))) *
          φ (wordElement (chordLetter (N.short (u + 1, pairMap (β.renumber q u) (outward g))))) *
            φ (classElement (ofAdd (0, -C.down (u + 1) (pairMap (β.renumber q u) (outward g))))) *
              h7
    refine ⟨b * C.sign u (outer g), -(c * x false * x true), d * σ, ν + ν' * b * c * a,
      fun y => ?_, ?_, fun y => ?_⟩
    · have h9 : φ (N.shortAt C β q u (outward g) false * C.turnAt β q u (outward g) false) =
          turned N C φ u (outward g) := map_mul ..
      have h10 := hν y fun b => hφ.map_left b y
      rw [h9] at h10
      rw [h2]
      push_cast
      generalize turned N C φ u (outward g) = E at *
      linear_combination ((b : ℤ) : F) * way C φ j t (outer g) * h10 -
        (ν' : F) * (b : ℤ) * (c : ℤ) * (a : ℤ) * turned N C φ s (outward g) * h1 y -
        (ν' : F) * (b : ℤ) * (c : ℤ) * (a : ℤ) ^ 2 *
          evalProduct T.product φ (N.left u (inner g)) y * h3 -
        (ν' : F) * (b : ℤ) * way C φ j t (outer g) * E *
          evalProduct T.product φ (N.left u (inner g)) y * ((a : ℤ) ^ 2 * hsq c + hsq a)
    · push_cast
      linear_combination φ (classElement (C.passage u (inner g))) * h3 +
        ((c : ℤ) : F) * way C φ j t (outer g) * h8
    · push_cast
      linear_combination φ (classElement (C.passage u (inner g))) * h4 y +
        ((d : ℤ) : F) * φ (classElement (C.passage u (inner g))) * hσ y (hφ.map_right y _) +
          ((d : ℤ) : F) * (σ : ℤ) *
            evalProduct T.product φ y (N.right (u + 1) (β.renumber q u (inner g))) * h7

end KnotContact.Thin

end
