/-
The chords between a thin knot and a point, moved along a block.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisSteps

/-!
# Blocks of a thin knot

A block of a thin knot has `q` steps and at most one letter.  All its steps together move the values
of the chords from the point, and of those to it, from the slice before the block to the one after
it.

## Main definitions

* `KnotContact.Thin.slice m q r l`: the slice after `l` steps of the block `r`.
* `KnotContact.Thin.AxisChoice.way`: the ways along the strands through a block.

## Main result

* `KnotContact.Thin.IsAxisTriple.exists_ends`
-/

open Multiplicative MulOpposite Braid NgDGA Set

noncomputable section

namespace KnotContact.Thin

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}

/-- The narrow slice after `l` steps of the block `r`. -/
def slice (m q r l : ℕ) : ZMod (2 * m) :=
  (r * q + l : ℕ)

theorem slice_succ (m q r l : ℕ) : slice m q r (l + 1) = slice m q r l + 1 :=
  Nat.cast_succ _

theorem val_slice {r l : ℕ} (hl : l < q) (hr : (r + 1) * q ≤ 2 * m) :
    (slice m q r l).val = r * q + l :=
  ZMod.val_natCast_of_lt (by rw [add_one_mul] at hr; omega)

theorem val_slice_div {r l : ℕ} (hl : l < q) (hr : (r + 1) * q ≤ 2 * m) :
    (slice m q r l).val / q = r := by
  rw [val_slice hl hr, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, add_zero]

/-- The sign and the class of the way along a strand through the block `r`. -/
def AxisChoice.way (C : AxisChoice n m) (q r : ℕ) (i : Fin n) : ℤˣ × Multiplicative (ℤ × ℤ) :=
  ∏ l ∈ Finset.range q, (C.sign (slice m q r l) i, C.passage (slice m q r l) i)

namespace Blocks

variable (β)

/-- The permutation of the strands by a block. -/
def swap (r : ℕ) : Equiv.Perm (Fin n) :=
  (β.getD r none).elim 1 fun g => BraidGroup.adjSwap n g.1

theorem letter_slice {r l : ℕ} (hl : l < q) (hr : (r + 1) * q ≤ 2 * m) :
    β.letter q (slice m q r l) = β.getD r none := by
  rw [letter, val_slice_div hl hr]

theorem renumber_slice {r l : ℕ} (hl : l < q) (hr : (r + 1) * q ≤ 2 * m) :
    β.renumber q (slice m q r l) = if l + 1 = q then β.swap r else 1 := by
  rw [renumber, β.letter_slice hl hr, val_slice hl hr]
  have h1 : q ∣ r * q + (l + 1) ↔ l + 1 = q := (Nat.dvd_add_right (Dvd.intro_left r rfl)).trans
    ⟨fun h => le_antisymm (by omega) (Nat.le_of_dvd (by omega) h), fun h => by rw [h]⟩
  exact if_congr h1 rfl rfl

variable {β} in
theorem swap_outer {r : ℕ} {g : Fin (n - 1) × Bool} (hg : g ∈ β.getD r none) :
    β.swap r (outer g) = inner g ∧ β.swap r (inner g) = outer g := by
  rw [swap, Option.mem_def.1 hg, outer, inner]
  cases g.2
  · exact ⟨Equiv.swap_apply_right .., Equiv.swap_apply_left ..⟩
  · exact ⟨Equiv.swap_apply_left .., Equiv.swap_apply_right ..⟩

end Blocks

/-- The steps of a block. -/
private theorem exists_isStep_block (β : Blocks n) (hq : 0 < q) {r : ℕ} (hr : (r + 1) * q ≤ 2 * m)
    (x : ℕ → Fin n → ℤˣ × Multiplicative (ℤ × ℤ)) (ν : ℕ → ℤ) (ζ : ℕ → ℤˣ) :
    ∃ (N : ℤ) (z : ℤˣ), ∀ {R : Type} [Ring R] {θ : Multiplicative (ℤ × ℤ) →* R}
      {a : ZMod (2 * m) → OffDiag (Fin n) → R} {d d' : Fin (n - 1) × Bool → OffDiag (Fin n)},
      (∀ g ∈ β.getD r none, pairMap (β.swap r) (d g) = d' g) →
      (∀ l < q, ∀ g ∈ β.letter q (slice m q r l), a (slice m q r l) (d g) = (ζ l : ℤ) •
        (θ (x l (outer g)).2 *
          a (slice m q r l + 1) (pairMap (β.renumber q (slice m q r l)) (d g)) *
            θ (x l (inner g)).2⁻¹)) →
      (∀ g ∈ β.getD r none, a (slice m q r 0) (d g) = (z : ℤ) •
        (θ (∏ l ∈ Finset.range q, x l (outer g)).2 * a (slice m q r q) (d' g) *
          θ (∏ l ∈ Finset.range q, x l (inner g)).2⁻¹)) ∧
      ∀ {H : Type} [AddCommGroup H] [Module R H] {w : ℕ → Fin n → H},
        (∀ l < q, IsStep (β.letter q (slice m q r l)) (β.renumber q (slice m q r l))
          (fun i => signed θ (x l i)) (fun g => ν l • a (slice m q r l) (d g)) (w l) (w (l + 1))) →
        IsMove (β.getD r none) (β.swap r) (fun i => signed θ (∏ l ∈ Finset.range q, x l i))
          (fun g => N • a (slice m q r q) (d' g)) (w 0) (w q) := by
  obtain ⟨N, z, hN⟩ := exists_isStep_range (β.getD r none) (β.swap r) x ν ζ hq
  refine ⟨N, z, fun {R} _ {θ a d d'} hd ha => ?_⟩
  let b (l : ℕ) (g : Fin (n - 1) × Bool) : R :=
    a (slice m q r l) (pairMap (if l = q then β.swap r else 1) (d g))
  obtain ⟨h1, h2⟩ := hN (θ := θ) (a := b) fun g hg l hl => by
    have h1 := ha l hl g (by rwa [β.letter_slice hl hr])
    rw [β.renumber_slice hl hr, ← slice_succ] at h1
    simp only [b, if_neg hl.ne]
    exact h1
  refine ⟨fun g hg => ?_, fun {H} _ _ {w} hw i => ?_⟩
  · have h3 := h1 g hg
    simp only [b, if_pos, if_neg hq.ne, hd g hg] at h3
    exact h3
  · have h3 := h2 (w := w) (fun l hl => ?_) i
    · rw [h3]
      congr 2
      cases hg : β.getD r none with
      | none => rfl
      | some g => simp only [b, if_pos, hd g hg, Option.elim_some]
    · have h4 := hw l hl
      rw [β.letter_slice hl hr, β.renumber_slice hl hr] at h4
      refine h4.congr (fun i => rfl) fun g hg => ?_
      simp only [b, if_neg hl.ne]
      rfl

/-- The values at the ends of a block. -/
theorem IsAxisTriple.exists_ends (h : IsAxisTriple N C β q T) (hq : 0 < q) {r : ℕ}
    (hr : (r + 1) * q ≤ 2 * m) : ∃ (ν ν' : ℤ) (z : ℤˣ) (y : Fin n → ℤˣ),
    ∀ {S : Type} [Ring S] {τ : Multiplicative (ℤ × ℤ) →* S} {φ : ChordAlgebra A₀ →+* S},
      (∀ γ, φ (classElement γ) = τ γ) →
      (∀ l < q, ∀ p, φ (T.pure (N.pure (.inl (slice m q r l, p)))) = 0) →
      (∀ g ∈ β.getD r none, N.leftCord C φ (slice m q r 0) (outward g) = (z : ℤ) •
        (τ (C.way q r (outer g)).2 * N.leftCord C φ (slice m q r q) (inward g) *
          τ (C.way q r (inner g)).2⁻¹)) ∧
      (∀ {H : Type} [AddCommGroup H] [Module S H] {v : ℕ → Fin n → H},
        (∀ l < q, T.IsLeftStep N φ (slice m q r l) (v l) (v (l + 1))) →
        IsMove (β.getD r none) (β.swap r) (fun i => signed τ (C.way q r i))
          (fun g => ν • N.leftCord C φ (slice m q r q) (inward g)) (v 0) (v q)) ∧
      ∀ {H : Type} [AddCommGroup H] [Module Sᵐᵒᵖ H] {u : ℕ → Fin n → H},
        (∀ l < q, T.IsRightStep N φ (slice m q r l) (u l) (u (l + 1))) →
        IsMove (β.getD r none) (β.swap r) (fun i => signed (opClasses τ) (y i, (C.way q r i).2))
          (fun g => ν' • N.rightCord C φ (slice m q r q) (outward g)) (u 0) (u q) := by
  choose ν ζ key using fun l : ℕ => h.exists_isLeftStep_iff (slice m q r l)
  choose x ν' ζ' key' using fun l : ℕ => h.exists_isRightStep_iff (slice m q r l)
  obtain ⟨N₁, z, hN⟩ := exists_isStep_block β hq hr
    (fun l i => (C.sign (slice m q r l) i, C.passage (slice m q r l) i)) ν ζ
  obtain ⟨N₂, _, hN'⟩ := exists_isStep_block β hq hr
    (fun l i => (x l i, C.passage (slice m q r l) i)) ν' ζ'
  refine ⟨N₁, N₂, z, fun i => ∏ l ∈ Finset.range q, x l i, fun {S} _ {τ φ} hτ hφ => ?_⟩
  have hd (g) (hg : g ∈ β.getD r none) : pairMap (β.swap r) (outward g) = inward g ∧
      pairMap (β.swap r) (inward g) = outward g :=
    have ⟨h1, h2⟩ := Blocks.swap_outer hg
    ⟨Subtype.ext (Prod.ext h1 h2), Subtype.ext (Prod.ext h2 h1)⟩
  obtain ⟨h1, h2⟩ := hN (a := N.leftCord C φ) (d := outward) (fun g hg => (hd g hg).1)
    fun l hl => (key l hτ (hφ l hl)).1
  obtain ⟨_, h3⟩ := hN' (a := N.rightCord C φ) (d := inward) (fun g hg => (hd g hg).2)
    fun l hl => (key' l hτ (hφ l hl)).1
  refine ⟨h1, fun {H} _ _ {v} hv => h2 fun l hl => ((key l hτ (hφ l hl)).2).1 (hv l hl),
    fun {H} _ _ {u} hu i => ?_⟩
  refine (h3 (fun l hl => ((key' l hτ (hφ l hl)).2).1 (hu l hl)) i).trans
    (congrArg (fun c => signed (opClasses τ) c • _) ?_)
  rw [AxisChoice.way, ← prod_mk_prod, ← prod_mk_prod]

end KnotContact.Thin

end
