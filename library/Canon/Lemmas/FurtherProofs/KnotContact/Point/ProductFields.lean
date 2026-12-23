/-
Products of a thin knot with values in a field.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ShortMultiples

/-!
# Products with values in a field

In a field all chords from the point are multiples of one of them, and so are those to the point.

## Main definition

* `KnotContact.Thin.TripleValues.IsPoint`: maps to a field that respect the relations.

## Main result

* `KnotContact.Thin.IsAxisTriple.product_ne_zero`: no product at the end of a block is zero.
-/

open Braid NgDGA Multiplicative

noncomputable section

namespace KnotContact.Thin

variable {n M q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n (M * q) A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n (M * q)} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}
  {F : Type} [Field F] {φ : ChordAlgebra A₀ →+* F}

private theorem exists_mul_iff {X : Type} {f g h : X → F} {c : F} (hc : c ≠ 0) {r : X → F}
    (hr : ∃ a, ∀ y, r y = a * h y) (hf : ∀ y, f y = c * g y + r y) :
    (∃ a, ∀ y, f y = a * h y) ↔ ∃ a, ∀ y, g y = a * h y := by
  obtain ⟨b, hb⟩ := hr
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨c⁻¹ * (a - b), fun y => mul_left_cancel₀ hc ?_⟩
    rw [← mul_assoc, mul_inv_cancel_left₀ hc, sub_mul, ← ha, ← hb, hf, add_sub_cancel_right]
  · rintro ⟨a, ha⟩
    exact ⟨c * a + b, fun y => by rw [hf, ha, hb]; ring⟩

private theorem units_smul_eq (σ : ℤˣ) (a b : F) :
    (σ : ℤ) • (a * b) = ((σ : ℤ) : F) * a * b := by
  rw [zsmul_eq_mul, mul_assoc]

theorem cast_mul_self (σ : ℤˣ) : ((σ : ℤ) : F) * (σ : ℤ) = 1 := by
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

theorem ne_zero_units (σ : ℤˣ) : ((σ : ℤ) : F) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (cast_mul_self σ)

/-- A map to a field that is zero on the relations of the ring and of the two modules. -/
structure TripleValues.IsPoint (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂) (φ : ChordAlgebra A₀ →+* F) :
    Prop where
  map_pure : ∀ a, φ (T.pure a) = 0
  map_left : ∀ b y, evalProduct T.product φ (T.toKnot b) y = 0
  map_right : ∀ x c, evalProduct T.product φ x (T.fromKnot c) = 0

/-- All chords from the point are multiples of one, as far as products with values in a field can
see. -/
theorem IsAxisTriple.exists_left_eq_mul (h : IsAxisTriple N C β q T) (hφ : T.IsPoint φ)
    (hβ : Blocks.IsClosed M β) (hM : 0 < M) (hq : 0 < q) {i₀ : Fin n}
    (hout : ∀ j g, β.getD j none = some g → outer g = β.slot j i₀) (s i) :
    ∃ a, ∀ y, evalProduct T.product φ (N.left s i) y =
      a * evalProduct T.product φ (N.left 0 i₀) y := by
  have hP (s : ZMod (2 * (M * q))) (i : Fin n) : φ (classElement (C.passage s i)) ≠ 0 :=
    (isUnit_map_classElement _).ne_zero
  refine hβ.forall_of_outer hM hq hout (Z := fun s i => ∃ a, ∀ y,
    evalProduct T.product φ (N.left s i) y = a * evalProduct T.product φ (N.left 0 i₀) y)
    ⟨1, fun y => (one_mul _).symm⟩ (fun s i hi => ?_) (fun s g hg hk => ?_) s i
  · refine exists_mul_iff (r := fun _ => 0) (mul_ne_zero (ne_zero_units (C.sign s i)) (hP s i))
      ⟨0, by simp⟩ fun y => ?_
    rw [h.left_eq hi (hφ.map_left _ y), units_smul_eq, add_zero]
  · obtain ⟨ν, hν⟩ := h.exists_left_outer_eq hφ.map_pure hg
    obtain ⟨a, ha⟩ := hk
    refine exists_mul_iff (mul_ne_zero (ne_zero_units (C.sign s (outer g))) (hP s (outer g)))
      ⟨(ν : F) * φ (N.shortAt C β q s (outward g) false * C.turnAt β q s (outward g) false) * a,
        fun y => ?_⟩ fun y => (hν y fun b => hφ.map_left b y).trans
          (congrArg (· + _) (units_smul_eq _ _ _))
    rw [ha, zsmul_eq_mul]
    ring

/-- All chords to the point are multiples of one, as far as products with values in a field can
see. -/
theorem IsAxisTriple.exists_right_eq_mul (h : IsAxisTriple N C β q T) (hφ : T.IsPoint φ)
    (hβ : Blocks.IsClosed M β) (hM : 0 < M) (hq : 0 < q) {i₀ : Fin n}
    (hout : ∀ j g, β.getD j none = some g → outer g = β.slot j i₀) (s i) :
    ∃ a, ∀ x, evalProduct T.product φ x (N.right s i) =
      a * evalProduct T.product φ x (N.right 0 i₀) := by
  have hP (s : ZMod (2 * (M * q))) (i : Fin n) : φ (classElement (C.passage s i)⁻¹) ≠ 0 :=
    (isUnit_map_classElement _).ne_zero
  refine hβ.forall_of_outer hM hq hout (Z := fun s i => ∃ a, ∀ x,
    evalProduct T.product φ x (N.right s i) = a * evalProduct T.product φ x (N.right 0 i₀))
    ⟨1, fun y => (one_mul _).symm⟩ (fun s i hi => ?_) (fun s g hg hk => ?_) s i
  · obtain ⟨σ, hσ⟩ := h.exists_right_eq (φ := φ) hi
    refine exists_mul_iff (r := fun _ => 0) (mul_ne_zero (ne_zero_units σ) (hP s i))
      ⟨0, by simp⟩ fun y => ?_
    rw [hσ y (hφ.map_right y _), add_zero, zsmul_eq_mul]
    ring
  · obtain ⟨σ, ν, hν⟩ := h.exists_right_outer_eq hφ.map_pure hg
    obtain ⟨a, ha⟩ := hk
    refine exists_mul_iff (mul_ne_zero (ne_zero_units σ) (hP s (outer g)))
      ⟨(ν : F) * φ (C.turnAt β q s (inward g) false * N.shortAt C β q s (inward g) false) * a,
        fun y => ?_⟩ fun y => (hν y fun b => hφ.map_right y b).trans (congrArg (· + _) ?_)
    · rw [ha, zsmul_eq_mul]
      ring
    · rw [zsmul_eq_mul]
      ring

section Multiples

variable (h : IsAxisTriple N C β q T) {x y : ZMod (2 * (M * q)) → Fin n → ℤ}
  {z : ZMod (2 * (M * q)) → OffDiag (Fin n) → ℤ} (hT : T.HasShortMultiples N q x y z)
  (hφ : T.IsPoint φ) (hne : ∃ b c, φ (T.product b c) ≠ 0) (hβ : Blocks.IsClosed M β) (hM : 0 < M)
  (hq : 0 < q) {i₀ : Fin n} (hout : ∀ j g, β.getD j none = some g → outer g = β.slot j i₀)
include h hT hφ hne hβ hM hq hout

/-- If some product is not zero in a field, then no product of two chords at the end of a block
is. -/
theorem IsAxisTriple.product_ne_zero {s : ZMod (2 * (M * q))} (hs : q ∣ s.val) (i j : Fin n) :
    φ (T.product (N.toNarrow (s, i)) (N.fromNarrow (s, j))) ≠ 0 := by
  choose a ha using h.exists_left_eq_mul hφ hβ hM hq hout
  choose b hb using h.exists_right_eq_mul hφ hβ hM hq hout
  have key (s t i j) : φ (T.product (N.toNarrow (s, i)) (N.fromNarrow (t, j))) =
      a s i * b t j * φ (T.product (N.toNarrow (0, i₀)) (N.fromNarrow (0, i₀))) := by
    rw [← evalProduct_left_right, ha, hb, evalProduct_left_right]
    ring
  have h0 : φ (T.product (N.toNarrow (0, i₀)) (N.fromNarrow (0, i₀))) ≠ 0 := by
    obtain ⟨b', c', h1⟩ := hne
    obtain ⟨⟨s, i⟩, rfl⟩ := N.toNarrow.surjective b'
    obtain ⟨⟨t, j⟩, rfl⟩ := N.fromNarrow.surjective c'
    rw [key] at h1
    exact right_ne_zero_of_mul h1
  have hself {s : ZMod (2 * (M * q))} (hs : q ∣ s.val) (i) := hT.map_self (φ := φ) hs i
  have h1 (i) : a s i * b s i ≠ 0 := fun h1 => by
    have h2 := key s s i i
    obtain ⟨σ, h3, h4⟩ := h.exists_numbers_eq hT hβ hM hq hout hs i
    rw [h1, zero_mul, hself hs, h3, h4] at h2
    refine h0 ?_
    rw [hself (by simp)]
    refine (mul_eq_zero_iff_left (ne_zero_units (F := F) σ)).1 ?_
    rw [← h2]
    push_cast
    ring
  rw [key]
  exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h1 i)) (right_ne_zero_of_mul (h1 j))) h0

theorem IsAxisTriple.short_ne_zero {s : ZMod (2 * (M * q))} (hs : q ∣ s.val)
    (p : OffDiag (Fin n)) :
    (z s p : F) ≠ 0 ∧ φ (wordElement (chordLetter (N.short (s, p)))) ≠ 0 := by
  have h1 := h.product_ne_zero hT hφ hne hβ hM hq hout hs p.1.1 p.1.2
  rw [hT.map_short hs] at h1
  exact ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1⟩

end Multiples

end KnotContact.Thin

end
