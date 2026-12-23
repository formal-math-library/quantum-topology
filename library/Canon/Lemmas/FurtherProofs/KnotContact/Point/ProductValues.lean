/-
The products of the triple of a thin knot with values in a commutative ring.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisSolve

/-!
# Values of products

A map of the free algebra to a commutative ring that is zero on the relations of the ring gives the
products of the triple values there.  The relations of the left module carry the chords from the
point along the strands of a thin knot, and those of the right module the chords to the point.  At
the outer strand of a letter a multiple of the inner one comes in.

## Main definition

* `KnotContact.evalProduct`: the values of the products.

## Main results

* `KnotContact.Thin.IsAxisTriple.left_eq`, `exists_left_outer_eq`: chords from the point.
* `KnotContact.Thin.IsAxisTriple.exists_right_eq`, `exists_right_outer_eq`: chords to the point.
-/

open Braid NgDGA Multiplicative MulOpposite

noncomputable section

namespace KnotContact

variable {A₀ B C : Type} (P : B → C → ChordAlgebra A₀)

theorem extendProduct_add_left (x x' : B →₀ ChordAlgebra A₀) (y : C →₀ ChordAlgebra A₀) :
    extendProduct P (x + x') y = extendProduct P x y + extendProduct P x' y :=
  Finsupp.sum_add_index' (fun b => by simp) fun b r r' => by
    rw [← Finsupp.sum_add]
    simp only [add_mul]

theorem extendProduct_add_right (x : B →₀ ChordAlgebra A₀) (y y' : C →₀ ChordAlgebra A₀) :
    extendProduct P x (y + y') = extendProduct P x y + extendProduct P x y' := by
  simp only [extendProduct]
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun b _ => Finsupp.sum_add_index' (fun c => by simp) fun c r r' => by
    rw [mul_add]

theorem extendProduct_smul_left (r : ChordAlgebra A₀) (x : B →₀ ChordAlgebra A₀)
    (y : C →₀ ChordAlgebra A₀) : extendProduct P (r • x) y = r * extendProduct P x y := by
  simp only [extendProduct]
  rw [Finsupp.sum_smul_index' fun b => by simp, Finsupp.mul_sum]
  simp only [Finsupp.mul_sum, smul_eq_mul, mul_assoc]

theorem extendProduct_smul_right (x : B →₀ ChordAlgebra A₀) (r : ChordAlgebra A₀)
    (y : C →₀ ChordAlgebra A₀) : extendProduct P x (op r • y) = extendProduct P x y * r := by
  simp only [extendProduct]
  rw [Finsupp.sum_mul]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [Finsupp.sum_smul_index' fun c => by simp, Finsupp.sum_mul]
  simp only [op_smul_eq_mul, mul_assoc]

theorem extendProduct_single (b : B) (c : C) :
    extendProduct P (Finsupp.single b 1) (Finsupp.single c 1) = P b c := by
  simp [extendProduct]

variable {S : Type} [Ring S] (φ : ChordAlgebra A₀ →+* S)

/-- The products with values in another ring. -/
def evalProduct : (B →₀ ChordAlgebra A₀) →+ (C →₀ ChordAlgebra A₀) →+ S :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => φ (extendProduct P x y)) fun y y' => by
    rw [extendProduct_add_right, map_add]) fun x x' => AddMonoidHom.ext fun y =>
      (congrArg φ (extendProduct_add_left P x x' y)).trans (map_add φ _ _)

theorem evalProduct_apply (x : B →₀ ChordAlgebra A₀) (y : C →₀ ChordAlgebra A₀) :
    evalProduct P φ x y = φ (extendProduct P x y) := rfl

theorem evalProduct_smul_left (r : ChordAlgebra A₀) (x : B →₀ ChordAlgebra A₀)
    (y : C →₀ ChordAlgebra A₀) : evalProduct P φ (r • x) y = φ r * evalProduct P φ x y := by
  rw [evalProduct_apply, extendProduct_smul_left, map_mul, evalProduct_apply]

theorem evalProduct_smul_right (x : B →₀ ChordAlgebra A₀) (r : ChordAlgebra A₀)
    (y : C →₀ ChordAlgebra A₀) : evalProduct P φ x (op r • y) = evalProduct P φ x y * φ r := by
  rw [evalProduct_apply, extendProduct_smul_right, map_mul, evalProduct_apply]

end KnotContact

namespace KnotContact.Thin

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}

variable (N) in
/-- The chord from the point to a strand at a narrow slice. -/
def AxisNames.left (s : ZMod (2 * m)) (i : Fin n) : B₀ →₀ ChordAlgebra A₀ :=
  Finsupp.single (N.toNarrow (s, i)) 1

variable (N) in
/-- The chord to the point from a strand at a narrow slice. -/
def AxisNames.right (s : ZMod (2 * m)) (i : Fin n) : C₁ →₀ ChordAlgebra A₀ :=
  Finsupp.single (N.fromNarrow (s, i)) 1

theorem AxisNames.toAt_false (s : ZMod (2 * m)) (i : Fin n) :
    N.toAt C β q s i false = N.left s i := rfl

theorem AxisNames.toAt_true (s : ZMod (2 * m)) (i : Fin n) : N.toAt C β q s i true =
    (classElement (C.passage s i) : ChordAlgebra A₀) • N.left (s + 1) (β.renumber q s i) := by
  simp [AxisNames.toAt, AxisNames.left]

theorem AxisNames.fromAt_false (s : ZMod (2 * m)) (i : Fin n) :
    N.fromAt C β q s i false = N.right s i := rfl

theorem AxisNames.fromAt_true (s : ZMod (2 * m)) (i : Fin n) : N.fromAt C β q s i true =
    op (classElement (C.passage s i)⁻¹ : ChordAlgebra A₀) •
      N.right (s + 1) (β.renumber q s i) := by
  simp [AxisNames.fromAt, AxisNames.right]

variable {S : Type} [CommRing S] {φ : ChordAlgebra A₀ →+* S}

theorem eq_of_units_smul_sub {x : ℤˣ} {a b : S} (h : (x : ℤ) • (a - b) = 0) : a = b := by
  have h1 := congrArg ((x : ℤ) • ·) h
  simp only [smul_smul, Int.units_coe_mul_self, one_smul, smul_zero] at h1
  exact sub_eq_zero.1 h1

/-- The relation of a strand that is not the outer one, paired with `y`. -/
theorem IsAxisTriple.left_eq (h : IsAxisTriple N C β q T) {s : ZMod (2 * m)} {i : Fin n}
    (hi : ∀ g, β.letter q s = some g → i ≠ outer g) {y : C₁ →₀ ChordAlgebra A₀}
    (hy : evalProduct T.product φ (T.toKnot (N.toWide (s, i))) y = 0) :
    evalProduct T.product φ (N.left s i) y = (C.sign s i : ℤ) • (φ (classElement (C.passage s i)) *
      evalProduct T.product φ (N.left (s + 1) (β.renumber q s i)) y) := by
  obtain ⟨x, hx⟩ := h.toKnot s i hi
  rw [hx, AxisNames.toAt_false, AxisNames.toAt_true] at hy
  simp only [map_zsmul, map_sub, AddMonoidHom.smul_apply, AddMonoidHom.sub_apply,
    evalProduct_smul_left] at hy
  exact eq_of_units_smul_sub hy

/-- The relation of a strand that is not the outer one, paired with `x`. -/
theorem IsAxisTriple.exists_right_eq (h : IsAxisTriple N C β q T) {s : ZMod (2 * m)} {i : Fin n}
    (hi : ∀ g, β.letter q s = some g → i ≠ outer g) : ∃ σ : ℤˣ, ∀ x : B₀ →₀ ChordAlgebra A₀,
      evalProduct T.product φ x (T.fromKnot (N.fromWide (s, i))) = 0 →
      evalProduct T.product φ x (N.right s i) =
        (σ : ℤ) • (evalProduct T.product φ x (N.right (s + 1) (β.renumber q s i)) *
          φ (classElement (C.passage s i)⁻¹)) := by
  obtain ⟨c, hc⟩ := h.fromKnot s i hi
  refine ⟨-(c false * c true), fun x hx => ?_⟩
  rw [hc, Fintype.sum_bool, AxisNames.fromAt_false, AxisNames.fromAt_true] at hx
  simp only [map_zsmul, map_add, evalProduct_smul_right] at hx
  refine eq_of_units_smul_sub (x := c false) ?_
  rw [smul_sub, smul_smul, Units.val_neg, Units.val_mul, mul_neg, ← mul_assoc,
    Int.units_coe_mul_self, one_mul, neg_smul, sub_neg_eq_add, add_comm]
  exact hx

theorem map_classElement_one : φ (classElement 1) = 1 := by
  rw [classElement_one, map_one]

theorem map_classElement_mul (γ γ' : Multiplicative (ℤ × ℤ)) :
    φ (classElement (γ * γ')) = φ (classElement γ) * φ (classElement γ') := by
  rw [classElement_mul, map_mul]

theorem map_classElement_mul_inv (γ : Multiplicative (ℤ × ℤ)) :
    φ (classElement γ) * φ (classElement γ⁻¹) = 1 := by
  rw [← map_classElement_mul, mul_inv_cancel, map_classElement_one]

theorem isUnit_map_classElement (γ : Multiplicative (ℤ × ℤ)) : IsUnit (φ (classElement γ)) :=
  (isUnit_classElement γ).map φ

theorem inner_ne_outer_of {s : ZMod (2 * m)} {g : Fin (n - 1) × Bool} (hg : β.letter q s = some g) :
    ∀ g', β.letter q s = some g' → inner g ≠ outer g' := fun g' hg' => by
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  exact (outer_ne_inner g).symm

/-- The relation of the outer strand of a letter, paired with `y`. -/
theorem IsAxisTriple.exists_left_outer_eq (h : IsAxisTriple N C β q T) (hφ : ∀ a, φ (T.pure a) = 0)
    {s : ZMod (2 * m)} {g : Fin (n - 1) × Bool} (hg : β.letter q s = some g) :
    ∃ ν : ℤ, ∀ y : C₁ →₀ ChordAlgebra A₀,
      (∀ b, evalProduct T.product φ (T.toKnot b) y = 0) →
      evalProduct T.product φ (N.left s (outer g)) y =
        (C.sign s (outer g) : ℤ) • (φ (classElement (C.passage s (outer g))) *
          evalProduct T.product φ (N.left (s + 1) (β.renumber q s (outer g))) y) +
        ν • (φ (N.shortAt C β q s (outward g) false * C.turnAt β q s (outward g) false) *
          evalProduct T.product φ (N.left s (inner g)) y) := by
  obtain ⟨x, ν, hx⟩ := h.toKnot_outer s g hg
  obtain ⟨a, γ, ha⟩ := h.short_outward s g hg
  have h1 := hφ (N.pure (.inl (s, outward g)))
  rw [ha, map_mul, (isUnit_map_classElement (φ := φ) γ).mul_left_eq_zero, Fintype.sum_bool, map_add,
    map_zsmul, map_zsmul] at h1
  refine ⟨-x * (ν false false + C.sign s (inner g) * ν false true -
    a false * a true * (ν true false + C.sign s (inner g) * ν true true)), fun y hy => ?_⟩
  have h3 := hy (N.toWide (s, outer g))
  have h4 := h.left_eq (inner_ne_outer_of hg) (hy _)
  rw [hx] at h3
  simp only [Fintype.sum_bool, map_add, map_sub, map_zsmul, AddMonoidHom.add_apply,
    AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, evalProduct_smul_left,
    AxisNames.toAt_false, AxisNames.toAt_true] at h3
  have hu (u : ℤˣ) : ((u : ℤ) : S) * (u : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hx1 := hu x
  have ha1 := hu (a true)
  have hs1 := hu (C.sign s (inner g))
  simp only [zsmul_eq_mul] at h1 h3 h4 ⊢
  push_cast
  generalize φ (N.shortAt C β q s (outward g) false * C.turnAt β q s (outward g) false) = A at *
  generalize φ (N.shortAt C β q s (outward g) true * C.turnAt β q s (outward g) true) = A' at *
  generalize evalProduct T.product φ (N.left s (inner g)) y = V at *
  generalize φ (classElement (C.passage s (inner g))) *
    evalProduct T.product φ (N.left (s + 1) (β.renumber q s (inner g))) y = V' at *
  generalize evalProduct T.product φ (N.left s (outer g)) y = O at *
  generalize (((C.sign s (outer g) : ℤ) : S) * (φ (classElement (C.passage s (outer g))) *
    evalProduct T.product φ (N.left (s + 1) (β.renumber q s (outer g))) y)) = W at *
  obtain rfl : A' = -((a false : ℤ) * (a true : ℤ) * A) := by
    linear_combination ((a true : ℤ) : S) * h1 - A' * ha1
  obtain rfl : V' = (C.sign s (inner g) : ℤ) * V := by
    linear_combination -((C.sign s (inner g) : ℤ) : S) * h4 - V' * hs1
  linear_combination ((x : ℤ) : S) * h3 - (O - W) * hx1

/-- The relation of the outer strand of a letter, paired with `x`. -/
theorem IsAxisTriple.exists_right_outer_eq (h : IsAxisTriple N C β q T)
    (hφ : ∀ a, φ (T.pure a) = 0) {s : ZMod (2 * m)} {g : Fin (n - 1) × Bool}
    (hg : β.letter q s = some g) : ∃ (σ : ℤˣ) (ν : ℤ), ∀ x : B₀ →₀ ChordAlgebra A₀,
      (∀ c, evalProduct T.product φ x (T.fromKnot c) = 0) →
      evalProduct T.product φ x (N.right s (outer g)) =
        (σ : ℤ) • (evalProduct T.product φ x (N.right (s + 1) (β.renumber q s (outer g))) *
          φ (classElement (C.passage s (outer g))⁻¹)) +
        ν • (evalProduct T.product φ x (N.right s (inner g)) *
          φ (C.turnAt β q s (inward g) false * N.shortAt C β q s (inward g) false)) := by
  obtain ⟨x, ν, hx⟩ := h.fromKnot_outer s g hg
  obtain ⟨a, γ, ha⟩ := h.short_inward s g hg
  obtain ⟨τ, hτ⟩ := h.exists_right_eq (φ := φ) (inner_ne_outer_of hg)
  have h1 := hφ (N.pure (.inl (s, inward g)))
  rw [ha, map_mul, (isUnit_map_classElement (φ := φ) γ).mul_right_eq_zero, Fintype.sum_bool,
    map_add, map_zsmul, map_zsmul] at h1
  refine ⟨-(x false * x true), -x false * (ν false false + τ * ν false true -
    a false * a true * (ν true false + τ * ν true true)), fun y hy => ?_⟩
  have h3 := hy (N.fromWide (s, outer g))
  have h4 := hτ y (hy _)
  rw [hx] at h3
  simp only [Fintype.sum_bool, map_add, map_zsmul, evalProduct_smul_right,
    AxisNames.fromAt_false, AxisNames.fromAt_true] at h3
  have hu (u : ℤˣ) : ((u : ℤ) : S) * (u : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hx1 := hu (x false)
  have ha1 := hu (a true)
  have hs1 := hu τ
  simp only [zsmul_eq_mul] at h1 h3 h4 ⊢
  push_cast
  generalize φ (C.turnAt β q s (inward g) false * N.shortAt C β q s (inward g) false) = A at *
  generalize φ (C.turnAt β q s (inward g) true * N.shortAt C β q s (inward g) true) = A' at *
  generalize evalProduct T.product φ y (N.right s (inner g)) = V at *
  generalize evalProduct T.product φ y (N.right (s + 1) (β.renumber q s (inner g))) *
    φ (classElement (C.passage s (inner g))⁻¹) = V' at *
  generalize evalProduct T.product φ y (N.right s (outer g)) = O at *
  generalize evalProduct T.product φ y (N.right (s + 1) (β.renumber q s (outer g))) *
    φ (classElement (C.passage s (outer g))⁻¹) = W at *
  obtain rfl : A' = -((a false : ℤ) * (a true : ℤ) * A) := by
    linear_combination ((a true : ℤ) : S) * h1 - A' * ha1
  obtain rfl : V' = (τ : ℤ) * V := by
    linear_combination -((τ : ℤ) : S) * h4 - V' * hs1
  linear_combination ((x false : ℤ) : S) * h3 - O * hx1

end KnotContact.Thin

end
