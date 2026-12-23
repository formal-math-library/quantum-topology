/-
Products of a thin knot that are multiples of short chords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Derivation
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ProductValues
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OuterStrand

/-!
# Products that are multiples of short chords

Where the products of the chords at the ends of the blocks are known up to integers, those of one
strand are the same for all strands, up to signs: in the words without letters they are constant
along the knot.

## Main definition

* `KnotContact.Thin.TripleValues.HasShortMultiples`: products with unknown integers.

## Main results

* `KnotContact.Thin.TripleValues.HasShortMultiples.hasShortProducts`: if these integers are signs,
  then all knots with the same products have short products.
* `KnotContact.Thin.IsAxisTriple.exists_numbers_eq`: the integers of the single strands.
-/

open Braid NgDGA Multiplicative MulOpposite LaurentPolynomial

noncomputable section

namespace KnotContact.Thin

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}

/-- At the ends of the blocks the products of the chords from the point and to the point are
multiples of the short chords between their strands, and combinations of `1` and the meridian for
one strand. -/
structure TripleValues.HasShortMultiples (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂)
    (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (q : ℕ) (x y : ZMod (2 * m) → Fin n → ℤ)
    (z : ZMod (2 * m) → OffDiag (Fin n) → ℤ) : Prop where
  self : ∀ s i, q ∣ s.val → T.product (N.toNarrow (s, i)) (N.fromNarrow (s, i)) =
    x s i • 1 + y s i • classElement (ofAdd (0, 1))
  short : ∀ s p, q ∣ s.val → T.product (N.toNarrow (s, p.1.1)) (N.fromNarrow (s, p.1.2)) =
    z s p • wordElement (chordLetter (N.short (s, p)))

/-- Products that agree with those of another knot, up to the names of the chords, where the
integers are signs, and the same for `1` and for the meridian. -/
theorem TripleValues.HasShortMultiples.hasShortProducts {A₀' A₁' B₀' B₁' C₁' C₂' : Type}
    {N' : AxisNames n m A₀' A₁' B₀' B₁' C₁' C₂'} {T' : TripleValues A₀' A₁' B₀' B₁' C₁' C₂'}
    {x y : ZMod (2 * m) → Fin n → ℤ} {z : ZMod (2 * m) → OffDiag (Fin n) → ℤ}
    (hT : T.HasShortMultiples N q x y z)
    (h : ∀ s, q ∣ s.val → (∀ i, IsUnit (x s i) ∧ y s i = x s i) ∧ ∀ p, IsUnit (z s p))
    {f : A₀ → A₀'} (hf : ∀ s p, q ∣ s.val → f (N.short (s, p)) = N'.short (s, p))
    (hT' : ∀ s i j, q ∣ s.val → T'.product (N'.toNarrow (s, i)) (N'.fromNarrow (s, j)) =
      wordHom (fun a => wordElement (chordLetter (f a)))
        (T.product (N.toNarrow (s, i)) (N.fromNarrow (s, j)))) : T'.HasShortProducts N' q := by
  refine ⟨fun s i hs => ?_, fun s p hs => ?_⟩
  · obtain ⟨⟨v, hv⟩, h1⟩ := (h s hs).1 i
    refine ⟨v, ?_⟩
    rw [hT' s i i hs, hT.self s i hs, h1, ← hv, map_add, map_zsmul, map_zsmul, map_one,
      show wordHom _ (classElement (ofAdd (0, 1))) = classElement _ from wordHom_inl _ _,
      ← smul_add, sub_self]
    exact zero_mem _
  · obtain ⟨v, hv⟩ := (h s hs).2 p
    refine ⟨v, ?_⟩
    rw [hT' s _ _ hs, hT.short s p hs, ← hv, map_zsmul,
      show wordHom _ (wordElement (chordLetter (N.short (s, p)))) = _ from wordHom_chordLetter _ _,
      hf s p hs, sub_self]
    exact zero_mem _

variable {S : Type} [CommRing S] {φ : ChordAlgebra A₀ →+* S}

/-- The value of a product. -/
theorem evalProduct_left_right (s t : ZMod (2 * m)) (i j : Fin n) :
    evalProduct T.product φ (N.left s i) (N.right t j) =
      φ (T.product (N.toNarrow (s, i)) (N.fromNarrow (t, j))) :=
  congrArg φ (extendProduct_single T.product _ _)

theorem map_of_mem_nearIdeal (hφ : ∀ d, φ (T.pure (N.pure (.inl d))) = 0) {s : ZMod (2 * m)}
    {w : ChordAlgebra A₀} (hw : w ∈ T.nearIdeal N q s) : φ w = 0 := by
  refine (TwoSidedIdeal.mem_ker φ).1
    ((TwoSidedIdeal.span_le (I := TwoSidedIdeal.ker φ)).2 ?_ hw)
  rintro _ ⟨d, p, -, rfl⟩
  exact (TwoSidedIdeal.mem_ker φ).2 (hφ _)

section

variable {x y : ZMod (2 * m) → Fin n → ℤ} {z : ZMod (2 * m) → OffDiag (Fin n) → ℤ}
  (hT : T.HasShortMultiples N q x y z) {s : ZMod (2 * m)} (hs : q ∣ s.val)
include hT hs

theorem TripleValues.HasShortMultiples.map_self (i : Fin n) :
    φ (T.product (N.toNarrow (s, i)) (N.fromNarrow (s, i))) =
      x s i + y s i * φ (classElement (ofAdd (0, 1))) := by
  rw [hT.self s i hs]
  simp

theorem TripleValues.HasShortMultiples.map_short (p : OffDiag (Fin n)) :
    φ (T.product (N.toNarrow (s, p.1.1)) (N.fromNarrow (s, p.1.2))) =
      z s p * φ (wordElement (chordLetter (N.short (s, p)))) := by
  rw [hT.short s p hs, map_zsmul, zsmul_eq_mul]

end

section Classes

variable (hφ : ∀ a, φ (wordElement (chordLetter a)) = 0)
include hφ

private theorem map_shortAt (s : ZMod (2 * m)) (p : OffDiag (Fin n)) (b : Bool) :
    φ (N.shortAt C β q s p b) = 0 := by
  cases b <;> simp [AxisNames.shortAt, hφ]

private theorem IsAxisTriple.map_pure (h : IsAxisTriple N C β q T)
    (d : ZMod (2 * m) × OffDiag (Fin n)) : φ (T.pure (N.pure (.inl d))) = 0 :=
  (TwoSidedIdeal.mem_ker φ).1 ((TwoSidedIdeal.span_le (I := TwoSidedIdeal.ker φ)).2 (by
    rintro _ ⟨a, rfl⟩
    exact (TwoSidedIdeal.mem_ker φ).2 (hφ a)) (h.short_mem d.1 d.2))

private theorem IsAxisTriple.left_eq_of_letters (h : IsAxisTriple N C β q T) {s : ZMod (2 * m)}
    {i : Fin n} {y : C₁ →₀ ChordAlgebra A₀}
    (hy : evalProduct T.product φ (T.toKnot (N.toWide (s, i))) y = 0) :
    evalProduct T.product φ (N.left s i) y = (C.sign s i : ℤ) • (φ (classElement (C.passage s i)) *
      evalProduct T.product φ (N.left (s + 1) (β.renumber q s i)) y) := by
  by_cases hi : ∀ g, β.letter q s = some g → i ≠ outer g
  · exact h.left_eq hi hy
  · push Not at hi
    obtain ⟨g, hg, rfl⟩ := hi
    obtain ⟨x, ν, hx⟩ := h.toKnot_outer s g hg
    rw [hx, AxisNames.toAt_false, AxisNames.toAt_true] at hy
    simp only [map_zsmul, map_sub, map_add, AddMonoidHom.smul_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.add_apply, evalProduct_smul_left, Fintype.sum_bool, map_mul, map_shortAt hφ,
      zero_mul, smul_zero, add_zero] at hy
    exact eq_of_units_smul_sub hy

private theorem IsAxisTriple.exists_right_eq_of_letters (h : IsAxisTriple N C β q T)
    {s : ZMod (2 * m)} {i : Fin n} {x : B₀ →₀ ChordAlgebra A₀}
    (hx : evalProduct T.product φ x (T.fromKnot (N.fromWide (s, i))) = 0) : ∃ σ : ℤˣ,
      evalProduct T.product φ x (N.right s i) =
        (σ : ℤ) • (evalProduct T.product φ x (N.right (s + 1) (β.renumber q s i)) *
          φ (classElement (C.passage s i)⁻¹)) := by
  by_cases hi : ∀ g, β.letter q s = some g → i ≠ outer g
  · obtain ⟨σ, hσ⟩ := h.exists_right_eq (φ := φ) hi
    exact ⟨σ, hσ x hx⟩
  · push Not at hi
    obtain ⟨g, hg, rfl⟩ := hi
    obtain ⟨c, ν, hc⟩ := h.fromKnot_outer s g hg
    refine ⟨-(c false * c true), ?_⟩
    rw [hc, Fintype.sum_bool, AxisNames.fromAt_false, AxisNames.fromAt_true] at hx
    simp only [map_zsmul, map_add, evalProduct_smul_right, Fintype.sum_bool, map_mul,
      map_shortAt hφ, mul_zero, smul_zero, add_zero] at hx
    refine eq_of_units_smul_sub (x := c false) ?_
    rw [smul_sub, smul_smul, Units.val_neg, Units.val_mul, mul_neg, ← mul_assoc,
      Int.units_coe_mul_self, one_mul, neg_smul, sub_neg_eq_add, add_comm]
    exact hx

/-- Without letters the product of the two chords of one strand is constant along the strand. -/
private theorem IsAxisTriple.exists_self_eq (h : IsAxisTriple N C β q T) (s : ZMod (2 * m))
    (i : Fin n) : ∃ σ : ℤˣ, φ (T.product (N.toNarrow (s, i)) (N.fromNarrow (s, i))) =
      (σ : ℤ) • φ (T.product (N.toNarrow (s + 1, β.renumber q s i))
        (N.fromNarrow (s + 1, β.renumber q s i))) := by
  have h1 : evalProduct T.product φ (T.toKnot (N.toWide (s, i))) (N.right s i) = 0 :=
    map_of_mem_nearIdeal (h.map_pure hφ) (h.near_left s i i)
  have h2 : evalProduct T.product φ (N.left (s + 1) (β.renumber q s i))
      (T.fromKnot (N.fromWide (s, i))) = 0 :=
    map_of_mem_nearIdeal (h.map_pure hφ) (h.near_right s _ i)
  obtain ⟨σ, hσ⟩ := h.exists_right_eq_of_letters hφ h2
  refine ⟨C.sign s i * σ, ?_⟩
  have h3 := map_classElement_mul_inv (φ := φ) (C.passage s i)
  rw [← evalProduct_left_right, ← evalProduct_left_right, h.left_eq_of_letters hφ h1, hσ,
    mul_smul_comm, mul_left_comm, h3, mul_one, smul_smul, Units.val_mul]

end Classes

/-- The classes of the meridian alone. -/
private def meridianHom : ChordAlgebra A₀ →+* ℤ[T;T⁻¹] :=
  (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] (ChordWord A₀) (Monoid.Coprod.lift
    ((AddMonoidAlgebra.of ℤ ℤ).comp (AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ ℤ)))
      (FreeMonoid.lift fun _ => 0))).toRingHom

private theorem meridianHom_letter (a : A₀) :
    meridianHom (wordElement (chordLetter a)) = 0 := by
  simp [meridianHom, wordElement, chordLetter]

private theorem meridianHom_class (γ : Multiplicative (ℤ × ℤ)) :
    meridianHom (classElement γ : ChordAlgebra A₀) = LaurentPolynomial.T γ.toAdd.2 := by
  simp [meridianHom, wordElement, classElement]

/-- The two numbers of the product of the chords of one strand are the same for all strands. -/
theorem IsAxisTriple.exists_numbers_eq {M : ℕ} {N : AxisNames n (M * q) A₀ A₁ B₀ B₁ C₁ C₂}
    {C : AxisChoice n (M * q)} (h : IsAxisTriple N C β q T) {x y : ZMod (2 * (M * q)) → Fin n → ℤ}
    {z : ZMod (2 * (M * q)) → OffDiag (Fin n) → ℤ} (hT : T.HasShortMultiples N q x y z)
    (hβ : Blocks.IsClosed M β) (hM : 0 < M) (hq : 0 < q) {i₀ : Fin n}
    (hout : ∀ j g, β.getD j none = some g → outer g = β.slot j i₀) {s : ZMod (2 * (M * q))}
    (hs : q ∣ s.val) (i : Fin n) : ∃ σ : ℤˣ, x s i = σ * x 0 i₀ ∧ y s i = σ * y 0 i₀ := by
  let P (s i) : ℤ[T;T⁻¹] := meridianHom (T.product (N.toNarrow (s, i)) (N.fromNarrow (s, i)))
  have h0 (s i) : (∃ σ : ℤˣ, P s i = (σ : ℤ) • P 0 i₀) ↔
      ∃ σ : ℤˣ, P (s + 1) (β.renumber q s i) = (σ : ℤ) • P 0 i₀ := by
    obtain ⟨τ, hτ⟩ := h.exists_self_eq meridianHom_letter s i
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨τ * σ, ?_⟩
      rw [Units.val_mul, mul_smul, ← hσ, show P s i = _ from hτ, smul_smul,
        Int.units_coe_mul_self, one_smul]
    · rintro ⟨σ, hσ⟩
      exact ⟨τ * σ, hτ.trans (by rw [Units.val_mul, mul_smul, ← hσ])⟩
  have h1 (s i) : ∃ σ : ℤˣ, P s i = (σ : ℤ) • P 0 i₀ :=
    hβ.forall_of_outer hM hq hout ⟨1, by simp⟩ (fun s i _ => h0 s i) (fun s g _ _ => h0 s _) s i
  have h2 {s} (hs : q ∣ s.val) (i) : P s i = x s i • 1 + y s i • LaurentPolynomial.T 1 := by
    refine (hT.map_self hs i).trans ?_
    rw [meridianHom_class, zsmul_one, zsmul_eq_mul]
    rfl
  obtain ⟨σ, hσ⟩ := h1 s i
  rw [h2 hs, h2 (by simp)] at hσ
  refine ⟨σ, ?_, ?_⟩
  · simpa [-zsmul_eq_mul, ← LaurentPolynomial.T_zero] using
      congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 0) hσ
  · simpa [-zsmul_eq_mul, ← LaurentPolynomial.T_zero] using
      congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 1) hσ

end KnotContact.Thin

end
