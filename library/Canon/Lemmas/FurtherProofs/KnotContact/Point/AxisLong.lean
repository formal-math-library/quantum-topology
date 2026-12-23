/-
The relations of the long chords of a thin knot, from the products at opposite slices.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisWinding

/-!
# The relations of the long chords

The products of a chord to the point with the relations of the left module are zero, but for those
next to the opposite slice, which are multiples of the relation of a long chord.  So this relation
is the difference of the values of a chord from the point after one round of the circle, up to an
integer and units.

## Main result

* `KnotContact.Thin.IsAxisTriple.exists_long`
-/

open Multiplicative MulOpposite Braid NgDGA Set

noncomputable section

namespace KnotContact.Thin

open Cord

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}
  {S H H' : Type} [Ring S] [AddCommGroup H] [Module S H] [AddCommGroup H'] [Module Sᵐᵒᵖ H']
  {φ : ChordAlgebra A₀ →+* S} {μ : H →+ H' →+ S} {v : ℕ → Fin n → H} {u : ℕ → Fin n → H'}

/-- The sign of a chord from the point on one side of a step in its relation. -/
private def side (x y : ℤˣ) : Bool → ℤˣ
  | false => x
  | true => -(x * y)

/-- The relation of a chord from the point that bounds its neighbours, if one of them is zero. -/
private theorem apply_toAt {s : ZMod (2 * m)} {i : Fin n} {x : ℤˣ}
    {F : (B₀ →₀ ChordAlgebra A₀) →ₛₗ[φ] S} (hx : F (T.toKnot (N.toWide (s, i))) =
      F ((x : ℤ) • (N.toAt C β q s i false - (C.sign s i : ℤ) • N.toAt C β q s i true)))
    {e : Bool} (hF : F (N.toAt C β q s i !e) = 0) :
    F (N.toAt C β q s i e) = (side x (C.sign s i) e : ℤ) • F (T.toKnot (N.toWide (s, i))) := by
  rw [hx, map_zsmul, map_sub, map_zsmul]
  cases e
  · rw [show F (N.toAt C β q s i true) = 0 from hF, smul_zero, sub_zero, side,
      zsmul_zsmul_self]
  · rw [show F (N.toAt C β q s i false) = 0 from hF, side]
    simp only [zero_sub, Units.val_neg, Units.val_mul, neg_smul, smul_neg, neg_neg]
    rw [mul_comm, mul_smul, zsmul_zsmul_self, zsmul_zsmul_self]

/-- **The chords from the point on one side of a step**, if those on the other side are zero. -/
private theorem IsAxisTriple.exists_side (h : IsAxisTriple N C β q T)
    {rank : ZMod (2 * m) × Fin n × Fin n → ℕ} (hr : ∀ s g j, β.letter q s = some g →
      (∃ x : ℤˣ, T.toKnot (N.toWide (s, outer g)) = (x : ℤ) • (N.toAt C β q s (outer g) false -
        (C.sign s (outer g) : ℤ) • N.toAt C β q s (outer g) true)) ∨
      rank (opposite s, inner g, j) < rank (opposite s, outer g, j) ∧
        rank (opposite (s + 1), β.renumber q s (inner g), j) <
          rank (opposite (s + 1), β.renumber q s (outer g), j)) (s : ZMod (2 * m)) (i : Fin n) :
    ∃ y : Bool → ℤˣ, ∀ {S : Type} [Ring S] {φ : ChordAlgebra A₀ →+* S}
      (F : (B₀ →₀ ChordAlgebra A₀) →ₛₗ[φ] S) (e : Bool), (∀ i, F (N.toAt C β q s i !e) = 0) →
      (∀ g, β.letter q s = some g → i = outer g →
        (∀ j, rank (opposite s, inner g, j) < rank (opposite s, outer g, j) ∧
          rank (opposite (s + 1), β.renumber q s (inner g), j) <
            rank (opposite (s + 1), β.renumber q s (outer g), j)) →
        ∀ a w, φ (wordElement (chordLetter a) * w) * F (T.toKnot (N.toWide (s, inner g))) = 0) →
      F (N.toAt C β q s i e) = (y e : ℤ) • F (T.toKnot (N.toWide (s, i))) := by
  by_cases hx : ∃ x : ℤˣ, T.toKnot (N.toWide (s, i)) =
      (x : ℤ) • (N.toAt C β q s i false - (C.sign s i : ℤ) • N.toAt C β q s i true)
  · obtain ⟨x, hx⟩ := hx
    exact ⟨side x (C.sign s i), fun F e hF _ => apply_toAt (congrArg F hx) (hF i)⟩
  · obtain ⟨g, hg, rfl⟩ : ∃ g, β.letter q s = some g ∧ i = outer g := by
      by_contra hg
      push Not at hg
      exact hx (h.toKnot s i hg)
    obtain ⟨x, ν, h1⟩ := h.toKnot_outer s g hg
    refine ⟨side x (C.sign s (outer g)), fun {S} _ {φ} F e hF h2 => ?_⟩
    obtain ⟨x', hx'⟩ := h.toKnot s (inner g) fun g' hg' => by
      rw [hg, Option.some.injEq] at hg'
      exact hg' ▸ (outer_ne_inner g).symm
    have h3 := h2 g hg rfl fun j => (hr s g j hg).resolve_left hx
    have h4 (b c) : φ (N.shortAt C β q s (outward g) b * C.turnAt β q s (outward g) b) *
        F (N.toAt C β q s (inner g) c) = 0 := by
      by_cases hc : c = e
      · obtain ⟨γ, γ', hγ⟩ := exists_shortAt_eq (N := N) (C := C) (β := β) (q := q) s (outward g) b
        rw [hc, apply_toAt (congrArg F hx') (hF _), mul_smul_comm, hγ, mul_assoc, mul_assoc,
          map_mul, mul_assoc, h3, mul_zero, smul_zero]
      · rw [Bool.eq_not.2 hc, hF, mul_zero]
    refine apply_toAt (Eq.trans ?_ (add_zero _)) (hF _)
    rw [h1, map_add]
    congr 1
    simp only [map_sum, map_zsmul, map_smulₛₗ, smul_eq_mul, h4, smul_zero, Finset.sum_const_zero]

/-- The relations of the long chords of rank less than `r` are annihilated by the short chords. -/
def TripleValues.Annihilates (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂)
    (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (φ : ChordAlgebra A₀ →+* S)
    (rank : ZMod (2 * m) × Fin n × Fin n → ℕ) (r : ℕ) : Prop :=
  ∀ c, rank c < r → ∀ a w, φ (wordElement (chordLetter a) * w * T.pure (N.pure (.inr c))) = 0 ∧
    φ (T.pure (N.pure (.inr c)) * w * wordElement (chordLetter a)) = 0

/-- The products with a chord to the point next to the opposite slice. -/
private theorem exists_extendProduct {rank : ZMod (2 * m) × Fin n × Fin n → ℕ}
    (hl : ∀ s i j, ∃ (κ κ' : ℤ) (γ γ' : Multiplicative (ℤ × ℤ)),
      let t := opposite (s + 1)
      let i' := β.renumber q s i
      let c := classElement γ * T.pure (N.pure (.inr (t, i', j))) * classElement γ'
      extendProduct T.product (T.toKnot (N.toWide (s, i)))
          (Finsupp.single (N.fromNarrow (t, j)) 1) - κ • (classElement (C.passage s i) * c) ∈
            T.lowerIdeal N rank (rank (t, i', j)) ∧
        extendProduct T.product (T.toKnot (N.toWide (s + 1, i')))
          (Finsupp.single (N.fromNarrow (t, j)) 1) - κ' • c ∈
            T.lowerIdeal N rank (rank (t, i', j))) (s : ZMod (2 * m)) (i j : Fin n) :
    ∃ (κ κ' : ℤ) (γ γ' : Multiplicative (ℤ × ℤ)), ∀ {S : Type} [Ring S] {φ : ChordAlgebra A₀ →+* S},
      (∀ x, φ (T.pure (N.pure (.inl x))) = 0) →
      T.Annihilates N φ rank (rank (opposite (s + 1), β.renumber q s i, j)) →
      φ (extendProduct T.product (T.toKnot (N.toWide (s, i)))
          (Finsupp.single (N.fromNarrow (opposite (s + 1), j)) 1)) =
        κ • (φ (classElement (C.passage s i)) * φ (classElement γ *
          T.pure (N.pure (.inr (opposite (s + 1), β.renumber q s i, j))) * classElement γ')) ∧
      φ (extendProduct T.product (T.toKnot (N.toWide (s + 1, β.renumber q s i)))
          (Finsupp.single (N.fromNarrow (opposite (s + 1), j)) 1)) =
        κ' • φ (classElement γ *
          T.pure (N.pure (.inr (opposite (s + 1), β.renumber q s i, j))) * classElement γ') := by
  obtain ⟨κ, κ', γ, γ', h1, h2⟩ := hl s i j
  refine ⟨κ, κ', γ, γ', fun {S} _ {φ} h3 h4 => ?_⟩
  have h5 {z} (hz : z ∈ T.lowerIdeal N rank (rank (opposite (s + 1), β.renumber q s i, j))) :
      φ z = 0 := by
    refine map_eq_zero_of_mem_span ?_ hz
    rintro _ (⟨p, rfl⟩ | ⟨c, a, w, hc, rfl | rfl⟩)
    · exact h3 p
    · exact (h4 c hc a w).1
    · exact (h4 c hc a w).2
  constructor
  · rw [← map_mul, ← map_zsmul, ← sub_eq_zero, ← map_sub]
    exact h5 h1
  · rw [← map_zsmul, ← sub_eq_zero, ← map_sub]
    exact h5 h2

/-- Values of the chords from the point, less those along the line. -/
private theorem exists_difference (hw : T.IsWinding N φ μ v u) (y : H')
    (E : (B₀ →₀ ChordAlgebra A₀) →ₛₗ[φ] S) {l : ℕ} {s : ZMod (2 * m)}
    (hs : (l : ZMod (2 * m)) = s) :
    ∃ F : (B₀ →₀ ChordAlgebra A₀) →ₛₗ[φ] S, ∀ i,
      F (N.toAt C β q s i false) = E (Finsupp.single (N.toNarrow (s, i)) 1) - μ (v l i) y ∧
      F (N.toAt C β q s i true) = φ (classElement (C.passage s i)) *
        (E (Finsupp.single (N.toNarrow (s + 1, β.renumber q s i)) 1) -
          μ (v (l + 1) (β.renumber q s i)) y) ∧
      F (T.toKnot (N.toWide (s, i))) = E (T.toKnot (N.toWide (s, i))) := by
  subst hs
  obtain ⟨Z, hZ⟩ := (hw.left l).pair hw.toIsPairing y
  refine ⟨E - Z, fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [LinearMap.sub_apply, AxisNames.toAt, (hZ i).1]
  · have h1 : N.toAt C β q l i true = (classElement (C.passage l i) : ChordAlgebra A₀) •
        Finsupp.single (N.toNarrow ((l : ZMod (2 * m)) + 1,
          β.renumber q (l : ZMod (2 * m)) i)) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, AxisNames.toAt]
    rw [h1, map_smulₛₗ, LinearMap.sub_apply, (hZ _).2.1, smul_eq_mul]
  · rw [LinearMap.sub_apply, (hZ i).2.2, sub_zero]

/-- **The relations of the long chords**: multiples of them are the differences of the values at the
two ends of the line. -/
theorem IsAxisTriple.exists_long (h : IsAxisTriple N C β q T) (hm : 1 < 2 * m) :
    ∃ rank : ZMod (2 * m) × Fin n × Fin n → ℕ, ∀ (s : ZMod (2 * m)) (i j : Fin n),
      ∃ (K : ℤ) (γ γ' : Multiplicative (ℤ × ℤ)), ∀ {S H H' : Type} [Ring S] [AddCommGroup H]
        [Module S H] [AddCommGroup H'] [Module Sᵐᵒᵖ H'] {φ : ChordAlgebra A₀ →+* S}
        {μ : H →+ H' →+ S} {v : ℕ → Fin n → H} {u : ℕ → Fin n → H'}, T.IsWinding N φ μ v u →
        T.Annihilates N φ rank (rank (opposite s, i, j)) → ∀ b : ℕ, (b : ZMod (2 * m)) = s →
        K • φ (classElement γ * T.pure (N.pure (.inr (opposite s, i, j))) * classElement γ') =
          μ (v (b + 2 * m) i - v b i) (u (b + m) j) := by
  obtain ⟨rank, hr, hl⟩ := h.long
  choose y hy using h.exists_side hr
  choose κ κ' γ γ' hκ using exists_extendProduct hl
  refine ⟨rank, fun s i j => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, (sub_add_cancel s 1).symm⟩
  obtain ⟨i, rfl⟩ := (β.renumber q s).surjective i
  refine ⟨y (s + 1) (β.renumber q s i) false * κ' s i j - y s i true * κ s i j, γ s i j, γ' s i j,
    fun {S H H'} _ _ _ _ _ {φ μ v u} hw ha b hb => ?_⟩
  have hb' : ((b + (2 * m - 1) : ℕ) : ZMod (2 * m)) = s := by
    have h1 : ((b + (2 * m - 1) + 1 : ℕ) : ZMod (2 * m)) = s + 1 := by
      rw [add_assoc, Nat.sub_add_cancel hm.le, Nat.cast_add, ZMod.natCast_self, add_zero, hb]
    exact add_right_cancel ((Nat.cast_succ _).symm.trans h1)
  obtain ⟨E, hE⟩ := exists_leftProduct T.product φ
    (Finsupp.single (N.fromNarrow (opposite (s + 1), j)) 1)
  obtain ⟨F, hF⟩ := exists_difference (C := C) (β := β) (q := q) hw (u (b + m) j) E hb
  obtain ⟨F', hF'⟩ := exists_difference (C := C) (β := β) (q := q) hw (u (b + m) j) E hb'
  have h0 {k : ℕ} (hk : 0 < k) (hk' : k < 2 * m) {t : ZMod (2 * m)}
      (ht : ((b + k : ℕ) : ZMod (2 * m)) = t) (i) :
      E (Finsupp.single (N.toNarrow (t, i)) 1) - μ (v (b + k) i) (u (b + m) j) = 0 := by
    rw [hE, extendProduct_single, ← ht, ← hb, h.product_far hw b hk hk', sub_self]
  have h1 (i') (hi : rank (opposite (s + 1), i', j) < rank (opposite (s + 1), β.renumber q s i, j))
      (a w δ δ') : φ (wordElement (chordLetter a) * w) * φ (classElement δ *
        T.pure (N.pure (.inr (opposite (s + 1), i', j))) * classElement δ') = 0 := by
    have h2 := (ha _ hi a (w * classElement δ)).1
    rw [← map_mul, ← mul_assoc, map_mul, ← mul_assoc, mul_assoc _ w, h2, zero_mul]
  have h3 := hy (s + 1) (β.renumber q s i) F false (fun i => by
    refine (hF i).2.1.trans ?_
    rw [h0 one_pos hm (by rw [Nat.cast_add, Nat.cast_one, hb]), mul_zero]) fun g hg hi hr a w => by
      obtain ⟨i', hi'⟩ := (β.renumber q s).surjective (inner g)
      have h4 := (hr j).1
      rw [← hi, ← hi'] at h4
      rw [(hF _).2.2, hE, ← hi', (hκ s i' j hw.pure fun c hc => ha c (hc.trans h4)).2,
        mul_smul_comm, h1 _ h4, smul_zero]
  have h4 := hy s i F' true (fun i => by
    refine (hF' i).1.trans (h0 (by omega) (by omega) hb' i)) fun g hg hi hr a w => by
      have h4 := (hr j).2
      rw [← hi] at h4
      rw [(hF' _).2.2, hE, (hκ s (inner g) j hw.pure fun c hc => ha c (hc.trans h4)).1,
        mul_smul_comm, ← mul_assoc, ← map_mul, mul_assoc, h1 _ h4, smul_zero]
  rw [(hF _).1, (hF _).2.2, hE (T.toKnot _), (hκ s i j hw.pure ha).2] at h3
  rw [(hF' _).2.1, (hF' _).2.2, hE (T.toKnot _), (hκ s i j hw.pure ha).1, add_assoc,
    Nat.sub_add_cancel hm.le, ← mul_smul_comm, ← mul_smul_comm] at h4
  have h5 := congrArg (φ (classElement (C.passage s i)⁻¹) * ·) h4
  simp only [← mul_assoc, ← map_mul, ← classElement_mul, inv_mul_cancel, classElement_one, map_one,
    one_mul] at h5
  rw [sub_smul, mul_smul, mul_smul, ← h3, ← h5, map_sub, AddMonoidHom.sub_apply,
    sub_sub_sub_cancel_left]

end KnotContact.Thin

end
