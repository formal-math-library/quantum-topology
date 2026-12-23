/-
The signs of the products of a thin knot with a point of its axis.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisProducts
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisBlocks

/-!
# Signs of the products

At the ends of the blocks the product of a chord from the point with one to it is the short chord
between their strands, up to a sign.  The numbers in the steps of a block are given by these signs:
they are found by a test with rational values.

## Main definition

* `KnotContact.Thin.TripleValues.HasSigns`: the signs of the products.

## Main results

* `KnotContact.Thin.TripleValues.HasSigns.product_iff`: the short chords as products.
* `KnotContact.Thin.IsAxisTriple.exists_isMove`: the numbers in the steps of a block.
-/

open Multiplicative MulOpposite Braid NgDGA Set

noncomputable section

namespace KnotContact.Thin

open Cord

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}
  {S H H' : Type} [Ring S] [AddCommGroup H] [Module S H] [AddCommGroup H'] [Module Sᵐᵒᵖ H']
  {φ : ChordAlgebra A₀ →+* S} {μ : H →+ H' →+ S} {s : ZMod (2 * m)}

/-- The signs of the products at the ends of the blocks. -/
structure TripleValues.HasSigns (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂)
    (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (q : ℕ) (X : ZMod (2 * m) → Fin n → ℤˣ)
    (Y : ZMod (2 * m) → OffDiag (Fin n) → ℤˣ) : Prop where
  self : ∀ s i, q ∣ s.val → T.product (N.toNarrow (s, i)) (N.fromNarrow (s, i)) -
    (X s i : ℤ) • (1 + classElement (ofAdd (0, 1))) ∈ T.nearIdeal N q s
  short : ∀ s (p : OffDiag (Fin n)), q ∣ s.val →
    T.product (N.toNarrow (s, p.1.1)) (N.fromNarrow (s, p.1.2)) -
      (Y s p : ℤ) • wordElement (chordLetter (N.short (s, p))) ∈ T.nearIdeal N q s

theorem TripleValues.HasShortProducts.exists_hasSigns (h : T.HasShortProducts N q) :
    ∃ X Y, T.HasSigns N q X Y := by
  choose! X hX using h.self
  choose! Y hY using h.short
  exact ⟨X, Y, hX, hY⟩

/-- Values before some steps from those after them. -/
theorem exists_seq {X : Type} {R : ℕ → X → X → Prop} {L : ℕ} (h : ∀ l < L, ∀ y, ∃ x, R l x y)
    (x₁ : X) : ∃ w : ℕ → X, w L = x₁ ∧ ∀ l < L, R l (w l) (w (l + 1)) := by
  induction L generalizing x₁ with
  | zero => exact ⟨fun _ => x₁, rfl, fun l hl => absurd hl l.not_lt_zero⟩
  | succ L ih =>
    obtain ⟨x, hx⟩ := h L L.lt_succ_self x₁
    obtain ⟨w, hw, hw'⟩ := ih (fun l hl => h l (by omega)) x
    refine ⟨Function.update w (L + 1) x₁, Function.update_self .., fun l hl => ?_⟩
    rw [Function.update_of_ne (by omega)]
    rcases (Nat.lt_succ_iff.1 hl).lt_or_eq with hl | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hw' l hl
    · rwa [Function.update_self, hw]

/-- The relations near a slice generate its ideal. -/
theorem eq_zero_of_mem_nearIdeal
    (h : ∀ d : ℤ, |d| ≤ q → ∀ p, φ (T.pure (N.pure (.inl (s + d, p)))) = 0) :
    ∀ z ∈ T.nearIdeal N q s, φ z = 0 := by
  refine fun z hz => map_eq_zero_of_mem_span ?_ hz
  rintro _ ⟨d, p, hd, rfl⟩
  exact h d hd p

variable {X : ZMod (2 * m) → Fin n → ℤˣ} {Y : ZMod (2 * m) → OffDiag (Fin n) → ℤˣ}

omit [Module S H] [Module Sᵐᵒᵖ H'] in
/-- The products at the end of a block are given by the short chords. -/
theorem TripleValues.HasSigns.product_iff (h : T.HasSigns N q X Y) (hs : q ∣ s.val)
    (hφ : ∀ z ∈ T.nearIdeal N q s, φ z = 0) {v : Fin n → H} {u : Fin n → H'} :
    (∀ i j, φ (T.product (N.toNarrow (s, i)) (N.fromNarrow (s, j))) = μ (v i) (u j)) ↔
      (∀ i, μ (v i) (u i) = (X s i : ℤ) • (1 + φ (classElement (ofAdd (0, 1))))) ∧
      ∀ p : OffDiag (Fin n), φ (wordElement (chordLetter (N.short (s, p)))) =
        (Y s p : ℤ) • μ (v p.1.1) (u p.1.2) := by
  have h1 (i) := hφ _ (h.self s i hs)
  have h2 (p) := hφ _ (h.short s p hs)
  simp only [map_sub, map_zsmul, map_add, map_one, sub_eq_zero] at h1 h2
  have h3 (x : ℤˣ) (a b : S) : a = (x : ℤ) • b ↔ b = (x : ℤ) • a := by
    constructor <;> rintro rfl <;> rw [zsmul_zsmul_self]
  refine ⟨fun h4 => ⟨fun i => by rw [← h4, h1], fun p => ?_⟩, fun ⟨h4, h5⟩ i j => ?_⟩
  · rw [← h4, ← h3, h2]
  · rcases eq_or_ne i j with rfl | hij
    · rw [h1, h4]
    · exact (h2 ⟨(i, j), hij⟩).trans ((h3 _ _ _).1 (h5 ⟨(i, j), hij⟩)).symm

/-- The products at the first and at the last of some slices. -/
theorem IsAxisTriple.product_seq (h : IsAxisTriple N C β q T) (hμ : IsPairing μ) {L : ℕ}
    {s : ℕ → ZMod (2 * m)} (hs : ∀ l, s (l + 1) = s l + 1) {v : ℕ → Fin n → H} {u : ℕ → Fin n → H'}
    (hφ : ∀ l < L, ∀ z ∈ T.nearIdeal N q (s l), φ z = 0)
    (hv : ∀ l < L, T.IsLeftStep N φ (s l) (v l) (v (l + 1)))
    (hu : ∀ l < L, T.IsRightStep N φ (s l) (u l) (u (l + 1))) :
    (∀ i j, φ (T.product (N.toNarrow (s 0, i)) (N.fromNarrow (s 0, j))) = μ (v 0 i) (u 0 j)) ↔
      ∀ i j, φ (T.product (N.toNarrow (s L, i)) (N.fromNarrow (s L, j))) = μ (v L i) (u L j) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [ih (fun l hl => hφ l (by omega)) (fun l hl => hv l (by omega)) fun l hl => hu l (by omega),
      h.product_iff hμ (hφ L (by omega)) (hv L (by omega)) (hu L (by omega)), hs]

/-- The slices at the ends of a block have numbers that `q` divides. -/
theorem dvd_val_slice {r : ℕ} (hr : (r + 1) * q ≤ 2 * m) {l : ℕ} (hl : l ∈ ({0, q} : Set ℕ)) :
    q ∣ (slice m q r l).val := by
  have h1 : q ∣ r * q + l := by rcases hl with rfl | rfl <;> simp
  have h2 : r * q + l ≤ 2 * m := by
    rw [add_one_mul] at hr
    rcases hl with rfl | rfl <;> omega
  rcases h2.lt_or_eq with h2 | h2
  · rwa [slice, ZMod.val_natCast_of_lt h2]
  · rw [slice, h2, ZMod.natCast_self]
    cases m <;> exact dvd_zero q

private theorem eq_neg_one {a b : ℤ} {x : ℤˣ} (hb : b = 1 ∨ b = 2)
    (h : (x : ℤ) * (b + 3 * a) = 3 - b) : a = -1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> push_cast at h <;> omega

private theorem eq_neg_one_and {a b : ℤ} {x : ℤˣ} (hb : b = 1 ∨ b = 2)
    (h : (b - 3) * (3 - b + 3 * a) = b * (3 - b) * x) : a = -1 ∧ x = 1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases hb with rfl | rfl <;> push_cast at h <;>
    first | exact ⟨by omega, rfl⟩ | omega

private theorem eq_of_mul {e y x x' : ℤˣ} {t : ℚ} (ht : t ≠ 0)
    (h : e * t * (y * t⁻¹ * (3 * x')) = x * 3) : x * y * x' = e := by
  have h1 : (e * y * x' : ℚ) = x := by
    field_simp at h
    linear_combination h
  have h2 : e * y * x' = x := Units.ext (by exact_mod_cast h1)
  rw [← h2, mul_assoc, mul_assoc e, mul_assoc, Int.units_mul_self, mul_one]

private theorem ends_arithmetic {e y y' z w w₀ w' x₀ x x' : ℤˣ} {ν ν' b : ℤ} {t t' : ℚ}
    (hb : b = 1 ∨ b = 2) (ht : t ≠ 0) (ht' : t' ≠ 0)
    (h1 : w₀ * (e * t * (1 + ν * (3 * w * x' * (b : ℚ)⁻¹)) * (y' * t'⁻¹ * (3 * x'))) *
      (3 - b : ℚ)⁻¹ = z * (t * (3 * w * x' * (b : ℚ)⁻¹) * t'⁻¹))
    (h2 : e * t * (1 + ν * (3 * w * x' * (b : ℚ)⁻¹)) *
      (y * t⁻¹ * (3 * x + ν' * ((3 - b : ℚ)⁻¹ * (3 * w' * x)) * (3 * x'))) = x₀ * 3) :
    x₀ * y * x = e ∧ ν * w * x' = -1 ∧ ν' * w' * x' = -1 := by
  have hu (u : ℤˣ) : (u : ℚ) * u = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hu' (u : ℤˣ) : (u : ℚ) ≠ 0 := left_ne_zero_of_mul_eq_one (hu u)
  have hb0 : (b : ℚ) ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have hb1 : (3 - b : ℚ) ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have hx' := hu' x'
  have h3 : (w₀ * e * y' * z * w) * (b + 3 * (ν * w * x')) = (3 - b : ℚ) := by
    field_simp at h1
    linear_combination (z * w : ℚ) * h1 + (3 - b) * (w * w * hu z + hu w)
  have h4 := eq_neg_one (x := w₀ * e * y' * z * w) hb (by exact_mod_cast h3)
  have h5 : (b - 3) * (3 - b + 3 * (ν' * w' * x')) = b * (3 - b) * (e * y * x * x₀ : ℚ) := by
    have h6 : (1 + ν * (3 * w * x' * (b : ℚ)⁻¹)) = (b - 3) * (b : ℚ)⁻¹ := by
      have h4' : (ν * w * x' : ℚ) = -1 := by exact_mod_cast h4
      field_simp
      linear_combination 3 * h4'
    rw [h6] at h2
    field_simp at h2
    linear_combination (e * y * x : ℚ) * h2 - (b - 3) * (3 - b + 3 * (ν' * w' * x')) *
      (y * y * x * x * hu e + x * x * hu y + hu x)
  obtain ⟨h7, h8⟩ := eq_neg_one_and (x := e * y * x * x₀) hb (by exact_mod_cast h5)
  refine ⟨?_, h4, h7⟩
  rw [← Int.units_inv_eq_self e]
  exact eq_inv_of_mul_eq_one_right (by rw [← h8]; ac_rfl)

/-- At the ends of the blocks the chords of a letter go down on one side only. -/
theorem IsAxisTriple.down_letter (h : IsAxisTriple N C β q T) (hs : q ∣ s.val)
    (g : Fin (n - 1) × Bool) : C.down s (outward g) = (if g.2 then 0 else 1) ∧
      C.down s (inward g) = if g.2 then 1 else 0 := by
  have h1 : lowStrand g.1 < highStrand g.1 := Nat.lt_succ_self _
  rw [h.down_eq _ _ hs, h.down_eq _ _ hs]
  obtain ⟨k, _ | _⟩ := g <;> simp [outward, inward, outer, inner, h1, h1.le]

/-- Values near a block with given products at its end. -/
theorem IsAxisTriple.exists_local (h : IsAxisTriple N C β q T) (hX : T.HasSigns N q X Y)
    (hm : 3 * q + 1 < 2 * m) {r : ℕ} (hr : (r + 1) * q ≤ 2 * m) (hμ : IsPairing μ)
    (τ : Multiplicative (ℤ × ℤ) →* S) {v₁ : Fin n → H} {u₁ : Fin n → H'}
    (hd : ∀ i, μ (v₁ i) (u₁ i) = (X (slice m q r q) i : ℤ) • (1 + τ (ofAdd (0, 1)))) :
    ∃ (φ : ChordAlgebra A₀ →+* S) (v : ℕ → Fin n → H) (u : ℕ → Fin n → H'), v q = v₁ ∧ u q = u₁ ∧
      (∀ γ, φ (classElement γ) = τ γ) ∧
      (∀ l ≤ q, ∀ z ∈ T.nearIdeal N q (slice m q r l), φ z = 0) ∧
      (∀ l < q, T.IsLeftStep N φ (slice m q r l) (v l) (v (l + 1))) ∧
      (∀ l < q, T.IsRightStep N φ (slice m q r l) (u l) (u (l + 1))) ∧
      ∀ l ∈ ({0, q} : Set ℕ), ∀ i j, φ (T.product (N.toNarrow (slice m q r l, i))
        (N.fromNarrow (slice m q r l, j))) = μ (v l i) (u l j) := by
  obtain ⟨φ₀, h1, h2⟩ := exists_ringHom_letters τ fun a : A₀ =>
    (Y (N.short.symm a).1 (N.short.symm a).2 : ℤ) • μ (v₁ (N.short.symm a).2.1.1)
      (u₁ (N.short.symm a).2.1.2)
  obtain ⟨φ, h3, h4, h5⟩ := h.exists_near φ₀ (slice m q r q) (a := 2 * q) (b := q + 1) (by omega)
  simp only [h1] at h3
  simp only [h2, Equiv.symm_apply_apply] at h4
  have h6 (l : ℕ) (hl : l ≤ q) : ∀ z ∈ T.nearIdeal N q (slice m q r l), φ z = 0 :=
    eq_zero_of_mem_nearIdeal fun d hd p => by
      rw [abs_le] at hd
      have h7 := h5 (d + l - q) (by push_cast; omega) (by push_cast; omega) p
      rwa [show slice m q r q + ((d + l - q : ℤ) : ZMod (2 * m)) = slice m q r l + d by
        simp [slice]; ring] at h7
  have h7 (l : ℕ) (hl : l ≤ q) (p) : φ (T.pure (N.pure (.inl (slice m q r l, p)))) = 0 :=
    h6 l hl _ (TwoSidedIdeal.subset_span ⟨0, p, by simp, by simp⟩)
  obtain ⟨v, hv1, hv⟩ := exists_seq (R := fun l => T.IsLeftStep N φ (slice m q r l)) (L := q)
    (fun l hl w => by
      obtain ⟨f, hf⟩ := h.exists_leftEquiv H (h7 l hl.le)
      exact ⟨f.symm w, (hf _ _).2 (f.apply_symm_apply w)⟩) v₁
  obtain ⟨u, hu1, hu⟩ := exists_seq (R := fun l => T.IsRightStep N φ (slice m q r l)) (L := q)
    (fun l hl w => by
      obtain ⟨f, hf⟩ := h.exists_rightEquiv H' (h7 l hl.le)
      exact ⟨f.symm w, (hf _ _).2 (f.apply_symm_apply w)⟩) u₁
  have h8 := (hX.product_iff (μ := μ) (v := v₁) (u := u₁) (dvd_val_slice hr (by simp))
    (h6 q le_rfl)).2 ⟨fun i => by rw [hd, h3], h4⟩
  refine ⟨φ, v, u, hv1, hu1, h3, h6, hv, hu, ?_⟩
  rintro l (rfl | rfl)
  · exact (h.product_seq hμ (slice_succ m q r) (fun l hl => h6 l hl.le) hv hu).2 (hv1 ▸ hu1 ▸ h8)
  · exact hv1 ▸ hu1 ▸ h8

/-- The values at the ends of a block, with the numbers that the products there give. -/
theorem IsAxisTriple.exists_isMove (h : IsAxisTriple N C β q T) (hX : T.HasSigns N q X Y)
    (hq : 0 < q) (hm : 3 * q + 1 < 2 * m) {r : ℕ} (hr : (r + 1) * q ≤ 2 * m) :
    ∃ (ν ν' : ℤ) (y : Fin n → ℤˣ),
      (∀ i, X (slice m q r 0) i * y i * X (slice m q r q) (β.swap r i) = (C.way q r i).1) ∧
      (∀ g ∈ β.getD r none, ν * Y (slice m q r q) (inward g) * X (slice m q r q) (outer g) = -1 ∧
        ν' * Y (slice m q r q) (outward g) * X (slice m q r q) (outer g) = -1) ∧
      ∀ {S : Type} [Ring S] {τ : Multiplicative (ℤ × ℤ) →* S} {φ : ChordAlgebra A₀ →+* S},
        (∀ γ, φ (classElement γ) = τ γ) →
        (∀ l < q, ∀ p, φ (T.pure (N.pure (.inl (slice m q r l, p)))) = 0) →
        (∀ {H : Type} [AddCommGroup H] [Module S H] {v : ℕ → Fin n → H},
          (∀ l < q, T.IsLeftStep N φ (slice m q r l) (v l) (v (l + 1))) →
          IsMove (β.getD r none) (β.swap r) (fun i => signed τ (C.way q r i))
            (fun g => ν • N.leftCord C φ (slice m q r q) (inward g)) (v 0) (v q)) ∧
        ∀ {H : Type} [AddCommGroup H] [Module Sᵐᵒᵖ H] {u : ℕ → Fin n → H},
          (∀ l < q, T.IsRightStep N φ (slice m q r l) (u l) (u (l + 1))) →
          IsMove (β.getD r none) (β.swap r) (fun i => signed (opClasses τ) (y i, (C.way q r i).2))
            (fun g => ν' • N.rightCord C φ (slice m q r q) (outward g)) (u 0) (u q) := by
  obtain ⟨ν, ν', z, y, key⟩ := h.exists_ends hq hr
  suffices h0 : _ ∧ _ from ⟨ν, ν', y, h0.1, h0.2, fun hτ hφ => (key hτ hφ).2⟩
  let τ : Multiplicative (ℤ × ℤ) →* ℚ :=
    (Units.coeHom ℚ).comp (powers 1 (Units.mk0 2 two_ne_zero))
  have hτ (b : ℤ) : τ (ofAdd (0, b)) = 2 ^ b := by simp [τ, powers]
  obtain ⟨φ, v, u, hv1, hu1, h3, h6, hv, hu, h8⟩ := h.exists_local (μ := AddMonoidHom.mul) hX hm hr
    ⟨fun r x y => mul_assoc r x y, fun r x y => (mul_assoc x y r).symm⟩ τ (v₁ := fun _ => (1 : ℚ))
    (u₁ := fun j => 3 * X (slice m q r q) j) fun i => by simp [hτ]; ring
  have hs₀ := dvd_val_slice hr (l := 0) (by simp)
  have hs₁ := dvd_val_slice hr (l := q) (by simp)
  have h4 (p) : φ (wordElement (chordLetter (N.short (slice m q r q, p)))) =
      3 * Y (slice m q r q) p * X (slice m q r q) p.1.2 := by
    rw [((hX.product_iff hs₁ (h6 q le_rfl)).1 (h8 q (by simp))).2 p, hv1, hu1]
    simp
    ring
  obtain ⟨h9, h10⟩ := (hX.product_iff hs₀ (h6 0 q.zero_le)).1 (h8 0 (by simp))
  have h7 (l : ℕ) (hl : l ≤ q) (p) : φ (T.pure (N.pure (.inl (slice m q r l, p)))) = 0 :=
    h6 l hl _ (TwoSidedIdeal.subset_span ⟨0, p, by simp, by simp⟩)
  obtain ⟨k1, k2, k3⟩ := key h3 fun l hl => h7 l hl.le
  replace k2 := k2 hv
  replace k3 := k3 hu
  rw [hv1] at k2
  rw [hu1] at k3
  have hτ' (γ) : τ γ⁻¹ = (τ γ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
  have k4 (i) (x : ℚ) : signed (opClasses τ) (y i, (C.way q r i).2) • x =
      y i * (τ (C.way q r i).2)⁻¹ * x := by
    rw [Units.smul_def, coe_signed, smul_assoc, ← hτ', zsmul_eq_mul, mul_assoc, mul_comm (τ _)]
    rfl
  have k5 (a b : ℚ) : ((ν' : ℚᵐᵒᵖ) * op a) • b = ν' * a * b := by
    rw [smul_eq_mul_unop, unop_mul, unop_op, unop_intCast]
    ring
  have ht (i) : τ (C.way q r i).2 ≠ 0 := Units.ne_zero _
  simp only [AddMonoidHom.mul_apply, h3, hτ, zsmul_eq_mul] at h9 h10
  simp only [AxisNames.leftCord, h3, hτ, h4, h10, hτ'] at k1
  simp only [IsMove, k4, k5, Units.smul_def, coe_signed, zsmul_eq_mul, smul_eq_mul,
    AxisNames.leftCord, AxisNames.rightCord, h3, h4, hτ, mul_one] at k2 k3
  replace k5 (i) (hi : ∀ g ∈ β.getD r none, i ≠ outer g) :
      X (slice m q r 0) i * y i * X (slice m q r q) (β.swap r i) = (C.way q r i).1 := by
    have h11 := h9 i
    rw [k2, k3] at h11
    refine eq_of_mul (ht i) (Eq.trans ?_ (h11.trans (by norm_num)))
    cases hg : β.getD r none with
    | none => simp only [Option.elim_none, add_zero, mul_one]
    | some g => simp only [Option.elim_some, if_neg (hi g hg), add_zero, mul_one]
  have k6 (g) (hg : g ∈ β.getD r none) :
      X (slice m q r 0) (outer g) * y (outer g) * X (slice m q r q) (inner g) =
        (C.way q r (outer g)).1 ∧
      ν * Y (slice m q r q) (inward g) * X (slice m q r q) (outer g) = -1 ∧
      ν' * Y (slice m q r q) (outward g) * X (slice m q r q) (outer g) = -1 := by
    obtain ⟨d₀, -⟩ := h.down_letter hs₀ g
    obtain ⟨d₁, d₂⟩ := h.down_letter hs₁ g
    have e₀ : (2 : ℚ) ^ (-C.down (slice m q r 0) (outward g)) =
        (3 - ((if g.2 then 2 else 1 : ℤ) : ℚ))⁻¹ := by
      rw [d₀]; cases g.2 <;> norm_num
    have e₁ : (2 : ℚ) ^ (-C.down (slice m q r q) (outward g)) =
        (3 - ((if g.2 then 2 else 1 : ℤ) : ℚ))⁻¹ := by
      rw [d₁]; cases g.2 <;> norm_num
    have e₂ : (2 : ℚ) ^ (-C.down (slice m q r q) (inward g)) =
        ((if g.2 then 2 else 1 : ℤ) : ℚ)⁻¹ := by
      rw [d₂]; cases g.2 <;> norm_num
    rw [Option.mem_def.1 hg] at k2 k3
    have k8 := k2 (outer g)
    have k9 := k3 (inner g)
    have k10 := k3 (outer g)
    rw [Option.elim_some, if_pos rfl, e₂] at k8
    rw [Option.elim_some, if_neg (outer_ne_inner g).symm, (Blocks.swap_outer hg).2, add_zero] at k9
    rw [Option.elim_some, if_pos rfl, (Blocks.swap_outer hg).1, (Blocks.swap_outer hg).2, e₁] at k10
    have k11 := k1 g hg
    have k12 := h9 (outer g)
    rw [e₀, e₂, zsmul_eq_mul] at k11
    rw [k8, k10] at k12
    refine ends_arithmetic (b := if g.2 then 2 else 1) (y' := y (inner g)) (z := z)
      (w₀ := Y (slice m q r 0) (outward g)) (by cases g.2 <;> simp) (ht (outer g)) (ht (inner g))
      (Eq.trans ?_ k11) (Eq.trans ?_ (k12.trans (by norm_num)))
    · exact congrArg (_ * · * _) (congrArg₂ (· * ·) k8 k9).symm
    · rfl
  refine ⟨fun i => ?_, fun g hg => (k6 g hg).2⟩
  by_cases hi : ∃ g ∈ β.getD r none, i = outer g
  · obtain ⟨g, hg, rfl⟩ := hi
    rw [(Blocks.swap_outer hg).1, (k6 g hg).1]
  · exact k5 i fun g hg hi' => hi ⟨g, hg, hi'⟩

end KnotContact.Thin

end
