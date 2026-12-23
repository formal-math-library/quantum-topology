/-
Values of the chords between a thin knot and a point of its axis, along the line over the circle.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisFrames

/-!
# Values along the line

Values of the chords from the point, and of those to it, may change from one round of the circle to
the next one.  They are given by a frame whose products are the same after one round.

## Main definition

* `KnotContact.Thin.TripleValues.IsWinding`

## Main results

* `KnotContact.Thin.IsAxisTriple.eq_scaleFrame_round`: the frames before and after one round.
* `KnotContact.Thin.IsAxisTriple.exists_isWinding`: values along the line from a frame.
* `KnotContact.Thin.IsAxisTriple.product_far`: all products but those at opposite slices.
-/

open Multiplicative MulOpposite Braid NgDGA Set

noncomputable section

namespace KnotContact.Thin

open Cord

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}
  {S H H' : Type} [Ring S] [AddCommGroup H] [Module S H] [AddCommGroup H'] [Module Sᵐᵒᵖ H']
  {φ : ChordAlgebra A₀ →+* S} {μ : H →+ H' →+ S} {v : ℕ → Fin n → H} {u : ℕ → Fin n → H'}
  {X : ZMod (2 * m) → Fin n → ℤˣ} {Y : ZMod (2 * m) → OffDiag (Fin n) → ℤˣ}
  {τ τ' : Multiplicative (ℤ × ℤ) →* S}

/-- Values of the chords along the line that covers the circle: those of the short chords solve
their relations, those of the chords from the point and to it solve theirs from each slice to the
next one, and the products are right at equal slices. -/
structure TripleValues.IsWinding (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂)
    (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (φ : ChordAlgebra A₀ →+* S) (μ : H →+ H' →+ S)
    (v : ℕ → Fin n → H) (u : ℕ → Fin n → H') : Prop extends IsPairing μ where
  pure : ∀ x, φ (T.pure (N.pure (.inl x))) = 0
  left : ∀ l : ℕ, T.IsLeftStep N φ l (v l) (v (l + 1))
  right : ∀ l : ℕ, T.IsRightStep N φ l (u l) (u (l + 1))
  product : ∀ (l : ℕ) i j,
    φ (T.product (N.toNarrow (l, i)) (N.fromNarrow (l, j))) = μ (v l i) (u l j)

/-- **The frames at the ends of the line.** -/
theorem IsAxisTriple.eq_scaleFrame_round (h : IsAxisTriple N C β q T) (hX : T.HasSigns N q X Y)
    (hq : 0 < q) (hm : 3 * q + 1 < 2 * m) {L : ℕ} (hL : L * q = 2 * m) (hβ : β.length ≤ L)
    (hτ : ∀ γ, φ (classElement γ) = τ γ) (hτ' : τ' (ofAdd (0, -1)) = -τ (ofAdd (0, -1)))
    (hw : T.IsWinding N φ μ v u) :
    (v 0, fun i => (X 0 i : ℤ) • u 0 i) = scaleFrame (signed τ) (C.round β q L)
      (moveWord τ' μ β.reduceOption (v (2 * m), fun i => (X 0 i : ℤ) • u (2 * m) i)) := by
  have h1 := hw.toIsPairing.eq_scaleFrame_moveWord (τ := τ') (χ := signed τ) (β := β) (L := L)
    (F := fun r => (v (r * q), fun i => (X (r * q : ℕ) i : ℤ) • u (r * q) i)) (c := C.way q)
    (commute_signed hτ') fun r hr => by
      have h2 := h.eq_scaleFrame hX hq hm (r := r) (hL ▸ Nat.mul_le_mul_right q hr) (μ := μ) hτ hτ'
        (fun l hl => eq_zero_of_mem_nearIdeal fun d _ p => hw.pure _) (v := fun l => v (r * q + l))
        (u := fun l => u (r * q + l)) (fun l _ => hw.left _) (fun l _ => hw.right _)
        (hw.product _)
      rw [add_one_mul]
      exact h2
  simp only [List.take_of_length_le hβ, zero_mul, hL, ZMod.natCast_self, Nat.cast_zero] at h1
  exact h1

/-- A sequence of values, one after the other, through a given one. -/
private theorem exists_seq_equiv {X : Type} (f : ℕ → X ≃ X) (L : ℕ) (x : X) :
    ∃ w : ℕ → X, w L = x ∧ ∀ l, f l (w l) = w (l + 1) := by
  induction L generalizing x with
  | zero => exact ⟨Nat.rec x fun l x => f l x, rfl, fun l => rfl⟩
  | succ L ih =>
    obtain ⟨w, hw, hw'⟩ := ih ((f L).symm x)
    exact ⟨w, by rw [← hw', hw, Equiv.apply_symm_apply], hw'⟩

/-- **Values along the line** that are given by a frame at its end. -/
theorem IsAxisTriple.exists_isWinding (h : IsAxisTriple N C β q T) (hX : T.HasSigns N q X Y)
    (hq : 0 < q) (hm : 3 * q + 1 < 2 * m) {L : ℕ} (hL : L * q = 2 * m) (hβ : β.length ≤ L)
    (hμ : IsPairing μ) (hτ' : τ' (ofAdd (0, -1)) = -τ (ofAdd (0, -1)))
    {F F' : (Fin n → H) × (Fin n → H')}
    (hF' : F' = scaleFrame (signed τ) (C.round β q L) (moveWord τ' μ β.reduceOption F))
    (hd : ∀ i, μ (F.1 i) (F.2 i) = 1 + τ (ofAdd (0, 1)))
    (hF : ∀ i j, μ (F'.1 i) (F'.2 j) = μ (F.1 i) (F.2 j)) :
    ∃ (φ : ChordAlgebra A₀ →+* S) (v : ℕ → Fin n → H) (u : ℕ → Fin n → H'),
      (∀ γ, φ (classElement γ) = τ γ) ∧ T.IsWinding N φ μ v u ∧
      (v 0, fun i => (X 0 i : ℤ) • u 0 i) = F' ∧
      (v (2 * m), fun i => (X 0 i : ℤ) • u (2 * m) i) = F := by
  obtain ⟨φ, h1, h2, h3⟩ := h.exists_ringHom hX hq hm hL hβ hμ hτ' hF' hd hF
  choose f hf using fun l : ℕ => h.exists_leftEquiv H (s := l) fun p => h2 (_, p)
  choose f' hf' using fun l : ℕ => h.exists_rightEquiv H' (s := l) fun p => h2 (_, p)
  obtain ⟨v, hv, hv'⟩ := exists_seq_equiv f (2 * m) F.1
  obtain ⟨u, hu, hu'⟩ := exists_seq_equiv f' (2 * m) fun i => (X 0 i : ℤ) • F.2 i
  have h5 (s : ZMod (2 * m)) : ∀ z ∈ T.nearIdeal N q s, φ z = 0 :=
    eq_zero_of_mem_nearIdeal fun d _ p => h2 _
  have h6 (l : ℕ) := h.product_seq hμ (L := l) (s := Nat.cast) Nat.cast_succ (fun l _ => h5 l)
    (fun l _ => (hf l _ _).2 (hv' l)) fun l _ => (hf' l _ _).2 (hu' l)
  have h7 := (hX.product_iff (s := 0) (by cases m <;> exact dvd_zero q) (h5 0) (μ := μ) (v := F.1)
    (u := fun i => (X 0 i : ℤ) • F.2 i)).2
      ⟨fun i => by rw [map_zsmul, hd, h1], fun p => by rw [h3, map_zsmul, smul_smul]⟩
  have hw : T.IsWinding N φ μ v u := { hμ with
    pure := h2
    left := fun l => (hf l _ _).2 (hv' l)
    right := fun l => (hf' l _ _).2 (hu' l)
    product := fun l => (h6 l).1 ((h6 (2 * m)).2 (by rwa [ZMod.natCast_self, hv, hu])) }
  have h8 : (v (2 * m), fun i => (X 0 i : ℤ) • u (2 * m) i) = F := by
    simp only [hv, hu, zsmul_zsmul_self]
  exact ⟨φ, v, u, h1, hw, by rw [h.eq_scaleFrame_round hX hq hm hL hβ h1 hτ' hw, h8, hF'], h8⟩

theorem opposite_involutive : Function.Involutive (opposite : ZMod (2 * m) → ZMod (2 * m)) :=
  fun s => by rw [opposite, opposite, add_assoc, ← Nat.cast_add, ← two_mul, ZMod.natCast_self,
    add_zero]

/-- **The products of a chord to the point**, but for those at the opposite slice. -/
theorem IsAxisTriple.product_far (h : IsAxisTriple N C β q T) (hw : T.IsWinding N φ μ v u) (b : ℕ)
    {k : ℕ} (hk : 0 < k) (hk' : k < 2 * m) (i j : Fin n) :
    φ (T.product (N.toNarrow ((b + k : ℕ), i)) (N.fromNarrow (opposite b, j))) =
      μ (v (b + k) i) (u (b + m) j) := by
  have hb := opposite_involutive (b : ZMod (2 * m))
  have hb' : ((b + m : ℕ) : ZMod (2 * m)) = opposite b := Nat.cast_add b m
  have hne (l : ℕ) (hl : 0 < l) (hl' : l < 2 * m) : ((b + l : ℕ) : ZMod (2 * m)) ≠ b := by
    have h1 := add_intCast_ne (s := (b : ZMod (2 * m))) (d := l) (d' := 0) (by omega)
      (by rw [abs_lt]; omega)
    simpa using h1
  let P (k : ℕ) (i : Fin n) : S :=
    φ (T.product (N.toNarrow ((b + k : ℕ), i)) (N.fromNarrow (opposite b, j)))
  let W (k : ℕ) (i : Fin n) : S := μ (v (b + k) i) (u (b + m) j)
  obtain ⟨E, hE⟩ := exists_leftProduct T.product φ (Finsupp.single (N.fromNarrow (opposite b, j)) 1)
  have h1 (l) (hl : 0 < l) (hl' : l + 1 < 2 * m) : P l = W l ↔ P (l + 1) = W (l + 1) := by
    obtain ⟨f, hf⟩ := h.exists_leftEquiv S (s := (b + l : ℕ)) fun p => hw.pure _
    have h2 (i) : E (T.toKnot (N.toWide ((b + l : ℕ), i))) = 0 := by
      rw [hE]
      refine map_eq_zero_of_mem_span ?_ (h.far _ _ i j ?_ ?_)
      · rintro _ ⟨p, rfl⟩
        exact hw.pure p
      · rw [hb]
        exact hne l hl (by omega)
      · rw [hb, ← Nat.cast_succ]
        exact hne (l + 1) (by omega) hl'
    have h3 : f (P l) = P (l + 1) := (hf _ _).1 ⟨E, fun i => ⟨by rw [hE, extendProduct_single], by
      rw [hE, extendProduct_single, ← Nat.cast_succ]; rfl, h2 i⟩⟩
    have h4 : f (W l) = W (l + 1) := (hf _ _).1 ((hw.left (b + l)).pair hw.toIsPairing _)
    rw [← h3, ← h4, f.apply_eq_iff_eq]
  have h2 (l) (hl : l + 1 < 2 * m) : P 1 = W 1 ↔ P (l + 1) = W (l + 1) := by
    induction l with
    | zero => rfl
    | succ l ih => rw [ih (by omega), h1 _ (by omega) hl]
  have h3 : P m = W m := funext fun i => by
    simp only [P, W, ← hw.product, hb']
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  exact congrFun ((h2 k hk').1 ((h2 l (by omega)).2 (hl ▸ h3))) i

end KnotContact.Thin

end
