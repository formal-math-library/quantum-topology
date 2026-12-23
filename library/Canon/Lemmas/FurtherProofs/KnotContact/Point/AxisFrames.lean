/-
The frames of a thin knot and a point of its axis at the ends of the blocks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ScaledFrames

/-!
# Frames along a thin knot

At the end of a block the chords from the point and those to it are a frame.  The frame before a
block is the one after it, moved by the letter of the block and scaled by the ways along the
strands.  So a frame gives values of the short chords that solve their relations, once it comes
back up to these ways.

## Main definition

* `KnotContact.Thin.AxisChoice.round`: the ways along the strands once round the circle.

## Main results

* `KnotContact.Thin.IsAxisTriple.eq_scaleFrame`: the frames at the ends of a block.
* `KnotContact.Thin.IsAxisTriple.exists_ringHom`: values of the short chords from a frame.
-/

open Multiplicative MulOpposite Braid NgDGA Set

noncomputable section

namespace KnotContact.Thin

open Cord

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}
  {S H H' : Type} [Ring S] [AddCommGroup H] [Module S H] [AddCommGroup H'] [Module Sᵐᵒᵖ H']
  {φ : ChordAlgebra A₀ →+* S} {μ : H →+ H' →+ S} {s : ZMod (2 * m)}
  {X : ZMod (2 * m) → Fin n → ℤˣ} {Y : ZMod (2 * m) → OffDiag (Fin n) → ℤˣ}
  {τ τ' : Multiplicative (ℤ × ℤ) →* S}

theorem commute_signed (h : τ' (ofAdd (0, -1)) = -τ (ofAdd (0, -1)))
    (c : ℤˣ × Multiplicative (ℤ × ℤ)) : Commute (signed τ c : S) (τ' (ofAdd (0, -1))) := by
  rw [h, coe_signed]
  exact (((Commute.all _ _).map τ).smul_left _).neg_right

/-- A letter changes the outer strand. -/
theorem moveLetter_apply (h : τ' (ofAdd (0, -1)) = -τ (ofAdd (0, -1))) (g : Fin (n - 1) × Bool)
    (F : (Fin n → H) × (Fin n → H')) (i : Fin n) :
    (moveLetter τ' μ g F).1 i = F.1 (BraidGroup.adjSwap n g.1 i) + (if i = outer g then
      -(μ (F.1 (inner g)) (F.2 (outer g)) * τ (ofAdd (0, -if g.2 then 1 else 0))) • F.1 (outer g)
        else 0) ∧
    (moveLetter τ' μ g F).2 i = F.2 (BraidGroup.adjSwap n g.1 i) + if i = outer g then
      -op (τ (ofAdd (0, -if g.2 then 0 else 1)) * μ (F.1 (outer g)) (F.2 (inner g))) • F.2 (outer g)
        else 0 := by
  obtain ⟨k, b⟩ := g
  have h1 : BraidGroup.adjSwap n k = Equiv.swap (lowStrand k) (highStrand k) := rfl
  have h2 := lowStrand_ne_highStrand k
  have h3 : (⟨k, by omega⟩ : Fin n) = lowStrand k := rfl
  have h4 : (⟨k + 1, by omega⟩ : Fin n) = highStrand k := rfl
  rcases eq_or_ne i (lowStrand k) with rfl | hi
  · cases b <;>
      simp [moveLetter, h1, h3, h4, outer, inner, h2, h, ← Prod.zero_eq_mk, sub_eq_add_neg]
  · rcases eq_or_ne i (highStrand k) with rfl | hi'
    · cases b <;>
        simp [moveLetter, h1, h3, h4, outer, inner, h2.symm, h, ← Prod.zero_eq_mk, sub_eq_add_neg]
    · cases b <;> simp [moveLetter, h1, h3, h4, outer, hi, hi', Equiv.swap_apply_of_ne_of_ne]

/-- **The frames at the ends of a block** differ by its letter and by the way along the strands. -/
theorem IsAxisTriple.eq_scaleFrame (h : IsAxisTriple N C β q T) (hX : T.HasSigns N q X Y)
    (hq : 0 < q) (hm : 3 * q + 1 < 2 * m) {r : ℕ} (hr : (r + 1) * q ≤ 2 * m)
    (hτ : ∀ γ, φ (classElement γ) = τ γ) (hτ' : τ' (ofAdd (0, -1)) = -τ (ofAdd (0, -1)))
    (hφ : ∀ l ≤ q, ∀ z ∈ T.nearIdeal N q (slice m q r l), φ z = 0) {v : ℕ → Fin n → H}
    {u : ℕ → Fin n → H'} (hv : ∀ l < q, T.IsLeftStep N φ (slice m q r l) (v l) (v (l + 1)))
    (hu : ∀ l < q, T.IsRightStep N φ (slice m q r l) (u l) (u (l + 1)))
    (hvu : ∀ i j, φ (T.product (N.toNarrow (slice m q r q, i)) (N.fromNarrow (slice m q r q, j))) =
      μ (v q i) (u q j)) :
    (v 0, fun i => (X (slice m q r 0) i : ℤ) • u 0 i) = scaleFrame (signed τ) (C.way q r)
      ((β.getD r none).elim (v q, fun i => (X (slice m q r q) i : ℤ) • u q i) fun g =>
        moveLetter τ' μ g (v q, fun i => (X (slice m q r q) i : ℤ) • u q i)) := by
  obtain ⟨ν, ν', y, hy, hν, key⟩ := h.exists_isMove hX hq hm hr
  obtain ⟨k1, k2⟩ := key hτ fun l hl p =>
    hφ l hl.le _ (TwoSidedIdeal.subset_span ⟨0, p, by simp, by simp⟩)
  replace k1 := k1 hv
  replace k2 := k2 hu
  have hs := dvd_val_slice hr (l := q) (by simp)
  obtain ⟨-, h1⟩ := (hX.product_iff hs (hφ q le_rfl)).1 hvu
  have h2 (x : ℤˣ) : (x : ℤ) * x = 1 := Int.units_coe_mul_self x
  have h3 (i : Fin n) (x : H') :
      (X (slice m q r 0) i : ℤ) • signed (opClasses τ) (y i, (C.way q r i).2) • x =
        op (signed τ (C.way q r i)⁻¹ : S) • (X (slice m q r q) (β.swap r i) : ℤ) • x := by
    rw [Units.smul_def, coe_signed, coe_signed, Prod.fst_inv, Prod.snd_inv, Int.units_inv_eq_self,
      ← hy, op_smul, smul_assoc, smul_assoc, smul_comm (op _), smul_smul, smul_smul, Units.val_mul,
      mul_assoc _ _ (X _ _ : ℤ), h2, mul_one, Units.val_mul]
    rfl
  refine Prod.ext (funext fun i => (k1 i).trans (congrArg (_ • ·) ?_)) (funext fun i =>
    (congrArg (_ • ·) (k2 i)).trans ((h3 i _).trans (congrArg (op _ • ·) ?_)))
  · cases hg : β.getD r none with
    | none =>
      rw [Blocks.swap, hg]
      exact add_zero _
    | some g =>
      have h4 : ν * Y (slice m q r q) (inward g) = -X (slice m q r q) (outer g) := by
        linear_combination X (slice m q r q) (outer g) * (hν g hg).1 -
          ν * Y (slice m q r q) (inward g) * h2 (X (slice m q r q) (outer g))
      rw [Option.elim_some, Option.elim_some, (moveLetter_apply hτ' g _ i).1,
        (Blocks.swap_outer hg).2, ← (h.down_letter hs g).2, ← hτ]
      refine congrArg₂ (· + ·) (by rw [Blocks.swap, hg]; rfl) (if_congr Iff.rfl ?_ rfl)
      beta_reduce
      rw [AxisNames.leftCord, h1, map_zsmul, smul_mul_assoc, smul_mul_assoc, smul_smul, h4,
        neg_smul]
      rfl
  · cases hg : β.getD r none with
    | none =>
      rw [Blocks.swap, hg]
      exact congrArg (_ • ·) (add_zero _)
    | some g =>
      rw [Option.elim_some, Option.elim_some, (moveLetter_apply hτ' g _ i).2, Blocks.swap, hg,
        Option.elim_some, smul_add, add_right_inj]
      by_cases hi : i = outer g
      · have h4 : ν' * Y (slice m q r q) (outward g) = -X (slice m q r q) (outer g) := by
          linear_combination X (slice m q r q) (outer g) * (hν g hg).2 -
            ν' * Y (slice m q r q) (outward g) * h2 (X (slice m q r q) (outer g))
        have h5 := Blocks.swap_outer hg
        rw [Blocks.swap, hg, Option.elim_some] at h5
        subst hi
        rw [if_pos rfl, if_pos rfl, h5.1, h5.2, ← (h.down_letter hs g).1, ← hτ]
        beta_reduce
        rw [AxisNames.rightCord, h1, mul_smul_comm, op_smul, smul_smul, h4, map_zsmul,
          mul_smul_comm, op_smul, ← smul_neg, smul_assoc, neg_smul, smul_assoc, neg_smul]
        exact congrArg (_ • -·) (smul_comm ..)
      · rw [if_neg hi, if_neg hi, smul_zero]

/-- **Values over a block** that are given by frames at its ends. -/
theorem IsAxisTriple.exists_block (h : IsAxisTriple N C β q T) (hX : T.HasSigns N q X Y)
    (hq : 0 < q) (hm : 3 * q + 1 < 2 * m) {r : ℕ} (hr : (r + 1) * q ≤ 2 * m) (hμ : IsPairing μ)
    (hτ' : τ' (ofAdd (0, -1)) = -τ (ofAdd (0, -1))) {F F' : (Fin n → H) × (Fin n → H')}
    (hF : F = scaleFrame (signed τ) (C.way q r)
      ((β.getD r none).elim F' fun g => moveLetter τ' μ g F'))
    (hd : ∀ i, μ (F'.1 i) (F'.2 i) = 1 + τ (ofAdd (0, 1))) :
    (∀ i, μ (F.1 i) (F.2 i) = 1 + τ (ofAdd (0, 1))) ∧ ∃ φ : ChordAlgebra A₀ →+* S,
      (∀ γ, φ (classElement γ) = τ γ) ∧
      (∀ l < q, ∀ p, φ (T.pure (N.pure (.inl (slice m q r l, p)))) = 0) ∧
      (∀ p, φ (wordElement (chordLetter (N.short (slice m q r 0, p)))) =
        (Y (slice m q r 0) p * X (slice m q r 0) p.1.2 : ℤ) • μ (F.1 p.1.1) (F.2 p.1.2)) ∧
      ∀ p, φ (wordElement (chordLetter (N.short (slice m q r q, p)))) =
        (Y (slice m q r q) p * X (slice m q r q) p.1.2 : ℤ) • μ (F'.1 p.1.1) (F'.2 p.1.2) := by
  obtain ⟨φ, v, u, hv1, hu1, h3, h6, hv, hu, h8⟩ := h.exists_local (v₁ := F'.1)
    (u₁ := fun i => (X (slice m q r q) i : ℤ) • F'.2 i) hX hm hr hμ τ fun i => by
      rw [map_zsmul, hd]
  have h9 := h.eq_scaleFrame hX hq hm hr h3 hτ' h6 hv hu (h8 q (by simp))
  simp only [hv1, hu1, zsmul_zsmul_self, Prod.mk.eta] at h9
  have h10 (i) : v 0 i = F.1 i ∧ u 0 i = (X (slice m q r 0) i : ℤ) • F.2 i := by
    rw [hF, ← h9, zsmul_zsmul_self]
    exact ⟨rfl, rfl⟩
  obtain ⟨h11, h12⟩ :=
    (hX.product_iff (dvd_val_slice hr (by simp)) (h6 0 q.zero_le)).1 (h8 0 (by simp))
  obtain ⟨-, h13⟩ := (hX.product_iff (dvd_val_slice hr (by simp)) (h6 q le_rfl)).1 (h8 q (by simp))
  refine ⟨fun i => ?_, φ, h3, fun l hl p => h6 l hl.le _ (TwoSidedIdeal.subset_span
    ⟨0, p, by simp, by simp⟩), fun p => ?_, fun p => ?_⟩
  · rw [← (h10 i).1, ← zsmul_zsmul_self (X (slice m q r 0) i) (F.2 i), ← (h10 i).2, map_zsmul, h11,
      zsmul_zsmul_self, h3]
  · rw [h12, (h10 _).1, (h10 _).2, map_zsmul, smul_smul]
  · rw [h13, hv1, hu1, map_zsmul, smul_smul]

/-- The sign and the class of the way along each strand once round the circle, in `L` blocks. -/
def AxisChoice.round (C : AxisChoice n m) (β : Blocks n) (q L : ℕ) (i : Fin n) :
    ℤˣ × Multiplicative (ℤ × ℤ) :=
  ∏ r ∈ Finset.range L, C.way q r (strandPerm (β.take r).reduceOption i)

private theorem prod_round (C : AxisChoice n m) (β : Blocks n) (q L : ℕ) :
    ∏ i, C.round β q L i =
      ∏ s ∈ Finset.range (L * q), ∏ i, (C.sign (s : ℕ) i, C.passage (s : ℕ) i) := by
  induction L with
  | zero => simp [AxisChoice.round]
  | succ L ih =>
    rw [add_one_mul, Finset.prod_range_add, ← ih, Finset.prod_comm]
    simp only [AxisChoice.round, Finset.prod_range_succ, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp (strandPerm (β.take L).reduceOption) (C.way q L)]
    rfl

/-- **The ways of all strands together** are the way along the knot. -/
theorem IsAxisTriple.snd_prod_round (h : IsAxisTriple N C β q T) {L : ℕ} (hL : L * q = 2 * m) :
    (∏ i, C.round β q L i).2 = ofAdd (1, β.exponent) := by
  rw [prod_round, hL, ← h.prod_passage, Prod.snd_prod]
  exact Finset.prod_congr rfl fun s _ => Prod.snd_prod

/-- **Values along the whole knot** that are given by a frame. -/
theorem IsAxisTriple.exists_ringHom (h : IsAxisTriple N C β q T) (hX : T.HasSigns N q X Y)
    (hq : 0 < q) (hm : 3 * q + 1 < 2 * m) {L : ℕ} (hL : L * q = 2 * m) (hβ : β.length ≤ L)
    (hμ : IsPairing μ) (hτ' : τ' (ofAdd (0, -1)) = -τ (ofAdd (0, -1)))
    {F F' : (Fin n → H) × (Fin n → H')}
    (hF' : F' = scaleFrame (signed τ) (C.round β q L) (moveWord τ' μ β.reduceOption F))
    (hd : ∀ i, μ (F.1 i) (F.2 i) = 1 + τ (ofAdd (0, 1)))
    (hF : ∀ i j, μ (F'.1 i) (F'.2 j) = μ (F.1 i) (F.2 j)) :
    ∃ φ : ChordAlgebra A₀ →+* S, (∀ γ, φ (classElement γ) = τ γ) ∧
      (∀ x, φ (T.pure (N.pure (.inl x))) = 0) ∧
      ∀ p, φ (wordElement (chordLetter (N.short (0, p)))) =
        (Y 0 p * X 0 p.1.2 : ℤ) • μ (F.1 p.1.1) (F.2 p.1.2) := by
  obtain ⟨G, hG, hG'⟩ := exists_seq (L := L) (R := fun r F F' => F = scaleFrame (signed τ)
    (C.way q r) ((β.getD r none).elim F' fun g => moveLetter τ' μ g F')) (fun r _ F' => ⟨_, rfl⟩) F
  have h1 : G 0 = F' := by
    rw [hμ.eq_scaleFrame_moveWord (commute_signed hτ') hG', hG, List.take_of_length_le hβ, hF']
    rfl
  have hr {r : ℕ} (h : r < L) : (r + 1) * q ≤ 2 * m := hL ▸ Nat.mul_le_mul_right q h
  have h2 (k : ℕ) (hk : k ≤ L) :
      ∀ i, μ ((G (L - k)).1 i) ((G (L - k)).2 i) = 1 + τ (ofAdd (0, 1)) := by
    induction k with
    | zero => simpa [hG] using hd
    | succ k ih =>
      have h3 := hG' (L - (k + 1)) (by omega)
      rw [show L - (k + 1) + 1 = L - k by omega] at h3
      exact (h.exists_block hX hq hm (hr (by omega)) hμ hτ' h3 (ih (by omega))).1
  have h3 (r : ℕ) (hrL : r < L) := (h.exists_block hX hq hm (hr hrL) hμ hτ' (hG' r hrL) (by
    have h3 := h2 (L - (r + 1)) (by omega)
    rwa [show L - (L - (r + 1)) = r + 1 by omega] at h3)).2
  have : Nonempty (ChordAlgebra A₀ →+* S) := ⟨(exists_ringHom_letters τ 0).choose⟩
  choose! ψ h4 h5 h6 h7 using h3
  obtain ⟨φ, h8, h9⟩ := exists_ringHom_letters τ fun a => ψ ((N.short.symm a).1.val / q)
    (wordElement (chordLetter a))
  have : NeZero (2 * m) := ⟨by omega⟩
  have h10 (r l : ℕ) (hrL : r < L) (hl : l < q) (p) :
      φ (wordElement (chordLetter (N.short (slice m q r l, p)))) =
        ψ r (wordElement (chordLetter (N.short (slice m q r l, p)))) := by
    rw [h9, N.short.symm_apply_apply, val_slice_div hl (hr hrL)]
  have h11 (r : ℕ) (hr : r ≤ L) (p) : φ (wordElement (chordLetter (N.short (slice m q r 0, p)))) =
      (Y (slice m q r 0) p * X (slice m q r 0) p.1.2 : ℤ) • μ ((G r).1 p.1.1) ((G r).2 p.1.2) := by
    rcases hr.lt_or_eq with hr | rfl
    · rw [h10 r 0 hr hq, h6 r hr]
    · have h12 : slice m q r 0 = slice m q 0 0 := by simp [slice, hL]
      have h13 : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h] at hL; omega
      rw [h12, h10 0 0 h13 hq, h6 0 h13, h1, hG, hF]
  refine ⟨φ, h8, fun ⟨s, p⟩ => ?_, fun p => ?_⟩
  · have h12 : s.val / q < L :=
      Nat.div_lt_of_lt_mul (s.val_lt.trans_eq (hL.symm.trans (mul_comm ..)))
    have h13 : s.val % q < q := Nat.mod_lt _ hq
    have h14 : slice m q (s.val / q) (s.val % q) = s := by
      rw [slice, Nat.div_add_mod', ZMod.natCast_zmod_val]
    rw [← h14, h.map_pure_eq (φ := ψ (s.val / q)) (fun γ => by rw [h8, h4 _ h12])
      (fun p => h10 _ _ h12 h13 p) (fun p => ?_), h5 _ h12 _ h13]
    rw [← slice_succ]
    rcases (Nat.succ_le_of_lt h13).lt_or_eq with h15 | h15
    · exact h10 _ _ h12 h15 p
    · have h16 : slice m q (s.val / q) q = slice m q (s.val / q + 1) 0 := by
        simp [slice, add_one_mul]
      rw [← Nat.succ_eq_add_one, h15, h7 _ h12, h16, h11 _ h12]
  · simpa [slice, hL, hG] using h11 L le_rfl p

end KnotContact.Thin

end
