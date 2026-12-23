/-
Values of the short chords of a thin knot that solve the relations near a slice.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisTriple
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Steps

/-!
# Solving the relations of short chords

The relations of the short chords of a step are triangular in those of the slice before it, and in
those of the slice after it.  So the values of the short chords of one slice may be given, and those
of the slices near it follow.

## Main results

* `KnotContact.Thin.exists_ringHom_letters`: maps with given values on the classes and the letters.
* `KnotContact.Thin.IsAxisTriple.exists_near`: values that solve the relations near a slice.
* `KnotContact.Thin.IsAxisTriple.map_letter_mem`: a ring with the short chords of a slice has those
  of the next one.
-/

open NgDGA Set

noncomputable section

namespace KnotContact.Thin

variable {A₀ P S : Type} [Ring S]

/-- A map of the free algebra with given values on the classes of the torus and on the letters. -/
theorem exists_ringHom_letters (τ : Multiplicative (ℤ × ℤ) →* S) (f : A₀ → S) :
    ∃ φ : ChordAlgebra A₀ →+* S, (∀ γ, φ (classElement γ) = τ γ) ∧
      ∀ a, φ (wordElement (chordLetter a)) = f a := by
  refine ⟨(MonoidAlgebra.lift ℤ S _ (Monoid.Coprod.lift τ (FreeMonoid.lift f))).toRingHom,
    fun γ => ?_, fun a => ?_⟩
  · refine (MonoidAlgebra.lift_of _ _).trans ?_
    simp
  · refine (MonoidAlgebra.lift_of _ _).trans ?_
    simp [chordLetter]

/-- The values of the classes of the torus. -/
def classes (φ : ChordAlgebra A₀ →+* S) : Multiplicative (ℤ × ℤ) →* S :=
  φ.toMonoidHom.comp ((MonoidAlgebra.of ℤ (ChordWord A₀)).comp Monoid.Coprod.inl)

theorem map_eq_zero_of_mem_span {φ : ChordAlgebra A₀ →+* S} {I : Set (ChordAlgebra A₀)}
    (hI : ∀ z ∈ I, φ z = 0) {z : ChordAlgebra A₀} (hz : z ∈ TwoSidedIdeal.span I) : φ z = 0 :=
  (TwoSidedIdeal.mem_ker (f := φ)).1
    (TwoSidedIdeal.span_le.2 (fun z hz => (TwoSidedIdeal.mem_ker (f := φ)).2 (hI z hz)) hz)

theorem classElement_mul (γ δ : Multiplicative (ℤ × ℤ)) :
    (classElement (γ * δ) : ChordAlgebra A₀) = classElement γ * classElement δ := by
  simp only [classElement, wordElement, map_mul]

theorem classElement_one : (classElement 1 : ChordAlgebra A₀) = 1 := by
  simp only [classElement, wordElement, map_one]

theorem isUnit_classElement (γ : Multiplicative (ℤ × ℤ)) :
    IsUnit (classElement γ : ChordAlgebra A₀) :=
  (Group.isUnit γ).map ((MonoidAlgebra.of ℤ (ChordWord A₀)).comp Monoid.Coprod.inl)

/-- Relations that are triangular in the letters `e p` have a solution for them. -/
theorem exists_solution [Finite P] {e : P → A₀} (he : Function.Injective e)
    {y : P → ChordAlgebra A₀} {rank : P → ℕ} (hy : ∀ p, ∃ (x : ℤˣ) (γ γ' : Multiplicative (ℤ × ℤ)),
      y p - (x : ℤ) • (classElement γ * wordElement (chordLetter (e p)) * classElement γ') ∈
        Subring.closure (range classElement ∪
          {z | ∃ a, (∀ r, a = e r → rank r < rank p) ∧ z = wordElement (chordLetter a)}))
    (φ : ChordAlgebra A₀ →+* S) :
    ∃ φ' : ChordAlgebra A₀ →+* S, (∀ γ, φ' (classElement γ) = φ (classElement γ)) ∧
      (∀ a ∉ range e, φ' (wordElement (chordLetter a)) = φ (wordElement (chordLetter a))) ∧
      ∀ p, φ' (y p) = 0 := by
  have hinv (ψ : ChordAlgebra A₀ →+* S) (γ : Multiplicative (ℤ × ℤ)) :
      ψ (classElement γ) * ψ (classElement γ⁻¹) = 1 ∧
        ψ (classElement γ⁻¹) * ψ (classElement γ) = 1 := by
    simp only [← map_mul, ← classElement_mul, mul_inv_cancel, inv_mul_cancel, classElement_one,
      map_one, and_self]
  choose x γ γ' hx using hy
  have key (k : ℕ) : ∃ φ' : ChordAlgebra A₀ →+* S, (∀ γ, φ' (classElement γ) = φ (classElement γ)) ∧
      (∀ a ∉ range e, φ' (wordElement (chordLetter a)) = φ (wordElement (chordLetter a))) ∧
      ∀ p, rank p < k → φ' (y p) = 0 := by
    induction k with
    | zero => exact ⟨φ, fun _ => rfl, fun _ _ => rfl, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨φ₁, h1, h2, h3⟩ := ih
      obtain ⟨φ₂, h4, h5⟩ := exists_ringHom_letters (classes φ₁)
        fun a => φ₁ (wordElement (chordLetter a)) - Function.extend e (fun p =>
          if rank p = k then (x p : ℤ) • (φ₁ (classElement (γ p)⁻¹) * φ₁ (y p) *
            φ₁ (classElement (γ' p)⁻¹)) else 0) 0 a
      replace h4 (γ) : φ₂ (classElement γ) = φ₁ (classElement γ) := h4 γ
      have h6 (p : P) (hp : rank p ≤ k) (z) (hz : z ∈ Subring.closure (range classElement ∪
          {z | ∃ a, (∀ r, a = e r → rank r < rank p) ∧ z = wordElement (chordLetter a)})) :
          φ₂ z = φ₁ z := by
        refine RingHom.eqOn_set_closure (f := φ₂) (g := φ₁) ?_ hz
        rintro _ (⟨γ, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact h4 γ
        · rw [h5, sub_eq_self]
          by_cases hr : ∃ r, e r = a
          · obtain ⟨r, rfl⟩ := hr
            rw [he.extend_apply, if_neg (by have := ha r rfl; omega)]
          · exact Function.extend_apply' _ _ _ hr
      refine ⟨φ₂, fun γ => (h4 γ).trans (h1 γ), fun a ha => ?_, fun p hp => ?_⟩
      · rw [h5, Function.extend_apply' _ _ _ ha, Pi.zero_apply, sub_zero, h2 a ha]
      · have h7 := h6 p (by omega) _ (hx p)
        rw [map_sub, map_sub, map_zsmul, map_zsmul, map_mul, map_mul, map_mul, map_mul, h4, h4, h5,
          he.extend_apply] at h7
        rcases (Nat.lt_succ_iff.1 hp).lt_or_eq with hp | hp
        · rw [if_neg hp.ne, sub_zero, h3 p hp] at h7
          exact sub_left_injective h7
        · have h8 : (x p : ℤ) • (φ₁ (classElement (γ p)) * ((x p : ℤ) •
              (φ₁ (classElement (γ p)⁻¹) * φ₁ (y p) * φ₁ (classElement (γ' p)⁻¹))) *
                φ₁ (classElement (γ' p))) = φ₁ (y p) := by
            rw [mul_smul_comm, smul_mul_assoc, zsmul_zsmul_self, mul_assoc, mul_assoc,
              (hinv φ₁ (γ' p)).2, mul_one, ← mul_assoc, (hinv φ₁ (γ p)).1, one_mul]
          rwa [if_pos hp, mul_sub, sub_mul, smul_sub, h8, sub_sub_eq_add_sub, sub_left_inj,
            add_eq_right] at h7
  have := Fintype.ofFinite P
  obtain ⟨φ', h1, h2, h3⟩ := key (Finset.univ.sup rank + 1)
  exact ⟨φ', h1, h2, fun p => h3 p (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ p)))⟩

section Near

variable {n m q : ℕ} {A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}

/-- The short chord `p` at the narrow slice before the step `s`, or after it. -/
def AxisNames.shortName (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (β : Blocks n) (q : ℕ)
    (s : ZMod (2 * m)) (p : OffDiag (Fin n)) : Bool → A₀
  | false => N.short (s, p)
  | true => N.short (s + 1, pairMap (β.renumber q s) p)

theorem exists_shortAt_eq (s : ZMod (2 * m)) (p : OffDiag (Fin n)) (b : Bool) :
    ∃ γ γ' : Multiplicative (ℤ × ℤ), N.shortAt C β q s p b =
      classElement γ * wordElement (chordLetter (N.shortName β q s p b)) * classElement γ' := by
  cases b
  · exact ⟨1, 1, by rw [classElement_one, one_mul, mul_one]; rfl⟩
  · exact ⟨_, _, rfl⟩

theorem shortName_injective (s : ZMod (2 * m)) (b : Bool) :
    Function.Injective fun p => N.shortName β q s p b := by
  intro p p' h
  cases b
  · exact (Prod.ext_iff.1 (N.short.injective h)).2
  · have h1 := (Prod.ext_iff.1 (N.short.injective h)).2
    exact Function.LeftInverse.injective (g := pairMap (β.renumber q s).symm)
      (fun x => congrFun (pairMap_symm_comp _) x) h1

/-- A short chord is given by its relations, from those on the other side. -/
theorem IsAxisTriple.exists_solve (h : IsAxisTriple N C β q T) (φ : ChordAlgebra A₀ →+* S)
    (s : ZMod (2 * m)) (b : Bool) :
    ∃ φ' : ChordAlgebra A₀ →+* S, (∀ γ, φ' (classElement γ) = φ (classElement γ)) ∧
      (∀ x : ZMod (2 * m) × OffDiag (Fin n), x.1 ≠ (bif b then s + 1 else s) →
        φ' (wordElement (chordLetter (N.short x))) = φ (wordElement (chordLetter (N.short x)))) ∧
      ∀ p, φ' (T.pure (N.pure (.inl (s, p)))) = 0 := by
  obtain ⟨rank, hr⟩ := h.short s
  obtain ⟨φ', h1, h2, h3⟩ := exists_solution (shortName_injective (N := N) (β := β) (q := q) s b)
    (y := fun p => T.pure (N.pure (.inl (s, p)))) (rank := rank) (fun p => by
      obtain ⟨x, γ, γ', hx⟩ := hr p
      set K := Subring.closure (range classElement ∪ {z | ∃ a, (∀ r, a = N.shortName β q s r b →
        rank r < rank p) ∧ z = wordElement (chordLetter a)})
      have hc (γ) : classElement γ ∈ K := Subring.subset_closure (.inl ⟨γ, rfl⟩)
      have hK (r b') (hrb : b' = b → rank r < rank p) : N.shortAt C β q s r b' ∈ K := by
        obtain ⟨u, v, huv⟩ := exists_shortAt_eq (N := N) (C := C) (β := β) (q := q) s r b'
        refine huv ▸ mul_mem (mul_mem (hc u)
          (Subring.subset_closure (.inr ⟨_, fun r' hr' => ?_, rfl⟩))) (hc v)
        by_cases hb : b' = b
        · subst hb
          exact shortName_injective s b' hr' ▸ hrb rfl
        · have := ZMod.nontrivial_iff.2 (show 2 * m ≠ 1 by omega)
          cases b <;> cases b' <;> simp [AxisNames.shortName] at hr' hb
      obtain ⟨u, v, huv⟩ := exists_shortAt_eq (N := N) (C := C) (β := β) (q := q) s p b
      refine ⟨x b, γ b * u, v * γ' b, ?_⟩
      have h1 : Subring.closure (range classElement ∪ {z | ∃ r b, rank r < rank p ∧
          z = N.shortAt C β q s r b}) ≤ K := Subring.closure_le.2 <| union_subset
        (fun z hz => Subring.subset_closure (.inl hz)) (by
          rintro _ ⟨r, b', hrp, rfl⟩
          exact hK r b' fun _ => hrp)
      have h2 := add_mem (h1 hx) (zsmul_mem (mul_mem (mul_mem (hc (γ !b)) (hK p (!b) (by simp)))
        (hc (γ' !b))) (x !b))
      convert h2 using 1
      rw [classElement_mul, classElement_mul, ← mul_assoc (_ * _), mul_assoc (classElement (γ b)),
        mul_assoc (classElement (γ b)), ← huv]
      cases b <;> rw [Fintype.sum_bool] <;> simp only [Bool.not_true, Bool.not_false] <;> abel) φ
  refine ⟨φ', h1, fun x hx => h2 _ ?_, h3⟩
  rintro ⟨p, hp⟩
  cases b
  · exact hx (congrArg Prod.fst (N.short.injective hp)).symm
  · exact hx (congrArg Prod.fst (N.short.injective hp)).symm

/-- The relations of the short chords of a step have letters of the slices next to it. -/
theorem IsAxisTriple.map_pure_eq (h : IsAxisTriple N C β q T) {φ φ' : ChordAlgebra A₀ →+* S}
    (h0 : ∀ γ, φ' (classElement γ) = φ (classElement γ)) {s : ZMod (2 * m)}
    (h1 : ∀ r, φ' (wordElement (chordLetter (N.short (s, r)))) =
      φ (wordElement (chordLetter (N.short (s, r)))))
    (h2 : ∀ r, φ' (wordElement (chordLetter (N.short (s + 1, r)))) =
      φ (wordElement (chordLetter (N.short (s + 1, r))))) (p : OffDiag (Fin n)) :
    φ' (T.pure (N.pure (.inl (s, p)))) = φ (T.pure (N.pure (.inl (s, p)))) := by
  obtain ⟨rank, hr⟩ := h.short s
  obtain ⟨x, γ, γ', hx⟩ := hr p
  have h3 (r b) : φ' (N.shortAt C β q s r b) = φ (N.shortAt C β q s r b) := by
    obtain ⟨u, v, huv⟩ := exists_shortAt_eq (N := N) (C := C) (β := β) (q := q) s r b
    rw [huv, map_mul, map_mul, map_mul, map_mul, h0, h0]
    cases b
    · exact congrArg (_ * · * _) (h1 r)
    · exact congrArg (_ * · * _) (h2 _)
  have h4 := RingHom.eqOn_set_closure (f := φ') (g := φ) (by
    rintro _ (⟨γ, rfl⟩ | ⟨r, b, -, rfl⟩)
    · exact h0 γ
    · exact h3 r b) hx
  simpa only [map_sub, map_sum, map_zsmul, map_mul, h0, h3, sub_left_inj] using h4

/-- Some relations of the short chords may be solved one after the other. -/
private theorem IsAxisTriple.exists_solve_list (h : IsAxisTriple N C β q T)
    (φ : ChordAlgebra A₀ →+* S) (σ : ℕ → ZMod (2 * m) × Bool) (l : ℕ)
    (hσ : ∀ i j, i < j → j < l → (bif (σ j).2 then (σ j).1 + 1 else (σ j).1) ≠ (σ i).1 ∧
      (bif (σ j).2 then (σ j).1 + 1 else (σ j).1) ≠ (σ i).1 + 1) :
    ∃ φ' : ChordAlgebra A₀ →+* S, (∀ γ, φ' (classElement γ) = φ (classElement γ)) ∧
      (∀ x : ZMod (2 * m) × OffDiag (Fin n),
        (∀ i < l, x.1 ≠ (bif (σ i).2 then (σ i).1 + 1 else (σ i).1)) →
        φ' (wordElement (chordLetter (N.short x))) = φ (wordElement (chordLetter (N.short x)))) ∧
      ∀ i < l, ∀ p, φ' (T.pure (N.pure (.inl ((σ i).1, p)))) = 0 := by
  induction l with
  | zero => exact ⟨φ, fun _ => rfl, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ l ih =>
    obtain ⟨φ₁, h1, h2, h3⟩ := ih fun i j hij hj => hσ i j hij (by omega)
    obtain ⟨φ₂, h4, h5, h6⟩ := h.exists_solve φ₁ (σ l).1 (σ l).2
    refine ⟨φ₂, fun γ => (h4 γ).trans (h1 γ), fun x hx => (h5 x (hx l (by omega))).trans
      (h2 x fun i hi => hx i (by omega)), fun i hi p => ?_⟩
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
    · rw [h.map_pure_eq h4 (fun r => h5 _ (hσ i l hi (by omega)).1.symm)
        (fun r => h5 _ (hσ i l hi (by omega)).2.symm), h3 i hi]
    · exact h6 p

theorem add_intCast_ne {s : ZMod (2 * m)} {d d' : ℤ} (h : d ≠ d') (h' : |d - d'| < 2 * m) :
    s + d ≠ s + d' := by
  intro h1
  have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (add_left_cancel h1)
  have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_sub_comm]; exact_mod_cast h')
  omega

/-- **The relations near a slice have a solution** with given values of its short chords. -/
theorem IsAxisTriple.exists_near (h : IsAxisTriple N C β q T) (φ : ChordAlgebra A₀ →+* S)
    (s : ZMod (2 * m)) {a b : ℕ} (hab : a + b < 2 * m) :
    ∃ φ' : ChordAlgebra A₀ →+* S, (∀ γ, φ' (classElement γ) = φ (classElement γ)) ∧
      (∀ p, φ' (wordElement (chordLetter (N.short (s, p)))) =
        φ (wordElement (chordLetter (N.short (s, p))))) ∧
      ∀ d : ℤ, -a ≤ d → d < b → ∀ p, φ' (T.pure (N.pure (.inl (s + d, p)))) = 0 := by
  let d (i : ℕ) : ℤ := if i < b then i else b - 1 - i
  let e (i : ℕ) : ℤ := if i < b then i + 1 else b - 1 - i
  have he (i : ℕ) : (bif decide (i < b) then s + d i + 1 else s + d i) = s + e i := by
    by_cases hi : i < b <;> simp [d, e, hi, add_assoc]
  obtain ⟨φ', h1, h2, h3⟩ := h.exists_solve_list φ (fun i => (s + d i, decide (i < b))) (a + b)
    fun i j hij hj => by
      rw [he, add_assoc, ← Int.cast_one, ← Int.cast_add]
      constructor <;> refine add_intCast_ne ?_ ?_ <;> simp only [d, e] <;> split_ifs <;>
        first | omega | (rw [abs_lt]; omega)
  refine ⟨φ', h1, fun p => h2 _ fun i hi => ?_, fun k hk hk' p => ?_⟩
  · rw [he]
    conv_lhs => rw [← add_zero s, ← Int.cast_zero]
    refine add_intCast_ne ?_ ?_ <;> simp only [e] <;> split_ifs <;>
      first | omega | (rw [abs_lt]; omega)
  · rcases le_or_gt 0 k with h0 | h0
    · have := h3 k.toNat (by omega) p
      simpa [d, show k.toNat < b by omega, h0] using this
    · have := h3 (b - 1 - k).toNat (by omega) p
      have h4 : d (b - 1 - k).toNat = k := by
        simp only [d]
        rw [if_neg (by omega)]
        omega
      rwa [h4] at this

/-- A subring with the short chords of a slice has those of the next one. -/
theorem IsAxisTriple.map_letter_mem (h : IsAxisTriple N C β q T) {φ : ChordAlgebra A₀ →+* S}
    {s : ZMod (2 * m)} {K : Subring S} (hK : ∀ γ, φ (classElement γ) ∈ K)
    (h0 : ∀ p, φ (T.pure (N.pure (.inl (s, p)))) ∈ K)
    (h1 : ∀ p, φ (wordElement (chordLetter (N.short (s, p)))) ∈ K) (p : OffDiag (Fin n)) :
    φ (wordElement (chordLetter (N.short (s + 1, p)))) ∈ K := by
  obtain ⟨rank, hr⟩ := h.short s
  have hinv (γ) {x : S} : φ (classElement γ) * x ∈ K ↔ x ∈ K := by
    refine ⟨fun hx => ?_, mul_mem (hK γ)⟩
    have h2 := mul_mem (hK γ⁻¹) hx
    rwa [← mul_assoc, ← map_mul, ← classElement_mul, inv_mul_cancel, classElement_one, map_one,
      one_mul] at h2
  have hinv' (γ) {x : S} : x * φ (classElement γ) ∈ K ↔ x ∈ K := by
    refine ⟨fun hx => ?_, fun hx => mul_mem hx (hK γ)⟩
    have h2 := mul_mem hx (hK γ⁻¹)
    rwa [mul_assoc, ← map_mul, ← classElement_mul, mul_inv_cancel, classElement_one, map_one,
      mul_one] at h2
  have key (k : ℕ) (r) (hk : rank r = k) (b) : φ (N.shortAt C β q s r b) ∈ K := by
    induction k using Nat.strong_induction_on generalizing r b with
    | _ k ih =>
    subst hk
    obtain ⟨x, γ, γ', hx⟩ := hr r
    have h5 := Subring.closure_le (t := K.comap φ) |>.2 (by
      rintro _ (⟨δ, rfl⟩ | ⟨r', b', hr', rfl⟩)
      · exact hK δ
      · exact ih _ hr' r' rfl b') hx
    have h6 : φ (N.shortAt C β q s r false) ∈ K := h1 r
    have h7 := sub_mem (sub_mem (h0 r) h5) (zsmul_mem (mul_mem (mul_mem (hK (γ false)) h6)
      (hK (γ' false))) (x false))
    simp only [map_sub, sub_sub_cancel, Fintype.sum_bool, map_add, map_zsmul, map_mul,
      add_sub_cancel_right] at h7
    cases b
    · exact h6
    · have h8 := zsmul_mem h7 (x true)
      rwa [zsmul_zsmul_self, hinv', hinv] at h8
  obtain ⟨r, rfl⟩ : ∃ r, pairMap (β.renumber q s) r = p :=
    ⟨_, congrFun (pairMap_symm_comp (β.renumber q s).symm) p⟩
  have h5 := key _ r rfl true
  rwa [AxisNames.shortAt, map_mul, map_mul, hinv', hinv] at h5

/-- If the short chords of a slice are zero, so are those of the next one. -/
theorem IsAxisTriple.map_letter_eq_zero (h : IsAxisTriple N C β q T) {φ : ChordAlgebra A₀ →+* S}
    {s : ZMod (2 * m)} (h0 : ∀ p, φ (T.pure (N.pure (.inl (s, p)))) = 0)
    (h1 : ∀ p, φ (wordElement (chordLetter (N.short (s, p)))) = 0) (p : OffDiag (Fin n)) :
    φ (wordElement (chordLetter (N.short (s + 1, p)))) = 0 := by
  obtain ⟨φ₀, h2, h3⟩ := exists_ringHom_letters (classes φ) (0 : A₀ → S)
  have h4 (p) := map_eq_zero_of_mem_span (φ := φ₀) (by rintro _ ⟨a, rfl⟩; exact h3 a)
    (h.short_mem s p)
  exact (h.map_letter_mem (φ := φ.prod φ₀) (K := (RingHom.fst S S).eqLocus (RingHom.snd S S))
    (fun γ => (h2 γ).symm) (fun p => (h0 p).trans (h4 p).symm) (fun p => (h1 p).trans (h3 _).symm)
      p).trans (h3 _)

end Near

end KnotContact.Thin

end
