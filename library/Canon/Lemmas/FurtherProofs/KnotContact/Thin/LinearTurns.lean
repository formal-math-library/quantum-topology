/-
The half turns with one letter change by the crossings of the strands.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Totals
import Mathlib.Data.List.ReduceOption

/-!
# Half turns with one letter

The half turns over the strands at rest are flat: they change by the discs at the ends of the half
circle when it moves on by one step.  Once round the knot they come back, so the numbers of those
with one letter differ by the discs over the crossings of the two strands of the letter.

## Main results

* `KnotContact.Thin.IsThin.turn_sub`

## Implementation notes

The slices are numbered by natural numbers, from the slice `m - 1` on for one turn and a half.  All
words are evaluated in dual numbers: at each slice one cord has a multiple of `ε` as its value, the
cord of the two given strands, and the boundaries of the wide slices vanish.
-/

open scoped DualNumber

noncomputable section

namespace KnotContact.Thin

open Braid NgDGA

variable {n m : ℕ}

namespace Blocks

variable (β : Blocks n)

/-- The permutation of the strands after one more block. -/
private theorem slot_succ (j : ℕ) : β.slot (j + 1) =
    ((β.getD j none).elim 1 fun g => BraidGroup.adjSwap n g.1) * β.slot j := by
  rw [slot, slot, List.take_add_one, List.reduceOption_append, strandPerm_append,
    List.getD_eq_getElem?_getD]
  congr 1
  rcases β[j]? with _ | _ | g <;> simp [List.reduceOption]

/-- The factor of a cord after one more block. -/
private theorem factor_succ (x : ℕ → Fin (n - 1) × Bool → OffDiag (Fin n) → ℤ)
    (p : OffDiag (Fin n)) (j : ℕ) : β.factor x p (j + 1) = β.factor x p j *
      (β.getD j none).elim 1 fun g => x j g (pairMap (β.slot j) p) :=
  Finset.prod_range_succ ..

variable {β} in
/-- The strands rest from the last block on. -/
private theorem rest (h1 : β.getD (β.length - 1) none = none)
    (x : ℕ → Fin (n - 1) × Bool → OffDiag (Fin n) → ℤ) (p : OffDiag (Fin n)) {j : ℕ}
    (hj : β.length - 1 ≤ j) : β.getD j none = none ∧ β.slot j = β.slot β.length ∧
      β.factor x p j = β.factor x p β.length := by
  have h (j : ℕ) (hj : β.length - 1 ≤ j) : β.getD j none = none := by
    rcases hj.eq_or_lt with rfl | hj
    · exact h1
    · exact List.getD_eq_default _ _ (by omega)
  have h2 (j : ℕ) (hj : β.length - 1 ≤ j) : β.slot j = β.slot (β.length - 1) ∧
      β.factor x p j = β.factor x p (β.length - 1) := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ j hj ih =>
      rw [slot_succ, factor_succ, h j hj]
      exact ⟨(one_mul _).trans ih.1, (mul_one _).trans ih.2⟩
  have h3 := h2 β.length (Nat.sub_le _ _)
  exact ⟨h j hj, (h2 j hj).1.trans h3.1.symm, (h2 j hj).2.trans h3.2.symm⟩

end Blocks

namespace StepCounts

variable (D : StepCounts n) (q : ℕ) (β : Blocks n) (p : OffDiag (Fin n))

/-- The multiple of the cord `p` after `t` steps. -/
private def multipleAt (t : ℕ) : ℤ :=
  β.factor (fun k g p => D.multiple q k g p q) p (t / q) * (β.getD (t / q) none).elim 1 fun g =>
    D.multiple q (t / q) g (pairMap (β.slot (t / q)) p) (t % q)

variable {D q β p}

/-- The multiples inside a block and at its end. -/
private theorem multipleAt_add {j r : ℕ} (hr : r ≤ q) (hq : 0 < q) :
    D.multipleAt q β p (j * q + r) = β.factor (fun k g p => D.multiple q k g p q) p j *
      (β.getD j none).elim 1 fun g => D.multiple q j g (pairMap (β.slot j) p) r := by
  rcases hr.lt_or_eq with h | rfl
  · rw [multipleAt, Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt h, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · rw [multipleAt, ← Nat.succ_mul, Nat.mul_div_cancel _ hq, Nat.mul_mod_left, β.factor_succ]
    rcases β.getD (j + 1) none <;> simp [multiple]

/-- The multiple after one more step. -/
private theorem multipleAt_succ (hq : 0 < q) (t : ℕ) :
    D.multipleAt q β p (t + 1) = (β.getD (t / q) none).elim (D.multipleAt q β p t) fun g =>
      -(D.strip t g (pairMap (β.slot (t / q)) p) false *
        D.strip t g (pairMap (β.slot (t / q)) p) true * D.multipleAt q β p t) := by
  have h : t / q * q + t % q = t := by rw [mul_comm]; exact Nat.div_add_mod t q
  have h1 := multipleAt_add (D := D) (β := β) (p := p) (j := t / q) (Nat.mod_lt t hq).le hq
  have h2 := multipleAt_add (D := D) (β := β) (p := p) (j := t / q) (Nat.mod_lt t hq) hq
  rw [h] at h1
  rw [Nat.succ_eq_add_one, ← add_assoc, h] at h2
  rw [h1, h2]
  rcases β.getD (t / q) none with _ | g
  · rfl
  · simp only [Option.elim_some, multiple, h]
    ring

/-- A step multiplies small cords by units. -/
theorem IsUnital.lift_short {N : ℤ} (hD : D.IsUnital N) (k : ℕ)
    (g : Fin (n - 1) × Bool) (p : OffDiag (Fin n)) :
    ∃ x y : ℤˣ, D.strip k g p false = x ∧ D.strip k g p true = y ∧
      ∀ f : OffDiag (Fin n) × Bool → ℤ, FreeAlgebra.lift ℤ (fun a => f a • (ε : ℤ[ε]))
        (D.short k g p) = (x * f (p, false) + y * f (p, true)) • ε := by
  obtain ⟨rank, h⟩ := hD.short k g
  obtain ⟨x, y, h⟩ := h p
  have key (f : OffDiag (Fin n) × Bool → ℤ) : FreeAlgebra.lift ℤ (fun a => f a • (ε : ℤ[ε]))
      (D.short k g p) = (x * f (p, false) + y * f (p, true)) • ε := by
    have h0 : FreeAlgebra.lift ℤ (fun a => f a • (ε : ℤ[ε])) (D.short k g p -
        ((x : ℤ) • FreeAlgebra.ι ℤ (p, false) + (y : ℤ) • FreeAlgebra.ι ℤ (p, true))) = 0 := by
      generalize D.short k g p - _ = z at h
      induction h using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨_ | ⟨a, _ | ⟨b, w⟩⟩, hw, -, rfl⟩ := hz
        · simp at hw
        · simp at hw
        · rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul, map_mul,
            FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, ← mul_assoc, smul_mul_smul_comm,
            DualNumber.eps_mul_eps, smul_zero, zero_mul]
      | zero => exact map_zero _
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul r a _ ha => rw [map_smul, ha, smul_zero]
    rw [map_sub, sub_eq_zero] at h0
    rw [h0]
    simp [add_smul, mul_smul]
  have hs (u : Bool) : D.strip k g p u = (((x * (Pi.single (p, u) 1 : OffDiag (Fin n) × Bool → ℤ)
      (p, false) + y * (Pi.single (p, u) 1 : OffDiag (Fin n) × Bool → ℤ) (p, true)) •
        (ε : ℤ[ε]))).snd := by
    rw [← key, strip]
    congr 4
    ext a <;> by_cases ha : a = (p, u) <;> simp [ha]
  exact ⟨x, y, by simp [hs], by simp [hs], key⟩

end StepCounts

section Step

variable {β : Blocks n} {q : ℕ} (hq : 0 < q) (h0 : β.getD 0 none = none)
  (h1 : β.getD (β.length - 1) none = none) (hm : m = β.length * q)

include hq h0 h1 hm

/-- The letters of the steps over one turn, which begins where the strands rest. -/
private theorem letter_natCast {i : ℕ} (hi : m ≤ i + 1) (hi' : i ≤ 4 * m) :
    (β.letter q (i : ZMod (2 * m)) = none ∧ β.getD ((i - 2 * m) / q) none = none) ∨
      (β.letter q (i : ZMod (2 * m)) = β.getD ((i - 2 * m) / q) none ∧ 2 * m ≤ i ∧
        (i : ZMod (2 * m)).val = i - 2 * m) := by
  rw [Blocks.letter, ZMod.val_natCast]
  have hlen {j : ℕ} (hj : β.length ≤ j) : β.getD j none = none :=
    List.getD_eq_default _ _ hj
  rcases lt_or_ge i (2 * m) with h | h
  · refine .inl ⟨?_, by rw [Nat.sub_eq_zero_of_le h.le, Nat.zero_div, h0]⟩
    rw [Nat.mod_eq_of_lt h]
    rcases lt_or_ge i m with h' | h'
    · have hβ : β.length ≠ 0 := fun h2 => by rw [hm, h2, zero_mul] at h'; omega
      rw [show i / q = β.length - 1 from Nat.div_eq_of_lt_le (by rw [Nat.sub_one_mul]; omega)
        (by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hβ), ← hm]), h1]
    · exact hlen ((Nat.le_div_iff_mul_le hq).2 (hm ▸ h'))
  · rcases hi'.lt_or_eq with h' | rfl
    · have : i % (2 * m) = i - 2 * m := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      rw [this]
      exact .inr ⟨rfl, h, rfl⟩
    · refine .inl ⟨?_, hlen ((Nat.le_div_iff_mul_le hq).2 (by omega))⟩
      rw [show 4 * m = 2 * m * 2 by ring, Nat.mul_mod_right, Nat.zero_div, h0]

/-- The strands and the multiples of their cords after one more step. -/
private theorem step (D : StepCounts n) (p : OffDiag (Fin n)) {i : ℕ} (hi : m ≤ i + 1)
    (hi' : i ≤ 4 * m) :
    β.slot ((i + 1 - 2 * m) / q) =
        β.renumber q (i : ZMod (2 * m)) * β.slot ((i - 2 * m) / q) ∧
      ((β.letter q (i : ZMod (2 * m)) = none ∧ β.renumber q (i : ZMod (2 * m)) = 1 ∧
        D.multipleAt q β p (i + 1 - 2 * m) = D.multipleAt q β p (i - 2 * m)) ∨
      ∃ g, β.letter q (i : ZMod (2 * m)) = some g ∧ (i : ZMod (2 * m)).val = i - 2 * m ∧
        D.multipleAt q β p (i + 1 - 2 * m) =
          -(D.strip (i - 2 * m) g (pairMap (β.slot ((i - 2 * m) / q)) p) false *
            D.strip (i - 2 * m) g (pairMap (β.slot ((i - 2 * m) / q)) p) true *
            D.multipleAt q β p (i - 2 * m))) := by
  have h2 := D.multipleAt_succ (β := β) (p := p) hq (i - 2 * m)
  have h3 : β.slot ((i - 2 * m + 1) / q) = (if q ∣ i - 2 * m + 1 then
      (β.getD ((i - 2 * m) / q) none).elim 1 fun g => BraidGroup.adjSwap n g.1 else 1) *
        β.slot ((i - 2 * m) / q) := by
    rw [Nat.succ_div]
    split_ifs
    · exact β.slot_succ _
    · rw [add_zero, one_mul]
  have hren (h : β.letter q (i : ZMod (2 * m)) = none) :
      β.renumber q (i : ZMod (2 * m)) = 1 := by
    rw [Blocks.renumber, h]
    exact ite_self _
  rcases letter_natCast hq h0 h1 hm hi hi' with ⟨h, h'⟩ | ⟨h, h', hval⟩
  · rw [h'] at h2 h3
    have h4 : (i + 1 - 2 * m = i - 2 * m) ∨ i + 1 - 2 * m = i - 2 * m + 1 := by omega
    refine ⟨?_, .inl ⟨h, hren h, ?_⟩⟩
    · rw [hren h, one_mul]
      rcases h4 with h4 | h4
      · rw [h4]
      · rw [h4, h3]
        simp
    · rcases h4 with h4 | h4
      · rw [h4]
      · rw [h4, h2]
        rfl
  · rw [show i + 1 - 2 * m = i - 2 * m + 1 by omega, h2, h3, Blocks.renumber, hval, h]
    refine ⟨rfl, ?_⟩
    rcases hg : β.getD ((i - 2 * m) / q) none with _ | g
    · exact .inl ⟨rfl, ite_self _, rfl⟩
    · exact .inr ⟨g, rfl, rfl, rfl⟩

end Step

section LinearValue

variable {R : Type*} [CommRing R] [Algebra R ℤ] {c : ℕ → OffDiag (Fin n) → ℤ} {a l : ℕ}
  {x : FreeAlgebra R (SlicedChord n m)}

/-- The value of a word up to products of cords: the cord `p` at the slice `i` has the value
`c i p ε`, for `2 m` slices from `a` on. -/
private def linearValue (c : ℕ → OffDiag (Fin n) → ℤ) (a : ℕ) :
    FreeAlgebra R (SlicedChord n m) →ₐ[R] ℤ[ε] :=
  FreeAlgebra.lift R fun
    | .a σ p => c (a + (σ - (a : ZMod (2 * m))).val) p • ε
    | _ => 0

private theorem linearValue_a {i : ℕ} (h : a ≤ i) (h' : i < a + 2 * m) (p : OffDiag (Fin n)) :
    linearValue c a (FreeAlgebra.ι R (.a (i : ZMod (2 * m)) p)) = c i p • ε := by
  rw [linearValue, FreeAlgebra.lift_ι_apply]
  show c (a + ((i : ZMod (2 * m)) - (a : ZMod (2 * m))).val) p • _ = _
  rw [← Nat.cast_sub h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel' h]

private theorem linearValue_b (s : ZMod (2 * m)) (p : OffDiag (Fin n)) :
    linearValue c a (FreeAlgebra.ι R (.b s p)) = 0 :=
  FreeAlgebra.lift_ι_apply ..

/-- The values of the words of an arc do not depend on the first slice. -/
private theorem linearValue_succ (hl : l + 1 < 2 * m)
    (hx : x ∈ arc R ((a + 1 : ℕ) : ZMod (2 * m)) l) :
    linearValue c a x = linearValue c (a + 1) x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩
    · rw [← Nat.cast_add, linearValue_a (by omega) (by omega),
        linearValue_a (by omega) (by omega)]
    · rw [linearValue_b, linearValue_b]
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- The values of the words of an arc whose slices are the same. -/
private theorem linearValue_eq (hl : l < 2 * m) {c' : OffDiag (Fin n) → ℤ}
    (hc : ∀ k ≤ l, c (a + k) = c') (hx : x ∈ arc R (a : ZMod (2 * m)) l) :
    linearValue c a x = FreeAlgebra.lift R (fun p => c' p • (ε : ℤ[ε])) (collapse R x) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩
    · rw [← Nat.cast_add, linearValue_a (by omega) (by omega), hc k hk]
      simp [collapse]
    · rw [linearValue_b]
      simp [collapse]
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

/-- Boundaries in an arc have the value zero, if those of its wide slices have it. -/
private theorem linearValue_signedDer {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    (hd : ∀ s p, d (.a s p) = 0)
    (hb : ∀ k < l, ∀ p, linearValue c a (d (.b ((a + k : ℕ) : ZMod (2 * m)) p)) = 0)
    (hx : x ∈ arc R (a : ZMod (2 * m)) l) :
    linearValue c a (signedDer SlicedChord.degree d x) = 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩
    · rw [signedDer_ι, hd, map_zero]
    · rw [signedDer_ι, ← Nat.cast_add, hb k hk]
  | algebraMap r => rw [signedDer_algebraMap, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy =>
    rw [signedDer_mul, map_add, map_mul, map_mul, hx, hy, mul_zero, zero_mul, add_zero]

end LinearValue

private theorem smul_eps_mul (z : ℤ) (x : ℤ[ε]) :
    z • (ε : ℤ[ε]) * x = (z * x.fst) • (ε : ℤ[ε]) := by
  ext <;> simp

private theorem mul_smul_eps (z : ℤ) (x : ℤ[ε]) :
    x * z • (ε : ℤ[ε]) = (z * x.fst) • (ε : ℤ[ε]) := by
  rw [mul_comm, smul_eps_mul]

private theorem pairMap_injective (e : Equiv.Perm (Fin n)) : Function.Injective (pairMap e) :=
  Function.LeftInverse.injective (g := pairMap e.symm) (congrFun (pairMap_symm_comp e))

section Flat

variable {D : StepCounts n} {N : ℤ} {q : ℕ} {β : Blocks n} {R : Type*} [CommRing R] [Algebra R ℤ]
  {U μ l : Rˣ} {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
  {X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
  {p : OffDiag (Fin n)}

/-- The value of the cord `p` at the slice `i`, when `p` rests up to the slice `2 m`. -/
private def cordValue (D : StepCounts n) (q : ℕ) (β : Blocks n) (m : ℕ) (p : OffDiag (Fin n))
    (i : ℕ) (p' : OffDiag (Fin n)) : ℤ :=
  if p' = pairMap (β.slot ((i - 2 * m) / q)) p then D.multipleAt q β p (i - 2 * m) else 0

/-- Units from the place where the knot is cut have the value one. -/
private theorem smul_firstScale (hl : algebraMap R ℤ l = 1) (P Q : Prop) [Decidable P]
    [Decidable Q] (i j : Fin n) (x : ℤ[ε]) :
    (((if P then firstScale l i else 1) * (if Q then firstScale l j else 1)⁻¹ : Rˣ) : R) • x =
      x := by
  let f : Rˣ →* ℤˣ := Units.map (algebraMap R ℤ : R →* ℤ)
  have h (P : Prop) [Decidable P] (i : Fin n) : f (if P then firstScale l i else 1) = 1 := by
    unfold firstScale
    split_ifs
    exacts [Units.ext hl, map_one f, map_one f]
  have h1 : f ((if P then firstScale l i else 1) * (if Q then firstScale l j else 1)⁻¹) = 1 := by
    rw [map_mul, map_inv, h, h, inv_one, one_mul]
  rw [← algebraMap_smul ℤ]
  exact (congrArg (· • x) (congrArg Units.val h1)).trans (one_smul _ _)

/-- The value of a short chord before a step, or after it. -/
private theorem linearValue_short (hq : 0 < q) (h0 : β.getD 0 none = none)
    (h1 : β.getD (β.length - 1) none = none) (hm : m = β.length * q) {i a : ℕ} (hi : m ≤ i + 1)
    (hi' : i ≤ 4 * m) (ha : a ≤ i) (ha' : i + 1 < a + 2 * m) (x : OffDiag (Fin n) × Bool) :
    linearValue (cordValue D q β m p) a
        (FreeAlgebra.ι R (β.short q (i : ZMod (2 * m)) x)) =
      (if x.1 = pairMap (β.slot ((i - 2 * m) / q)) p then
        D.multipleAt q β p (i + x.2.toNat - 2 * m) else 0) • ε := by
  obtain ⟨x, _ | _⟩ := x
  · exact linearValue_a ha (by omega) x
  · refine (congrArg (fun s => linearValue _ a (FreeAlgebra.ι R (SlicedChord.a s _)))
      (Nat.cast_succ i).symm).trans ((linearValue_a (by omega) (by omega) _).trans ?_)
    rw [cordValue, (step hq h0 h1 hm D p hi hi').1]
    congr 2
    exact propext ((pairMap_injective (β.renumber q (i : ZMod (2 * m)))).eq_iff (a := x)
      (b := pairMap (β.slot ((i - 2 * m) / q)) p))

/-- The differentials of the chords at wide slices have the value zero. -/
private theorem linearValue_wide (hD : D.IsUnital N) (h : IsThin D q β U μ l d X Y ξ η)
    (hl : algebraMap R ℤ l = 1) (hq : 0 < q) (h0 : β.getD 0 none = none)
    (h1 : β.getD (β.length - 1) none = none) (hm : m = β.length * q) {i a : ℕ} (hi : m ≤ i + 1)
    (hi' : i ≤ 4 * m) (ha : a ≤ i) (ha' : i + 1 < a + 2 * m) (x : OffDiag (Fin n)) :
    linearValue (cordValue D q β m p) a (d (.b (i : ZMod (2 * m)) x)) = 0 := by
  have hs := linearValue_short (D := D) (R := R) (p := p) hq h0 h1 hm hi hi' ha ha'
  rcases (step hq h0 h1 hm D p hi hi').2 with ⟨hg, hr, hT⟩ | ⟨g, hg, hv, hT⟩
  · have h2 : linearValue _ a (FreeAlgebra.ι R (.a (i : ZMod (2 * m)) x)) = _ := hs (x, false)
    have h3 := hs (x, true)
    rw [show β.short q (i : ZMod (2 * m)) (x, true) =
      .a (i + 1) (pairMap (β.renumber q (i : ZMod (2 * m))) x) from rfl, hr] at h3
    have h4 : linearValue _ a (FreeAlgebra.ι R (.a ((i : ZMod (2 * m)) + 1) x)) = _ := h3
    have h5 := smul_firstScale hl ((i : ZMod (2 * m)) = 1) ((i : ZMod (2 * m)) = 1) x.1.1 x.1.2
    rw [h.b_rest _ _ hg, map_sub, map_smul, h2, h4, Bool.toNat_false, Bool.toNat_true, hT,
      add_zero, sub_eq_zero]
    refine (h5 _).symm.trans ?_
    split_ifs <;> simp
  · obtain ⟨y, z, hy, hz, hs'⟩ := hD.lift_short (i - 2 * m) g x
    have h2 : linearValue (cordValue D q β m p) a (FreeAlgebra.lift ℤ
        (FreeAlgebra.ι R ∘ β.short q (i : ZMod (2 * m))) (D.short (i - 2 * m) g x)) =
        FreeAlgebra.lift ℤ (fun x => linearValue (cordValue D q β m p) a
          (FreeAlgebra.ι R (β.short q (i : ZMod (2 * m)) x))) (D.short (i - 2 * m) g x) := by
      have : ((linearValue (cordValue D q β m p) a).toRingHom.toIntAlgHom.comp (FreeAlgebra.lift ℤ
          (FreeAlgebra.ι R ∘ β.short q (i : ZMod (2 * m))))) =
        FreeAlgebra.lift ℤ (fun x => linearValue (cordValue D q β m p) a
          (FreeAlgebra.ι R (β.short q (i : ZMod (2 * m)) x))) := by
        refine FreeAlgebra.hom_ext (funext fun x => ?_)
        refine (congrArg (linearValue _ a) (FreeAlgebra.lift_ι_apply ..)).trans ?_
        exact (FreeAlgebra.lift_ι_apply (R := ℤ) (fun x => linearValue (cordValue D q β m p) a
          (FreeAlgebra.ι R (β.short q (i : ZMod (2 * m)) x))) x).symm
      exact DFunLike.congr_fun this _
    rw [h.b _ _ _ hg, hv, h2, funext hs, hs']
    by_cases hx : x = pairMap (β.slot ((i - 2 * m) / q)) p
    · rw [← hx, hy, hz] at hT
      rw [if_pos hx, if_pos hx, Bool.toNat_false, Bool.toNat_true, hT, add_zero]
      refine (congrArg (· • (ε : ℤ[ε])) ?_).trans (zero_smul ℤ _)
      linear_combination -(y * D.multipleAt q β p (i - 2 * m) : ℤ) * Int.units_coe_mul_self z
    · simp [hx]

/-- The value of the words with a long chord, for matrices `M` and `M'` in the places of these. -/
private theorem linearValue_long (hl : algebraMap R ℤ l = 1) {c : ℕ → OffDiag (Fin n) → ℤ} {a : ℕ}
    {s : ZMod (2 * m)} {e e' : OffDiag (Fin n) × Bool → ℤ}
    (he : ∀ x, linearValue c a (FreeAlgebra.ι R (β.short q (opposite s) x)) = e x • ε)
    (he' : ∀ x, linearValue c a (FreeAlgebra.ι R (β.short q s x)) = e' x • ε)
    (M M' : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) (i j : Fin n) :
    let f : Bool → Fin n → Fin n → ℤ[ε] := fun v i j => linearValue c a
      (cond v (M' (β.renumber q (opposite s) i) (β.renumber q s j)) (M i j))
    linearValue c a (D.long q β l s M M' i j) = f false i j - f true i j +
      ((β.letter q (opposite s)).elim 0 fun g => if i = outer g then ∑ u, ∑ v,
        D.finish (opposite s).val g j u v * (e (outward g, u) * (f v (inner g) j).fst) else 0) • ε +
      ((β.letter q s).elim 0 fun g => if j = outer g then ∑ u, ∑ v,
        D.start s.val g i u v * (e' (inward g, v) * (f u i (inner g)).fst) else 0) • ε := by
  intro f
  let g : Bool → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))
    | false => M
    | true => fun i j =>
      (((if opposite s = 1 then firstScale l i else 1) *
        (if s = 1 then firstScale l j else 1)⁻¹ : Rˣ) : R) •
          M' (β.renumber q (opposite s) i) (β.renumber q s j)
  have hg (v i j) : linearValue c a (g v i j) = f v i j := by
    rcases v with _ | _
    · rfl
    · exact (map_smul _ _ _).trans (smul_firstScale hl _ _ i j _)
  change linearValue c a (g false i j - g true i j +
    ((β.letter q (opposite s)).elim 0 fun x => if i = outer x then ∑ u, ∑ v,
      (D.finish (opposite s).val x j u v : R) •
        (FreeAlgebra.ι R (β.short q (opposite s) (outward x, u)) * g v (inner x) j) else 0) +
    (β.letter q s).elim 0 fun x => if j = outer x then ∑ u, ∑ v, (D.start s.val x i u v : R) •
      (g u i (inner x) * FreeAlgebra.ι R (β.short q s (inward x, v))) else 0) = _
  clear_value g f
  have hz (z y : ℤ) : (z : R) • y • (ε : ℤ[ε]) = (z * y) • ε := by
    rw [Int.cast_smul_eq_zsmul, mul_smul]
  rw [map_add, map_add, map_sub, hg, hg]
  congr 1
  · congr 1
    rcases β.letter q (opposite s) with _ | x
    · exact (map_zero _).trans (zero_smul ℤ _).symm
    · rw [Option.elim_some, Option.elim_some, apply_ite (linearValue c a), ite_smul, map_zero,
        zero_smul]
      simp only [map_sum, map_smul, map_mul, he, hg, smul_eps_mul, hz, Finset.sum_smul]
  · rcases β.letter q s with _ | x
    · exact (map_zero _).trans (zero_smul ℤ _).symm
    · rw [Option.elim_some, Option.elim_some, apply_ite (linearValue c a), ite_smul, map_zero,
        zero_smul]
      simp only [map_sum, map_smul, map_mul, he', hg, mul_smul_eps, hz, Finset.sum_smul]

/-- The discs of the step `t` at the end of the half circle, if `p` is a crossing there, for the
strand `j` at its beginning. -/
private def finishAt (D : StepCounts n) (q : ℕ) (β : Blocks n) (p : OffDiag (Fin n)) (t : ℕ)
    (j : Fin n) : ℤ :=
  (β.getD (t / q) none).elim 0 fun g => if pairMap (β.slot (t / q)) p = outward g then
    ∑ u : Bool, ∑ v, D.multipleAt q β p (t + u.toNat) * D.finish t g j u v else 0

/-- The discs of the step `t` at the beginning of the half circle, if `p` is a crossing there, for
the strand `i` at its end. -/
private def startAt (D : StepCounts n) (q : ℕ) (β : Blocks n) (p : OffDiag (Fin n)) (t : ℕ)
    (i : Fin n) : ℤ :=
  (β.getD (t / q) none).elim 0 fun g => if pairMap (β.slot (t / q)) p = inward g then
    ∑ u, ∑ v : Bool, D.multipleAt q β p (t + v.toNat) * D.start t g i u v else 0

/-- The values of the half turns over the half circle from the slice `a + 1` on. -/
private def turnValue (D : StepCounts n) (q : ℕ) (β : Blocks n) (p : OffDiag (Fin n))
    (X : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) (a : ℕ)
    (i j : Fin n) : ℤ[ε] :=
  linearValue (cordValue D q β m p) a (X ((a + 1 : ℕ) : ZMod (2 * m))
    (β.slot ((a + 1 + m - 2 * m) / q) i) (β.slot ((a + 1 - 2 * m) / q) j))

/-- The half turns from one of the given strands to the other change by the discs at the ends of the
half circle when it moves on by one step. -/
private theorem turnValue_succ (hD : D.IsUnital N) (h : IsThin D q β U μ l d X Y ξ η)
    (hl : algebraMap R ℤ l = 1) (hq : 0 < q) (h0 : β.getD 0 none = none)
    (h1 : β.getD (β.length - 1) none = none) (hm : m = β.length * q) (hm3 : 3 < m) {a : ℕ}
    (ha : m ≤ a + 1) (ha' : a + 1 < 3 * m) {w : ℤ}
    (hw : ∀ i j, (turnValue D q β p X a i j).fst = if i = j then w else 0) :
    (∀ i j, (turnValue D q β p X (a + 1) i j).fst = if i = j then w else 0) ∧
      (turnValue D q β p X a p.1.1 p.1.2).snd +
        w * (finishAt D q β p (a + 1 + m - 2 * m) (β.slot ((a + 1 - 2 * m) / q) p.1.2) +
          startAt D q β p (a + 1 - 2 * m) (β.slot ((a + 1 + m - 2 * m) / q) p.1.1)) =
        (turnValue D q β p X (a + 1) p.1.1 p.1.2).snd := by
  have hr : opposite ((a + 1 : ℕ) : ZMod (2 * m)) = ((a + 1 + m : ℕ) : ZMod (2 * m)) :=
    (Nat.cast_add _ _).symm
  have hs := linearValue_short (D := D) (R := R) (p := p) hq h0 h1 hm (i := a + 1) (a := a)
    (by omega) (by omega) (by omega) (by omega)
  have hf := linearValue_short (D := D) (R := R) (p := p) hq h0 h1 hm (i := a + 1 + m) (a := a)
    (by omega) (by omega) (by omega) (by omega)
  rw [← hr] at hf
  have key (i j : Fin n) : linearValue (cordValue D q β m p) a
      (D.long q β l ((a + 1 : ℕ) : ZMod (2 * m)) (X ((a + 1 : ℕ) : ZMod (2 * m)))
        (X (((a + 1 : ℕ) : ZMod (2 * m)) + 1)) i j) = 0 := by
    have h2 := congrArg (linearValue (cordValue D q β m p) a)
      (congrFun (congrFun (h.flat_X ((a + 1 : ℕ) : ZMod (2 * m))) i) j)
    have h3 := h.ξ_mem ((a + 1 : ℕ) : ZMod (2 * m)) i j
    rw [Nat.cast_succ, add_sub_cancel_right, ← Nat.cast_succ] at h3
    rw [Matrix.add_apply, Matrix.map_apply, map_add, linearValue_signedDer
      (fun s p => h.isSemifree.eq_zero _ rfl) (fun k hk x => linearValue_wide hD h hl hq h0 h1 hm
        (by omega) (by omega) (by omega) (by omega) x) h3, add_zero] at h2
    exact h2.trans (map_zero _)
  have hsf := (step hq h0 h1 hm D p (i := a + 1 + m) (by omega) (by omega)).1
  have hss := (step hq h0 h1 hm D p (i := a + 1) (by omega) (by omega)).1
  rw [← hr, Nat.add_right_comm (a + 1) m 1] at hsf
  have hA (i j : Fin n) : linearValue (cordValue D q β m p) a (X (((a + 1 : ℕ) : ZMod (2 * m)) + 1)
      (β.renumber q (opposite ((a + 1 : ℕ) : ZMod (2 * m))) (β.slot ((a + 1 + m - 2 * m) / q) i))
      (β.renumber q ((a + 1 : ℕ) : ZMod (2 * m)) (β.slot ((a + 1 - 2 * m) / q) j))) =
      turnValue D q β p X (a + 1) i j := by
    have h2 := h.X_mem (((a + 1 : ℕ) : ZMod (2 * m)) + 1)
      (β.renumber q (opposite ((a + 1 : ℕ) : ZMod (2 * m))) (β.slot ((a + 1 + m - 2 * m) / q) i))
      (β.renumber q ((a + 1 : ℕ) : ZMod (2 * m)) (β.slot ((a + 1 - 2 * m) / q) j))
    rw [add_sub_cancel_right] at h2
    rw [linearValue_succ (by omega) h2, turnValue, hsf, hss, Nat.cast_succ (a + 1)]
    rfl
  have E (i j : Fin n) := (key _ _).symm.trans (linearValue_long (D := D) (β := β) hl hf hs
    (X ((a + 1 : ℕ) : ZMod (2 * m))) (X (((a + 1 : ℕ) : ZMod (2 * m)) + 1))
    (β.slot ((a + 1 + m - 2 * m) / q) i) (β.slot ((a + 1 - 2 * m) / q) j))
  simp only [cond_true, cond_false, hA] at E
  have hw' (i j : Fin n) : (turnValue D q β p X (a + 1) i j).fst = if i = j then w else 0 := by
    have h2 := congrArg TrivSqZeroExt.fst (E i j)
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_smul,
      DualNumber.fst_eps, smul_zero, add_zero, TrivSqZeroExt.fst_zero] at h2
    rw [← hw, ← sub_eq_zero.1 h2.symm]
    rfl
  refine ⟨hw', ?_⟩
  have hv (v : Bool) (i j : Fin n) : (linearValue (cordValue D q β m p) a
      (cond v (X (((a + 1 : ℕ) : ZMod (2 * m)) + 1)
        (β.renumber q (opposite ((a + 1 : ℕ) : ZMod (2 * m))) (β.slot ((a + 1 + m - 2 * m) / q) i))
        (β.renumber q ((a + 1 : ℕ) : ZMod (2 * m)) (β.slot ((a + 1 - 2 * m) / q) j)))
        (X ((a + 1 : ℕ) : ZMod (2 * m)) (β.slot ((a + 1 + m - 2 * m) / q) i)
          (β.slot ((a + 1 - 2 * m) / q) j)))).fst = if i = j then w else 0 := by
    rcases v with _ | _
    · exact hw i j
    · exact (congrArg TrivSqZeroExt.fst (hA i j)).trans (hw' i j)
  have h2 := congrArg TrivSqZeroExt.snd (E p.1.1 p.1.2)
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_smul,
    DualNumber.snd_eps, smul_eq_mul, mul_one, TrivSqZeroExt.snd_zero] at h2
  generalize hF : Option.elim (β.letter q (opposite _)) (0 : ℤ) _ = F at h2
  generalize hS : Option.elim (β.letter q _) (0 : ℤ) _ = S at h2
  have hF' : F = w * finishAt D q β p (a + 1 + m - 2 * m)
      (β.slot ((a + 1 - 2 * m) / q) p.1.2) := by
    have hlet := letter_natCast hq h0 h1 hm (i := a + 1 + m) (by omega) (by omega)
    rw [← hr] at hlet
    rw [← hF, finishAt]
    rcases hlet with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
    · rw [h3, h4]
      exact (mul_zero w).symm
    · rw [h3]
      rcases β.getD ((a + 1 + m - 2 * m) / q) none with _ | g
      · exact (mul_zero w).symm
      · simp only [Option.elim_some]
        by_cases hP : pairMap (β.slot ((a + 1 + m - 2 * m) / q)) p = outward g
        · have hi : β.slot ((a + 1 + m - 2 * m) / q) p.1.1 = outer g := congrArg (·.1.1) hP
          have hj : β.slot ((a + 1 + m - 2 * m) / q) p.1.2 = inner g := congrArg (·.1.2) hP
          rw [if_pos hi, if_pos hP]
          simp only [if_pos hP.symm, ← hj, hv, if_pos, h5, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [show a + 1 + m + u.toNat - 2 * m = a + 1 + m - 2 * m + u.toNat by omega]
          ring
        · simp [hP, Ne.symm hP]
  have hS' : S = w * startAt D q β p (a + 1 - 2 * m)
      (β.slot ((a + 1 + m - 2 * m) / q) p.1.1) := by
    rw [← hS, startAt]
    rcases letter_natCast hq h0 h1 hm (i := a + 1) (by omega) (by omega) with
      ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
    · rw [h3, h4]
      exact (mul_zero w).symm
    · rw [h3]
      rcases β.getD ((a + 1 - 2 * m) / q) none with _ | g
      · exact (mul_zero w).symm
      · simp only [Option.elim_some]
        by_cases hP : pairMap (β.slot ((a + 1 - 2 * m) / q)) p = inward g
        · have hi : β.slot ((a + 1 - 2 * m) / q) p.1.1 = inner g := congrArg (·.1.1) hP
          have hj : β.slot ((a + 1 - 2 * m) / q) p.1.2 = outer g := congrArg (·.1.2) hP
          rw [if_pos hj, if_pos hP]
          simp only [if_pos hP.symm, ← hi, hv, if_pos, h5, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [show a + 1 + v.toNat - 2 * m = a + 1 - 2 * m + v.toNat by omega]
          ring
        · simp [hP, Ne.symm hP]
  rw [hF', hS'] at h2
  simp only [turnValue] at h2 ⊢
  linear_combination -h2

/-- The value of the half turns over the strands at rest, if the cord `x` has the multiple `y`. -/
private theorem linearValue_turn (hD : D.IsUnital N) (h : IsThin D q β U μ l d X Y ξ η)
    (hU : algebraMap R ℤ U = 1) {a : ℕ} (ha : ((a + 1 : ℕ) : ZMod (2 * m)) = m) (hm3 : 3 < m)
    {x : OffDiag (Fin n)} {y : ℤ}
    (hx : ∀ k ≤ m + 2, cordValue D q β m p (a + k) = fun x' => if x' = x then y else 0)
    (i j : Fin n) :
    linearValue (cordValue D q β m p) a (X ((a + 1 : ℕ) : ZMod (2 * m)) i j) =
      if h : i = j then ((1 + algebraMap R ℤ μ) * N : ℤ) • (1 : ℤ[ε]) else
        (((D.turn true).α i j + algebraMap R ℤ μ * (D.turn true).β i j) *
          if (⟨(i, j), h⟩ : OffDiag (Fin n)) = x then y else 0) • ε := by
  have h2 := h.X_mem ((a + 1 : ℕ) : ZMod (2 * m)) i j
  rw [Nat.cast_succ, add_sub_cancel_right, ← Nat.cast_succ] at h2
  have h3 : collapse R (X m i j) = D.halfTurn true (U : R) μ i j :=
    congrFun (congrFun h.turn_X i) j
  rw [linearValue_eq (by omega) hx h2, ha, h3, StepCounts.halfTurn]
  split_ifs with hij hx'
  · subst hij
    rw [weighted_self, AlgHom.commutes, hD.turn_δ, hD.turn_γ, Algebra.algebraMap_eq_smul_one,
      ← algebraMap_smul ℤ]
    simp [hU, add_mul]
  · rw [weighted_ne _ _ _ hij, map_smul, FreeAlgebra.lift_ι_apply, if_pos hx',
      ← algebraMap_smul ℤ, mul_smul]
    simp [hU]
  · rw [weighted_ne _ _ _ hij, map_smul, FreeAlgebra.lift_ι_apply, if_neg hx']
    simp

/-- The discs at the ends of the half circle on its way round the knot. -/
private theorem turn_add (hD : D.IsUnital N) (h : IsThin D q β U μ l d X Y ξ η)
    (hU : algebraMap R ℤ U = 1) (hl : algebraMap R ℤ l = 1) (hq : 2 ≤ q)
    (h0 : β.getD 0 none = none) (h1 : β.getD (β.length - 1) none = none)
    (hm : m = β.length * q) (hm3 : 3 < m) :
    (D.turn true).α p.1.1 p.1.2 + algebraMap R ℤ μ * (D.turn true).β p.1.1 p.1.2 +
      (1 + algebraMap R ℤ μ) * N * ∑ t ∈ Finset.range (2 * m),
        (finishAt D q β p t (β.slot ((t - m) / q) p.1.2) +
          startAt D q β p (t - m) (β.slot (t / q) p.1.1)) =
      β.factor (fun k g p => D.multiple q k g p q) p β.length *
        ((D.turn true).α (β.slot β.length p.1.1) (β.slot β.length p.1.2) +
          algebraMap R ℤ μ *
            (D.turn true).β (β.slot β.length p.1.1) (β.slot β.length p.1.2)) := by
  have hb := linearValue_turn (β := β) (p := p) (x := p) (y := 1) hD h hU (a := m - 1)
    (by rw [Nat.sub_add_cancel (by omega)]) hm3 fun k hk => by
      funext x
      rw [cordValue, StepCounts.multipleAt, Nat.div_eq_of_lt (by omega), h0]
      rfl
  have he := linearValue_turn (β := β) (p := p) (x := pairMap (β.slot β.length) p)
    (y := β.factor (fun k g p => D.multiple q k g p q) p β.length) hD h hU (a := m - 1 + 2 * m)
    (by rw [show m - 1 + 2 * m + 1 = m + 2 * m by omega, Nat.cast_add, ZMod.natCast_self,
      add_zero]) hm3 fun k hk => by
      funext x
      have hj : β.length - 1 ≤ (m - 1 + 2 * m + k - 2 * m) / q := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.sub_one_mul]
        omega
      have hr := Blocks.rest h1 (fun k g p => D.multiple q k g p q) p hj
      rw [cordValue, StepCounts.multipleAt, hr.1, hr.2.1, hr.2.2]
      exact if_congr Iff.rfl (mul_one _) rfl
  have hb' (i j : Fin n) : turnValue D q β p X (m - 1) i j =
      linearValue (cordValue D q β m p) (m - 1) (X ((m - 1 + 1 : ℕ) : ZMod (2 * m)) i j) := by
    rw [turnValue, show m - 1 + 1 + m - 2 * m = 0 by omega, show m - 1 + 1 - 2 * m = 0 by omega,
      Nat.zero_div]
    rfl
  have he' : turnValue D q β p X (m - 1 + 2 * m) p.1.1 p.1.2 =
      linearValue (cordValue D q β m p) (m - 1 + 2 * m) (X ((m - 1 + 2 * m + 1 : ℕ) : ZMod (2 * m))
        (β.slot β.length p.1.1) (β.slot β.length p.1.2)) := by
    have hj : (m - 1 + 2 * m + 1 + m - 2 * m) / q = 2 * β.length := by
      rw [show m - 1 + 2 * m + 1 + m - 2 * m = 2 * β.length * q by rw [mul_assoc, ← hm]; omega,
        Nat.mul_div_cancel _ (by omega)]
    have hj' : (m - 1 + 2 * m + 1 - 2 * m) / q = β.length := by
      rw [show m - 1 + 2 * m + 1 - 2 * m = β.length * q by omega, Nat.mul_div_cancel _ (by omega)]
    rw [turnValue, hj, hj', (Blocks.rest h1 (fun _ _ _ => 0) p (j := 2 * β.length) (by omega)).2.1]
  have key (k : ℕ) (hk : k ≤ 2 * m) : (∀ i j, (turnValue D q β p X (m - 1 + k) i j).fst =
      if i = j then (1 + algebraMap R ℤ μ) * N else 0) ∧
      (turnValue D q β p X (m - 1) p.1.1 p.1.2).snd + (1 + algebraMap R ℤ μ) * N *
        ∑ t ∈ Finset.range k, (finishAt D q β p t (β.slot ((t - m) / q) p.1.2) +
          startAt D q β p (t - m) (β.slot (t / q) p.1.1)) =
        (turnValue D q β p X (m - 1 + k) p.1.1 p.1.2).snd := by
    induction k with
    | zero =>
      refine ⟨fun i j => ?_, by simp⟩
      rw [add_zero, hb', hb]
      split_ifs <;> simp
    | succ k ih =>
      obtain ⟨ih, ih'⟩ := ih (by omega)
      obtain ⟨h2, h3⟩ := turnValue_succ hD h hl (by omega) h0 h1 hm hm3 (by omega) (by omega) ih
      refine ⟨h2, ?_⟩
      rw [show m - 1 + k + 1 + m - 2 * m = k by omega,
        show m - 1 + k + 1 - 2 * m = k - m by omega] at h3
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih', h3]
      rfl
  have h2 := (key (2 * m) le_rfl).2
  have hp : (⟨(β.slot β.length p.1.1, β.slot β.length p.1.2),
    (β.slot β.length).injective.ne p.2⟩ : OffDiag (Fin n)) = pairMap (β.slot β.length) p := rfl
  rw [hb', he', hb, he, dif_neg p.2, dif_neg ((β.slot β.length).injective.ne p.2), if_pos rfl,
    if_pos hp, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul,
    smul_eq_mul] at h2
  linear_combination h2

end Flat

/-- The discs over the crossings of two strands. -/
private theorem sum_crossings (D : StepCounts n) {q : ℕ} (hq : 0 < q) {β : Blocks n}
    (h0 : β.getD 0 none = none) (h1 : β.getD (β.length - 1) none = none)
    (hm : m = β.length * q) (p : OffDiag (Fin n)) :
    ∑ t ∈ Finset.range (2 * m), (finishAt D q β p t (β.slot ((t - m) / q) p.1.2) +
        startAt D q β p (t - m) (β.slot (t / q) p.1.1)) =
      β.crossingSum (fun k g p => D.multiple q k g p q) (D.finishTotal q) (D.startTotal q) p := by
  have h2 (j : ℕ) (hj : β.length ≤ j) := Blocks.rest h1 (fun _ _ _ => 0) p (j := j) (by omega)
  have hdiv (t : ℕ) : β.length ≤ (m + t) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    omega
  have h3 : ∑ t ∈ Finset.range (2 * m), (finishAt D q β p t (β.slot ((t - m) / q) p.1.2) +
      startAt D q β p (t - m) (β.slot (t / q) p.1.1)) = ∑ t ∈ Finset.range (β.length * q),
        (finishAt D q β p t p.1.2 + startAt D q β p t (β.slot β.length p.1.1)) := by
    rw [two_mul, Finset.sum_range_add, ← hm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h4 (i : Fin n) : startAt D q β p 0 i = 0 := by
      rw [startAt, Nat.zero_div, h0]
      rfl
    have h5 (j : Fin n) : finishAt D q β p (m + t) j = 0 := by
      rw [finishAt, (h2 _ (hdiv t)).1]
      rfl
    rw [Nat.sub_eq_zero_of_le (Finset.mem_range.1 ht).le, h4, h5, Nat.zero_div,
      Nat.add_sub_cancel_left, (h2 _ (hdiv t)).2.1, add_zero, zero_add]
    rfl
  have h4 (f : ℕ → ℤ) (M : ℕ) : ∑ t ∈ Finset.range (M * q), f t =
      ∑ k ∈ Finset.range M, ∑ r ∈ Finset.range q, f (k * q + r) := by
    induction M with
    | zero => simp
    | succ M ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [h3, h4, Blocks.crossingSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk {r : ℕ} (hr : r ∈ Finset.range q) : (k * q + r) / q = k := by
    rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt (Finset.mem_range.1 hr), add_zero]
  rcases hg : β.getD k none with _ | g
  · refine Finset.sum_eq_zero fun r hr => ?_
    rw [finishAt, startAt, hk hr, hg]
    rfl
  have h5 {r : ℕ} (hr : r ∈ Finset.range q) (u : Bool) := StepCounts.multipleAt_add (D := D)
    (β := β) (p := p) (j := k) (r := r + u.toNat)
    ((Nat.add_le_add_left u.toNat_le r).trans (Finset.mem_range.1 hr)) hq
  rw [hg] at h5
  rw [Finset.sum_add_distrib, Option.elim_some, mul_add]
  congr 1
  · by_cases hP : pairMap (β.slot k) p = outward g
    · rw [if_pos hP, StepCounts.finishTotal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [finishAt, hk hr, hg, Option.elim_some, hP, if_true, Finset.mul_sum, add_assoc,
        h5 hr, mul_assoc]
    · rw [if_neg hP, mul_zero]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [finishAt, hk hr, hg, Option.elim_some, if_neg hP]
  · by_cases hP : pairMap (β.slot k) p = inward g
    · rw [if_pos hP, StepCounts.startTotal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [startAt, hk hr, hg, Option.elim_some, hP, if_true, Finset.mul_sum, add_assoc,
        h5 hr, mul_assoc]
    · rw [if_neg hP, mul_zero]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [startAt, hk hr, hg, Option.elim_some, if_neg hP]

/-- **The half turns with one letter.**  When the half circle moves once round the knot, the number
of half turns with the letter `p` changes by the totals of the crossings of its two strands. -/
theorem IsThin.turn_sub {D : StepCounts n} {N : ℤ} (hD : D.IsUnital N) {q : ℕ} (hq : 2 ≤ q)
    {β : Blocks n} (hβ : 2 ≤ β.length) (h0 : β.getD 0 none = none)
    (h1 : β.getD (β.length - 1) none = none) (hm : m = β.length * q) {R : Type*} [CommRing R]
    {U μ l : Rˣ} (hR : ∀ δ : ℤˣ, ∃ χ : R →+* ℤ, χ U = 1 ∧ χ μ = δ ∧ χ l = 1)
    {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    {X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (h : IsThin D q β U μ l d X Y ξ η) (p : OffDiag (Fin n)) :
    let x := fun k g p => D.multiple q k g p q
    let s := N * β.crossingSum x (D.finishTotal q) (D.startTotal q) p
    let p' := pairMap (β.slot β.length) p
    (D.turn true).α p.1.1 p.1.2 + s = β.factor x p β.length * (D.turn true).α p'.1.1 p'.1.2 ∧
      (D.turn true).β p.1.1 p.1.2 + s =
        β.factor x p β.length * (D.turn true).β p'.1.1 p'.1.2 := by
  intro x s p'
  have hm3 : 3 < m := by rw [hm]; nlinarith
  have key (δ : ℤˣ) : (D.turn true).α p.1.1 p.1.2 + δ * (D.turn true).β p.1.1 p.1.2 +
      (1 + δ) * s = β.factor x p β.length *
        ((D.turn true).α p'.1.1 p'.1.2 + δ * (D.turn true).β p'.1.1 p'.1.2) := by
    obtain ⟨χ, hU, hμ, hl⟩ := hR δ
    let _ : Algebra R ℤ := χ.toAlgebra
    have h2 := turn_add (p := p) hD h hU hl hq h0 h1 hm hm3
    rwa [show algebraMap R ℤ μ = δ from hμ, sum_crossings D (by omega) h0 h1 hm, mul_assoc] at h2
  have h2 := key 1
  have h3 := key (-1)
  simp only [Units.val_one, Units.val_neg] at h2 h3
  constructor <;> linarith

end KnotContact.Thin

end
