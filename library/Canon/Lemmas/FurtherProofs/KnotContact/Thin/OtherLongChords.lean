/-
A change of the long chords of a thin knot inside the blocks of its braid word.
-/
import Canon.Lemmas.NgDGA.StableEquiv
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Data
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.NormalTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Relative

/-!
# Other long chords inside the blocks

Inside a block, a multiple of the long chord that ends on the inner strand of the letter, with a
short chord as a factor, can be added to the one that ends on the outer strand.  This changes the
counts of the discs between these two.  The half turns over the resting half, the short chords and
the chain equivalence class of the differential stay as they are.

## Main definitions

* `KnotContact.Thin.StepCounts.shift D w w'`: the counts after the change.

## Main results

* `KnotContact.Thin.IsThin.exists_shift`: they are the counts of a chain equivalent differential.
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows

variable {n m : ℕ}

/-- The counts for other long chords: `w k g j` is the multiple of the chord from the resting strand
`j` to the inner strand that is added to the one to the outer strand, before the step `k` through
the letter `g`, and `w' k g i` is that of the chord from the inner strand to the resting strand
`i`. -/
def StepCounts.shift (D : StepCounts n) (w w' : ℕ → Fin (n - 1) × Bool → Fin n → ℤ) :
    StepCounts n where
  short := D.short
  finish k g j u v := D.finish k g j u v +
    if u = v then if u then w (k + 1) g j else -w k g j else 0
  start k g i u v := D.start k g i u v +
    if u = v then if u then w' (k + 1) g i else -w' k g i else 0
  turn := D.turn

instance [NeZero m] : Finite (SlicedChord n m) := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  let f : (ZMod (2 * m) × Bool) × (OffDiag (Fin n) ⊕ Fin n × Fin n) → SlicedChord n m
    | ((s, false), .inl p) => .a s p
    | ((s, true), .inl p) => .b s p
    | ((s, false), .inr (i, j)) => .c s i j
    | ((s, true), .inr (i, j)) => .e s i j
  refine .of_surjective f ?_
  rintro (⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩)
  exacts [⟨((s, false), .inl p), rfl⟩, ⟨((s, true), .inl p), rfl⟩, ⟨((s, false), .inr (i, j)), rfl⟩,
    ⟨((s, true), .inr (i, j)), rfl⟩]

variable {R : Type*} [CommRing R]

/-- What is added to the long chords `M` of the slice `s`. -/
private def added (w w' : ℕ → Fin (n - 1) × Bool → Fin n → ℤ) (q : ℕ) (β : Blocks n)
    (s : ZMod (2 * m)) (M : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) :
    Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)) := fun i j =>
  ((β.letter q (opposite s)).elim 0 fun g => if i = outer g then (w (opposite s).val g j : R) •
    (FreeAlgebra.ι R (.a (opposite s) (outward g)) * M (inner g) j) else 0) +
  (β.letter q s).elim 0 fun g => if j = outer g then (w' s.val g i : R) •
    (M i (inner g) * FreeAlgebra.ι R (.a s (inward g))) else 0

variable {w w' : ℕ → Fin (n - 1) × Bool → Fin n → ℤ} {q : ℕ} {β : Blocks n} {s : ZMod (2 * m)}
  {M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}

private theorem added_add : added w w' q β s (M + N) = added w w' q β s M + added w w' q β s N := by
  ext i j
  rw [Matrix.add_apply, added, added, added]
  rcases β.letter q (opposite s) with _ | g <;> rcases β.letter q s with _ | g' <;>
    simp only [Option.elim_none, Option.elim_some, Matrix.add_apply, mul_add, add_mul, smul_add,
      zero_add, add_zero] <;> split_ifs <;> abel

private theorem added_neg : added (-w) (-w') q β s M = -added w w' q β s M := by
  ext i j
  rw [Matrix.neg_apply, added, added]
  rcases β.letter q (opposite s) with _ | g <;> rcases β.letter q s with _ | g' <;>
    simp only [Option.elim_none, Option.elim_some] <;> (try split_ifs) <;> simp [add_comm]

section Map

variable {φ : FreeAlgebra R (SlicedChord n m) →ₐ[R] FreeAlgebra R (SlicedChord n m)}
  (hφ : ∀ s p, φ (FreeAlgebra.ι R (.a s p)) = FreeAlgebra.ι R (.a s p))

include hφ

private theorem map_added : (added w w' q β s M).map φ = added w w' q β s (M.map φ) := by
  ext i j
  rw [Matrix.map_apply, added, added]
  rcases β.letter q (opposite s) with _ | g <;> rcases β.letter q s with _ | g' <;>
    simp [apply_ite φ, hφ]

/-- A map that fixes the short chords at narrow slices fixes those of each step. -/
theorem Blocks.map_short (s : ZMod (2 * m)) (p : OffDiag (Fin n) × Bool) :
    φ (FreeAlgebra.ι R (β.short q s p)) = FreeAlgebra.ι R (β.short q s p) := by
  rcases p with ⟨p, _ | _⟩
  · exact hφ _ _
  · exact hφ _ _

/-- Such a map fixes the words in the short chords of each step. -/
theorem Blocks.map_lift (x : FreeAlgebra ℤ (OffDiag (Fin n) × Bool)) :
    φ (FreeAlgebra.lift ℤ (FreeAlgebra.ι R ∘ β.short q s) x) =
      FreeAlgebra.lift ℤ (FreeAlgebra.ι R ∘ β.short q s) x := by
  have h : (φ.restrictScalars ℤ).comp (FreeAlgebra.lift ℤ (FreeAlgebra.ι R ∘ β.short q s)) =
      FreeAlgebra.lift ℤ (FreeAlgebra.ι R ∘ β.short q s) :=
    FreeAlgebra.hom_ext (funext fun p => by simpa using Blocks.map_short hφ s p)
  exact DFunLike.congr_fun h x

/-- Such a map goes over to the places of the long chords. -/
theorem StepCounts.map_long {D : StepCounts n} {l : Rˣ} :
    (D.long q β l s M N).map φ = D.long q β l s (M.map φ) (N.map φ) := by
  ext i j
  have h (s : ZMod (2 * m)) (p) := Blocks.map_short (β := β) (q := q) hφ s p
  rw [Matrix.map_apply, StepCounts.long, StepCounts.long]
  rcases β.letter q (opposite s) with _ | g <;> rcases β.letter q s with _ | g' <;>
    simp [apply_ite φ, h]

theorem map_eq_of_mem_arc
    (hφ' : ∀ s p, φ (FreeAlgebra.ι R (.b s p)) = FreeAlgebra.ι R (.b s p)) {k : ℕ}
    {p : FreeAlgebra R (SlicedChord n m)} (hp : p ∈ arc R s k) : φ p = p := by
  have h : arc R s k ≤ AlgHom.equalizer φ (AlgHom.id R _) := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨k, -, p, rfl⟩ | ⟨k, -, p, rfl⟩)
    · exact hφ _ _
    · exact hφ' _ _
  exact h hp

end Map

private theorem map_signedDer_added {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    (hd : ∀ s p, d (.a s p) = 0) : (added w w' q β s M).map (signedDer SlicedChord.degree d) =
      added w w' q β s (M.map (signedDer SlicedChord.degree d)) := by
  have h1 (s : ZMod (2 * m)) (p) (x : FreeAlgebra R (SlicedChord n m)) :
      signedDer SlicedChord.degree d (FreeAlgebra.ι R (.a s p) * x) =
        FreeAlgebra.ι R (.a s p) * signedDer SlicedChord.degree d x := by
    rw [signedDer_mul, signedDer_ι, hd, zero_mul, add_zero, parity_ι]
    simp [SlicedChord.degree]
  have h2 (s : ZMod (2 * m)) (p) (x : FreeAlgebra R (SlicedChord n m)) :
      signedDer SlicedChord.degree d (x * FreeAlgebra.ι R (.a s p)) =
        signedDer SlicedChord.degree d x * FreeAlgebra.ι R (.a s p) := by
    rw [signedDer_mul, signedDer_ι, hd, mul_zero, zero_add]
  ext i j
  rw [Matrix.map_apply, added, added]
  rcases β.letter q (opposite s) with _ | g <;> rcases β.letter q s with _ | g' <;>
    simp [apply_ite (signedDer SlicedChord.degree d), h1, h2]

private theorem added_mem {S : Submodule R (FreeAlgebra R (SlicedChord n m))} (i j : Fin n)
    (h : ∀ i j p, FreeAlgebra.ι R (.a (opposite s) p) * M i j ∈ S)
    (h' : ∀ i j p, M i j * FreeAlgebra.ι R (.a s p) ∈ S) : added w w' q β s M i j ∈ S := by
  refine add_mem ?_ ?_
  · rcases β.letter q (opposite s) with _ | g
    · exact zero_mem _
    · rw [Option.elim_some]
      split_ifs
      · exact S.smul_mem _ (h _ _ _)
      · exact zero_mem _
  · rcases β.letter q s with _ | g
    · exact zero_mem _
    · rw [Option.elim_some]
      split_ifs
      · exact S.smul_mem _ (h' _ _ _)
      · exact zero_mem _

private theorem matHomog_added {k : ℕ} (hM : MatHomog SlicedChord.degree k M) :
    MatHomog SlicedChord.degree k (added w w' q β s M) := fun i j => by
  have ha (s : ZMod (2 * m)) (p : OffDiag (Fin n)) :
      FreeAlgebra.ι R (.a s p) ∈ homog R SlicedChord.degree 0 :=
    ι_mem_homog SlicedChord.degree (.a s p)
  exact added_mem i j (fun i j p => by simpa using mul_mem_homog (ha _ p) (hM i j))
    fun i j p => by simpa using mul_mem_homog (hM i j) (ha _ p)

private theorem add_added_mem_arc [NeZero m] {r : ZMod (2 * m)} (hr : r = s ∨ r = opposite s)
    (hM : ∀ i j, M i j ∈ arc R (r - 1) (m + 2)) (i j : Fin n) :
    (M + added w w' q β s M) i j ∈ arc R (r - 1) (m + 2) := by
  have h1 {k : ℕ} (hk : k ≤ m + 2) (p : OffDiag (Fin n)) :
      FreeAlgebra.ι R (.a (r - 1 + (k : ZMod (2 * m))) p) ∈ arc R (r - 1) (m + 2) :=
    Algebra.subset_adjoin (.inl ⟨k, hk, p, rfl⟩)
  have h2 (p : OffDiag (Fin n)) : FreeAlgebra.ι R (.a r p) ∈ arc R (r - 1) (m + 2) := by
    simpa using h1 (k := 1) (by omega) p
  have h3 (p : OffDiag (Fin n)) : FreeAlgebra.ι R (.a (opposite r) p) ∈ arc R (r - 1) (m + 2) := by
    have := h1 (k := m + 1) (by omega) p
    rwa [show r - 1 + ((m + 1 : ℕ) : ZMod (2 * m)) = opposite r by
      rw [opposite]; push_cast; ring] at this
  have h4 (p : OffDiag (Fin n)) : FreeAlgebra.ι R (.a s p) ∈ arc R (r - 1) (m + 2) ∧
      FreeAlgebra.ι R (.a (opposite s) p) ∈ arc R (r - 1) (m + 2) := by
    rcases hr with rfl | rfl
    · exact ⟨h2 p, h3 p⟩
    · exact ⟨by simpa [opposite_opposite] using h3 p, h2 p⟩
  exact add_mem (hM i j) (added_mem (S := Subalgebra.toSubmodule (arc R (r - 1) (m + 2))) i j
    (fun i j p => Subalgebra.mul_mem _ (h4 p).2 (hM i j))
    fun i j p => Subalgebra.mul_mem _ (hM i j) (h4 p).1)

variable (h2 : ∀ s : ZMod (2 * m), β.letter q s = none ∨ β.letter q (opposite s) = none)

include h2

/-- Nothing is added to what is added. -/
private theorem added_added {v v' : ℕ → Fin (n - 1) × Bool → Fin n → ℤ} :
    added v v' q β s (added w w' q β s M) = 0 := by
  ext i j
  rw [added, Matrix.zero_apply]
  rcases h3 : β.letter q (opposite s) with _ | g
  · rcases h4 : β.letter q s with _ | g
    · simp
    · simp [added, h3, h4, (outer_ne_inner g).symm]
  · have h4 := (h2 s).resolve_right (by simp [h3])
    simp [added, h3, h4, (outer_ne_inner g).symm]

omit h2

/-- The change of the generators. -/
private def change (w w' : ℕ → Fin (n - 1) × Bool → Fin n → ℤ) (q : ℕ) (β : Blocks n) :
    FreeAlgebra R (SlicedChord n m) →ₐ[R] FreeAlgebra R (SlicedChord n m) :=
  FreeAlgebra.lift R fun
    | .c s i j => longChords R s i j + added w w' q β s (longChords R s) i j
    | x => FreeAlgebra.ι R x

private theorem map_longChords_change : (longChords R s).map (change w w' q β) =
    longChords R s + added w w' q β s (longChords R s) := by
  ext i j
  simp [change, longChords]

include h2

private theorem change_mul_change :
    change (R := R) (m := m) (-w) (-w') q β * change w w' q β = 1 := by
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  rcases x with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
  · simp [change]
  · simp [change]
  · have h3 : ((longChords R s).map (change w w' q β)).map (change (-w) (-w') q β) =
        longChords R s := by
      rw [map_longChords_change, Matrix.map_add _ (map_add _),
        map_added fun s p => by simp [change], map_longChords_change, added_add, added_added h2,
        added_neg, add_zero, neg_add_cancel_right]
    exact congrFun₂ h3 i j
  · simp [change]

omit h2

/-- The rank of a chord in the change of the generators. -/
private def rank (q : ℕ) (β : Blocks n) : SlicedChord n m → ℕ
  | .c s i j => 1 + ((β.letter q (opposite s)).elim 0 fun g => if i = outer g then 1 else 0) +
      (β.letter q s).elim 0 fun g => if j = outer g then 1 else 0
  | _ => 0

include h2

private theorem change_mem_tame [NeZero m] :
    change w w' q β ∈ tame R (SlicedChord.degree (n := n) (m := m)) := by
  have hF (x : SlicedChord n m) : change w w' q β (FreeAlgebra.ι R x) - FreeAlgebra.ι R x ∈
      homog R SlicedChord.degree x.degree ∧ change w w' q β (FreeAlgebra.ι R x) -
        FreeAlgebra.ι R x ∈ below R (rank q β) (rank q β x) := by
    rcases x with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
    · simp [change]
    · simp [change]
    · have h3 : change w w' q β (FreeAlgebra.ι R (.c s i j)) - FreeAlgebra.ι R (.c s i j) =
          added w w' q β s (longChords R s) i j := by
        simp [change, longChords]
      rw [h3]
      refine ⟨matHomog_added (fun i j => ι_mem_homog SlicedChord.degree (.c s i j)) i j, ?_⟩
      rw [added]
      rcases h4 : β.letter q (opposite s) with _ | g
      · rcases h5 : β.letter q s with _ | g
        · simp
        · rw [Option.elim_none, Option.elim_some, zero_add]
          split_ifs with h6
          · refine Subalgebra.smul_mem _ (mul_mem (ι_mem_below ?_) (ι_mem_below ?_)) _
            · simp [rank, h4, h5, h6, (outer_ne_inner g).symm]
            · simp [rank, h4, h5, h6]
          · exact zero_mem _
      · rw [(h2 s).resolve_right (by simp [h4]), Option.elim_none, Option.elim_some, add_zero]
        split_ifs with h6
        · refine Subalgebra.smul_mem _ (mul_mem (ι_mem_below ?_) (ι_mem_below ?_)) _
          · simp [rank, h4, h6]
          · simp [rank, h4, h6, (outer_ne_inner g).symm]
        · exact zero_mem _
    · simp [change]
  refine mem_tame_of_triangular (rank q β) (fun x => ?_) fun x => ⟨1, ?_⟩
  · simpa using add_mem (hF x).1 (ι_mem_homog SlicedChord.degree x)
  · simpa using (hF x).2

omit h2

namespace Blocks

theorem renumber_of_none (h : β.letter q s = none) : β.renumber q s = 1 := by
  rw [renumber, h, Option.elim_none, ite_self]

/-- There are no letters over the resting half. -/
theorem letter_of_le_val (hq : q ≠ 0) (hm : m = β.length * q) (hs : m ≤ s.val) :
    β.letter q s = none := by
  refine List.getD_eq_default _ _ ?_
  rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hq), ← hm]
  exact hs

theorem letter_or_opposite (hq : q ≠ 0) (hm : m = β.length * q) (s : ZMod (2 * m)) :
    β.letter q s = none ∨ β.letter q (opposite s) = none := by
  rcases lt_or_ge s.val m with hs | hs
  · exact .inr (letter_of_le_val hq hm (by rw [val_opposite_of_lt hs]; omega))
  · exact .inl (letter_of_le_val hq hm hs)

theorem letter_one (hq : 2 ≤ q) (hβ : β ≠ []) (hm : m = β.length * q) (h0 : β.getD 0 none = none) :
    β.letter q (1 : ZMod (2 * m)) = none := by
  have := List.length_pos_of_ne_nil hβ
  rw [letter, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by nlinarith), Nat.div_eq_of_lt (by omega),
    h0]

end Blocks

section Steps

variable [NeZero m]

private theorem letter_add_one (h : ¬q ∣ (s + 1).val) :
    (s + 1).val = s.val + 1 ∧ β.letter q (s + 1) = β.letter q s ∧ β.renumber q s = 1 := by
  have h1 : s ≠ -1 := fun h' => h (by rw [h', neg_add_cancel, ZMod.val_zero]; exact dvd_zero q)
  have h2 := val_add_one h1
  rw [h2] at h
  refine ⟨h2, ?_, if_neg h⟩
  rw [Blocks.letter, Blocks.letter, h2, Nat.succ_div_of_not_dvd h]

variable (hm : q ∣ m)

include hm

private theorem eq_zero_of_dvd (hw : ∀ k, q ∣ k → w k = 0) (h : q ∣ (s + 1).val) :
    w (s + 1).val = 0 ∧ w (s.val + 1) = 0 := by
  refine ⟨hw _ h, hw _ ?_⟩
  by_cases h1 : s = -1
  · rw [h1, val_neg_one, Nat.sub_add_cancel (by have := NeZero.pos m; omega)]
    exact hm.mul_left 2
  · rwa [← val_add_one h1]

variable (hw : ∀ k, q ∣ k → w k = 0) (hw' : ∀ k, q ∣ k → w' k = 0)

include hw hw' h2

/-- What is added after the step `s`, in the numbers of the strands before it. -/
private theorem added_add_one (s : ZMod (2 * m)) (i j : Fin n) :
    added w w' q β (s + 1) N (β.renumber q (opposite s) i) (β.renumber q s j) =
      ((β.letter q (opposite s)).elim 0 fun g => if i = outer g then
        (w ((opposite s).val + 1) g j : R) •
          (FreeAlgebra.ι R (β.short q (opposite s) (outward g, true)) *
            N (β.renumber q (opposite s) (inner g)) (β.renumber q s j)) else 0) +
      (β.letter q s).elim 0 fun g => if j = outer g then (w' (s.val + 1) g i : R) •
        (N (β.renumber q (opposite s) i) (β.renumber q s (inner g)) *
          FreeAlgebra.ι R (β.short q s (inward g, true))) else 0 := by
  rw [added, opposite_add_one]
  congr 1
  · by_cases h : q ∣ (opposite s + 1).val
    · obtain ⟨h3, h4⟩ := eq_zero_of_dvd hm hw h
      rw [h3, h4]
      rcases β.letter q (opposite s + 1) <;> rcases β.letter q (opposite s) <;> simp
    · obtain ⟨h3, h4, h5⟩ := letter_add_one (β := β) h
      rw [h3, h4, h5]
      rcases h6 : β.letter q (opposite s) with _ | g
      · simp
      · rw [Blocks.renumber_of_none ((h2 s).resolve_right (by simp [h6]))]
        simp [Blocks.short, h5, pairMap]
        rfl
  · by_cases h : q ∣ (s + 1).val
    · obtain ⟨h3, h4⟩ := eq_zero_of_dvd hm hw' h
      rw [h3, h4]
      rcases β.letter q (s + 1) <;> rcases β.letter q s <;> simp
    · obtain ⟨h3, h4, h5⟩ := letter_add_one (β := β) h
      rw [h3, h4, h5]
      rcases h6 : β.letter q s with _ | g
      · simp
      · rw [Blocks.renumber_of_none ((h2 s).resolve_left (by simp [h6]))]
        simp [Blocks.short, h5, pairMap]
        rfl

/-- The words with a long chord after the change. -/
private theorem long_sub_added (h1 : β.letter q (1 : ZMod (2 * m)) = none) (D : StepCounts n)
    (l : Rˣ) : D.long q β l s (M - added w w' q β s M) (N - added w w' q β (s + 1) N) =
      (D.shift w w').long q β l s M N := by
  ext i j
  have h3 := added_add_one (N := N) h2 hm hw hw' s
  rcases hr : β.letter q (opposite s) with _ | g
  · rcases hs : β.letter q s with _ | g
    · have h4 (i j : Fin n) : added w w' q β s M i j = 0 := by simp [added, hr, hs]
      simp only [hr, hs, Option.elim_none, add_zero] at h3
      simp [StepCounts.long, hr, hs, h3, h4]
    · have h4 (i j : Fin n) : added w w' q β s M i j = if j = outer g then (w' s.val g i : R) •
          (M i (inner g) * FreeAlgebra.ι R (β.short q s (inward g, false))) else 0 := by
        simp [added, hr, hs, Blocks.short]
      have h5 : s ≠ 1 := fun h => by simp [h, h1] at hs
      have h6 := (outer_ne_inner g).symm
      simp only [hr, hs, Option.elim_none, Option.elim_some, zero_add] at h3
      by_cases hj : j = outer g
      · subst hj
        simp only [StepCounts.long, StepCounts.shift, hr, hs, h3, h4, h5, h6, Matrix.sub_apply,
          if_true, if_false, Option.elim_none, Option.elim_some, add_zero, sub_zero,
          Fintype.sum_bool]
        simp
        module
      · simp [StepCounts.long, hr, hs, h3, h4, hj]
  · have hs := (h2 s).resolve_right (by simp [hr])
    have h4 (i j : Fin n) : added w w' q β s M i j = if i = outer g then
        (w (opposite s).val g j : R) •
          (FreeAlgebra.ι R (β.short q (opposite s) (outward g, false)) * M (inner g) j) else 0 := by
      simp [added, hr, hs, Blocks.short]
    have h5 : opposite s ≠ 1 := fun h => by simp [h, h1] at hr
    have h6 := (outer_ne_inner g).symm
    simp only [hr, hs, Option.elim_none, Option.elim_some, add_zero] at h3
    by_cases hi : i = outer g
    · subst hi
      simp only [StepCounts.long, StepCounts.shift, hr, hs, h3, h4, h5, h6, Matrix.sub_apply,
        if_true, if_false, Option.elim_none, Option.elim_some, add_zero, sub_zero, Fintype.sum_bool]
      simp
      module
    · simp [StepCounts.long, hr, hs, h3, h4, hi]

end Steps

/-- **Other long chords inside the blocks.**  They change the counts of the discs between long
chords, and nothing else. -/
theorem IsThin.exists_shift {D : StepCounts n} (hq : 2 ≤ q) (hβ : β ≠ []) (hm : m = β.length * q)
    (h0 : β.getD 0 none = none) (hw : ∀ k, q ∣ k → w k = 0) (hw' : ∀ k, q ∣ k → w' k = 0)
    {U μ l : Rˣ} {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    {X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (h : IsThin D q β U μ l d X Y ξ η) :
    ∃ d' X' Y', IsThin (D.shift w w') q β U μ l d' X' Y' ξ η ∧
      ChainEquiv SlicedChord.degree d SlicedChord.degree d' := by
  have hl := List.length_pos_of_ne_nil hβ
  have : NeZero m := ⟨by rw [hm]; positivity⟩
  have hqm : q ∣ m := hm ▸ dvd_mul_left q _
  have h1 := Blocks.letter_one hq hβ hm h0
  have h2 := Blocks.letter_or_opposite (β := β) (by omega) hm
  set F := change (R := R) (m := m) w w' q β with hF
  set G := change (R := R) (m := m) (-w) (-w') q β with hG
  have hGF : G * F = 1 := change_mul_change h2
  have hFG : F * G = 1 := by
    have := change_mul_change (R := R) (w := -w) (w' := -w') h2
    rwa [neg_neg, neg_neg] at this
  obtain ⟨hd, hc⟩ := h.isSemifree.change (change_mem_tame h2) (change_mem_tame h2) hFG hGF
  have hFa (s : ZMod (2 * m)) (p) : F (FreeAlgebra.ι R (.a s p)) = FreeAlgebra.ι R (.a s p) := by
    simp [hF, change]
  have hFb (s : ZMod (2 * m)) (p) : F (FreeAlgebra.ι R (.b s p)) = FreeAlgebra.ι R (.b s p) := by
    simp [hF, change]
  have hGa (s : ZMod (2 * m)) (p) : G (FreeAlgebra.ι R (.a s p)) = FreeAlgebra.ι R (.a s p) := by
    simp [hG, change]
  have hGb (s : ZMod (2 * m)) (p) : G (FreeAlgebra.ι R (.b s p)) = FreeAlgebra.ι R (.b s p) := by
    simp [hG, change]
  have hFm {s : ZMod (2 * m)} {k p} (hp : p ∈ arc R s k) : F p = p := map_eq_of_mem_arc hFa hFb hp
  have hGm {s : ZMod (2 * m)} {k p} (hp : p ∈ arc R s k) : G p = p := map_eq_of_mem_arc hGa hGb hp
  have hb (s : ZMod (2 * m)) (p) :
      conjugate SlicedChord.degree d F G (.b s p) = G (d (.b s p)) := by
    rw [conjugate, hFb, signedDer_ι]
  -- the half turns over both halves stay flat
  have flat {W ζ : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
      (h3 : ∀ s, D.long q β l s (W s) (W (s + 1)) + (ζ s).map (signedDer SlicedChord.degree d) = 0)
      (hW : ∀ s i j, G (W s i j) = W s i j) (hζ : ∀ s i j, F (ζ s i j) = ζ s i j) (s) :
      (D.shift w w').long q β l s (W s + added w w' q β s (W s))
        (W (s + 1) + added w w' q β (s + 1) (W (s + 1))) +
          (ζ s).map (signedDer SlicedChord.degree (conjugate SlicedChord.degree d F G)) = 0 := by
    have h4 : (ζ s).map (signedDer SlicedChord.degree (conjugate SlicedChord.degree d F G)) =
        ((ζ s).map (signedDer SlicedChord.degree d)).map G := by
      ext i j
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
        signedDer_conjugate (F := F) (tame_mem_homog (change_mem_tame h2)) hGF, hζ]
    have h5 (s) : (W s).map G = W s := by
      ext i j
      exact hW s i j
    rw [← long_sub_added h2 hqm hw hw' h1, added_add, added_add, added_added h2, added_added h2,
      add_zero, add_zero, add_sub_cancel_right, add_sub_cancel_right, h4,
      eq_neg_of_add_eq_zero_right (h3 s), Matrix.map_neg _ (map_neg G), StepCounts.map_long hGa, h5,
      h5, add_neg_cancel]
  -- nothing changes at the ends of the blocks
  have h3 {s : ZMod (2 * m)} (hs : s = 0 ∨ s = opposite 0)
      {M : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))} : added w w' q β s M = 0 := by
    have h4 : β.letter q (0 : ZMod (2 * m)) = none := by
      rw [Blocks.letter, ZMod.val_zero, Nat.zero_div, h0]
    have h5 : β.letter q (opposite (0 : ZMod (2 * m))) = none :=
      Blocks.letter_of_le_val (by omega) hm val_opposite_zero.ge
    ext i j
    rcases hs with rfl | rfl
    · simp [added, h4, h5]
    · simp [added, h4, h5, opposite_opposite]
  refine ⟨_, fun s => X s + added w w' q β s (X s), fun s => Y s + added w w' q β s (Y s),
    { isSemifree := hd
      b_rest := fun s p hs => ?_
      b := fun s p g hs => ?_
      c := fun s i j => ?_
      e := fun s i j => ?_
      X_mem := fun s => add_added_mem_arc (.inl rfl) (h.X_mem s)
      Y_mem := fun s => add_added_mem_arc (.inr rfl) (h.Y_mem s)
      ξ_mem := h.ξ_mem
      η_mem := h.η_mem
      X_homog := fun s i j => add_mem (h.X_homog s i j) (matHomog_added (h.X_homog s) i j)
      Y_homog := fun s i j => add_mem (h.Y_homog s i j) (matHomog_added (h.Y_homog s) i j)
      ξ_homog := h.ξ_homog
      η_homog := h.η_homog
      flat_X := flat h.flat_X (fun s i j => hGm (h.X_mem s i j)) fun s i j => hFm (h.ξ_mem s i j)
      flat_Y := flat h.flat_Y (fun s i j => hGm (h.Y_mem s i j)) fun s i j => hFm (h.η_mem s i j)
      turn_X := ?_
      turn_Y := ?_ }, hc⟩
  · rw [hb, h.b_rest s p hs, map_sub, map_smul, hGa, hGa]
  · rw [hb, h.b s p g hs, Blocks.map_lift hGa]
    rfl
  · have h4 : (((longChords R s).map F).map (signedDer SlicedChord.degree d)).map G =
        X s + added w w' q β s (X s) + (Y s + added w w' q β s (Y s)) := by
      have h5 : (longChords R s).map (signedDer SlicedChord.degree d) = X s + Y s := by
        ext i j
        simp [longChords, h.c]
      have h6 : (X s + Y s).map G = X s + Y s := by
        ext i j
        simp [hGm (h.X_mem s i j), hGm (h.Y_mem s i j)]
      rw [map_longChords_change, Matrix.map_add _ (map_add _), map_signedDer_added
        fun s p => h.isSemifree.eq_zero _ rfl, h5, Matrix.map_add _ (map_add _), map_added hGa, h6,
        added_add]
      abel
    exact congrFun₂ h4 i j
  · have h4 : (D.long q β l s (longChords R s) (longChords R (s + 1))).map G =
        (D.shift w w').long q β l s (longChords R s) (longChords R (s + 1)) := by
      rw [StepCounts.map_long hGa, map_longChords_change, map_longChords_change, added_neg,
        added_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, long_sub_added h2 hqm hw hw' h1]
    have h5 : F (FreeAlgebra.ι R (.e s i j)) = FreeAlgebra.ι R (.e s i j) := by
      simp [hF, change]
    rw [conjugate, h5, signedDer_ι, h.e, map_add, map_add, hGm (h.ξ_mem s i j), hGm (h.η_mem s i j),
      ← h4]
    rfl
  · have h4 : ((m : ℕ) : ZMod (2 * m)) = opposite 0 := (zero_add _).symm
    rw [h3 (.inr h4), add_zero, h.turn_X]
    rfl
  · rw [h3 (.inl rfl), add_zero, h.turn_Y]
    rfl

end KnotContact.Thin
