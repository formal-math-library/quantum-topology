import Canon.Lemmas.Greene.DecomposableStructure
import Canon.Lemmas.Links3.Changemaker.RunVector
import Canon.Published3.Changemaker.DecomposableStructure

/-!
# Just right standard bases of decomposable lattices

The proofs record a standard basis `v₁, …, vₙ`, all of whose vectors are just right, by the function
`low` with `v_j = -e_j + e_{j-1} + ⋯ + e_{low j}`.  Their families of bases and the shape of the
bases of decomposable lattices are the official ones.

## Main results

* `Published3.Links.DecomposableStructure.isBaseB_iff`: the family `B_m`.
* `Published3.Links.DecomposableStructure.isBaseC_iff`: the family `C_{s,m}`.
* `Published3.Links.DecomposableStructure.isDecomposableShape_iff`: the structure of a decomposable
  lattice.
-/

open Matrix Greene

namespace Published3.Links.DecomposableStructure

open Changemaker

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ}
  (hlow : ∀ j : Fin (n + 1), j ≠ 0 → ∃ k < j, (k : ℕ) = low j ∧
    standardVector σ j = runVector k j)
include hlow

/-- The vectors of the standard basis. -/
theorem standardVector_eq_iff {j k : Fin (n + 1)} (hk : k < j) :
    standardVector σ j = runVector k j ↔ low j = k := by
  obtain ⟨l, hl, h1, h2⟩ := hlow j (Fin.ne_zero_of_lt hk)
  rw [h2, runVector_inj hl hk, ← h1, Fin.ext_iff]

/-- The vectors of norm two. -/
theorem norm_eq_two_iff {j : Fin (n + 1)} (hj : j ≠ 0) :
    standardVector σ j ⬝ᵥ standardVector σ j = 2 ↔ low j + 1 = j := by
  obtain ⟨l, hl, h1, h2⟩ := hlow j hj
  have : (l : ℕ) < j := hl
  rw [h2, runVector_dotProduct_self hl, ← h1]
  omega

/-- The vectors of norm at least three. -/
theorem three_le_norm_iff {j : Fin (n + 1)} (hj : j ≠ 0) :
    3 ≤ standardVector σ j ⬝ᵥ standardVector σ j ↔ low j + 2 ≤ j := by
  obtain ⟨l, hl, h1, h2⟩ := hlow j hj
  have : (l : ℕ) < j := hl
  rw [h2, runVector_dotProduct_self hl, ← h1]
  omega

/-- Families of vectors of norm two. -/
theorem forall_norm_eq_two_iff (m : Fin (n + 1)) (p : ℕ → Prop) :
    (∀ k < m, k ≠ 0 → p k → standardVector σ k ⬝ᵥ standardVector σ k = 2) ↔
      ∀ j : ℕ, 1 ≤ j → j < m → p j → low j + 1 = j := by
  constructor
  · intro h j hj hjm hp
    have h0 : (⟨j, hjm.trans m.2⟩ : Fin (n + 1)) ≠ 0 :=
      Fin.val_ne_zero_iff.1 (Nat.one_le_iff_ne_zero.1 hj)
    exact (norm_eq_two_iff hlow h0).1 (h _ hjm h0 hp)
  · intro h k hk h0 hp
    exact (norm_eq_two_iff hlow h0).2
      (h k (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 h0)) hk hp)

/-- The support of a vector begins below its index. -/
theorem low_lt {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) : low j < j := by
  obtain ⟨k, hk, h, -⟩ := hlow ⟨j, by omega⟩ (Fin.val_ne_zero_iff.1 (Nat.one_le_iff_ne_zero.1 hj))
  exact h ▸ hk

/-- **The family `B_m`.** -/
theorem isBaseB_iff (m : Fin (n + 1)) : JustRight.IsBaseB low m ↔ IsFamilyB σ m := by
  refine and_congr_right fun hm => ?_
  have h2 : ((2 : Fin (n + 1)) : ℕ) = 2 :=
    (Fin.val_ofNat (n + 1) 2).trans (Nat.mod_eq_of_lt (by omega))
  have h3 := forall_norm_eq_two_iff hlow m (· ≠ 2)
  have h4 := low_lt hlow le_rfl (by omega)
  rw [standardVector_eq_iff hlow (Fin.lt_def.2 (by rw [h2]; exact Nat.two_pos)),
    standardVector_eq_iff hlow (Fin.lt_def.2 (Nat.zero_lt_of_lt hm)), h2]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [ne_eq, Fin.ext_iff (b := 2), h2] at h3 ⊢
  refine Iff.trans ⟨fun h j hj hjm hj2 => ?_, fun h j hj hjm => h j (by omega) hjm (by omega)⟩
    h3.symm
  obtain rfl | hj := hj.eq_or_lt
  · omega
  · exact h j (by omega) hjm

/-- **The family `C_{s,m}`.** -/
theorem isBaseC_iff (s m : Fin (n + 1)) :
    2 ≤ (s : ℕ) ∧ JustRight.SmallBelow low s ∧ JustRight.IsBaseC low s m ↔
      (s : ℕ) + 1 < m ∧ IsFamilyC σ s m := by
  have h3 := forall_norm_eq_two_iff hlow m (· ≠ s)
  simp only [ne_eq, ← Fin.ext_iff] at h3
  constructor
  · rintro ⟨hs, hb, h1, h2, h4, h5⟩
    have hsm : s < m := Fin.lt_def.2 (by omega)
    refine ⟨h1, hs, hsm, (standardVector_eq_iff hlow (Fin.lt_def.2 (Nat.zero_lt_of_lt hs))).2 h2,
      (standardVector_eq_iff hlow hsm).2 h4, h3.2 fun j hj hjm hjs => ?_⟩
    rcases lt_or_gt_of_ne hjs with h | h
    · exact hb j hj h
    · exact h5 j h hjm
  · rintro ⟨h1, hs, hsm, h2, h4, h5⟩
    have h6 := h3.1 h5
    exact ⟨hs, fun j hj hjs => h6 j hj (hjs.trans hsm) hjs.ne, h1,
      (standardVector_eq_iff hlow (Fin.lt_def.2 (Nat.zero_lt_of_lt hs))).1 h2,
      (standardVector_eq_iff hlow hsm).1 h4, fun j hj hjm => h6 j (by omega) hjm hj.ne'⟩

/-- The family `A_{s,m}`. -/
theorem isBaseA_iff (s m : Fin (n + 1)) :
    2 ≤ (s : ℕ) ∧ JustRight.SmallBelow low s ∧ JustRight.IsBaseA low s m ↔ IsFamilyA σ s m := by
  have key (hs : 2 ≤ (s : ℕ)) (hsm : (s : ℕ) + 1 < m) :
      ((s + 1 : Fin (n + 1)) : ℕ) = s + 1 ∧ ((s - 1 : Fin (n + 1)) : ℕ) = s - 1 :=
    ⟨Fin.val_add_one_of_lt (Fin.lt_def.2 (by rw [Fin.val_last]; omega)),
      Fin.val_sub_one_of_ne_zero (Fin.val_ne_zero_iff.1 (by omega))⟩
  have h3 := forall_norm_eq_two_iff hlow m fun j => j ≠ s ∧ j ≠ s + 1
  constructor
  · rintro ⟨hs, hb, h1, h2, h4, h5, h6⟩
    obtain ⟨k1, k2⟩ := key hs h1
    refine ⟨hs, h1, (standardVector_eq_iff hlow (Fin.lt_def.2 (Nat.zero_lt_of_lt hs))).2 h2,
      (standardVector_eq_iff hlow (Fin.lt_def.2 (by omega))).2 (by rw [k1]; omega),
      (standardVector_eq_iff hlow (Fin.lt_def.2 (by omega))).2 (by omega),
      fun k hk h0 hks hks' => h3.2 (fun j hj hjm hjs => ?_) k hk h0
        ⟨Fin.val_ne_iff.2 hks, k1 ▸ Fin.val_ne_iff.2 hks'⟩⟩
    rcases lt_or_gt_of_ne hjs.1 with h | h
    · exact hb j hj h
    · exact h6 j (by omega) hjm
  · rintro ⟨hs, h1, h2, h4, h5, h6⟩
    obtain ⟨k1, k2⟩ := key hs h1
    have h7 := h3.1 fun k hk h0 hks =>
      h6 k hk h0 (Fin.val_ne_iff.1 hks.1) (Fin.val_ne_iff.1 (k1 ▸ hks.2))
    rw [standardVector_eq_iff hlow (Fin.lt_def.2 (by omega))] at h4 h5
    rw [k1] at h4
    exact ⟨hs, fun j hj hjs => h7 j hj (by omega) (by omega), h1,
      (standardVector_eq_iff hlow (Fin.lt_def.2 (Nat.zero_lt_of_lt hs))).1 h2, by omega, by omega,
      fun j hj hjm => h7 j (by omega) hjm (by omega)⟩

/-- The expansions. -/
theorem isExpansionAt_iff {j : Fin (n + 1)} (hj : j ≠ 0) :
    IsExpansionAt σ j ↔ low j + 1 = j ∨ ((low j = 0 ∨ JustRight.Big low (low j + 1)) ∧
      ∀ i, low j + 1 < i → i < j → low i + 1 = i) := by
  have hlt := low_lt hlow (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hj)) (by omega)
  have h3 := forall_norm_eq_two_iff hlow j fun i => low j + 1 < i
  have h4 (i : Fin (n + 1)) (hi : (i : ℕ) = low j + 1) :=
    three_le_norm_iff hlow (j := i) (Fin.val_ne_zero_iff.1 (by omega))
  constructor
  · rintro ⟨k, hk, h, h1, h2⟩
    have hk' := (standardVector_eq_iff hlow hk).1 h
    rw [← hk'] at h1 h2
    refine or_iff_not_imp_left.2 fun hne => ⟨or_iff_not_imp_left.2 fun h0 => ?_, fun i hi hij =>
      h3.1 (fun i hi _ h => h1 i hi h) i (by omega) hij hi⟩
    have hi : low j + 1 < n + 1 := by omega
    exact (h4 ⟨low j + 1, hi⟩ rfl).1 (h2 (Fin.val_ne_zero_iff.1 (by omega)) ⟨low j + 1, hi⟩
      (Fin.lt_def.2 (by simp only; omega)) rfl)
  · intro h
    refine ⟨⟨low j, by omega⟩, hlt, (standardVector_eq_iff hlow hlt).2 rfl, fun i hi hki => ?_,
      fun h0 i hi hki => ?_⟩ <;>
    · have hi' : (i : ℕ) < j := hi
      simp only at hki
      obtain h | ⟨h, h'⟩ := h
      · omega
      first
        | exact h3.2 (fun i _ hij hi => h' i hi hij) i hi (Fin.val_ne_zero_iff.1 (by omega)) hki
        | exact (h4 i hki).2 (hki ▸ h.resolve_left (Fin.val_ne_zero_iff.2 h0))

/-- The expansions after a vector of norm at least three. -/
theorem isExpansion_iff {s : ℕ} (hs : low s + 2 ≤ s) {j : Fin (n + 1)} (hj : s < j) :
    JustRight.IsExpansion low j ↔ IsExpansionAt σ j := by
  rw [isExpansionAt_iff hlow (Fin.val_ne_zero_iff.1 (by omega))]
  have hlt := low_lt hlow (j := j) (by omega) (by omega)
  refine or_congr_right' fun hne => ⟨fun h => ⟨.inr h.2.1, h.2.2⟩, fun h => ⟨?_, ?_, h.2⟩⟩
  · simp only [JustRight.Big]
    omega
  · refine h.1.resolve_left fun h0 => ?_
    have := h.2 s (by omega) hj
    omega

/-- **The structure of a decomposable lattice.** The shape of the proofs also asks for a vector of
norm at least three, and so it leaves out the standard basis all of whose vectors have norm two. -/
theorem isDecomposableShape_iff :
    JustRight.IsDecomposableShape low n ↔ HasDecomposableStructure σ ∧
      ∃ j, j ≠ 0 ∧ standardVector σ j ⬝ᵥ standardVector σ j ≠ 2 := by
  constructor
  · rintro ⟨s, hs, hsn, hb, h0, h⟩
    refine ⟨?_, ⟨s, by omega⟩, Fin.val_ne_zero_iff.1 (by simp only; omega), fun h2 => ?_⟩
    · have hexp {m : ℕ} (hm : JustRight.IsExpandedFrom low m n) (hsm : s ≤ m) (j : Fin (n + 1))
          (hj : m < j) : IsExpansionAt σ j :=
        (isExpansion_iff hlow (s := s) (by omega) (by omega)).1 (hm j hj (by omega))
      obtain h | ⟨m, hmn, h, h'⟩ := h
      · refine ⟨0, .inl rfl, fun j hj => ?_⟩
        have hj' : 0 < (j : ℕ) := hj
        obtain hjs | hjs | hjs := lt_trichotomy (j : ℕ) s
        · exact (isExpansionAt_iff hlow hj.ne').2 (.inl (hb j hj' hjs))
        · refine (isExpansionAt_iff hlow hj.ne').2 (.inr ⟨.inl (hjs ▸ h0), fun i hi hij => ?_⟩)
          exact hb i (by omega) (by omega)
        · exact hexp h le_rfl j hjs
      · refine ⟨⟨m, by omega⟩, .inr ?_, fun j hj => hexp h' ?_ j hj⟩
        · obtain h | ⟨-, h⟩ | h := h
          · exact .inr ⟨⟨s, by omega⟩, .inl ((isBaseA_iff hlow _ _).1 ⟨hs, hb, h⟩)⟩
          · exact .inl ((isBaseB_iff hlow _).1 h)
          · exact .inr ⟨⟨s, by omega⟩, .inr ((isBaseC_iff hlow _ _).1 ⟨hs, hb, h⟩).2⟩
        · obtain h | ⟨h1, h⟩ | h := h
          · exact (Nat.lt_of_succ_lt h.1).le
          · exact h1 ▸ h.1.le
          · exact (Nat.lt_of_succ_lt h.1).le
    · have h3 := (norm_eq_two_iff hlow (Fin.val_ne_zero_iff.1 (by simp only; omega))).1 h2
      simp only at h3
      omega
  · rintro ⟨⟨m, hm, hexp⟩, j₀, hj₀, hne⟩
    have hexp' {s : ℕ} (hs : 2 ≤ s) (h0 : low s = 0) (j : ℕ) (hsj : s < j) (hmj : m < j)
        (hjn : j ≤ n) : JustRight.IsExpansion low j :=
      (isExpansion_iff hlow (s := s) (j := ⟨j, by omega⟩) (by omega) hsj).2 (hexp _ hmj)
    obtain rfl | hm | ⟨s, hm | hm⟩ := hm
    · classical
      have hex : ∃ s, 1 ≤ s ∧ s ≤ n ∧ low s + 1 ≠ s :=
        ⟨j₀, Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hj₀), by omega,
          fun h => hne ((norm_eq_two_iff hlow hj₀).2 h)⟩
      obtain ⟨s, ⟨hs1, hsn, hs⟩, hmin⟩ : ∃ s, (1 ≤ s ∧ s ≤ n ∧ low s + 1 ≠ s) ∧
          ∀ j, 1 ≤ j → j < s → low j + 1 = j := ⟨Nat.find hex, Nat.find_spec hex, fun j hj hjs =>
        by_contra fun h => Nat.find_min hex hjs ⟨hj, by have := (Nat.find_spec hex).2.1; omega, h⟩⟩
      have hlt := low_lt hlow hs1 hsn
      have h0 : low s = 0 := by
        have hs0 : (⟨s, by omega⟩ : Fin (n + 1)) ≠ 0 := Fin.val_ne_zero_iff.1 (by simp only; omega)
        have h1 := (isExpansionAt_iff hlow hs0).1 (hexp _ (Fin.pos_of_ne_zero hs0))
        refine (h1.resolve_left hs).1.resolve_right fun hb => ?_
        have := hmin (low s + 1) (by omega) (by omega)
        simp only [JustRight.Big] at hb
        omega
      exact ⟨s, by omega, hsn, hmin, h0, .inl fun j hj => hexp' (by omega) h0 j hj
        (Nat.zero_lt_of_lt hj)⟩
    · have h := (isBaseB_iff hlow _).2 hm
      refine ⟨2, le_rfl, by have := h.1; omega, fun j hj hj2 => ?_, h.2.1, .inr ⟨m, by omega, .inr
        (.inl ⟨rfl, h⟩), fun j hj => hexp' le_rfl h.2.1 j (h.1.trans hj) hj⟩⟩
      have := low_lt hlow hj (by have := h.1; omega)
      omega
    · obtain ⟨hs, hb, h⟩ := (isBaseA_iff hlow _ _).2 hm
      exact ⟨s, hs, by omega, hb, h.2.1, .inr ⟨m, by omega, .inl h, fun j hj =>
        hexp' hs h.2.1 j (by have := h.1; omega) hj⟩⟩
    · by_cases hsm : (s : ℕ) + 1 < m
      · obtain ⟨hs, hb, h⟩ := (isBaseC_iff hlow _ _).2 ⟨hsm, hm⟩
        exact ⟨s, hs, by omega, hb, h.2.1, .inr ⟨m, by omega, .inr (.inr h), fun j hj =>
          hexp' hs h.2.1 j (by omega) hj⟩⟩
      · obtain ⟨hs, hsm', h, h', hb⟩ := hm
        have h0 := (standardVector_eq_iff hlow (Fin.lt_def.2 (Nat.zero_lt_of_lt hs))).1 h
        have hlt : (s : ℕ) < m := hsm'
        refine ⟨s, hs, by omega, fun j hj hjs => ?_, h0, .inl fun j hj hjn => ?_⟩
        · exact (forall_norm_eq_two_iff hlow m (· ≠ s)).1
            (fun k hk hk0 hks => hb k hk hk0 (Fin.val_ne_iff.1 hks)) j hj (by omega) (by omega)
        · obtain rfl | hmj : j = m ∨ (m : ℕ) < j := by omega
          · have := (standardVector_eq_iff hlow hsm').1 h'
            exact .inl (by omega)
          · exact hexp' hs h0 j hj hmj hjn

end Published3.Links.DecomposableStructure
