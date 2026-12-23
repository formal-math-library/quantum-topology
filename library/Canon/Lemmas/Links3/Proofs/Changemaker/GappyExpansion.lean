/-
Standard bases with a gappy vector after expansions of the empty basis.
-/
import Canon.Lemmas.Links3.Proofs.Changemaker.OneGap
import Canon.Lemmas.Links3.Proofs.Changemaker.StandardBasis
import Canon.Published3.Changemaker.GappyForm

/-!
# A gappy vector after expansions

One family of standard bases with a gappy and no tight vector has only expansions of the empty basis
before its gappy vector, which is the last one.

## Main results

* `Published3.Links.OneGap.isNothingShape₂_iff`: the conditions of the proofs and the official ones
  agree.
* `Published3.Links.OneGap.isGappyForm_of_isNothingShape₂`: so the basis has an official form.
-/

open Finset Matrix Greene.Gappy Greene.JustRight

namespace Published3.Links.OneGap

open Changemaker

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {g : Fin (n + 1)} {k j : ℕ}
  (hσ : IsChangemaker σ) (h : HasOneGap (supports σ) low g k j n)
include hσ h

/-- The expansions before the gappy vector. -/
theorem isExpansionAt_iff {m : Fin (n + 1)} (h0 : m ≠ 0) (hm : m < g) :
    IsExpansionAt σ m ↔ low m + 1 = m ∨ ((low m = 0 ∨ Big low (low m + 1)) ∧
      ∀ i, low m + 1 < i → i < m → low i + 1 = i) := by
  have key : ∀ i : Fin (n + 1), i ≠ 0 → i < m → low i < i ∧
      standardVector σ i ⬝ᵥ standardVector σ i = (i : ℤ) - low i + 1 := fun i hi him =>
    ⟨low_lt h hi (him.trans hm).ne, norm_eq hσ h hi (him.trans hm).ne⟩
  obtain ⟨l, hl, h1, h2⟩ := standardVector_eq hσ h h0 hm.ne
  have hv : ∀ k < m, standardVector σ m = runVector k m ↔ k = l := fun k hk => by
    rw [h2, runVector_inj hl hk, eq_comm]
  have hlm : (l : ℕ) < m := hl
  rw [← h1]
  constructor
  · rintro ⟨k, hk, hkm, h3, h4⟩
    obtain rfl := (hv k hk).1 hkm
    refine or_iff_not_imp_left.2 fun hne =>
      ⟨or_iff_not_imp_left.2 fun hk0 => ?_, fun i hi him => ?_⟩
    · have hk1 : (k : ℕ) + 1 < n + 1 := by omega
      have h5 : (⟨(k : ℕ) + 1, hk1⟩ : Fin (n + 1)) < m := Fin.lt_def.2 (by simp only; omega)
      have h6 := key _ (Fin.val_ne_zero_iff.1 (Nat.succ_ne_zero _)) h5
      have h7 := h4 (Fin.val_ne_zero_iff.1 hk0) _ h5 rfl
      rw [h6.2] at h7
      simp only at h6 h7
      simp only [Big]
      omega
    · have h5 : (⟨i, him.trans m.isLt⟩ : Fin (n + 1)) < m := him
      have h6 := key _ (Fin.val_ne_zero_iff.1 (by simp only; omega)) h5
      have h7 := h3 _ h5 hi
      rw [h6.2] at h7
      simp only at h6 h7
      omega
  · intro H
    refine ⟨l, hl, h2, fun i him hi => ?_, fun hl0 i him hi => ?_⟩
    · have him' : (i : ℕ) < m := him
      have h6 := key i (Fin.val_ne_zero_iff.1 (by omega)) him
      have h7 := (H.resolve_left (by omega)).2 i hi him
      omega
    · have him' : (i : ℕ) < m := him
      have h6 := key i (Fin.val_ne_zero_iff.1 (by omega)) him
      have h7 := (H.resolve_left (by omega)).1.resolve_left (Fin.val_ne_zero_iff.2 hl0)
      rw [Big, ← hi] at h7
      omega

/-- The vector after the gap has norm at least three. -/
theorem big_succ : Big low (k + 1) := by
  have hk : k + 1 < g := h.2.2.1.trans h.2.2.2.1
  have hg := g.isLt
  have h0 : (⟨k + 1, by omega⟩ : Fin (n + 1)) ≠ 0 := Fin.val_ne_zero_iff.1 (Nat.succ_ne_zero k)
  have hs : ∀ a : Fin (n + 1), a ∈ Greene.maxSet σ g ↔ (a : ℕ) = k ∨ j ≤ a ∧ a < g := fun a => by
    rw [← mem_supports, h.2.2.2.2.1, mem_insert, mem_Ico, Fin.lt_def]
  have h1 := (GappyVector.isChangemaker hσ).three_le_dotProduct_self_of_gappy (j := g)
    (k := ⟨k, by omega⟩) (l := ⟨k + 1, by omega⟩)
    (not_isTight hσ (a := k) (h.2.2.2.2.1 ▸ mem_insert_self _ _)) ((hs _).2 (.inl rfl)) rfl hk
    fun hl => by
      have := (hs _).1 hl
      have := h.2.2.1
      simp only at *
      omega
  rw [StandardBasis.standardVector_eq h0, norm_eq hσ h h0 (Fin.val_ne_iff.1 hk.ne)] at h1
  simp only [Big] at h1 ⊢
  omega

/-- **A gappy vector after expansions.**  The conditions of the proofs on the supports say that the
gappy vector is `-e_g + e_{g-1} + ⋯ + e_{k+2} + e_k`, that all vectors before it are expansions, and
that those after `v_{k+1}` have norm two. -/
theorem isNothingShape₂_iff : IsNothingShape₂ low g k j ↔ j = k + 2 ∧
    (∀ i < g, i ≠ 0 → IsExpansionAt σ i) ∧
      ∀ i < g, k + 1 < i → standardVector σ i ⬝ᵥ standardVector σ i = 2 := by
  have hk : k + 1 < g := h.2.2.1.trans h.2.2.2.1
  have hg := g.isLt
  constructor
  · rintro ⟨s, hs, hsk, hj, hb, h0, hexp, -, hsm⟩
    refine ⟨hj, fun i hi hi0 => ?_, fun i hi hki => ?_⟩
    · have hi1 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hi0)
      rw [isExpansionAt_iff hσ h hi0 hi]
      obtain his | his | his := lt_trichotomy (i : ℕ) s
      · exact .inl (hb i hi1 his)
      · exact .inr ⟨.inl (his ▸ h0), fun l hl hli => hb l (by omega) (by omega)⟩
      · obtain hik | hik := Nat.lt_or_ge (k + 1) i
        · exact .inl (hsm i hik hi)
        · exact (hexp i his hik).imp_right fun H => ⟨.inr H.2.1, H.2.2⟩
    · have hi0 : i ≠ 0 := Fin.val_ne_zero_iff.1 (by omega)
      have := hsm i hki hi
      rw [norm_eq hσ h hi0 hi.ne]
      omega
  · rintro ⟨hj, hexp, hn⟩
    have hbig := big_succ hσ h
    have hlow : ∀ i : ℕ, 1 ≤ i → i < g → low i < i := fun i hi hig =>
      (h.2.2.2.2.2 i hi (by omega) hig.ne).1
    have hexp' : ∀ i : ℕ, 1 ≤ i → i < g → low i + 1 = i ∨ ((low i = 0 ∨ Big low (low i + 1)) ∧
        ∀ l, low i + 1 < l → l < i → low l + 1 = l) := fun i hi hig =>
      have h0 : (⟨i, hig.trans hg⟩ : Fin (n + 1)) ≠ 0 := Fin.val_ne_zero_iff.1 (by simp only; omega)
      (isExpansionAt_iff hσ h h0 hig).1 (hexp _ hig h0)
    -- the first vector of norm at least three
    obtain ⟨s, ⟨hs1, hs⟩, hmin⟩ : ∃ s, (1 ≤ s ∧ low s + 1 ≠ s) ∧
        ∀ i, 1 ≤ i → i < s → low i + 1 = i := by
      have hex : ∃ s, 1 ≤ s ∧ low s + 1 ≠ s := ⟨k + 1, by omega, by rw [Big] at hbig; omega⟩
      classical
      exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi his =>
        by_contra fun H => Nat.find_min hex his ⟨hi, H⟩⟩
    have hsk : s ≤ k + 1 := by
      by_contra! H
      have := hmin (k + 1) (by omega) H
      rw [Big] at hbig
      omega
    have hls := hlow s hs1 (by omega)
    have h0 : low s = 0 := by
      refine ((hexp' s hs1 (by omega)).resolve_left hs).1.resolve_right fun H => ?_
      have := hmin (low s + 1) (by omega) (by omega)
      rw [Big] at H
      omega
    refine ⟨s, by omega, hsk, hj, hmin, h0, fun i his hik => ?_, hbig, fun i hki hig => ?_⟩
    · have hli := hlow i (by omega) (by omega)
      refine or_iff_not_imp_left.2 fun hne => ?_
      obtain ⟨H, H'⟩ := (hexp' i (by omega) (by omega)).resolve_left hne
      refine ⟨by rw [Big]; omega, H.resolve_left fun hi0 => ?_, H'⟩
      exact hs (H' s (by omega) his)
    · have hi0 : (⟨i, hig.trans hg⟩ : Fin (n + 1)) ≠ 0 :=
        Fin.val_ne_zero_iff.1 (by simp only; omega)
      have H := hn ⟨i, hig.trans hg⟩ hig hki
      have hi1 : (⟨i, hig.trans hg⟩ : Fin (n + 1)) < g := hig
      rw [norm_eq hσ h hi0 hi1.ne] at H
      simp only at H
      omega

/-- If the gappy vector is the last one, then the standard basis has the official form with
expansions. -/
theorem isGappyForm_of_isNothingShape₂ (hn : (g : ℕ) = n) (H : IsNothingShape₂ low g k j) :
    IsGappyForm σ g := by
  obtain ⟨rfl, hexp, hl⟩ := (isNothingShape₂_iff hσ h).1 H
  exact .expansions k hn (isGappyWith hσ h) hexp hl

end Published3.Links.OneGap
