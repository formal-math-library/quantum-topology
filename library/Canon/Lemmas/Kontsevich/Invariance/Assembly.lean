/-
The final Kontsevich integral is an invariant of Morse knots, from the events of a generic isotopy.
-/
import Canon.Lemmas.Kontsevich.Invariance.Flip
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts

/-!
# Invariance of the final Kontsevich integral: the assembly

Along a generic isotopy between two Morse knots the Kontsevich integral does not change as long as
the knot stays a Morse knot, and it is multiplied by one of two universal series at each birth of
a pair of critical points, according to the direction of the strand on which the pair is born.
The half-turn about the vertical axis exchanges the two directions. Comparing the round unknot
with the hump, both fixed by the half-turn, shows that the two series are equal to the integral
of the hump; so the integral divided by the power of the integral of the hump that counts the
maxima is the same for isotopic Morse knots.

## Main statements

* `Kontsevich.Invariance.finalIntegral_eq_of_isotopic_of`: the final integral of isotopic Morse
  knots is the same, given the invariance along Morse families, the constancy of the number of
  critical points, the rule at a birth and the existence of generic isotopies.
-/

open scoped Manifold ContDiff

open ChordDiagram Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- A point of a finite set of reals has a neighbourhood that contains no other point of the
set. -/
theorem exists_pos_forall_lt_abs_sub (B : Finset ℝ) (e : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ B, x ≠ e → ρ < |x - e| := by
  induction B using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert y B _ ih =>
    obtain ⟨ρ, hρ, h⟩ := ih
    by_cases hy : y = e
    · refine ⟨ρ, hρ, fun x hx hxe => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact absurd hy hxe
      · exact h x hx hxe
    · have hpos : 0 < |y - e| := abs_pos.mpr (sub_ne_zero.mpr hy)
      refine ⟨min ρ (|y - e| / 2), lt_min hρ (by linarith), fun x hx hxe => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_left _ _) (h x hx hxe)

variable (Sup Sdown : (Completed ℂ 1)ˣ)

/-- Two knots are related when the second has `2 (a + b)` more critical points than the first
and its Kontsevich integral is that of the first multiplied by `Sup ^ a * Sdown ^ b`, while for
the knots turned by a half-turn the factor is `Sdown ^ a * Sup ^ b`. -/
def Related (A B : Knot3) : Prop :=
  ∃ a b : ℤ, (numCritical B 0 : ℤ) = numCritical A 0 + 2 * (a + b) ∧
    integral B = ((Sup ^ a * Sdown ^ b : (Completed ℂ 1)ˣ) : Completed ℂ 1) * integral A ∧
    integral (flip B) =
      ((Sdown ^ a * Sup ^ b : (Completed ℂ 1)ˣ) : Completed ℂ 1) * integral (flip A)

variable {Sup Sdown}

/-- The relation is transitive: the exponents of the two factors add. -/
theorem Related.trans {A B C : Knot3} (h : Related Sup Sdown A B) (h' : Related Sup Sdown B C) :
    Related Sup Sdown A C := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  obtain ⟨a', b', h1', h2', h3'⟩ := h'
  refine ⟨a + a', b + b', by rw [h1', h1]; ring, ?_, ?_⟩
  · rw [h2', h2, ← mul_assoc, ← Units.val_mul]
    congr 2
    simp only [zpow_add]
    ac_rfl
  · rw [h3', h3, ← mul_assoc, ← Units.val_mul]
    congr 2
    simp only [zpow_add]
    ac_rfl

section Steps

variable
  (hMorse : ∀ (F : ℝ → Knot3), IsSmoothFamily F → ∀ a b : ℝ, a ≤ b →
    (∀ u ∈ Icc a b, (F u).IsMorse) → ∀ S : Finset ℝ,
    (∀ u ∈ Icc a b, u ∉ S → HasDistinctCriticalValues (F u)) → integral (F a) = integral (F b))
  (hCount : ∀ (F : ℝ → Knot3), IsSmoothFamily F → ∀ a b : ℝ, a ≤ b →
    (∀ u ∈ Icc a b, (F u).IsMorse) → numCritical (F a) 0 = numCritical (F b) 0)
  (hBirth : ∀ (F : ℝ → Knot3) (e s₀ ρ u v : ℝ) (S : Finset ℝ), IsSmoothFamily F →
    IsBirthDeathAt F e s₀ → 0 < ρ →
    (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse) →
    (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w)) →
    u ∈ Icc (e - ρ) (e + ρ) → v ∈ Icc (e - ρ) (e + ρ) →
    (u - e) * birthSign F e s₀ < 0 → 0 < (v - e) * birthSign F e s₀ →
      integral (F u) =
          (if 0 < iteratedDeriv 3 ((F e).height 0) s₀ then (Sup : Completed ℂ 1)
            else (Sdown : Completed ℂ 1)) * integral (F v) ∧
        numCritical (F u) 0 = numCritical (F v) 0 + 2)

include hMorse hCount in
/-- The two ends of a family of Morse knots are related, with no factor. -/
theorem related_of_forall_isMorse {G : ℝ → Knot3} (hG : IsSmoothFamily G) (S : Finset ℝ)
    {a b : ℝ} (hab : a ≤ b) (hM : ∀ u ∈ Icc a b, (G u).IsMorse)
    (hS : ∀ u ∈ Icc a b, u ∉ S → HasDistinctCriticalValues (G u)) :
    Related Sup Sdown (G a) (G b) := by
  refine ⟨0, 0, ?_, ?_, ?_⟩
  · rw [hCount G hG a b hab hM]
    simp
  · rw [hMorse G hG a b hab hM S hS]
    simp
  · have h := hMorse (fun u => flip (G u)) (isSmoothFamily_flip hG) a b hab
      (fun u hu => isMorse_flip.mpr (hM u hu)) S
      (fun u hu huS => hasDistinctCriticalValues_flip.mpr (hS u hu huS))
    rw [h]
    simp

include hBirth in
/-- The two sides of a birth or death of a pair of critical points are related, with one
factor. -/
theorem related_of_isBirthDeathAt {G : ℝ → Knot3} (hG : IsSmoothFamily G) (S : Finset ℝ)
    {e s₀ ρ : ℝ} (hbd : IsBirthDeathAt G e s₀) (hρ : 0 < ρ)
    (hM : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (G w).IsMorse)
    (hS : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (G w)) :
    Related Sup Sdown (G (e - ρ)) (G (e + ρ)) := by
  have hsgn : birthSign G e s₀ ≠ 0 := mul_ne_zero hbd.speed hbd.cubic
  obtain ⟨hbd', hsgn', hcub'⟩ := isBirthDeathAt_flip hbd
  have hG' := isSmoothFamily_flip hG
  have hM' : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (flip (G w)).IsMorse :=
    fun w hw hwe => isMorse_flip.mpr (hM w hw hwe)
  have hS' : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S →
      HasDistinctCriticalValues (flip (G w)) :=
    fun w hw hwe hwS => hasDistinctCriticalValues_flip.mpr (hS w hw hwe hwS)
  have hl : e - ρ ∈ Icc (e - ρ) (e + ρ) := ⟨le_rfl, by linarith⟩
  have hr : e + ρ ∈ Icc (e - ρ) (e + ρ) := ⟨by linarith, le_rfl⟩
  have hcub := hbd.cubic
  rcases lt_or_gt_of_ne hsgn with hneg | hpos
  · have hu : (e + ρ - e) * birthSign G e s₀ < 0 := by
      rw [add_sub_cancel_left]
      exact mul_neg_of_pos_of_neg hρ hneg
    have hv : 0 < (e - ρ - e) * birthSign G e s₀ := by
      rw [sub_sub_cancel_left]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hρ) hneg
    obtain ⟨h1, h2⟩ := hBirth G e s₀ ρ (e + ρ) (e - ρ) S hG hbd hρ hM hS hr hl hu hv
    obtain ⟨h1', -⟩ := hBirth (fun u => flip (G u)) e (Real.pi - s₀) ρ (e + ρ) (e - ρ) S hG'
      hbd' hρ hM' hS' hr hl (by rw [hsgn']; exact hu) (by rw [hsgn']; exact hv)
    rw [hcub'] at h1'
    by_cases h3 : 0 < iteratedDeriv 3 ((G e).height 0) s₀
    · rw [if_pos h3] at h1
      rw [if_neg (by linarith)] at h1'
      exact ⟨1, 0, by rw [h2]; push_cast; ring, by rw [h1]; simp, by rw [h1']; simp⟩
    · have h3' : 0 < -iteratedDeriv 3 ((G e).height 0) s₀ := by
        rcases lt_or_gt_of_ne hcub with h | h
        · linarith
        · exact absurd h h3
      rw [if_neg h3] at h1
      rw [if_pos h3'] at h1'
      exact ⟨0, 1, by rw [h2]; push_cast; ring, by rw [h1]; simp, by rw [h1']; simp⟩
  · have hu : (e - ρ - e) * birthSign G e s₀ < 0 := by
      rw [sub_sub_cancel_left]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hρ) hpos
    have hv : 0 < (e + ρ - e) * birthSign G e s₀ := by
      rw [add_sub_cancel_left]
      exact mul_pos hρ hpos
    obtain ⟨h1, h2⟩ := hBirth G e s₀ ρ (e - ρ) (e + ρ) S hG hbd hρ hM hS hl hr hu hv
    obtain ⟨h1', -⟩ := hBirth (fun u => flip (G u)) e (Real.pi - s₀) ρ (e - ρ) (e + ρ) S hG'
      hbd' hρ hM' hS' hl hr (by rw [hsgn']; exact hu) (by rw [hsgn']; exact hv)
    rw [hcub'] at h1'
    by_cases h3 : 0 < iteratedDeriv 3 ((G e).height 0) s₀
    · rw [if_pos h3] at h1
      rw [if_neg (by linarith)] at h1'
      exact ⟨-1, 0, by rw [h2]; push_cast; ring, by rw [h1]; simp, by rw [h1']; simp⟩
    · have h3' : 0 < -iteratedDeriv 3 ((G e).height 0) s₀ := by
        rcases lt_or_gt_of_ne hcub with h | h
        · linarith
        · exact absurd h h3
      rw [if_neg h3] at h1
      rw [if_pos h3'] at h1'
      exact ⟨0, -1, by rw [h2]; push_cast; ring, by rw [h1]; simp, by rw [h1']; simp⟩

include hMorse hCount hBirth in
/-- Two regular times of a generic family are related. -/
theorem related_of_generic {G : ℝ → Knot3} (hG : IsSmoothFamily G) (B S : Finset ℝ)
    (σ : ℝ → ℝ) (hBD : ∀ e ∈ B, 0 < e ∧ e < 1 ∧ IsBirthDeathAt G e (σ e))
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ B → (G u).IsMorse)
    (hS : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ S → HasDistinctCriticalValues (G u)) :
    ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → a ∉ B → b ∉ B →
      (B.filter fun e => a < e ∧ e < b).card = n → Related Sup Sdown (G a) (G b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b ha hab hb haB hbB hn
    by_cases hne : (B.filter fun e => a < e ∧ e < b).Nonempty
    · obtain ⟨e, he⟩ := hne
      rw [Finset.mem_filter] at he
      obtain ⟨heB, hae, heb⟩ := he
      obtain ⟨ρ₀, hρ₀, hρ₀B⟩ := exists_pos_forall_lt_abs_sub B e
      obtain ⟨ρ, hρ, hρ1, hρ2, hρ3⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ ≤ (e - a) / 2 ∧
          ρ ≤ (b - e) / 2 :=
        ⟨min ρ₀ (min ((e - a) / 2) ((b - e) / 2)),
          lt_min hρ₀ (lt_min (by linarith) (by linarith)), min_le_left _ _,
          (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
      have hnear : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ B := by
        intro w hw hwe hwB
        have h1 := hρ₀B w hwB hwe
        have h2 : |w - e| ≤ ρ := abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
        linarith
      have hin : ∀ w ∈ Icc (e - ρ) (e + ρ), w ∈ Icc (0 : ℝ) 1 :=
        fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have hlB : e - ρ ∉ B := hnear _ ⟨le_rfl, by linarith⟩ (by linarith)
      have hrB : e + ρ ∉ B := hnear _ ⟨by linarith, le_rfl⟩ (by linarith)
      have hemem : e ∈ B.filter fun e => a < e ∧ e < b := Finset.mem_filter.mpr ⟨heB, hae, heb⟩
      have h1 : Related Sup Sdown (G a) (G (e - ρ)) := by
        refine ih _ ?_ a (e - ρ) ha (by linarith) (by linarith) haB hlB rfl
        rw [← hn]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨e, hemem, ?_⟩)
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
        · rw [Finset.mem_filter]
          intro hx
          linarith [hx.2.2]
      have h3 : Related Sup Sdown (G (e + ρ)) (G b) := by
        refine ih _ ?_ (e + ρ) b (by linarith) (by linarith) hb hrB hbB rfl
        rw [← hn]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨e, hemem, ?_⟩)
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
        · rw [Finset.mem_filter]
          intro hx
          linarith [hx.2.1]
      have h2 : Related Sup Sdown (G (e - ρ)) (G (e + ρ)) :=
        related_of_isBirthDeathAt hBirth hG S (hBD e heB).2.2 hρ
          (fun w hw hwe => hM w (hin w hw) (hnear w hw hwe))
          (fun w hw _ hwS => hS w (hin w hw) hwS)
      exact (h1.trans h2).trans h3
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hnoB : ∀ u ∈ Icc a b, u ∉ B := by
        intro u hu huB
        rcases eq_or_lt_of_le hu.1 with h | h
        · exact haB (h ▸ huB)
        rcases eq_or_lt_of_le hu.2 with h' | h'
        · exact hbB (h' ▸ huB)
        · have hmem : u ∈ B.filter fun e => a < e ∧ e < b :=
            Finset.mem_filter.mpr ⟨huB, h, h'⟩
          rw [hne] at hmem
          exact absurd hmem (Finset.notMem_empty _)
      have hsub : ∀ u ∈ Icc a b, u ∈ Icc (0 : ℝ) 1 :=
        fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact related_of_forall_isMorse hMorse hCount hG S hab
        (fun u hu => hM u (hsub u hu) (hnoB u hu)) (fun u hu huS => hS u (hsub u hu) huS)

end Steps

/-- The final Kontsevich integral is the same for isotopic Morse knots, given that the Kontsevich
integral and the number of critical points are constant along families of Morse knots whose
critical values are pairwise distinct off finitely many times, that a birth of a pair of critical
points multiplies the integral by one of two universal series, according to the direction of the
strand, and that isotopic Morse knots are joined by a family with finitely many births and
deaths. -/
theorem finalIntegral_eq_of_isotopic_of
    (hMorse : ∀ (F : ℝ → Knot3), IsSmoothFamily F → ∀ a b : ℝ, a ≤ b →
      (∀ u ∈ Icc a b, (F u).IsMorse) → ∀ S : Finset ℝ,
      (∀ u ∈ Icc a b, u ∉ S → HasDistinctCriticalValues (F u)) →
      integral (F a) = integral (F b))
    (hCount : ∀ (F : ℝ → Knot3), IsSmoothFamily F → ∀ a b : ℝ, a ≤ b →
      (∀ u ∈ Icc a b, (F u).IsMorse) → numCritical (F a) 0 = numCritical (F b) 0)
    (hBirth : ∃ Sup Sdown : (Completed ℂ 1)ˣ,
      ((Sup : Completed ℂ 1) 0 : ReducedSpace ℂ 1) = 1 ∧
      ((Sdown : Completed ℂ 1) 0 : ReducedSpace ℂ 1) = 1 ∧
      ∀ (F : ℝ → Knot3) (e s₀ ρ u v : ℝ) (S : Finset ℝ), IsSmoothFamily F →
        IsBirthDeathAt F e s₀ → 0 < ρ →
        (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse) →
        (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w)) →
        u ∈ Icc (e - ρ) (e + ρ) → v ∈ Icc (e - ρ) (e + ρ) →
        (u - e) * birthSign F e s₀ < 0 → 0 < (v - e) * birthSign F e s₀ →
          integral (F u) =
              (if 0 < iteratedDeriv 3 ((F e).height 0) s₀ then (Sup : Completed ℂ 1)
                else (Sdown : Completed ℂ 1)) * integral (F v) ∧
            numCritical (F u) 0 = numCritical (F v) 0 + 2)
    (hGen : ∀ K K' : Knot3, K.IsMorse → K'.IsMorse → K.IsotopicB K' →
      ∃ G : ℝ → Knot3, IsSmoothFamily G ∧ G 0 = K ∧ G 1 = K' ∧
        ∃ (B S : Finset ℝ) (σ : ℝ → ℝ),
          (∀ e ∈ B, 0 < e ∧ e < 1 ∧ IsBirthDeathAt G e (σ e)) ∧
          (∀ u ∈ Icc (0 : ℝ) 1, u ∉ B → (G u).IsMorse) ∧
          (∀ u ∈ Icc (0 : ℝ) 1, u ∉ S → HasDistinctCriticalValues (G u)))
    {K K' : Knot3} (hK : K.IsMorse) (hK' : K'.IsMorse) (h : K.IsotopicB K') :
    finalIntegral K = finalIntegral K' := by
  obtain ⟨Sup, Sdown, hSup, hSdown, hB⟩ := hBirth
  have key : ∀ A B : Knot3, A.IsMorse → B.IsMorse → A.IsotopicB B → Related Sup Sdown A B := by
    intro A B hA hB' hAB
    obtain ⟨G, hG, rfl, rfl, Bs, S, σ, hBD, hM, hS⟩ := hGen A B hA hB' hAB
    exact related_of_generic hMorse hCount hB hG Bs S σ hBD hM hS _ 0 1 le_rfl zero_le_one
      le_rfl (fun h0 => lt_irrefl _ (hBD 0 h0).1) (fun h1 => lt_irrefl _ (hBD 1 h1).2.1) rfl
  obtain ⟨a, b, hc, hZ, hZ'⟩ :=
    key roundUnknot hump isMorse_roundUnknot isMorse_hump isotopic_roundUnknot_hump
  rw [numCritical_hump, numCritical_roundUnknot] at hc
  rw [integral_roundUnknot, mul_one] at hZ
  rw [flip_hump, flip_roundUnknot, integral_roundUnknot, mul_one, hZ] at hZ'
  have hu : Sup ^ a * Sdown ^ b = Sdown ^ a * Sup ^ b := Units.ext hZ'
  have hab : a + b = 1 := by
    push_cast at hc
    omega
  have hpow : Sup ^ (a - b) = Sdown ^ (a - b) := by
    rw [zpow_sub, zpow_sub, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
    exact hu
  have hx : (Sup * Sdown⁻¹) ^ (a - b) = 1 := by
    rw [mul_zpow, inv_zpow, hpow, mul_inv_cancel]
  have hd : a - b ≠ 0 := by omega
  have hx0 : (((Sup * Sdown⁻¹ : (Completed ℂ 1)ˣ) : Completed ℂ 1) 0 : ReducedSpace ℂ 1) = 1 := by
    rw [Units.val_mul, mul_apply_zero, hSup, inv_apply_zero hSdown, one_mul]
  have hSS : Sup = Sdown := mul_inv_eq_one.mp (eq_one_of_zpow_eq_one hx0 hd hx)
  subst hSS
  have hS : integral hump = (Sup : Completed ℂ 1) := by
    rw [hZ, ← zpow_add, hab, zpow_one]
  obtain ⟨a', b', hc', hZK, -⟩ := key K K' hK hK' h
  obtain ⟨p, hp⟩ := even_numCritical hK
  obtain ⟨p', hp'⟩ := even_numCritical hK'
  have e1 : (p + p) / 2 = p := by omega
  have e2 : (p' + p') / 2 = p' := by omega
  rw [finalIntegral_knot hK, finalIntegral_knot hK', hZK, hS, Ring.inverse_unit, hp, hp', e1, e2,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    mul_comm ((Sup ^ a' * Sup ^ b' : (Completed ℂ 1)ˣ) : Completed ℂ 1), mul_assoc,
    ← Units.val_mul]
  congr 2
  rw [hp, hp'] at hc'
  push_cast at hc'
  have hpp : (p' : ℤ) = p + (a' + b') := by linarith
  rw [← zpow_natCast, ← zpow_natCast, inv_zpow', inv_zpow', ← zpow_add, ← zpow_add, hpp]
  congr 1
  ring

end Invariance

end Kontsevich

end
