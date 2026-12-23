/-
The final Kontsevich integral is an invariant of Morse links, from the events of a generic isotopy.
-/
import Canon.Lemmas.Kontsevich.Link.Defs
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.MorseExtension

/-!
# Invariance of the final Kontsevich integral of links: the assembly

Along a generic isotopy between two Morse links the Kontsevich integral and the numbers of
critical points of the components do not change as long as the link stays a Morse link.  At a
birth of a pair of critical points on a component the integral is multiplied, along the circle of
that component, by the integral of the hump, and the component gains one maximum, while the
other components keep theirs.  The final integral divides the integral, along each circle, by the
power of the integral of the hump that counts the maxima of the component, so it does not change
at a birth either, and it is the same for isotopic Morse links.

That the factor of a birth is the integral of the hump, whatever the direction of the strand, is
a fact on knots (`Kontsevich.Invariance.ZigzagProfile.series_eq_integral_hump`); so, unlike for
knots, no half-turn of the links is needed here.

## Main statements

* `ChordDiagram.Completed.foldr_connectedSum_absorb`: a connected sum along one circle is
  absorbed by the connected sums along all circles.
* `Kontsevich.LinkInvariance.eq_of_forall_step`: a function of the time that does not change
  along the intervals free of finitely many times, nor across these times, takes the same value
  at any two other times.
* `Kontsevich.LinkInvariance.finalIntegral_ofMorse_eq_of_isotopic_of`,
  `Kontsevich.LinkInvariance.finalIntegral_eq_of_isotopic_of`: the final integral of isotopic
  links is the same, given the invariance along Morse families, the constancy of the numbers of
  critical points, the rule at a birth and the existence of generic isotopies.
-/

open scoped Manifold ContDiff

open ChordDiagram Set

noncomputable section

namespace ChordDiagram

variable {k : ℕ} {R : Type*} [CommRing R]

/-- Taking the connected sum with `c` along the circle `i` and then connected sums with `a j`
along all the circles `j` is taking connected sums with `b j` along all the circles, if
`a i * c = b i` and `a j = b j` on the other circles. -/
theorem Completed.foldr_connectedSum_absorb (a b : Fin k → Completed R 1) (i : Fin k)
    (c : Completed R 1) (hi : a i * c = b i) (hj : ∀ j, j ≠ i → a j = b j) (x : Completed R k) :
    (List.finRange k).foldr (fun j y => Completed.connectedSum j (a j) y)
        (Completed.connectedSum i c x)
      = (List.finRange k).foldr (fun j y => Completed.connectedSum j (b j) y) x := by
  have key : ∀ l : List (Fin k), l.Nodup →
      l.foldr (fun j y => Completed.connectedSum j (a j) y) (Completed.connectedSum i c x)
        = if i ∈ l then l.foldr (fun j y => Completed.connectedSum j (b j) y) x
          else Completed.connectedSum i c
            (l.foldr (fun j y => Completed.connectedSum j (b j) y) x) := by
    intro l hl
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldr_cons, List.foldr_cons, ih hl.2]
      by_cases hji : j = i
      · subst hji
        rw [if_neg hl.1, if_pos List.mem_cons_self, ← Completed.connectedSum_mul, hi]
      · have hmem : i ∈ j :: l ↔ i ∈ l := by
          rw [List.mem_cons]
          exact or_iff_right (Ne.symm hji)
        rw [hj j hji]
        by_cases hil : i ∈ l
        · rw [if_pos hil, if_pos (hmem.2 hil)]
        · rw [if_neg hil, if_neg fun h => hil (hmem.1 h),
            Completed.connectedSum_connectedSum_comm]
  rw [key _ (List.nodup_finRange k), if_pos (List.mem_finRange i)]

end ChordDiagram

namespace Kontsevich

namespace LinkInvariance

variable {k : ℕ}

/-- A function of the time in `[0, 1]` that takes the same value at the two ends of every
interval free of the times of a finite set `B`, and on the two sides of every time of `B`, takes
the same value at any two times off `B`. -/
theorem eq_of_forall_step {α : Type*} (f : ℝ → α) (B : Finset ℝ)
    (hreg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (∀ u ∈ Icc a b, u ∉ B) → f a = f b)
    (hjump : ∀ e ∈ B, ∀ ρ : ℝ, 0 < ρ → 0 ≤ e - ρ → e + ρ ≤ 1 →
      (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ B) → f (e - ρ) = f (e + ρ))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (haB : a ∉ B) (hbB : b ∉ B) :
    f a = f b := by
  suffices key : ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → a ∉ B → b ∉ B →
      (B.filter fun e => a < e ∧ e < b).card = n → f a = f b from
    key _ a b ha hab hb haB hbB rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b ha hab hb haB hbB hn
    by_cases hne : (B.filter fun e => a < e ∧ e < b).Nonempty
    · obtain ⟨e, he⟩ := hne
      rw [Finset.mem_filter] at he
      obtain ⟨heB, hae, heb⟩ := he
      -- a neighbourhood of `e` inside `(a, b)` without other times of `B`
      obtain ⟨ρ₀, hρ₀, hρ₀B⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ x ∈ B, x ≠ e → ρ₀ < |x - e| := by
        by_cases hB' : (B.erase e).Nonempty
        · refine ⟨(B.erase e).inf' hB' (fun x => |x - e|) / 2, ?_, fun x hx hxe => ?_⟩
          · refine half_pos ((Finset.lt_inf'_iff hB').2 fun x hx => ?_)
            exact abs_pos.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hx))
          · have h1 : (B.erase e).inf' hB' (fun x => |x - e|) ≤ |x - e| :=
              Finset.inf'_le _ (Finset.mem_erase.2 ⟨hxe, hx⟩)
            have h2 : 0 < |x - e| := abs_pos.2 (sub_ne_zero.2 hxe)
            linarith
        · refine ⟨1, one_pos, fun x hx hxe => ?_⟩
          exact absurd ⟨x, Finset.mem_erase.2 ⟨hxe, hx⟩⟩ hB'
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
      have hlB : e - ρ ∉ B := hnear _ ⟨le_rfl, by linarith⟩ (by linarith)
      have hrB : e + ρ ∉ B := hnear _ ⟨by linarith, le_rfl⟩ (by linarith)
      have hemem : e ∈ B.filter fun e => a < e ∧ e < b := Finset.mem_filter.mpr ⟨heB, hae, heb⟩
      have h1 : f a = f (e - ρ) := by
        refine ih _ ?_ a (e - ρ) ha (by linarith) (by linarith) haB hlB rfl
        rw [← hn]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨e, hemem, ?_⟩)
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
        · rw [Finset.mem_filter]
          intro hx
          linarith [hx.2.2]
      have h3 : f (e + ρ) = f b := by
        refine ih _ ?_ (e + ρ) b (by linarith) (by linarith) hb hrB hbB rfl
        rw [← hn]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨e, hemem, ?_⟩)
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
        · rw [Finset.mem_filter]
          intro hx
          linarith [hx.2.1]
      have h2 : f (e - ρ) = f (e + ρ) :=
        hjump e heB ρ hρ (by linarith) (by linarith) hnear
      exact (h1.trans h2).trans h3
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine hreg a b ha hab hb fun u hu huB => ?_
      rcases eq_or_lt_of_le hu.1 with h | h
      · exact haB (h ▸ huB)
      rcases eq_or_lt_of_le hu.2 with h' | h'
      · exact hbB (h' ▸ huB)
      · have hmem : u ∈ B.filter fun e => a < e ∧ e < b :=
          Finset.mem_filter.mpr ⟨huB, h, h'⟩
        rw [hne] at hmem
        exact absurd hmem (Finset.notMem_empty _)

section Steps

variable
  (hMorse : ∀ (F : ℝ → Link3 k), IsSmoothFamily F → ∀ a b : ℝ, a ≤ b →
    (∀ u ∈ Icc a b, (F u).IsMorse) → ∀ S : Finset ℝ,
    (∀ u ∈ Icc a b, u ∉ S → HasDistinctCriticalValues (F u)) → integral (F a) = integral (F b))
  (hCount : ∀ (F : ℝ → Link3 k), IsSmoothFamily F → ∀ a b : ℝ, a ≤ b →
    (∀ u ∈ Icc a b, (F u).IsMorse) → ∀ i, numCritical (F a) i = numCritical (F b) i)
  (hBirth : ∀ (F : ℝ → Link3 k) (e : ℝ) (i : Fin k) (s₀ ρ u v : ℝ) (S : Finset ℝ),
    IsSmoothFamily F → IsBirthDeathAt F e i s₀ → 0 < ρ →
    (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse) →
    (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w)) →
    u ∈ Icc (e - ρ) (e + ρ) → v ∈ Icc (e - ρ) (e + ρ) →
    (u - e) * birthSign F e i s₀ < 0 → 0 < (v - e) * birthSign F e i s₀ →
      integral (F u) = Completed.connectedSum i (integral hump) (integral (F v)) ∧
        numCritical (F u) i = numCritical (F v) i + 2 ∧
        ∀ j, j ≠ i → numCritical (F u) j = numCritical (F v) j)

include hMorse hCount in
/-- The final integral is the same at the two ends of a family of Morse links. -/
theorem finalIntegral_ofMorse_eq_of_forall_isMorse {G : ℝ → Link3 k} (hG : IsSmoothFamily G)
    (S : Finset ℝ) {a b : ℝ} (hab : a ≤ b) (hM : ∀ u ∈ Icc a b, (G u).IsMorse)
    (hS : ∀ u ∈ Icc a b, u ∉ S → HasDistinctCriticalValues (G u)) :
    finalIntegral.ofMorse (G a) = finalIntegral.ofMorse (G b) := by
  have hnum : finalIntegral.numMaxima (G a) = finalIntegral.numMaxima (G b) := by
    funext i
    unfold finalIntegral.numMaxima
    rw [hCount G hG a b hab hM i]
  unfold finalIntegral.ofMorse
  rw [hMorse G hG a b hab hM S hS, hnum]

include hBirth in
/-- The final integral is the same on the two sides of a birth or death of a pair of critical
points: the factor of the birth is divided out with the new maximum. -/
theorem finalIntegral_ofMorse_eq_of_isBirthDeathAt {G : ℝ → Link3 k} (hG : IsSmoothFamily G)
    (S : Finset ℝ) {e : ℝ} {i : Fin k} {s₀ ρ : ℝ} (hbd : IsBirthDeathAt G e i s₀) (hρ : 0 < ρ)
    (hM : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (G w).IsMorse)
    (hS : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (G w)) :
    finalIntegral.ofMorse (G (e - ρ)) = finalIntegral.ofMorse (G (e + ρ)) := by
  have hsgn : birthSign G e i s₀ ≠ 0 := mul_ne_zero hbd.speed hbd.cubic
  have hl : e - ρ ∈ Icc (e - ρ) (e + ρ) := ⟨le_rfl, by linarith⟩
  have hr : e + ρ ∈ Icc (e - ρ) (e + ρ) := ⟨by linarith, le_rfl⟩
  -- `u` on the side of the pair, `v` on the other side
  have key : ∀ u v : ℝ, u ∈ Icc (e - ρ) (e + ρ) → v ∈ Icc (e - ρ) (e + ρ) →
      (u - e) * birthSign G e i s₀ < 0 → 0 < (v - e) * birthSign G e i s₀ →
      finalIntegral.ofMorse (G u) = finalIntegral.ofMorse (G v) := by
    intro u v hu hv hub hvb
    obtain ⟨h1, h2, h3⟩ := hBirth G e i s₀ ρ u v S hG hbd hρ hM hS hu hv hub hvb
    unfold finalIntegral.ofMorse
    rw [h1]
    refine Completed.foldr_connectedSum_absorb _ _ i _ ?_ (fun j hj => ?_) _
    · have hnum : finalIntegral.numMaxima (G u) i = finalIntegral.numMaxima (G v) i + 1 := by
        unfold finalIntegral.numMaxima
        rw [h2]
        exact Nat.add_div_right _ two_pos
      rw [hnum, pow_succ, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_integral hump), mul_one]
    · unfold finalIntegral.numMaxima
      rw [h3 j hj]
  rcases lt_or_gt_of_ne hsgn with hneg | hpos
  · refine (key (e + ρ) (e - ρ) hr hl ?_ ?_).symm
    · rw [add_sub_cancel_left]
      exact mul_neg_of_pos_of_neg hρ hneg
    · rw [sub_sub_cancel_left]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hρ) hneg
  · refine key (e - ρ) (e + ρ) hl hr ?_ ?_
    · rw [sub_sub_cancel_left]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hρ) hpos
    · rw [add_sub_cancel_left]
      exact mul_pos hρ hpos

include hMorse hCount hBirth in
/-- The final integral is the same at the two ends of a generic family of links: a family of
links that are Morse links off finitely many times, at each of which a pair of critical points
is born or dies on one component. -/
theorem finalIntegral_ofMorse_eq_of_generic {G : ℝ → Link3 k} (hG : IsSmoothFamily G)
    (B S : Finset ℝ)
    (hBD : ∀ e ∈ B, 0 < e ∧ e < 1 ∧ ∃ (i : Fin k) (s : ℝ), IsBirthDeathAt G e i s)
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ B → (G u).IsMorse)
    (hS : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ S → HasDistinctCriticalValues (G u)) :
    finalIntegral.ofMorse (G 0) = finalIntegral.ofMorse (G 1) := by
  refine eq_of_forall_step (fun u => finalIntegral.ofMorse (G u)) B ?_ ?_ le_rfl zero_le_one
    le_rfl (fun h0 => lt_irrefl _ (hBD 0 h0).1) (fun h1 => lt_irrefl _ (hBD 1 h1).2.1)
  · intro a b ha hab hb hnoB
    have hsub : ∀ u ∈ Icc a b, u ∈ Icc (0 : ℝ) 1 :=
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact finalIntegral_ofMorse_eq_of_forall_isMorse hMorse hCount hG S hab
      (fun u hu => hM u (hsub u hu) (hnoB u hu)) (fun u hu huS => hS u (hsub u hu) huS)
  · intro e heB ρ hρ hl hr hnear
    have hin : ∀ w ∈ Icc (e - ρ) (e + ρ), w ∈ Icc (0 : ℝ) 1 :=
      fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    obtain ⟨i, s, hbd⟩ := (hBD e heB).2.2
    exact finalIntegral_ofMorse_eq_of_isBirthDeathAt hBirth hG S hbd hρ
      (fun w hw hwe => hM w (hin w hw) (hnear w hw hwe))
      (fun w hw _ hwS => hS w (hin w hw) hwS)

end Steps

/-- The quotient of the Kontsevich integral by the powers of the integral of the hump that
count the maxima of the components is the same for isotopic Morse links, given that the
Kontsevich integral and the numbers of critical points of the components are constant along
families of Morse links whose critical values are pairwise distinct off finitely many times,
that a birth of a pair of critical points on a component multiplies the integral by the integral
of the hump along the circle of the component and adds two critical points to the component,
and that isotopic Morse links are joined by a family with finitely many births and deaths. -/
theorem finalIntegral_ofMorse_eq_of_isotopic_of
    (hMorse : ∀ (F : ℝ → Link3 k), IsSmoothFamily F → ∀ a b : ℝ, a ≤ b →
      (∀ u ∈ Icc a b, (F u).IsMorse) → ∀ S : Finset ℝ,
      (∀ u ∈ Icc a b, u ∉ S → HasDistinctCriticalValues (F u)) →
      integral (F a) = integral (F b))
    (hCount : ∀ (F : ℝ → Link3 k), IsSmoothFamily F → ∀ a b : ℝ, a ≤ b →
      (∀ u ∈ Icc a b, (F u).IsMorse) → ∀ i, numCritical (F a) i = numCritical (F b) i)
    (hBirth : ∀ (F : ℝ → Link3 k) (e : ℝ) (i : Fin k) (s₀ ρ u v : ℝ) (S : Finset ℝ),
      IsSmoothFamily F → IsBirthDeathAt F e i s₀ → 0 < ρ →
      (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse) →
      (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w)) →
      u ∈ Icc (e - ρ) (e + ρ) → v ∈ Icc (e - ρ) (e + ρ) →
      (u - e) * birthSign F e i s₀ < 0 → 0 < (v - e) * birthSign F e i s₀ →
        integral (F u) = Completed.connectedSum i (integral hump) (integral (F v)) ∧
          numCritical (F u) i = numCritical (F v) i + 2 ∧
          ∀ j, j ≠ i → numCritical (F u) j = numCritical (F v) j)
    (hGen : ∀ L L' : Link3 k, L.IsMorse → L'.IsMorse → L.IsotopicB L' →
      ∃ G : ℝ → Link3 k, IsSmoothFamily G ∧ G 0 = L ∧ G 1 = L' ∧
        ∃ B S : Finset ℝ,
          (∀ e ∈ B, 0 < e ∧ e < 1 ∧ ∃ (i : Fin k) (s : ℝ), IsBirthDeathAt G e i s) ∧
          (∀ u ∈ Icc (0 : ℝ) 1, u ∉ B → (G u).IsMorse) ∧
          (∀ u ∈ Icc (0 : ℝ) 1, u ∉ S → HasDistinctCriticalValues (G u)))
    {L L' : Link3 k} (hL : L.IsMorse) (hL' : L'.IsMorse) (h : L.IsotopicB L') :
    finalIntegral.ofMorse L = finalIntegral.ofMorse L' := by
  obtain ⟨G, hG, rfl, rfl, B, S, hBD, hM, hS⟩ := hGen L L' hL hL' h
  exact finalIntegral_ofMorse_eq_of_generic hMorse hCount hBirth hG B S hBD hM hS

/-- The final Kontsevich integral is the same for isotopic links, Morse links or not, given the
four facts of `Kontsevich.LinkInvariance.finalIntegral_ofMorse_eq_of_isotopic_of`. -/
theorem finalIntegral_eq_of_isotopic_of
    (hMorse : ∀ (F : ℝ → Link3 k), IsSmoothFamily F → ∀ a b : ℝ, a ≤ b →
      (∀ u ∈ Icc a b, (F u).IsMorse) → ∀ S : Finset ℝ,
      (∀ u ∈ Icc a b, u ∉ S → HasDistinctCriticalValues (F u)) →
      integral (F a) = integral (F b))
    (hCount : ∀ (F : ℝ → Link3 k), IsSmoothFamily F → ∀ a b : ℝ, a ≤ b →
      (∀ u ∈ Icc a b, (F u).IsMorse) → ∀ i, numCritical (F a) i = numCritical (F b) i)
    (hBirth : ∀ (F : ℝ → Link3 k) (e : ℝ) (i : Fin k) (s₀ ρ u v : ℝ) (S : Finset ℝ),
      IsSmoothFamily F → IsBirthDeathAt F e i s₀ → 0 < ρ →
      (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse) →
      (∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w)) →
      u ∈ Icc (e - ρ) (e + ρ) → v ∈ Icc (e - ρ) (e + ρ) →
      (u - e) * birthSign F e i s₀ < 0 → 0 < (v - e) * birthSign F e i s₀ →
        integral (F u) = Completed.connectedSum i (integral hump) (integral (F v)) ∧
          numCritical (F u) i = numCritical (F v) i + 2 ∧
          ∀ j, j ≠ i → numCritical (F u) j = numCritical (F v) j)
    (hGen : ∀ L L' : Link3 k, L.IsMorse → L'.IsMorse → L.IsotopicB L' →
      ∃ G : ℝ → Link3 k, IsSmoothFamily G ∧ G 0 = L ∧ G 1 = L' ∧
        ∃ B S : Finset ℝ,
          (∀ e ∈ B, 0 < e ∧ e < 1 ∧ ∃ (i : Fin k) (s : ℝ), IsBirthDeathAt G e i s) ∧
          (∀ u ∈ Icc (0 : ℝ) 1, u ∉ B → (G u).IsMorse) ∧
          (∀ u ∈ Icc (0 : ℝ) 1, u ∉ S → HasDistinctCriticalValues (G u)))
    {L L' : Link3 k} (h : L.IsotopicB L') : finalIntegral L = finalIntegral L' :=
  finalIntegral.extend_eq_of_isotopic
    (fun _ _ h₁ h₂ h₁₂ =>
      finalIntegral_ofMorse_eq_of_isotopic_of hMorse hCount hBirth hGen h₁ h₂ h₁₂) h

end LinkInvariance

end Kontsevich

end
