/-
The caps and cups of a narrow plat contribute negligibly to its Kontsevich integral.
-/
import Canon.Lemmas.Kontsevich.Plat.CapWordBound
import Canon.Lemmas.Kontsevich.Plat.DatumForms
import Canon.Lemmas.Kontsevich.Plat.TermLimit
import Canon.Lemmas.Kontsevich.Plat.WordDatum

/-!
# The caps and cups of a narrow plat are negligible

Let the tips of the caps of a plat lie at heights that differ by at least `1`, so that at most
one cap is curved at a time, and let every cap be narrow: half the distance of its two places
is at most `η` times the distance from its legs to the places of the caps with higher tips.
Then the iterated integral over the heights above `1` of a nonempty word that has a completion
without isolated chord is at most a constant times `η`; the constant depends on the word, on
the heights of the tips and on the permutation of the plat, not on the positions.  The same
holds below the height `-1`.

Consequently, for a family of such plats whose caps become narrow like a power of the
parameter, these iterated integrals are negligible: these are the hypotheses on the caps and
cups of `Kontsevich.Plat.tendsto_term_of_tendsto_kappa_holBetween`.

## Main results

* `Kontsevich.Plat.Datum.exists_norm_aboveCoeff_le`, `Datum.exists_norm_belowCoeff_le`: the
  bounds, uniform in the positions.
* `Kontsevich.Plat.mem_negligible_aboveCoeff_picture`,
  `Kontsevich.Plat.mem_negligible_belowCoeff_picture`: negligibility for a family.
* `Kontsevich.Plat.mem_negligible_aboveCoeff_hierDatum`,
  `Kontsevich.Plat.mem_negligible_belowCoeff_hierDatum`: the hierarchical plats of a plat word,
  whose caps are narrow at the scale `ε` (`Kontsevich.Plat.norm_hierBase_sub_partner_le`).
-/

open Set Filter Topology MeasureTheory KZAssociator ChordDiagram

noncomputable section

namespace Kontsevich

namespace Plat

open LinkInvariance Invariance Braid StrandChord.Plat

variable {n k : ℕ}

namespace Datum

/-- A bound above all the tips of a plat. -/
private theorem exists_H_lt (D : Datum n) : ∃ B : ℝ, ∀ s, D.H s < B := by
  obtain ⟨B, hB⟩ := (Set.finite_range D.H).bddAbove
  exact ⟨B + 1, fun s => lt_of_le_of_lt (hB (mem_range_self s)) (lt_add_one B)⟩

/-- Two different edges of a plat whose top places lie in one pair are the two edges at the
tip of the cap of that pair. -/
private theorem exists_cap_of_slot_eq {D : Datum n} (hD : D.IsPlat) {f : Fin k → Fin n}
    {g : Fin n → Fin k} (hf : IsBase D.τ f g) {a b : Fin (2 * n)} (hab : a ≠ b)
    (hs : slot (D.τ a) = slot (D.τ b)) :
    ∃ e, (D.picture f g).up e = true ∧
      ((a, b) = (e, (D.picture f g).succ e) ∨ (a, b) = ((D.picture f g).succ e, e)) := by
  have hp : D.τ a = partner (D.τ b) := by
    rcases eq_or_eq_partner_of_slot_eq hs with h | h
    · exact absurd (D.τ.injective h) hab
    · exact h
  have hpar := partner_mod_two (D.τ b)
  rw [← hp, hD.parity a, hD.parity b] at hpar
  rcases Nat.mod_two_eq_zero_or_one (a : ℕ) with ha | ha
  · have h : (D.picture f g).succ a = b := by
      rw [D.picture_succ hD hf, edgeSucc_of_even hD.parity ha, hp, partner_partner,
        Equiv.symm_apply_apply]
    exact ⟨a, decide_eq_true ha, Or.inl (congrArg (Prod.mk a) h.symm)⟩
  · have hb : (b : ℕ) % 2 = 0 := by omega
    have h : (D.picture f g).succ b = a := by
      rw [D.picture_succ hD hf, edgeSucc_of_even hD.parity hb, ← hp, Equiv.symm_apply_apply]
    exact ⟨b, decide_eq_true hb, Or.inr (congrArg (fun z => (z, b)) h.symm)⟩

/-- Two different edges of a plat whose bottom places lie in one pair are the two edges at the
tip of the cup of that pair. -/
private theorem exists_cup_of_slot_eq {D : Datum n} (hD : D.IsPlat) {f : Fin k → Fin n}
    {g : Fin n → Fin k} (hf : IsBase D.τ f g) {a b : Fin (2 * n)} (hab : a ≠ b)
    (hs : slot a = slot b) :
    ∃ e, (D.picture f g).up e = false ∧
      ((a, b) = (e, (D.picture f g).succ e) ∨ (a, b) = ((D.picture f g).succ e, e)) := by
  have hp : a = partner b := by
    rcases eq_or_eq_partner_of_slot_eq hs with h | h
    · exact absurd h hab
    · exact h
  have hpar := partner_mod_two b
  rw [← hp] at hpar
  rcases Nat.mod_two_eq_zero_or_one (a : ℕ) with ha | ha
  · have hb : (b : ℕ) % 2 = 1 := by omega
    have h : (D.picture f g).succ b = a := by
      rw [D.picture_succ hD hf, edgeSucc_of_odd _ hb, ← hp]
    exact ⟨b, decide_eq_false (by omega), Or.inr (congrArg (fun z => (z, b)) h.symm)⟩
  · have h : (D.picture f g).succ a = b := by
      rw [D.picture_succ hD hf, edgeSucc_of_odd _ ha, hp, partner_partner]
    exact ⟨a, decide_eq_false (by omega), Or.inl (congrArg (Prod.mk a) h.symm)⟩

/-- **The caps of a narrow plat are small.**  Let `D₀` be a plat whose tips lie at heights that
differ by at least `1`, and `v` a nonempty word of pairs of its edges that has a completion
`v ++ x` without isolated chord.  Then there is a constant `K` such that for every plat `D` with
the same tips and the same permutation, and every `η ≤ 1` such that half the width of each cap
of `D` is at most `η` times the distance from its legs to the places of the caps with higher
tips, the iterated integral of `v` over the heights above `1` is at most `K * η`. -/
theorem exists_norm_aboveCoeff_le (D₀ : Datum n) (hD₀ : D₀.IsPlat) {f : Fin k → Fin n}
    {g : Fin n → Fin k} (hf : IsBase D₀.τ f g)
    (hH : ∀ s s', s ≠ s' → D₀.H s + 1 ≤ D₀.H s' ∨ D₀.H s' + 1 ≤ D₀.H s)
    (v x : List (Fin (2 * n) × Fin (2 * n))) (hv : v ≠ []) (hl : ∀ q ∈ v ++ x, q.1 ≠ q.2)
    (hx : ¬ (wordDiagram (D₀.picture f g).up (D₀.picture f g).comp (D₀.picture f g).rank
      (v ++ x).get).HasIsolatedChord) :
    ∃ K : ℝ, ∀ D : Datum n, D.IsPlat → D.H = D₀.H → D.τ = D₀.τ → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (∀ p q, D.H (slot p) + 1 ≤ D.H (slot q) → ∀ s,
        ‖D.x p - D.x (partner p)‖ / 2 ≤ η * ‖legPos D.x p s - D.x q‖) →
      ‖aboveCoeff (D.picture f g).toPicture 1 v‖ ≤ K * η := by
  classical
  have hM := D₀.isMorseLike_picture hD₀ hf
  obtain ⟨C, hC, hC1, hC2⟩ := exists_abs_deriv_capProfile_le
  obtain ⟨B, hB⟩ := D₀.exists_H_lt
  have h2 := hD₀.two_le_H
  set lev : Fin (2 * n) × Fin (2 * n) → ℝ := fun q =>
    min (D₀.H (slot (D₀.τ q.1))) (D₀.H (slot (D₀.τ q.2))) with hlev
  have hlev1 : ∀ q, lev q ≤ D₀.H (slot (D₀.τ q.1)) := fun q => min_le_left _ _
  have hlev2 : ∀ q, lev q ≤ D₀.H (slot (D₀.τ q.2)) := fun q => min_le_right _ _
  have hlev3 : ∀ q, 2 ≤ lev q := fun q => le_min (h2 _) (h2 _)
  obtain ⟨K, hK⟩ := exists_norm_clipBelow_wordIntegral_le_of_caps (M := D₀.picture f g)
    hM.mem_order hM.nodup_order hM.up_succ hM.hi_succ (b := 1) (B := B) hC lev
    (fun q => Ioo (lev q - 1) (lev q)) (fun q => measurableSet_Ioo)
    (fun q t ht => ⟨by linarith [ht.1, hlev3 q], ht.2.trans_le ((hlev1 q).trans (hB _).le)⟩)
    (fun q t ht => ⟨⟨by
        show -D₀.H (slot q.1) < t
        linarith [ht.1, hlev3 q, h2 (slot q.1)], ht.2.trans_le (hlev1 q)⟩, ⟨by
        show -D₀.H (slot q.2) < t
        linarith [ht.1, hlev3 q, h2 (slot q.2)], ht.2.trans_le (hlev2 q)⟩⟩)
    v x hl hx hv
  refine ⟨K, fun D hD hDH hDτ η hη0 hη1 hw => ?_⟩
  obtain ⟨x', H', Z', τ'⟩ := D
  dsimp only at hDH hDτ
  subst hDH hDτ
  set D : Datum n := ⟨x', D₀.H, Z', D₀.τ⟩ with hDdef
  have hf' : IsBase D.τ f g := hf
  refine hK D.pos η hη0 hη1 ?_ ?_ ?_
  · -- the forms vanish where both caps are vertical
    intro (q : Fin (2 * n) × Fin (2 * n)) t ht ha1 ha2 hJ
    have ht1 : t < lev q := lt_min ha1.2 ha2.2
    have ht2 : t ≤ lev q - 1 := by
      by_contra hcon
      exact hJ ⟨not_le.1 hcon, ht1⟩
    exact form_eq_zero_of_one_le hD f g (e := q.1) (e' := q.2) ht.le (by linarith [hlev1 q])
      (by linarith [hlev2 q])
  · -- the two legs of a cap
    intro (e : Fin (2 * n)) he (q : Fin (2 * n) × Fin (2 * n)) hq t ht
    have he' : (e : ℕ) % 2 = 0 := of_decide_eq_true he
    have hsucc : D₀.τ ((D₀.picture f g).succ e) = partner (D₀.τ e) :=
      (congrArg D₀.τ ((D₀.picture_succ hD₀ hf e).trans (edgeSucc_of_even hD₀.parity he'))).trans
        (Equiv.apply_symm_apply _ _)
    have hs : slot (D₀.τ ((D₀.picture f g).succ e)) = slot (D₀.τ e) :=
      (congrArg slot hsucc).trans (slot_partner _)
    have hq' : lev q = D₀.H (slot (D₀.τ e)) := by
      rcases hq with rfl | rfl
      · exact (congrArg (fun s => min (D₀.H (slot (D₀.τ e))) (D₀.H s)) hs).trans (min_self _)
      · exact (congrArg (fun s => min (D₀.H s) (D₀.H (slot (D₀.τ e)))) hs).trans (min_self _)
    rw [hq'] at ht
    have ht1 : 1 ≤ t := by linarith [ht.1, h2 (slot (D₀.τ e))]
    have hpos : 0 < D₀.H (slot (D₀.τ e)) - t := sub_pos.2 ht.2
    have hpair : (D.picture f g).form (e, (D₀.picture f g).succ e) t =
        -((deriv capProfile (D₀.H (slot (D₀.τ e)) - t) /
          capProfile (D₀.H (slot (D₀.τ e)) - t) : ℝ) : ℂ) :=
      form_cap_pair hD f g (e := e) (e' := (D₀.picture f g).succ e) hsucc ht1 ht.2
    have hform : ‖Picture.form ⟨(D₀.picture f g).c, (D₀.picture f g).up, (D₀.picture f g).lo,
        (D₀.picture f g).hi, D.pos⟩ q t‖ =
        |deriv capProfile (D₀.H (slot (D₀.τ e)) - t)| /
          capProfile (D₀.H (slot (D₀.τ e)) - t) := by
      have hn : ‖(D.picture f g).form (e, (D₀.picture f g).succ e) t‖ =
          |deriv capProfile (D₀.H (slot (D₀.τ e)) - t)| /
            capProfile (D₀.H (slot (D₀.τ e)) - t) := by
        rw [hpair, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos (capProfile_pos hpos)]
      rcases hq with rfl | rfl
      · exact hn
      · exact (congrArg norm (Picture.form_swap (D.picture f g).toPicture e
          ((D₀.picture f g).succ e) t)).trans hn
    have habs : |t - (D₀.picture f g).hi e| = D₀.H (slot (D₀.τ e)) - t := by
      show |t - D₀.H (slot (D₀.τ e))| = _
      rw [abs_of_neg (by linarith), neg_sub]
    rw [hform, habs]
    exact hC2 _ hpos
  · -- a leg of a cap and an edge whose cap is vertical
    intro (q : Fin (2 * n) × Fin (2 * n)) hq t ht
    have hrhs : 0 ≤ η * (C * |t - lev q| ^ (-(1 / 2) : ℝ)) :=
      mul_nonneg hη0 (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))
    have hlong : ∀ a b : Fin (2 * n), D₀.H (slot (D₀.τ a)) + 1 ≤ D₀.H (slot (D₀.τ b)) →
        t ∈ Ioo (D₀.H (slot (D₀.τ a)) - 1) (D₀.H (slot (D₀.τ a))) →
        ‖(D.picture f g).form (a, b) t‖ ≤
          η * (C * |t - D₀.H (slot (D₀.τ a))| ^ (-(1 / 2) : ℝ)) := by
      intro a b hab ht
      have ht1 : 1 ≤ t := by linarith [ht.1, h2 (slot (D₀.τ a))]
      have hpos : 0 < D₀.H (slot (D₀.τ a)) - t := sub_pos.2 ht.2
      refine (norm_form_cap_le hD f g (e := a) (e' := b) hη0 ht1 ht.2
        (by linarith [ht.2] : t + 1 ≤ D₀.H (slot (D₀.τ b)))
        (hw (D₀.τ a) (D₀.τ b) hab _)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hη0
      rw [abs_of_neg (by linarith : t - D₀.H (slot (D₀.τ a)) < 0), neg_sub]
      exact (le_abs_self _).trans (hC1 _ hpos)
    by_cases hab : q.1 = q.2
    · have h0 : Picture.form ⟨(D₀.picture f g).c, (D₀.picture f g).up, (D₀.picture f g).lo,
          (D₀.picture f g).hi, D.pos⟩ q t = 0 := by
        unfold Picture.form
        rw [hab, sub_self, zero_div]
      rw [h0, norm_zero]
      exact hrhs
    by_cases hs : slot (D₀.τ q.1) = slot (D₀.τ q.2)
    · exact absurd (exists_cap_of_slot_eq hD hf' hab hs) hq
    rcases hH _ _ hs with h1 | h1
    · have hq' : lev q = D₀.H (slot (D₀.τ q.1)) := min_eq_left (by linarith)
      rw [hq'] at ht ⊢
      exact hlong q.1 q.2 h1 ht
    · have hq' : lev q = D₀.H (slot (D₀.τ q.2)) := min_eq_right (by linarith)
      rw [hq'] at ht ⊢
      exact le_trans (le_of_eq (congrArg norm
        (Picture.form_swap (D.picture f g).toPicture q.2 q.1 t))) (hlong q.2 q.1 h1 ht)

/-- **The cups of a narrow plat are small.**  Let `D₀` be a plat whose tips lie at heights that
differ by at least `1`, and `y` a nonempty word of pairs of its edges that has a completion
`x ++ y` without isolated chord.  Then there is a constant `K` such that for every plat `D` with
the same tips and the same permutation, and every `η ≤ 1` such that half the width of each cup
of `D` is at most `η` times the distance from its legs to the places of the cups with lower
tips, the iterated integral of `y` over the heights below `-1` is at most `K * η`. -/
theorem exists_norm_belowCoeff_le (D₀ : Datum n) (hD₀ : D₀.IsPlat) {f : Fin k → Fin n}
    {g : Fin n → Fin k} (hf : IsBase D₀.τ f g)
    (hH : ∀ s s', s ≠ s' → D₀.H s + 1 ≤ D₀.H s' ∨ D₀.H s' + 1 ≤ D₀.H s)
    (x y : List (Fin (2 * n) × Fin (2 * n))) (hy : y ≠ []) (hl : ∀ q ∈ x ++ y, q.1 ≠ q.2)
    (hx : ¬ (wordDiagram (D₀.picture f g).up (D₀.picture f g).comp (D₀.picture f g).rank
      (x ++ y).get).HasIsolatedChord) :
    ∃ K : ℝ, ∀ D : Datum n, D.IsPlat → D.H = D₀.H → D.τ = D₀.τ → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (∀ p q, D.H (slot p) + 1 ≤ D.H (slot q) → ∀ s,
        ‖D.x p - D.x (partner p)‖ / 2 ≤ η * ‖legPos D.x p s - D.x q‖) →
      ‖belowCoeff (D.picture f g).toPicture (-1) y‖ ≤ K * η := by
  classical
  have hM := D₀.isMorseLike_picture hD₀ hf
  obtain ⟨C, hC, hC1, hC2⟩ := exists_abs_deriv_capProfile_le
  obtain ⟨B, hB⟩ := D₀.exists_H_lt
  have h2 := hD₀.two_le_H
  set lev : Fin (2 * n) × Fin (2 * n) → ℝ := fun q =>
    max (-D₀.H (slot q.1)) (-D₀.H (slot q.2)) with hlev
  have hlev1 : ∀ q, -D₀.H (slot q.1) ≤ lev q := fun q => le_max_left _ _
  have hlev2 : ∀ q, -D₀.H (slot q.2) ≤ lev q := fun q => le_max_right _ _
  have hlev3 : ∀ q, lev q ≤ -2 := fun q =>
    max_le (by linarith [h2 (slot q.1)]) (by linarith [h2 (slot q.2)])
  obtain ⟨K, hK⟩ := exists_norm_clipAbove_wordIntegral_le_of_cups (M := D₀.picture f g)
    hM.mem_order hM.nodup_order hM.up_succ hM.lo_succ (a := -1) (A := -B) hC lev
    (fun q => Ioo (lev q) (lev q + 1)) (fun q => measurableSet_Ioo)
    (fun q t ht => ⟨by linarith [ht.1, hlev1 q, hB (slot q.1)], by linarith [ht.2, hlev3 q]⟩)
    (fun q t ht => ⟨⟨(hlev1 q).trans_lt ht.1, by
        show t < D₀.H (slot (D₀.τ q.1))
        linarith [ht.2, hlev3 q, h2 (slot (D₀.τ q.1))]⟩, ⟨(hlev2 q).trans_lt ht.1, by
        show t < D₀.H (slot (D₀.τ q.2))
        linarith [ht.2, hlev3 q, h2 (slot (D₀.τ q.2))]⟩⟩)
    x y hl hx hy
  refine ⟨K, fun D hD hDH hDτ η hη0 hη1 hw => ?_⟩
  obtain ⟨x', H', Z', τ'⟩ := D
  dsimp only at hDH hDτ
  subst hDH hDτ
  set D : Datum n := ⟨x', D₀.H, Z', D₀.τ⟩ with hDdef
  have hf' : IsBase D.τ f g := hf
  refine hK D.pos η hη0 hη1 ?_ ?_ ?_
  · -- the forms vanish where both cups are vertical
    intro (q : Fin (2 * n) × Fin (2 * n)) t ht ha1 ha2 hJ
    have ht1 : lev q < t := max_lt ha1.1 ha2.1
    have ht2 : lev q + 1 ≤ t := by
      by_contra hcon
      exact hJ ⟨ht1, not_le.1 hcon⟩
    exact form_eq_zero_of_le_neg_one hD f g (e := q.1) (e' := q.2) ht.le
      (by linarith [hlev1 q]) (by linarith [hlev2 q])
  · -- the two legs of a cup
    intro (e : Fin (2 * n)) he (q : Fin (2 * n) × Fin (2 * n)) hq t ht
    have he' : (e : ℕ) % 2 = 1 := by
      have h := of_decide_eq_false he
      omega
    have hsucc : (D₀.picture f g).succ e = partner e :=
      (D₀.picture_succ hD₀ hf e).trans (edgeSucc_of_odd _ he')
    have hs : slot ((D₀.picture f g).succ e) = slot e :=
      (congrArg slot hsucc).trans (slot_partner _)
    have hq' : lev q = -D₀.H (slot e) := by
      rcases hq with rfl | rfl
      · exact (congrArg (fun s => max (-D₀.H (slot e)) (-D₀.H s)) hs).trans (max_self _)
      · exact (congrArg (fun s => max (-D₀.H s) (-D₀.H (slot e))) hs).trans (max_self _)
    rw [hq'] at ht
    have ht1 : t ≤ -1 := by linarith [ht.2, h2 (slot e)]
    have hpos : 0 < t + D₀.H (slot e) := by linarith [ht.1]
    have hpair : (D.picture f g).form (e, partner e) t =
        ((deriv capProfile (t + D₀.H (slot e)) / capProfile (t + D₀.H (slot e)) : ℝ) : ℂ) :=
      form_cup_pair hD f g e ht1 ht.1
    have hform : ‖Picture.form ⟨(D₀.picture f g).c, (D₀.picture f g).up, (D₀.picture f g).lo,
        (D₀.picture f g).hi, D.pos⟩ q t‖ =
        |deriv capProfile (t + D₀.H (slot e))| / capProfile (t + D₀.H (slot e)) := by
      have hn : ‖(D.picture f g).form (e, (D₀.picture f g).succ e) t‖ =
          |deriv capProfile (t + D₀.H (slot e))| / capProfile (t + D₀.H (slot e)) := by
        refine (congrArg (fun z => ‖(D.picture f g).form (e, z) t‖) hsucc).trans ?_
        rw [hpair, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos (capProfile_pos hpos)]
      rcases hq with rfl | rfl
      · exact hn
      · exact (congrArg norm (Picture.form_swap (D.picture f g).toPicture e
          ((D₀.picture f g).succ e) t)).trans hn
    have habs : |t - (D₀.picture f g).lo e| = t + D₀.H (slot e) := by
      show |t - -D₀.H (slot e)| = _
      rw [sub_neg_eq_add, abs_of_pos hpos]
    rw [hform, habs]
    exact hC2 _ hpos
  · -- a leg of a cup and an edge whose cup is vertical
    intro (q : Fin (2 * n) × Fin (2 * n)) hq t ht
    have hrhs : 0 ≤ η * (C * |t - lev q| ^ (-(1 / 2) : ℝ)) :=
      mul_nonneg hη0 (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))
    have hlong : ∀ a b : Fin (2 * n), D₀.H (slot a) + 1 ≤ D₀.H (slot b) →
        t ∈ Ioo (-D₀.H (slot a)) (-D₀.H (slot a) + 1) →
        ‖(D.picture f g).form (a, b) t‖ ≤
          η * (C * |t - -D₀.H (slot a)| ^ (-(1 / 2) : ℝ)) := by
      intro a b hab ht
      have ht1 : t ≤ -1 := by linarith [ht.2, h2 (slot a)]
      have hpos : 0 < t + D₀.H (slot a) := by linarith [ht.1]
      refine (norm_form_cup_le hD f g (e := a) (e' := b) hη0 ht1 ht.1
        (by linarith [ht.1] : 1 ≤ t + D₀.H (slot b)) (hw a b hab _)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hη0
      rw [sub_neg_eq_add, abs_of_pos hpos]
      exact (le_abs_self _).trans (hC1 _ hpos)
    by_cases hab : q.1 = q.2
    · have h0 : Picture.form ⟨(D₀.picture f g).c, (D₀.picture f g).up, (D₀.picture f g).lo,
          (D₀.picture f g).hi, D.pos⟩ q t = 0 := by
        unfold Picture.form
        rw [hab, sub_self, zero_div]
      rw [h0, norm_zero]
      exact hrhs
    by_cases hs : slot q.1 = slot q.2
    · exact absurd (exists_cup_of_slot_eq hD hf' hab hs) hq
    rcases hH _ _ hs with h1 | h1
    · have hq' : lev q = -D₀.H (slot q.1) := max_eq_left (by linarith)
      rw [hq'] at ht ⊢
      exact hlong q.1 q.2 h1 ht
    · have hq' : lev q = -D₀.H (slot q.2) := max_eq_right (by linarith)
      rw [hq'] at ht ⊢
      exact le_trans (le_of_eq (congrArg norm
        (Picture.form_swap (D.picture f g).toPicture q.2 q.1 t))) (hlong q.2 q.1 h1 ht)

end Datum

/-- A positive power of the parameter, times a constant, is eventually at most `1`. -/
theorem eventually_mul_rpow_le_one (C : ℝ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, C * ε ^ α ≤ 1 := by
  have h0 : Tendsto (fun ε : ℝ => C * ε ^ α) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ε ^ α) (𝓝 0) (𝓝 ((0 : ℝ) ^ α)) :=
      (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto
    rw [Real.zero_rpow hα.ne'] at h1
    simpa using (h1.mono_left nhdsWithin_le_nhds).const_mul C
  exact h0.eventually_le_const one_pos

/-- **The caps of a family of narrowing plats are negligible.**  Let `D ε` be plats, for small
`ε > 0`, with the same tips, at heights that differ by at least `1`, and the same permutation,
such that half the width of each cap is at most `C * ε ^ α` times the distance from its legs to
the places of the caps with higher tips.  Then the iterated integral over the heights above `1`
of a nonempty word with a completion without isolated chord is a negligible function of
`ε`. -/
theorem mem_negligible_aboveCoeff_picture {D : ℝ → Datum n} {H : Fin n → ℝ}
    {τ : Equiv.Perm (Fin (2 * n))} {f : Fin k → Fin n} {g : Fin n → Fin k} (hf : IsBase τ f g)
    (hH : ∀ s s', s ≠ s' → H s + 1 ≤ H s' ∨ H s' + 1 ≤ H s)
    (hD : ∀ᶠ ε in 𝓝[>] 0, (D ε).IsPlat ∧ (D ε).H = H ∧ (D ε).τ = τ)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hw : ∀ᶠ ε in 𝓝[>] 0, ∀ p q, H (slot p) + 1 ≤ H (slot q) → ∀ s,
      ‖(D ε).x p - (D ε).x (partner p)‖ / 2 ≤
        C * ε ^ α * ‖legPos (D ε).x p s - (D ε).x q‖)
    (v x : List (Fin (2 * n) × Fin (2 * n))) (hv : v ≠ []) (hl : ∀ q ∈ v ++ x, q.1 ≠ q.2)
    (hx : ¬ (wordDiagram isUp (fun e => g (slot e))
      (fun e => (edgeOrder τ f (g (slot e))).idxOf e) (v ++ x).get).HasIsolatedChord) :
    (fun ε => aboveCoeff ((D ε).picture f g).toPicture 1 v) ∈ negligible := by
  obtain ⟨ε₀, hD₀, rfl, rfl⟩ := hD.exists
  obtain ⟨K, hK⟩ := (D ε₀).exists_norm_aboveCoeff_le hD₀ hf hH v x hv hl hx
  refine mem_negligible_of_le hα (C := K * C) ?_
  filter_upwards [hD, hw, eventually_mul_rpow_le_one C hα, self_mem_nhdsWithin]
    with ε hε hwε h1 hpos
  have h := hK (D ε) hε.1 hε.2.1 hε.2.2 (C * ε ^ α)
    (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hpos) _)) h1
    (fun p q hpq s => hwε p q (by rwa [hε.2.1] at hpq) s)
  rwa [← mul_assoc] at h

/-- **The cups of a family of narrowing plats are negligible.**  Let `D ε` be plats, for small
`ε > 0`, with the same tips, at heights that differ by at least `1`, and the same permutation,
such that half the width of each cup is at most `C * ε ^ α` times the distance from its legs to
the places of the cups with lower tips.  Then the iterated integral over the heights below
`-1` of a nonempty word with a completion without isolated chord is a negligible function of
`ε`. -/
theorem mem_negligible_belowCoeff_picture {D : ℝ → Datum n} {H : Fin n → ℝ}
    {τ : Equiv.Perm (Fin (2 * n))} {f : Fin k → Fin n} {g : Fin n → Fin k} (hf : IsBase τ f g)
    (hH : ∀ s s', s ≠ s' → H s + 1 ≤ H s' ∨ H s' + 1 ≤ H s)
    (hD : ∀ᶠ ε in 𝓝[>] 0, (D ε).IsPlat ∧ (D ε).H = H ∧ (D ε).τ = τ)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hw : ∀ᶠ ε in 𝓝[>] 0, ∀ p q, H (slot p) + 1 ≤ H (slot q) → ∀ s,
      ‖(D ε).x p - (D ε).x (partner p)‖ / 2 ≤
        C * ε ^ α * ‖legPos (D ε).x p s - (D ε).x q‖)
    (x y : List (Fin (2 * n) × Fin (2 * n))) (hy : y ≠ []) (hl : ∀ q ∈ x ++ y, q.1 ≠ q.2)
    (hx : ¬ (wordDiagram isUp (fun e => g (slot e))
      (fun e => (edgeOrder τ f (g (slot e))).idxOf e) (x ++ y).get).HasIsolatedChord) :
    (fun ε => belowCoeff ((D ε).picture f g).toPicture (-1) y) ∈ negligible := by
  obtain ⟨ε₀, hD₀, rfl, rfl⟩ := hD.exists
  obtain ⟨K, hK⟩ := (D ε₀).exists_norm_belowCoeff_le hD₀ hf hH x y hy hl hx
  refine mem_negligible_of_le hα (C := K * C) ?_
  filter_upwards [hD, hw, eventually_mul_rpow_le_one C hα, self_mem_nhdsWithin]
    with ε hε hwε h1 hpos
  have h := hK (D ε) hε.1 hε.2.1 hε.2.2 (C * ε ^ α)
    (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hpos) _)) h1
    (fun p q hpq s => hwε p q (by rwa [hε.2.1] at hpq) s)
  rwa [← mul_assoc] at h

/-! ### The hierarchical plats -/

/-- For the hierarchical base points at a scale `ε ≤ 1 / 2`, half the distance of the two
places of a pair is at most `ε` times the distance from a leg over them to a place of a later
pair. -/
theorem norm_hierBase_sub_partner_le {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {p q : Fin (2 * n)}
    (hpq : (slot p : ℕ) < (slot q : ℕ)) (s : ℝ) :
    ‖((hierBase (2 * n) ε p : ℝ) : ℂ) - (hierBase (2 * n) ε (partner p) : ℝ)‖ / 2 ≤
      ε * ‖legPos (fun j => ((hierBase (2 * n) ε j : ℝ) : ℂ)) p s -
        (hierBase (2 * n) ε q : ℝ)‖ := by
  have hX0 : ∀ j, 0 < hierBase (2 * n) ε j := fun j => hierBase_pos hε j
  have hXq : ∀ j : Fin (2 * n), (j : ℕ) < q →
      hierBase (2 * n) ε j ≤ ε * hierBase (2 * n) ε q := by
    intro j hj
    have hq := q.isLt
    show ε ^ (2 * n - 1 - (j : ℕ)) ≤ ε * ε ^ (2 * n - 1 - (q : ℕ))
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hε.le (by linarith) (by omega)
  have h1 : (p : ℕ) / 2 < (q : ℕ) / 2 := hpq
  have ha := hXq p (by omega)
  have hb := hXq (partner p) (by
    rw [val_partner]
    split_ifs <;> omega)
  have hc0 := capProfile_nonneg s
  have hc1 := capProfile_le_one s
  have hq0 := hX0 q
  have hleg : (1 + capProfile s) / 2 * hierBase (2 * n) ε p +
      (1 - capProfile s) / 2 * hierBase (2 * n) ε (partner p) ≤ ε * hierBase (2 * n) ε q := by
    nlinarith
  have habs : |hierBase (2 * n) ε p - hierBase (2 * n) ε (partner p)| ≤
      ε * hierBase (2 * n) ε q :=
    abs_sub_le_iff.2 ⟨by linarith [hX0 (partner p)], by linarith [hX0 p]⟩
  have hεq : 0 ≤ ε * hierBase (2 * n) ε q := mul_nonneg hε.le hq0.le
  rw [legPos_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (by nlinarith : (1 + capProfile s) / 2 * hierBase (2 * n) ε p +
      (1 - capProfile s) / 2 * hierBase (2 * n) ε (partner p) - hierBase (2 * n) ε q ≤ 0)]
  nlinarith [mul_le_mul_of_nonneg_left hleg hε.le, mul_le_mul_of_nonneg_right hε2 hεq]

/-- The tips of the caps of a word datum lie at heights that differ by at least `1`. -/
private theorem wordDatum_H_staggered (s s' : Fin n) (h : s ≠ s') :
    (2 : ℝ) + (s : ℕ) + 1 ≤ 2 + (s' : ℕ) ∨ (2 : ℝ) + (s' : ℕ) + 1 ≤ 2 + (s : ℕ) := by
  rcases lt_or_gt_of_ne (fun h' => h (Fin.ext h') : (s : ℕ) ≠ s') with h1 | h1
  · left
    have : ((s : ℕ) : ℝ) + 1 ≤ (s' : ℕ) := by exact_mod_cast h1
    linarith
  · right
    have : ((s' : ℕ) : ℝ) + 1 ≤ (s : ℕ) := by exact_mod_cast h1
    linarith

/-- The hierarchical plats are plats with the tips and the permutation of the word, and their
caps are narrow at the scale `ε`. -/
private theorem eventually_hierDatum {W : List (Fin (2 * n - 1) × Bool)} (hW : IsPlatWord W) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), (hierDatum W ε).IsPlat ∧
        (hierDatum W ε).H = (fun s : Fin n => (2 : ℝ) + (s : ℕ)) ∧
        (hierDatum W ε).τ =
          BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p q : Fin (2 * n),
        (2 : ℝ) + (slot p : ℕ) + 1 ≤ 2 + (slot q : ℕ) → ∀ s,
        ‖(hierDatum W ε).x p - (hierDatum W ε).x (partner p)‖ / 2 ≤
          1 * ε ^ (1 : ℝ) * ‖legPos (hierDatum W ε).x p s - (hierDatum W ε).x q‖ := by
  have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  constructor
  · filter_upwards [hmem] with ε hε
    exact ⟨isPlat_hierDatum hW hε.1 hε.2, rfl, rfl⟩
  · filter_upwards [hmem] with ε hε p q hpq s
    rw [one_mul, Real.rpow_one]
    refine norm_hierBase_sub_partner_le hε.1 hε.2.le ?_ s
    have h : ((slot p : ℕ) : ℝ) + 1 ≤ (slot q : ℕ) := by linarith
    exact_mod_cast h

/-- **The caps of the hierarchical plats are negligible.**  For the hierarchical plats of a plat
word, the iterated integral over the heights above `1` of a nonempty word of pairs of edges
with a completion without isolated chord is a negligible function of the scale. -/
theorem mem_negligible_aboveCoeff_hierDatum {W : List (Fin (2 * n - 1) × Bool)}
    (hW : IsPlatWord W) {f : Fin k → Fin n} {g : Fin n → Fin k}
    (hf : IsBase (BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))) f g)
    (v x : List (Fin (2 * n) × Fin (2 * n))) (hv : v ≠ []) (hl : ∀ q ∈ v ++ x, q.1 ≠ q.2)
    (hx : ¬ (wordDiagram isUp (fun e => g (slot e))
      (fun e => (edgeOrder (BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W)))
        f (g (slot e))).idxOf e) (v ++ x).get).HasIsolatedChord) :
    (fun ε => aboveCoeff ((hierDatum W ε).picture f g).toPicture 1 v) ∈ negligible :=
  mem_negligible_aboveCoeff_picture hf wordDatum_H_staggered (eventually_hierDatum hW).1
    zero_le_one one_pos (eventually_hierDatum hW).2 v x hv hl hx

/-- **The cups of the hierarchical plats are negligible.**  For the hierarchical plats of a plat
word, the iterated integral over the heights below `-1` of a nonempty word of pairs of edges
with a completion without isolated chord is a negligible function of the scale. -/
theorem mem_negligible_belowCoeff_hierDatum {W : List (Fin (2 * n - 1) × Bool)}
    (hW : IsPlatWord W) {f : Fin k → Fin n} {g : Fin n → Fin k}
    (hf : IsBase (BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))) f g)
    (x y : List (Fin (2 * n) × Fin (2 * n))) (hy : y ≠ []) (hl : ∀ q ∈ x ++ y, q.1 ≠ q.2)
    (hx : ¬ (wordDiagram isUp (fun e => g (slot e))
      (fun e => (edgeOrder (BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W)))
        f (g (slot e))).idxOf e) (x ++ y).get).HasIsolatedChord) :
    (fun ε => belowCoeff ((hierDatum W ε).picture f g).toPicture (-1) y) ∈ negligible :=
  mem_negligible_belowCoeff_picture hf wordDatum_H_staggered (eventually_hierDatum hW).1
    zero_le_one one_pos (eventually_hierDatum hW).2 x y hy hl hx

end Plat

end Kontsevich

end
