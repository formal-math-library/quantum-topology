/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.ChordFamilyBasic
import Canon.Lemmas.Kontsevich.FramedLimit.MeasurableFoot
import Canon.Lemmas.Kontsevich.FramedLimit.MixedForms
import Canon.Lemmas.Kontsevich.FramedLimit.NearMeeting
import Canon.Lemmas.Kontsevich.FramedLimit.WordDiagram
import Canon.Lemmas.Kontsevich.FramedLimit.WordLimit
import Canon.Lemmas.Kontsevich.Invariance.BridgeMorse
import Canon.Lemmas.Kontsevich.Plat.DatumForms

/-!
# The limit of the integrals without isolated chords

Let `K_u` be the push-offs of a framed Morse knot `K` whose framing is horizontal to first order at
the critical points of the height.  Then the integral `Z(K, K_u)`, with the values of a function of
chord diagrams that is zero on the diagrams with an isolated chord, tends to the Kontsevich integral
of `K` with these values.

A chord between `K` and `K_u` joins two edges in one of two ways, so every word of chords of `K`
comes from `2 ^ m` words of chords between `K` and `K_u`.

## Main results

* `Kontsevich.FramedLimit.sum_words_ne`: the sum over the words of pairs of different edges.
* `IsPushFamily.tendsto_value`: the limit.
-/

open ChordDiagram MeasureTheory Set Filter Topology

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

variable {c m : ℕ}

/-! ### Exchanging the two edges of a letter -/

/-- The word in which the two edges of the letters chosen by `b` are exchanged. -/
def flipWord (b : Fin m → Bool) (w : Fin m → Fin c × Fin c) (j : Fin m) : Fin c × Fin c :=
  bif b j then (w j).swap else w j

theorem involutive_flipWord (b : Fin m → Bool) :
    Function.Involutive (flipWord b : (Fin m → Fin c × Fin c) → Fin m → Fin c × Fin c) := by
  intro w
  funext j
  unfold flipWord
  cases b j <;> rfl

/-- A sum over the words of pairs of different edges, of a function that does not change when the
two edges of a letter are exchanged, is `2 ^ m` times the sum over the words of increasing pairs. -/
theorem sum_words_ne {A : Type*} [AddCommMonoid A] (H : (Fin m → Fin c × Fin c) → A)
    (hH : ∀ (b : Fin m → Bool) (w), (∀ j, (w j).1 < (w j).2) → H (flipWord b w) = H w) :
    ∑ w : Fin m → Fin c × Fin c, (if ∀ j, (w j).1 ≠ (w j).2 then H w else 0) =
      2 ^ m • ∑ w : Fin m → Fin c × Fin c, if ∀ j, (w j).1 < (w j).2 then H w else 0 := by
  have h1 : ∀ w : Fin m → Fin c × Fin c, (if ∀ j, (w j).1 ≠ (w j).2 then H w else 0) =
      ∑ b : Fin m → Bool, if ∀ j, (flipWord b w j).1 < (flipWord b w j).2 then H w else 0 := by
    intro w
    by_cases hw : ∀ j, (w j).1 ≠ (w j).2
    · rw [if_pos hw, Finset.sum_eq_single fun j => decide ((w j).2 < (w j).1)]
      · rw [if_pos]
        intro j
        unfold flipWord
        by_cases h : (w j).2 < (w j).1
        · simp [h]
        · simpa [h] using (hw j).lt_of_le (not_lt.1 h)
      · intro b _ hb
        rw [if_neg]
        intro h
        refine hb (funext fun j => ?_)
        have hj := h j
        unfold flipWord at hj
        cases hbj : b j
        · rw [hbj] at hj
          simpa using le_of_lt hj
        · rw [hbj] at hj
          simpa using hj
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [if_neg hw]
      push Not at hw
      obtain ⟨j, hj⟩ := hw
      refine (Finset.sum_eq_zero fun b _ => if_neg fun h => ?_).symm
      have hj' := h j
      unfold flipWord at hj'
      cases hbj : b j <;> rw [hbj] at hj' <;> simp [hj] at hj'
  have h2 : ∀ b : Fin m → Bool,
      (∑ w : Fin m → Fin c × Fin c,
        if ∀ j, (flipWord b w j).1 < (flipWord b w j).2 then H w else 0) =
      ∑ w : Fin m → Fin c × Fin c, if ∀ j, (w j).1 < (w j).2 then H w else 0 := by
    intro b
    refine Fintype.sum_equiv (involutive_flipWord b).toPerm _ _ fun w => ?_
    rw [Function.Involutive.coe_toPerm]
    refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
    rw [← hH b _ h, involutive_flipWord b w]
  rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_comm, Finset.sum_congr rfl fun b _ => h2 b,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem wordSign_flipWord (up : Fin c → Bool) (b : Fin m → Bool) (w : Fin m → Fin c × Fin c) :
    wordSign up (flipWord b w) = wordSign up w := by
  unfold wordSign flipWord
  refine Finset.prod_congr rfl fun j _ => ?_
  cases b j
  · rfl
  · exact mul_comm _ _

theorem wordDiagram_flipWord (up : Fin c → Bool) (b : Fin m → Bool) {w : Fin m → Fin c × Fin c}
    (hw : ∀ j, (w j).1 ≠ (w j).2) : wordDiagram up (flipWord b w) = wordDiagram up w := by
  have h := ofEndpoints_relabel
    (fun i b => ((0 : Fin 1), footCoord up m i (bif b then (w i).2 else (w i).1)))
    (wordFeet_injective up w hw) 1 b
  unfold wordDiagram
  rw [← h]
  congr 1
  funext i s
  unfold flipWord
  cases b i <;> cases s <;> simp

theorem wordIntegral_flipWord (M : Picture) (b : Fin m → Bool) (w : Fin m → Fin M.c × Fin M.c) :
    M.wordIntegral (flipWord b w) = M.wordIntegral w := by
  unfold Picture.wordIntegral Picture.wordIntegrand flipWord
  refine integral_congr_ae (Eventually.of_forall fun τ => Finset.prod_congr rfl fun j _ => ?_)
  cases b j
  · rfl
  · by_cases h : M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · exact (if_pos h.symm).trans ((Picture.form_swap M _ _ _).trans (if_pos h).symm)
    · exact (if_neg fun h' => h h'.symm).trans (if_neg h).symm

/-- A linear form on the part of degree `m` of the Kontsevich integral of a picture is a sum over
the words of pairs of different edges, divided by `(4πi) ^ m`. -/
theorem map_term_eq (M : Picture) (φ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) (m : ℕ) :
    φ (M.term m) = ∑ w : Fin m → Fin M.c × Fin M.c, if ∀ j, (w j).1 ≠ (w j).2 then
      ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m * (wordSign M.up w : ℂ) * M.wordIntegral w *
        φ (ReducedSpace.of ℂ (wordDiagram M.up w)) else 0 := by
  have hconst : (2 : ℂ) ^ m * ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m := by
    rw [← mul_pow]
    congr 1
    have := Complex.I_ne_zero
    have := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    norm_num
  rw [sum_words_ne (fun w => ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m * (wordSign M.up w : ℂ) *
    M.wordIntegral w * φ (ReducedSpace.of ℂ (wordDiagram M.up w))) fun b w hw => by
      simp only [wordSign_flipWord, wordIntegral_flipWord,
        wordDiagram_flipWord M.up b fun j => (hw j).ne]]
  unfold Picture.term
  rw [map_smul, map_sum, smul_eq_mul, ← hconst, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [map_smul, smul_eq_mul]
    ring
  · rw [map_zero, mul_zero]

/-! ### The limit -/

namespace IsPushFamily

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3}
  {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {δ : ℝ}

/-- The forms of the chords between the knot and a push-off are integrable. -/
theorem integrable_form (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo 0 δ)
    (q : Fin c × Fin c) : Integrable ((pushChords G s up ξ u).form q) :=
  have hu' := mem_Ioo_neg_of_mem_Ioo hu
  integrable_mixedChords_form (h.presentsBy h.zero_mem) (h.presentsBy hu')
    (h.disjoint u hu' hu.1.ne') q

/-- The feet of the chords between the knot and a push-off are measurable. -/
theorem measurable_foot (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo 0 δ)
    (q : Fin c × Fin c) (b : Bool) : Measurable ((pushChords G s up ξ u).foot q b) :=
  measurable_mixedChords_foot (h.presentsBy h.zero_mem)
    (h.presentsBy (mem_Ioo_neg_of_mem_Ioo hu)) q b

/-- The iterated integral of a word of chords between the knot and its push-off, with the values of
a function that is zero on the diagrams with an isolated chord. -/
theorem tendsto_setIntegral_mul (h : IsPushFamily K G s up ξ δ) {m : ℕ} (g : OnCircles 1 → ℂ)
    (hg : ∀ D : OnCircles 1, D.HasIsolatedChord → g D = 0) (w : Fin m → Fin c × Fin c) :
    Tendsto (fun u => ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
        (∏ j, (pushChords G s up ξ u).form (w j) (τ j)) * g ((pushChords G s up ξ u).diagram w τ))
      (𝓝[>] 0) (𝓝 (if ∀ j, (w j).1 ≠ (w j).2 then
        ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m * (wordSign up w : ℂ) *
          (pushPicture G s up ξ 0).wordIntegral w * g (wordDiagram up w) else 0)) := by
  set κ : ℂ := if ∀ j, (w j).1 ≠ (w j).2 then g (wordDiagram up w) else 0 with hκ
  set B : ℝ := ∑ D ∈ (OnCircles.finite_order 1 m).toFinset, ‖g D‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hgB : ∀ D : OnCircles 1, D.order = m → ‖g D‖ ≤ B := fun D hD =>
    Finset.single_le_sum (f := fun D => ‖g D‖) (fun _ _ => norm_nonneg _)
      ((OnCircles.finite_order 1 m).mem_toFinset.2 hD)
  have hκB : ‖κ‖ ≤ B := by
    rw [hκ]
    split_ifs
    · exact hgB _ (order_ofEndpoints _)
    · rwa [norm_zero]
  obtain ⟨C, δ', hC, hδ', hδ'δ, hdiag⟩ := h.exists_diagram_eq
  -- the product of the forms with the constant value `κ`
  have h1 : Tendsto (fun u => κ * ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
      ∏ j, (pushChords G s up ξ u).form (w j) (τ j)) (𝓝[>] 0) (𝓝 (if ∀ j, (w j).1 ≠ (w j).2 then
        ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m * (wordSign up w : ℂ) *
          (pushPicture G s up ξ 0).wordIntegral w * g (wordDiagram up w) else 0)) := by
    by_cases hw : ∀ j, (w j).1 ≠ (w j).2
    · rw [if_pos hw] at hκ ⊢
      by_cases hD : (wordDiagram up w).HasIsolatedChord
      · simp [hκ, hg _ hD]
      · rw [mul_comm _ (g _), hκ]
        exact (h.tendsto_setIntegral_form w hw hD).const_mul _
    · rw [if_neg hw] at hκ ⊢
      simp [hκ]
  -- the error
  have h2 : Tendsto (fun u => (∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
      (∏ j, (pushChords G s up ξ u).form (w j) (τ j)) * g ((pushChords G s up ξ u).diagram w τ)) -
        κ * ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
          ∏ j, (pushChords G s up ξ u).form (w j) (τ j)) (𝓝[>] 0) (𝓝 0) := by
    have h3 := (h.tendsto_setIntegral_not_isSeparated w hC).const_mul (2 * B)
    rw [mul_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [Ioo_mem_nhdsGT hδ'] with u hu
    have huδ : u ∈ Ioo 0 δ := ⟨hu.1, hu.2.trans_le hδ'δ⟩
    have hP := (pushChords G s up ξ u).integrable_prod_form (h.integrable_form huδ) w
    have hPg := (pushChords G s up ξ u).integrable_integrand (h.integrable_form huδ)
      (h.measurable_foot huδ) w g
    have hdiff : Integrable fun τ : Fin m → ℝ =>
        (∏ j, (pushChords G s up ξ u).form (w j) (τ j)) *
          (g ((pushChords G s up ξ u).diagram w τ) - κ) := by
      simp only [mul_sub]
      exact hPg.sub (hP.mul_const κ)
    have heq : (∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
        (∏ j, (pushChords G s up ξ u).form (w j) (τ j)) *
          g ((pushChords G s up ξ u).diagram w τ)) -
        κ * ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
          ∏ j, (pushChords G s up ξ u).form (w j) (τ j) =
        ∫ τ in {τ : Fin m → ℝ | StrictAnti τ}, (∏ j, (pushChords G s up ξ u).form (w j) (τ j)) *
          (g ((pushChords G s up ξ u).diagram w τ) - κ) := by
      simp only [mul_sub]
      rw [integral_sub hPg.integrableOn (hP.mul_const κ).integrableOn, integral_mul_const,
        mul_comm κ]
    rw [heq]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_strictAnti m)
      (s := {τ : Fin m → ℝ | StrictAnti τ ∧
        ¬ IsSeparated (pushPicture G s up ξ 0) (C * u) w τ}) (fun τ hτ => hτ.1) ?_,
      ← integral_const_mul]
    · refine integral_mono hdiff.norm.integrableOn
        ((hP.norm.const_mul (2 * B)).integrableOn.congr_fun_ae
          (Eventually.of_forall fun τ => ?_)) fun τ => ?_
      · simp only [norm_prod]
      · simp only [norm_mul, norm_prod]
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        have := hgB _ ((pushChords G s up ξ u).order_diagram w τ)
        exact (norm_sub_le _ _).trans (by linarith)
    · rintro τ ⟨hτ, hτ'⟩
      have hsep : IsSeparated (pushPicture G s up ξ 0) (C * u) w τ := by
        by_contra hcon
        exact hτ' ⟨hτ, hcon⟩
      rw [norm_eq_zero, mul_eq_zero]
      by_cases halive : ∀ j, (pushPicture G s up ξ 0).Alive (w j).1 (τ j) ∧
          (pushPicture G s up ξ 0).Alive (w j).2 (τ j)
      · right
        obtain ⟨hne, heq⟩ := hdiag u hu m w τ hτ halive hsep
        by_cases hw : ∀ j, (w j).1 ≠ (w j).2
        · rw [hκ, if_pos hw, hne hw, sub_self]
        · rw [hκ, if_neg hw, hg _ (heq hw), sub_self]
      · left
        push Not at halive
        obtain ⟨j, hj⟩ := halive
        exact Finset.prod_eq_zero (Finset.mem_univ j)
          (h.form_eq_zero (mem_Ioo_neg_of_mem_Ioo huδ) fun h' => hj h'.1 h'.2)
  simpa using h2.add h1

/-- **The limit without isolated chords.**  The integral `Z(K, K_u)` with the values of a linear
form on the classes of chord diagrams modulo isolated chords tends to the value of the linear form
at the Kontsevich integral of `K`. -/
theorem tendsto_value (h : IsPushFamily K G s up ξ δ) (m : ℕ) (φ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) :
    Tendsto (fun u => (pushChords G s up ξ u).value m fun D => φ (ReducedSpace.of ℂ D)) (𝓝[>] 0)
      (𝓝 (φ (integral.term K.toLink m))) := by
  rw [← h.zero, integral_term_eq_of_presents (Picture.presents_iff.2 ⟨s, h.presentsBy h.zero_mem⟩)
    (h.isMorseLike h.zero_mem) m, map_term_eq]
  exact tendsto_finsetSum _ fun w _ => h.tendsto_setIntegral_mul (fun D => φ (ReducedSpace.of ℂ D))
    (fun D hD => by rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, map_zero]) w

end IsPushFamily

end Kontsevich.FramedLimit

end
