/-
Cables of flat framed links.
-/
import Canon.Lemmas.FurtherNotions.FlatCrossing.StandardPlaces
import Canon.Lemmas.Skein.Cable
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Cables of flat framed links

The cables of a framed link that is flat in tubes are flat there as well, at other places.

## Main results

* `FurtherNotions.FlatCrossing.IsFlatAt.exists_cables`
-/

open Set Function Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.FlatCrossing

/-- A finite type is enumerated in the order of a function. -/
theorem exists_monotone_equiv {P : Type*} [Fintype P] (f : P → ℝ) :
    ∃ ε : Fin (Fintype.card P) ≃ P, Monotone (f ∘ ε) :=
  ⟨(Tuple.sort (f ∘ (Fintype.equivFin P).symm)).trans (Fintype.equivFin P).symm,
    Tuple.monotone_sort (f ∘ (Fintype.equivFin P).symm)⟩

/-- The bands of a cable. -/
theorem cableBands_apply {M : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → M) (m : Fin n → ℕ) (j : Fin n)
    (l : Fin (m j)) (s t : ℝ) : cableBands b m (finSigmaFinEquiv ⟨j, l⟩) (s, t) =
      b j (s, stripCentre (m j) l + stripWidth (m j) * t) := by
  rw [cableBands, subBandFamily, Equiv.symm_apply_apply, subBand, widthAffine_apply]
  congr 2
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {ι : Type*} {N : ι → ℕ}

/-- **The cables of a flat framed link are flat**, with an even number of strips when every
component is replaced by an even number of copies. -/
theorem IsFlatAt.exists_cables {D : Set ℂ} {e : ι → ℂ × ℝ → M} {a : ℝ} {x w : ∀ i, Fin (N i) → ℝ}
    {L : FramedLink I M} (hL : IsFlatAt D e a x w L) {p q : ℝ} (hw : ∀ i k, 0 < w i k)
    (hx : ∀ i k l, k < l → x i k + w i k < x i l - w i l)
    (hxp : ∀ i k, p ≤ x i k - w i k ∧ x i k + w i k ≤ q) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
      ∀ m : Fin n → ℕ, ∃ (N' : ι → ℕ) (x' w' : ∀ i, Fin (N' i) → ℝ),
        ((∀ j, Even (m j)) → ∀ i, Even (N' i)) ∧ (∀ i k, 0 < w' i k) ∧
        (∀ i k l, k < l → x' i k + w' i k < x' i l - w' i l) ∧
        (∀ i k, p ≤ x' i k - w' i k ∧ x' i k + w' i k ≤ q) ∧
        IsFlatAt D e a x' w' (cable I b m) := by
  obtain ⟨n, b, hb, hLb, h⟩ := hL.exists_bands
  choose j τ v σ hvσ hσ hstrip using h
  refine ⟨n, b, hb, hLb, fun m => ?_⟩
  have hσσ : ∀ i k, σ i k * σ i k = 1 := fun i k => by rw [← abs_mul_abs_self, hσ, one_mul]
  let P : ι → Type := fun i => Σ k : Fin (N i), Fin (m (j i k))
  let X : ∀ i, P i → ℝ := fun i s =>
    x i s.1 + w i s.1 * (σ i s.1 * stripCentre (m (j i s.1)) s.2)
  let W : ∀ i, P i → ℝ := fun i s => w i s.1 * stripWidth (m (j i s.1))
  have hW : ∀ i s, 0 < W i s := fun i s => mul_pos (hw _ _) (stripWidth_pos s.2.pos)
  have hin : ∀ i s, x i s.1 - w i s.1 ≤ X i s - W i s ∧ X i s + W i s ≤ x i s.1 + w i s.1 := by
    intro i s
    have h1 := neg_one_le_stripCentre_sub s.2.2
    have h2 := stripCentre_add_le_one s.2.2
    have h3 : |σ i s.1 * stripCentre (m (j i s.1)) s.2| ≤ 1 - stripWidth (m (j i s.1)) := by
      rw [abs_mul, hσ, one_mul, abs_le]
      constructor <;> linarith
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    have h6 := hw i s.1
    simp only [X, W]
    constructor <;> nlinarith
  have hsep : ∀ i s s', s ≠ s' → W i s + W i s' < |X i s - X i s'| := by
    rintro i ⟨k, l⟩ ⟨k', l'⟩ hne
    have h1 := hin i ⟨k, l⟩
    have h2 := hin i ⟨k', l'⟩
    rcases lt_trichotomy k k' with h | rfl | h
    · have h3 := hx i k k' h
      exact lt_abs.2 (Or.inr (by linarith [h1.2, h2.1]))
    · have h3 : 2 * stripWidth (m (j i k)) <
          |stripCentre (m (j i k)) l - stripCentre (m (j i k)) l'| := by
        have hl : l ≠ l' := fun h => hne (by rw [h])
        rcases lt_or_gt_of_ne hl with h | h
        · exact lt_abs.2 (Or.inr (by linarith [stripCentre_add_lt_sub l.pos h]))
        · exact lt_abs.2 (Or.inl (by linarith [stripCentre_add_lt_sub l.pos h]))
      have h4 : X i ⟨k, l⟩ - X i ⟨k, l'⟩ =
          w i k * (σ i k * (stripCentre (m (j i k)) l - stripCentre (m (j i k)) l')) := by
        simp only [X]
        ring
      rw [h4, abs_mul, abs_mul, hσ, one_mul, abs_of_pos (hw i k)]
      simp only [W]
      nlinarith [mul_lt_mul_of_pos_left h3 (hw i k)]
    · have h3 := hx i k' k h
      exact lt_abs.2 (Or.inl (by linarith [h2.2, h1.1]))
  have hpart : ∀ i s, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ t' ∈ Icc (-1 : ℝ) 1,
      X i s + W i s * t = x i s.1 + w i s.1 * t' ∧ σ i s.1 * t' =
        stripCentre (m (j i s.1)) s.2 + stripWidth (m (j i s.1)) * (σ i s.1 * t) := by
    intro i s t ht
    have h1 := neg_one_le_stripCentre_sub s.2.2
    have h2 := stripCentre_add_le_one s.2.2
    have h3 := stripWidth_pos s.2.pos
    refine ⟨σ i s.1 * stripCentre (m (j i s.1)) s.2 + stripWidth (m (j i s.1)) * t,
      abs_le.1 ((abs_add_le _ _).trans ?_), ?_, ?_⟩
    · rw [abs_mul, hσ, one_mul, abs_mul, abs_of_pos h3]
      have h4 : |stripCentre (m (j i s.1)) s.2| ≤ 1 - stripWidth (m (j i s.1)) :=
        abs_le.2 ⟨by linarith, by linarith⟩
      have h5 := mul_le_of_le_one_right h3.le (abs_le.2 ht)
      linarith
    · simp only [X, W]
      ring
    · rw [mul_add, ← mul_assoc, hσσ]
      ring
  choose ε hε using fun i => exists_monotone_equiv (X i)
  refine ⟨fun i => Fintype.card (P i), fun i k => X i (ε i k), fun i k => W i (ε i k),
    fun hm i => ?_, fun i k => hW i _, fun i k l hkl => ?_, fun i k => ?_, fun i u hu z hz => ?_,
    _, cableBands b m, hb.cableBands m, coe_cable_eq_bandSet_cableBands hb m, fun i k => ?_⟩
  · change Even (Fintype.card (Σ k : Fin (N i), Fin (m (j i k))))
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact Finset.even_sum _ fun k _ => hm _
  · have h1 := hsep i _ _ ((ε i).injective.ne hkl.ne)
    have h2 : X i (ε i k) ≤ X i (ε i l) := hε i hkl.le
    rw [abs_of_nonpos (by linarith)] at h1
    linarith
  · have h1 := hin i (ε i k)
    have h2 := hxp i (ε i k).1
    constructor <;> linarith
  · rw [coe_cable hb]
    constructor
    · rintro ⟨j', s, t', ht', hy⟩
      obtain ⟨k, t, ht, rfl⟩ := (hL.mem_iff i u hu z hz).1
        (hLb ▸ ⟨j', s, t', parallelStrip_subset _ ht', hy⟩)
      have h1 : |σ i k * t| ≤ 1 := by
        rw [abs_mul, hσ, one_mul]
        exact abs_le.2 ht
      obtain ⟨rfl, rfl, -⟩ := hb.2.2.2.1 _ _ _ _ _ _ h1 (parallelStrip_subset _ ht')
        ((hstrip i k z hz t ht).trans hy.symm)
      obtain ⟨l, hl, h2⟩ := ht'
      have h3 : |σ i k * t - stripCentre (m (j i k)) l| ≤ stripWidth (m (j i k)) := h2
      have h4 := stripWidth_pos (Nat.zero_lt_of_lt hl)
      refine ⟨(ε i).symm ⟨k, l, hl⟩, (t - σ i k * stripCentre (m (j i k)) l) /
        stripWidth (m (j i k)), abs_le.1 ?_, ?_⟩
      · rw [abs_div, abs_of_pos h4, div_le_one h4]
        refine le_trans (le_of_eq ?_) h3
        rw [← one_mul |σ i k * t - _|, ← hσ i k, ← abs_mul, mul_sub, ← mul_assoc, hσσ, one_mul]
      · simp only [Equiv.apply_symm_apply, X, W]
        congr 1
        field_simp
        ring
    · rintro ⟨k, t, ht, rfl⟩
      obtain ⟨t', ht', h1, h2⟩ := hpart i (ε i k) t ht
      rw [h1, ← hstrip i _ z hz t' ht', h2]
      refine ⟨_, _, _, ⟨_, (ε i k).2.2, ?_⟩, rfl⟩
      have h3 := stripWidth_pos (ε i k).2.pos
      change |_ - stripCentre _ _| ≤ stripWidth _
      rw [add_sub_cancel_left, abs_mul, abs_mul, hσ, one_mul, abs_of_pos h3]
      exact mul_le_of_le_one_right h3.le (abs_le.2 ht)
  · refine ⟨finSigmaFinEquiv ⟨j i (ε i k).1, (ε i k).2⟩, τ i (ε i k).1, v i (ε i k).1,
      σ i (ε i k).1, hvσ _ _, hσ _ _, fun z hz t ht => ?_⟩
    obtain ⟨t', ht', h1, h2⟩ := hpart i (ε i k) t ht
    rw [cableBands_apply, h1, ← hstrip i _ z hz t' ht', h2]

end FurtherNotions.FlatCrossing
