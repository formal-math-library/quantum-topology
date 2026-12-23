/-
Isotopic pictures with prescribed ends.
-/
import Canon.Lemmas.Analysis.DefiningQuotient
import Canon.Lemmas.FoamCategories.SpaceFoam.SameSeams
import Canon.Lemmas.FoamCategories.SpaceFoam.SliceCuts
import Canon.Lemmas.FoamCategories.SpaceFoam.Stack

/-!
# Isotopic pictures with prescribed ends

The slices of a left-directed foam are rows, and isotopic pictures are read from isotopic foams
whose lowest and highest slices are given rows.

## Main results

* `FoamCat.SpaceFoam.IsSlice.isRow`: slices are rows.
* `FoamCat.SpaceFoam.AreIsotopic.exists_isTube`: isotopic pictures with prescribed ends.
-/

open Set
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N : ℕ} {O : Finset ℕ} {x y : List ℕ}
  {A B : List Layer} {t : ℝ} {f f' : ℕ → ℝ → ℝ}

/-- The slices of a left-directed foam are rows. -/
theorem IsSlice.isRow (h : F.IsSlice univ t x) (hF : F.IsLeftDirected κ N) :
    IsRow N (F.openRight N) x fun k a => F.gap k ⟨a, t⟩ where
  colour _ := h.colour hF
  outer k hk _ := hF.outer k hk _
  exists_rowProd := by
    obtain ⟨xs, hl, hxs, h₀⟩ := h.exists_zip
    have hx : ∀ p ∈ xs.zip x, |p.1| < 1 := fun p hp =>
      not_le.1 fun h => hF.side p.2 ⟨p.1, t⟩ h ((h₀ p.1 p.2).2 hp).2
    refine ⟨xs, hl, hxs, fun a ha => ?_, fun k hk hk' => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      exact hx (xs[i], x[i]) (List.mem_iff_getElem.2 ⟨i, by simpa [← hl] using hi, by simp⟩)
    · have hp : 0 < rowProd xs x k 1 := List.prod_pos fun r hr => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
        split_ifs
        exacts [sub_pos.2 (abs_lt.1 (hx p hp)).2, one_pos]
      let c : ℝ := if k ∈ F.openRight N then 1 else -1
      have hc : 0 < c * F.gap k ⟨1, t⟩ := by
        have h₁ := hF.mem_openRight_iff ⟨hk, hk'⟩ t
        simp only [c]
        split_ifs with h₂
        · simpa using h₁.1 h₂
        · have h₃ := (not_lt.1 (mt h₁.2 h₂)).lt_of_ne (hF.side k ⟨1, t⟩ (by simp))
          linarith
      have hc₀ : c ≠ 0 := left_ne_zero_of_mul hc.ne'
      have hs : ContDiff ℝ ∞ fun a : ℝ => c * F.gap k ⟨a, t⟩ :=
        contDiff_const.mul ((hF.smooth k).comp
          (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)))
      have hz : ∀ a, rowProd xs x k a = 0 ↔ c * F.gap k ⟨a, t⟩ = 0 := fun a => by
        rw [rowProd_eq_zero_iff, mul_eq_zero_iff_left hc₀, ← h₀, and_iff_right (mem_univ a)]
      have hd : ∀ a, rowProd xs x k a = 0 → fderiv ℝ (rowProd xs x k) a ≠ 0 := fun a ha h₁ => by
        obtain ⟨d, hd, h₂⟩ := exists_hasDerivAt_rowProd hxs (rowProd_eq_zero_iff.1 ha)
        exact hd (by rw [← h₂.deriv, ← fderiv_apply_one_eq_deriv, h₁]; rfl)
      have hd' : ∀ a, c * F.gap k ⟨a, t⟩ = 0 →
          fderiv ℝ (fun a : ℝ => c * F.gap k ⟨a, t⟩) a ≠ 0 := fun a ha h₁ => by
        have h₂ := (hasDerivAt_dx (z := ⟨a, t⟩)
          ((hF.smooth k).differentiable (by simp) _)).const_mul c
        refine mul_ne_zero hc₀ (h.dx_ne_zero a (mem_univ a) k
          ((mul_eq_zero_iff_left hc₀).1 ha)) ?_
        rw [← h₂.deriv, ← fderiv_apply_one_eq_deriv, h₁]
        rfl
      have hn := mul_nonneg_of_zeros contDiff_rowProd_right hs hz hd hd' (mul_pos hp hc)
      obtain ⟨e, he, he₀, h₁⟩ := DefiningQuotient.exists_contDiffOn_pos_mul isOpen_univ
        contDiff_rowProd_right.contDiffOn hs.contDiffOn (fun a _ => hd a) (fun a _ => hd' a)
        (fun a _ => ⟨fun h₁ => (nonpos_of_mul_nonneg_right (hn a) h₁).lt_of_ne (mt (hz a).2 h₁.ne),
          fun h₁ => (nonpos_of_mul_nonneg_left (hn a) h₁).lt_of_ne (mt (hz a).1 h₁.ne)⟩)
        fun a _ => hz a
      refine ⟨e, contDiffOn_univ.1 he, fun a => he₀ a (mem_univ a), fun a => ?_⟩
      have h₂ := h₁ a (mem_univ a)
      simp only [c] at h₂
      split_ifs at h₂ ⊢ <;> linarith

/-- Isotopic pictures are read from isotopic foams with given ends, which move only at the heights
between `-1 / 2` and `1 / 2`. -/
theorem AreIsotopic.exists_isTube (h : AreIsotopic N O x y A B) (hf : IsRow N O x f)
    (hf' : IsRow N O y f') : ∃ (ι : Type) (_ : Finite ι) (κ : ι → ℕ × ℕ × ℕ) (F : ℝ → SpaceFoam ι),
      IsTube κ N F f f' ∧ (F 0).Reads κ (-1) x A 1 y ∧ (F 1).Reads κ (-1) x B 1 y ∧
        (∀ s k z, 1 / 2 ≤ |z.im| → (F s).gap k z = (F 0).gap k z) ∧
          ∀ s i, |((F s).dot i).im| < 1 / 2 := by
  obtain ⟨ι, _, κ, F, g, g', hF, hg, hg', hA, hB⟩ := h
  obtain ⟨V, hV, hVs⟩ := hf.exists_isTube hg Empty.elim
  obtain ⟨W, hW, hWs⟩ := hg'.exists_isTube hf' Empty.elim
  have h₁ := hV.stack hF hg.contDiff
  have h₂ := h₁.stack hW hg'.contDiff
  have hr : ∀ s {C : List Layer}, (F s).Reads κ (-1) x C 1 y →
      (stack g' (stack g V (F s)) W).Reads (Sum.elim (Sum.elim Empty.elim κ) Empty.elim) (-1) x C 1
        y := fun s C hC => by
    have h₃ := Reads.stack (hV.isLeftDirected s) (hF.isLeftDirected s)
      (fun k => (h₁.isLeftDirected s).smooth k) (hV.above s) (hF.below s)
      (.nil (by norm_num) fun t _ => hVs t) hC
    have h₄ := Reads.stack (h₁.isLeftDirected s) (hW.isLeftDirected s)
      (fun k => (h₂.isLeftDirected s).smooth k) (h₁.above s) (hW.below s) h₃
      (.nil (by norm_num) fun t _ => hWs t)
    simpa using h₄
  refine ⟨_, inferInstance, _, _, h₂, hr 0 hA, hr 1 hB, fun s k z hz => ?_, fun s i => ?_⟩
  · have h₃ := hF.fixed s k ⟨z.re, 2 * (2 * z.im + 1) - 1⟩ (.inr (le_abs'.2 ((le_abs'.1 hz).imp
      (fun h => ?_) fun h => ?_)))
    · change V.gap k _ + (F s).gap k _ - _ + _ - _ = V.gap k _ + (F 0).gap k _ - _ + _ - _
      rw [h₃]
    · change 2 * (2 * z.im + 1) - 1 ≤ -1
      linarith
    · change 1 ≤ 2 * (2 * z.im + 1) - 1
      linarith
  · rcases i with (i | i) | i
    · exact i.elim
    · have h₃ := abs_lt.1 ((hF.isLeftDirected s).dot i _ _ _ rfl).2.2.2.1
      change |((((F s).dot i).im + 1) / 2 - 1) / 2| < 1 / 2
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · exact i.elim

end FoamCat.SpaceFoam
