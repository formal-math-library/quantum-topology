/-
The series of the picture of a sum of two stacked Morse knots is the product of their series.
-/
import Canon.Lemmas.Kontsevich.Invariance.ZigzagFactor
import Canon.Lemmas.Kontsevich.Sum.Regroup
import Canon.Lemmas.Kontsevich.Sum.Cap

/-!
# The picture of a sum

Let the picture `M` be the sum, along a level `h`, of an upper picture `U` and a lower picture
`L` (`Picture.IsSum`), all three with the properties of the pictures of Morse knots.  Cutting the
heights at `h` splits the integral of every word of `M` into the products of an integral above
`h`, which is an integral of a word of `U` or zero, and an integral below `h`, which is an
integral of a word of `L` or zero.  Below `h` the picture `U` is a cup and above `h` the picture
`L` is a cap, and these carry no chord of a word without isolated chord.  So the term of degree
`m` of `M` is the term of degree `m` of the product of the series of `U` and `L`.

* `Kontsevich.Invariance.Picture.IsSum.term_eq`: the terms of the picture of a sum.
-/

open MeasureTheory Set ChordDiagram

noncomputable section

namespace Kontsevich

namespace Invariance

/-- **The picture of a sum.**  If the picture `M` is the sum along a level of the pictures `U`
and `L`, and all three have the properties of the pictures of Morse knots, then the term of
degree `m` of `M` is the sum, over the ways to write `m` as a sum of two numbers, of the products
of the terms of `U` and `L` of these degrees. -/
theorem Picture.IsSum.term_eq {M U L : Picture} {p q : ℕ} {h : ℝ} (hS : M.IsSum U L p q h)
    (hM : M.IsMorseLike) (hU : U.IsMorseLike) (hL : L.IsMorseLike) (m : ℕ) :
    M.term m = ∑ x ∈ Finset.antidiagonal m, U.term x.1 * L.term x.2 := by
  classical
  obtain ⟨cM, upM, loM, hiM, posM⟩ := M
  obtain ⟨cU, upU, loU, hiU, posU⟩ := U
  obtain ⟨cL, upL, loL, hiL, posL⟩ := L
  obtain rfl : cU = p + 2 := hS.c_upper
  obtain rfl : cL = q + 2 := hS.c_lower
  obtain rfl : cM = p + q + 2 := hS.c_sum
  set MM : Picture := ⟨p + q + 2, upM, loM, hiM, posM⟩ with hMM
  set UU : Picture := ⟨p + 2, upU, loU, hiU, posU⟩ with hUU
  set LL : Picture := ⟨q + 2, upL, loL, hiL, posL⟩ with hLL
  -- the directions
  have hUup : ∀ i, upM (sumUpper p q i) = upU i := fun i => hS.up_upper i _ rfl
  have hLup : ∀ j, upM (sumLower p q j) = upL j := fun j => hS.up_lower j _ rfl
  have hd : upU ⟨p, by omega⟩ = false := hS.up_cup (⟨p, by omega⟩ : Fin (p + 2)) rfl
  have hsuccU : UU.succ (⟨p, by omega⟩ : Fin (p + 2)) = (⟨p + 1, by omega⟩ : Fin (p + 2)) := by
    apply Fin.ext
    rw [Picture.succ, val_finRotate]
    exact if_neg (by simp [hUU])
  have ha : upU ⟨p + 1, by omega⟩ = true := by
    have h1 := hU.up_succ (⟨p, by omega⟩ : Fin (p + 2))
    rw [hsuccU] at h1
    have h2 : upU ⟨p + 1, by omega⟩ = !upU ⟨p, by omega⟩ := h1
    rw [h2, hd]
    rfl
  have hLa : upL ⟨q + 1, by omega⟩ = true := by
    rw [← hLup ⟨q + 1, by omega⟩, ← ha, ← hUup ⟨p + 1, by omega⟩]
    congr 1
    exact Fin.ext (by simp [val_sumLower, val_sumUpper]; omega)
  have hsuccL : LL.succ (⟨q + 1, by omega⟩ : Fin (q + 2)) = (⟨0, by omega⟩ : Fin (q + 2)) := by
    apply Fin.ext
    rw [Picture.succ, val_finRotate]
    exact if_pos (by simp [hLL])
  -- the edges of the sum above and below the level
  have haliveU : ∀ i t, h < t → (MM.Alive (sumUpper p q i) t ↔ UU.Alive i t) := fun i t ht =>
    hS.alive_upper i _ rfl t ht
  have hposU : ∀ i t, h < t → UU.Alive i t → MM.pos (sumUpper p q i) t = UU.pos i t :=
    fun i t ht => hS.pos_upper i _ rfl t ht
  have haliveL : ∀ j t, t < h → (MM.Alive (sumLower p q j) t ↔ LL.Alive j t) := fun j t ht =>
    hS.alive_lower j _ rfl t ht
  have hposL : ∀ j t, t < h → LL.Alive j t → MM.pos (sumLower p q j) t = LL.pos j t :=
    fun j t ht => hS.pos_lower j _ rfl t ht
  have hdeadU : ∀ e : Fin (p + q + 2), ¬ IsUpperEdge p q e → ∀ t, h < t → ¬ MM.Alive e t := by
    intro e he t ht
    have he2 := e.2
    unfold IsUpperEdge at he
    exact hS.dead_above e (by omega) (by omega) t ht
  have hdeadL : ∀ e : Fin (p + q + 2), ¬ IsLowerEdge p q e → ∀ t, t < h → ¬ MM.Alive e t := by
    intro e he t ht
    unfold IsLowerEdge at he
    exact hS.dead_below e (by omega) t ht
  -- the integrals of the words of the sum above and below the level
  have hBpos : ∀ l : List (Fin (p + q + 2) × Fin (p + q + 2)), IsUpperWord p q l →
      (MM.clipBelow h).listIntegral l =
        (UU.clipBelow h).listIntegral (l.map (Prod.map (upperOf p q) (upperOf p q))) := by
    intro l hl
    have h1 := MM.listIntegral_clipBelow_map UU (sumUpper p q) haliveU hposU
      (l.map (Prod.map (upperOf p q) (upperOf p q)))
    exact (congrArg (MM.clipBelow h).listIntegral hl.map_map).symm.trans h1
  have hBneg : ∀ l : List (Fin (p + q + 2) × Fin (p + q + 2)), ¬ IsUpperWord p q l →
      (MM.clipBelow h).listIntegral l = 0 := by
    intro l hl
    unfold IsUpperWord at hl
    push Not at hl
    obtain ⟨x, hx, hx'⟩ := hl
    refine MM.listIntegral_clipBelow_eq_zero l hx ?_
    by_cases h1 : IsUpperEdge p q x.1
    · exact Or.inr (hdeadU x.2 (hx' h1))
    · exact Or.inl (hdeadU x.1 h1)
  have hApos : ∀ l : List (Fin (p + q + 2) × Fin (p + q + 2)), IsLowerWord p q l →
      (MM.clipAbove h).listIntegral l =
        (LL.clipAbove h).listIntegral (l.map (Prod.map (lowerOf p q) (lowerOf p q))) := by
    intro l hl
    have h1 := MM.listIntegral_clipAbove_map LL (sumLower p q) haliveL hposL
      (l.map (Prod.map (lowerOf p q) (lowerOf p q)))
    exact (congrArg (MM.clipAbove h).listIntegral hl.map_map).symm.trans h1
  have hAneg : ∀ l : List (Fin (p + q + 2) × Fin (p + q + 2)), ¬ IsLowerWord p q l →
      (MM.clipAbove h).listIntegral l = 0 := by
    intro l hl
    unfold IsLowerWord at hl
    push Not at hl
    obtain ⟨x, hx, hx'⟩ := hl
    refine MM.listIntegral_clipAbove_eq_zero l hx ?_
    by_cases h1 : IsLowerEdge p q x.1
    · exact Or.inr (hdeadL x.2 (hx' h1))
    · exact Or.inl (hdeadL x.1 h1)
  -- the cup of the upper picture and the cap of the lower picture
  have hcup : ∀ (n : ℕ) (u : Fin n → Fin (p + 2) × Fin (p + 2)), (∀ j, (u j).1 < (u j).2) →
      ¬ (wordDiagram upU u).HasIsolatedChord →
      (UU.clipBelow h).listIntegral (List.ofFn u) = UU.wordIntegral u := by
    intro n u hu hD
    rw [UU.wordIntegral_eq_listIntegral u]
    refine hU.listIntegral_clipBelow_of_cup (⟨p, by omega⟩ : Fin (p + 2)) hd
      (fun j hj1 hj2 t ht => ?_)
      (List.ofFn u) (List.forall_mem_ofFn_iff.2 hu) ?_
    · rw [hsuccU] at hj2
      have hj : (j : ℕ) < p + 2 := j.2
      have hj1' : (j : ℕ) ≠ p := fun hc => hj1 (Fin.ext hc)
      have hj2' : (j : ℕ) ≠ p + 1 := fun hc => hj2 (Fin.ext hc)
      have hjp : (j : ℕ) < p := by omega
      exact hS.cup j hjp t ht
    · rw [wordDiagram_get_ofFn]
      exact hD
  have hcap : ∀ (n : ℕ) (v : Fin n → Fin (q + 2) × Fin (q + 2)), (∀ j, (v j).1 < (v j).2) →
      ¬ (wordDiagram upL v).HasIsolatedChord →
      (LL.clipAbove h).listIntegral (List.ofFn v) = LL.wordIntegral v := by
    intro n v hv hD
    rw [LL.wordIntegral_eq_listIntegral v]
    refine hL.listIntegral_clipAbove_of_cap (⟨q + 1, by omega⟩ : Fin (q + 2)) hLa
      (fun j hj1 hj2 t ht => ?_)
      (List.ofFn v) (List.forall_mem_ofFn_iff.2 hv) ?_
    · rw [hsuccL] at hj2
      have hj : (j : ℕ) < q + 2 := j.2
      have hj1' : (j : ℕ) ≠ q + 1 := fun hc => hj1 (Fin.ext hc)
      have hj2' : (j : ℕ) ≠ 0 := fun hc => hj2 (Fin.ext hc)
      have hj0 : 0 < (j : ℕ) := by omega
      have hjq : (j : ℕ) < q + 1 := by omega
      exact hS.cap j hj0 hjq t ht
    · rw [wordDiagram_get_ofFn]
      exact hD
  -- the sums over the words
  have key : wordSum upM m MM.wordIntegral = ∑ x ∈ Finset.antidiagonal m,
      wordSum upU x.1 UU.wordIntegral * wordSum upL x.2 LL.wordIntegral := by
    have hreg := sum_words_regroup (R := ℂ) upM upU upL hUup hLup hd ha m
      (fun l => (UU.clipBelow h).listIntegral l) (fun l => (LL.clipAbove h).listIntegral l)
    beta_reduce at hreg
    unfold wordSum
    refine Eq.trans (Finset.sum_congr rfl fun W _ => ?_)
      (hreg.trans (Finset.sum_congr rfl fun x _ => ?_))
    · by_cases hW : ∀ j, (W j).1 < (W j).2
      · rw [if_pos hW, if_pos hW]
        by_cases hD : (wordDiagram upM W).HasIsolatedChord
        · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, smul_zero, smul_zero, smul_zero]
        · have hint := hM.integrableOn_wordIntegrand W hW hD
          have hsplit := MM.listIntegral_split (List.ofFn W) h
            (MM.integrableOn_wordIntegrand_get_ofFn W hint)
          rw [List.length_ofFn, ← MM.wordIntegral_eq_listIntegral W] at hsplit
          rw [mul_comm, mul_smul, hsplit]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hu : IsUpperWord p q ((List.ofFn W).take k)
          · by_cases hv : IsLowerWord p q ((List.ofFn W).drop k)
            · rw [if_pos ⟨hu, hv⟩]
              exact congrArg₂ (· * ·) (hBpos _ hu) (hApos _ hv)
            · rw [if_neg fun hc => hv hc.2]
              exact mul_eq_zero_of_right _ (hAneg _ hv)
          · rw [if_neg fun hc => hu hc.1]
            exact mul_eq_zero_of_left (hBneg _ hu) _
      · rw [if_neg hW, if_neg hW]
    · congr 1
      · refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : ∀ j, (u j).1 < (u j).2
        · rw [if_pos hu, if_pos hu]
          by_cases hD : (wordDiagram upU u).HasIsolatedChord
          · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, smul_zero, smul_zero]
          · exact congrArg (fun z : ℂ => (((wordSign upU u : ℤ) : ℂ) * z) •
              ReducedSpace.of ℂ (wordDiagram upU u)) (hcup _ u hu hD)
        · rw [if_neg hu, if_neg hu]
      · refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : ∀ j, (v j).1 < (v j).2
        · rw [if_pos hv, if_pos hv]
          by_cases hD : (wordDiagram upL v).HasIsolatedChord
          · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, smul_zero, smul_zero]
          · exact congrArg (fun z : ℂ => (((wordSign upL v : ℤ) : ℂ) * z) •
              ReducedSpace.of ℂ (wordDiagram upL v)) (hcap _ v hv hD)
        · rw [if_neg hv, if_neg hv]
  rw [Picture.term_eq_smul_wordSum, key, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Picture.term_eq_smul_wordSum, Picture.term_eq_smul_wordSum, smul_mul_smul_comm, ← pow_add,
    Finset.mem_antidiagonal.1 hx]

end Invariance

end Kontsevich

end
