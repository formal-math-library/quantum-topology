import Canon.Lemmas.FurtherTheory.KRSSInvariance.MarkovStep
import Canon.Lemmas.Soergel.BlockBimodule.CableClosing

/-!
# Closing a cable in reduced block homology

The second Markov move at a block for a crossing inside a word, and its repetition: a cable of
new strands that crosses the last old one once can be closed strand by strand in every Hochschild
degree, as in triply graded homology.

## Main results

* `FurtherTheory.nonempty_reducedBlockHomology_word_markov_pos`, `…_neg`: one strand.
* `FurtherTheory.nonempty_reducedBlockHomology_cableClosing_pos`, `…_neg`: a cable.
-/

noncomputable section

namespace FurtherTheory

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer KnotsQuivers Garside Braid
  Braid.BraidGroup FoamCat

variable {k : Type} [CommRing k] {r : ℕ}

/-- Words of the same braid give the same reduced block homology after tensoring. -/
theorem nonempty_reducedBlockHomology_word_congr {N : ℕ} {u u' : List (ℕ × Bool)}
    (h : evalWord (σNat N) u = evalWord (σNat N) u') (X : BimoduleComplex k N) (a j b : ℤ) :
    Nonempty (ReducedBlockHomology ((rouquierEH k N (word N u)).tensor X) r a j b ≃ₗ[k]
      ReducedBlockHomology ((rouquierEH k N (word N u')).tensor X) r a j b) :=
  nonempty_reducedBlockHomology_equiv ((rouquierEH_htpyEquiv_of_mk_eq k N _ _
    (mk_word_eq_of_evalWord_eq h)).tensor (HtpyEquiv.refl X)) r a j b

section Markov

variable {m : ℕ}

/-- **The second Markov move at a block for a positive crossing in a word.** -/
theorem nonempty_reducedBlockHomology_word_markov_pos (a b : List (ℕ × Bool))
    (ha : ∀ x ∈ a, x.1 + 1 < m + 1) (hb : ∀ x ∈ b, x.1 + 1 < m + 1)
    (B : BimoduleComplex k (m + 1)) (hB : B.RightFreeUpToHtpy) (hr1 : 1 ≤ r) (hr : r ≤ m + 1)
    (i j q : ℤ) :
    Nonempty (ReducedBlockHomology
        ((rouquierEH k (m + 2) (word (m + 2) (a ++ (m, true) :: b))).tensor B.extend) r i j q
      ≃ₗ[k]
      ReducedBlockHomology ((rouquierEH k (m + 1) (word (m + 1) (a ++ b))).tensor B) r
        (i + 1) j (q - 1)) := by
  obtain ⟨XA, hXA, eA⟩ := rightFreeUpToHtpy_rouquierEH (k := k) (m + 1) (word (m + 1) a)
  obtain ⟨XM, hXM, eM⟩ := exists_rightFree_htpyEquiv_rouquierEH_tensor (word (m + 1) b) hB
  have hm : m < m + 2 - 1 := by omega
  have h1 := htpyEquiv_rouquierEH_word_append (k := k) (m + 2) a ((m, true) :: b)
  rw [word_cons_of_lt (m + 2) m true b hm] at h1
  have eA' : HtpyEquiv (rouquierEH k (m + 2) (word (m + 2) a)) XA.extend :=
    (htpyEquiv_rouquierEH_word_extend (m + 1) a ha).trans eA.extend
  have eM' : HtpyEquiv ((rouquierEH k (m + 2) (word (m + 2) b)).tensor B.extend) XM.extend :=
    (((htpyEquiv_rouquierEH_word_extend (m + 1) b hb).tensor (HtpyEquiv.refl B.extend)).trans
      (HtpyEquiv.extend_tensor _ B).symm).trans eM.extend
  have h2 : HtpyEquiv
      ((rouquierEH k (m + 2) (word (m + 2) (a ++ (m, true) :: b))).tensor B.extend)
      (XA.extend.tensor (Fp (Fin.last m).castSucc (Fin.last (m + 1)) XM.extend)) :=
    ((h1.tensor (HtpyEquiv.refl B.extend)).trans (HtpyEquiv.assoc _ _ _)).trans
      (eA'.tensor ((HtpyEquiv.assoc _ _ _).trans (htpyEquiv_positiveEH_tensor_of ⟨m, hm⟩ eM')))
  obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_equiv h2 r i j q
  obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_tensor_Fp_extend XA XM (Fin.last m) hXA hr1 hr
    i j q
  have h3 : HtpyEquiv (XA.tensor XM)
      ((rouquierEH k (m + 1) (word (m + 1) (a ++ b))).tensor B) :=
    ((eA.symm.tensor eM.symm).trans (HtpyEquiv.assoc _ _ _).symm).trans
      ((htpyEquiv_rouquierEH_word_append (m + 1) a b).symm.tensor (HtpyEquiv.refl B))
  obtain ⟨e₃⟩ := nonempty_reducedBlockHomology_equiv h3 r (i + 1) j (q - 1)
  exact ⟨e₁.trans (e₂.trans e₃)⟩

/-- **The second Markov move at a block for a negative crossing in a word.** -/
theorem nonempty_reducedBlockHomology_word_markov_neg (a b : List (ℕ × Bool))
    (ha : ∀ x ∈ a, x.1 + 1 < m + 1) (hb : ∀ x ∈ b, x.1 + 1 < m + 1)
    (B : BimoduleComplex k (m + 1)) (hB : B.RightFreeUpToHtpy) (hr1 : 1 ≤ r) (hr : r ≤ m + 1)
    (i j q : ℤ) :
    Nonempty (ReducedBlockHomology
        ((rouquierEH k (m + 2) (word (m + 2) (a ++ (m, false) :: b))).tensor B.extend) r i j q
      ≃ₗ[k]
      ReducedBlockHomology ((rouquierEH k (m + 1) (word (m + 1) (a ++ b))).tensor B) r
        (i + 3) (j - 1) q) := by
  obtain ⟨XA, hXA, eA⟩ := rightFreeUpToHtpy_rouquierEH (k := k) (m + 1) (word (m + 1) a)
  obtain ⟨XM, hXM, eM⟩ := exists_rightFree_htpyEquiv_rouquierEH_tensor (word (m + 1) b) hB
  have hm : m < m + 2 - 1 := by omega
  have h1 := htpyEquiv_rouquierEH_word_append (k := k) (m + 2) a ((m, false) :: b)
  rw [word_cons_of_lt (m + 2) m false b hm] at h1
  have eA' : HtpyEquiv (rouquierEH k (m + 2) (word (m + 2) a)) XA.extend :=
    (htpyEquiv_rouquierEH_word_extend (m + 1) a ha).trans eA.extend
  have eM' : HtpyEquiv ((rouquierEH k (m + 2) (word (m + 2) b)).tensor B.extend) XM.extend :=
    (((htpyEquiv_rouquierEH_word_extend (m + 1) b hb).tensor (HtpyEquiv.refl B.extend)).trans
      (HtpyEquiv.extend_tensor _ B).symm).trans eM.extend
  have h2 : HtpyEquiv
      ((rouquierEH k (m + 2) (word (m + 2) (a ++ (m, false) :: b))).tensor B.extend)
      (XA.extend.tensor (Fm (Fin.last m).castSucc (Fin.last (m + 1)) XM.extend)) :=
    ((h1.tensor (HtpyEquiv.refl B.extend)).trans (HtpyEquiv.assoc _ _ _)).trans
      (eA'.tensor ((HtpyEquiv.assoc _ _ _).trans (htpyEquiv_negativeEH_tensor_of ⟨m, hm⟩ eM')))
  obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_equiv h2 r i j q
  obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_tensor_Fm_extend XA XM (Fin.last m) hXA hr1 hr
    i j q
  have h3 : HtpyEquiv (XA.tensor XM)
      ((rouquierEH k (m + 1) (word (m + 1) (a ++ b))).tensor B) :=
    ((eA.symm.tensor eM.symm).trans (HtpyEquiv.assoc _ _ _).symm).trans
      ((htpyEquiv_rouquierEH_word_append (m + 1) a b).symm.tensor (HtpyEquiv.refl B))
  obtain ⟨e₃⟩ := nonempty_reducedBlockHomology_equiv h3 r (i + 3) (j - 1) q
  exact ⟨e₁.trans (e₂.trans e₃)⟩

end Markov

variable {p l : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ p + l + 1)

include hr1 hr in
/-- **Closing a cable, positive crossing.** -/
theorem nonempty_reducedBlockHomology_cableClosing_pos {B : BimoduleComplex k (p + l + 1)}
    (hB : B.RightFreeUpToHtpy) {U : List (ℕ × Bool)} (hU : ∀ x ∈ U, x.1 < p + l) (t : ℕ) :
    ∀ (G : List (ℕ × Bool)), (∀ x ∈ G, x.1 < p + l) → ∀ a j b : ℤ,
      Nonempty (ReducedBlockHomology ((rouquierEH k (p + l + t + 1)
          (word (p + l + t + 1) (U ++ (blockCrossingWord p (l + 1) t ++ G)))).tensor
            (B.extendTo (p + l + t + 1))) r a j b ≃ₗ[k]
        ReducedBlockHomology
          ((rouquierEH k (p + l + 1) (word (p + l + 1) (U ++ (runPower p l t ++ G)))).tensor B)
          r (a + t) j (b - t)) := by
  induction t with
  | zero =>
    intro G _ a j b
    rw [show a + ((0 : ℕ) : ℤ) = a by simp, show b - ((0 : ℕ) : ℤ) = b by simp]
    simp only [Nat.add_zero]
    rw [extendTo_self, blockCrossingWord_zero_right, show runPower p l 0 = [] from rfl]
    exact ⟨LinearEquiv.refl _ _⟩
  | succ t ih =>
    intro G hG a j b
    obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_word_congr (k := k)
      (N := p + l + t + 2) (u := U ++ (blockCrossingWord p (l + 1) (t + 1) ++ G))
      (u' := (U ++ risingNat (p + t) l true) ++
        (p + l + t, true) :: (blockCrossingWord p (l + 1) t ++ G))
      (by simp only [evalWord_append, evalWord_cons, evalWord_blockCrossingWord_succ_run,
        mul_assoc])
      (B.extendTo (p + l + t + 1)).extend a j b
    obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_word_markov_pos (k := k) (m := p + l + t)
      (U ++ risingNat (p + t) l true) (blockCrossingWord p (l + 1) t ++ G)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · have := hU x hx; omega
        · have := lt_of_mem_risingNat hx; omega)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · have := (mem_blockCrossingWord hx).2.1; omega
        · have := hG x hx; omega)
      (B.extendTo (p + l + t + 1)) (hB.extendTo (by omega)) hr1 (by omega) a j b
    obtain ⟨e₃⟩ := nonempty_reducedBlockHomology_word_congr (k := k)
      (N := p + l + t + 1)
      (u := (U ++ risingNat (p + t) l true) ++ (blockCrossingWord p (l + 1) t ++ G))
      (u' := U ++ (blockCrossingWord p (l + 1) t ++ (risingNat p l true ++ G)))
      (by
        have h := evalWord_risingNat_blockCrossingWord p l t
        simp only [evalWord_append] at h
        simp only [evalWord_append, mul_assoc]
        rw [← mul_assoc (evalWord _ (risingNat (p + t) l true)), h, mul_assoc])
      (B.extendTo (p + l + t + 1)) (a + 1) j (b - 1)
    obtain ⟨e₄⟩ := ih (risingNat p l true ++ G)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact lt_of_mem_risingNat hx
        · exact hG x hx)
      (a + 1) j (b - 1)
    rw [show p + l + (t + 1) + 1 = p + l + t + 2 by omega,
      extendTo_succ B (show p + l + 1 ≤ p + l + t + 1 by omega),
      show runPower p l (t + 1) ++ G = runPower p l t ++ (risingNat p l true ++ G) by
        simp [runPower, List.replicate_succ', List.append_assoc],
      show a + ((t + 1 : ℕ) : ℤ) = a + 1 + t by push_cast; ring,
      show b - ((t + 1 : ℕ) : ℤ) = b - 1 - t by push_cast; ring]
    exact ⟨e₁.trans (e₂.trans (e₃.trans e₄))⟩

include hr1 hr in
/-- **Closing a cable, negative crossing.** -/
theorem nonempty_reducedBlockHomology_cableClosing_neg {B : BimoduleComplex k (p + l + 1)}
    (hB : B.RightFreeUpToHtpy) {G : List (ℕ × Bool)} (hG : ∀ x ∈ G, x.1 < p + l) (t : ℕ) :
    ∀ (U : List (ℕ × Bool)), (∀ x ∈ U, x.1 < p + l) → ∀ a j b : ℤ,
      Nonempty (ReducedBlockHomology ((rouquierEH k (p + l + t + 1)
          (word (p + l + t + 1) (U ++ (invWord (blockCrossingWord p (l + 1) t) ++ G)))).tensor
            (B.extendTo (p + l + t + 1))) r a j b ≃ₗ[k]
        ReducedBlockHomology ((rouquierEH k (p + l + 1)
          (word (p + l + 1) (U ++ (invWord (runPower p l t) ++ G)))).tensor B)
          r (a + 3 * t) (j - t) b) := by
  induction t with
  | zero =>
    intro U _ a j b
    rw [show a + 3 * ((0 : ℕ) : ℤ) = a by simp, show j - ((0 : ℕ) : ℤ) = j by simp]
    simp only [Nat.add_zero]
    rw [extendTo_self, blockCrossingWord_zero_right, show runPower p l 0 = [] from rfl]
    exact ⟨LinearEquiv.refl _ _⟩
  | succ t ih =>
    intro U hU a j b
    obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_word_congr (k := k)
      (N := p + l + t + 2) (u := U ++ (invWord (blockCrossingWord p (l + 1) (t + 1)) ++ G))
      (u' := (U ++ invWord (blockCrossingWord p (l + 1) t)) ++
        (p + l + t, false) :: (invWord (risingNat (p + t) l true) ++ G))
      (by simp only [evalWord_append, evalWord_cons, evalWord_invWord,
        evalWord_blockCrossingWord_succ_run, evalLetter_true, evalLetter_false, mul_inv_rev,
        mul_assoc])
      (B.extendTo (p + l + t + 1)).extend a j b
    obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_word_markov_neg (k := k) (m := p + l + t)
      (U ++ invWord (blockCrossingWord p (l + 1) t)) (invWord (risingNat (p + t) l true) ++ G)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · have := hU x hx; omega
        · obtain ⟨y, hy, e⟩ := exists_mem_of_mem_invWord hx
          have := (mem_blockCrossingWord hy).2.1
          omega)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨y, hy, e⟩ := exists_mem_of_mem_invWord hx
          have := lt_of_mem_risingNat hy
          omega
        · have := hG x hx; omega)
      (B.extendTo (p + l + t + 1)) (hB.extendTo (by omega)) hr1 (by omega) a j b
    obtain ⟨e₃⟩ := nonempty_reducedBlockHomology_word_congr (k := k)
      (N := p + l + t + 1)
      (u := (U ++ invWord (blockCrossingWord p (l + 1) t)) ++
        (invWord (risingNat (p + t) l true) ++ G))
      (u' := (U ++ invWord (risingNat p l true)) ++
        (invWord (blockCrossingWord p (l + 1) t) ++ G))
      (by
        have h := congrArg (·⁻¹) (evalWord_risingNat_blockCrossingWord p l t)
        simp only [evalWord_append, mul_inv_rev] at h
        simp only [evalWord_append, evalWord_invWord, mul_assoc]
        rw [← mul_assoc (evalWord _ (blockCrossingWord p (l + 1) t))⁻¹, h, mul_assoc])
      (B.extendTo (p + l + t + 1)) (a + 3) (j - 1) b
    obtain ⟨e₄⟩ := ih (U ++ invWord (risingNat p l true))
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hU x hx
        · obtain ⟨y, hy, e⟩ := exists_mem_of_mem_invWord hx
          have := lt_of_mem_risingNat hy
          omega)
      (a + 3) (j - 1) b
    rw [show p + l + (t + 1) + 1 = p + l + t + 2 by omega,
      extendTo_succ B (show p + l + 1 ≤ p + l + t + 1 by omega),
      show U ++ (invWord (runPower p l (t + 1)) ++ G) =
          (U ++ invWord (risingNat p l true)) ++ (invWord (runPower p l t) ++ G) by
        simp [runPower, List.replicate_succ', invWord, List.append_assoc],
      show a + 3 * ((t + 1 : ℕ) : ℤ) = a + 3 + 3 * t by push_cast; ring,
      show j - ((t + 1 : ℕ) : ℤ) = j - 1 - t by push_cast; ring]
    exact ⟨e₁.trans (e₂.trans (e₃.trans e₄))⟩

end FurtherTheory
