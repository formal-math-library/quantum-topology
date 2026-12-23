import Canon.Lemmas.Kontsevich.Milnor.BridgeTerm
import Canon.Lemmas.Kontsevich.Milnor.EraseChord
import Canon.Lemmas.Kontsevich.Milnor.FormBound
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Insertion
import Canon.Lemmas.Kontsevich.Milnor.IsolatedFeet
import Canon.Lemmas.Kontsevich.Milnor.StringPictureExists
import Canon.Lemmas.Kontsevich.Milnor.WordIntegrable
import Canon.Tangle.Longitude

/-!
# A level inserted in the iterated integral

The words with one chord more between two given strands are the words with this chord inserted at
one of the places, and the sum over the places of the iterated integrals is the product of the
integral of the chord and of the iterated integral of the word. So the removal of a chord between
two different strands multiplies the preceding term of the Kontsevich integral without framing by
the coefficient of this chord in degree one.

## Main results

* `Kontsevich.Milnor.StringPicture.sum_wordIntegral_insertNth`: one level inserted.
* `Kontsevich.stringLinkIntegral.removeChord_unframedTerm_of_ne`: the removal on the terms.
-/

noncomputable section

open MeasureTheory

namespace Kontsevich

namespace Milnor

namespace StringPicture

open Invariance stringLinkIntegral

variable {m d : ℕ} {M : StringPicture m}

/-- **A level inserted in a word.** The iterated integrals of the words in which the letter `q`
is inserted at all places add up to the product of the integral of `q` and of the word. -/
theorem sum_wordIntegral_insertNth {q : Fin M.c × Fin M.c} {w : Fin d → Fin M.c × Fin M.c}
    (hq : IntegrableOn (M.wordIntegrand fun _ : Fin 1 => q) {τ | StrictAnti τ})
    (hw : IntegrableOn (M.wordIntegrand w) {τ | StrictAnti τ}) :
    ∑ j : Fin (d + 1), M.wordIntegral (j.insertNth q w : Fin (d + 1) → Fin M.c × Fin M.c) =
      M.wordIntegral (fun _ : Fin 1 => q) * M.wordIntegral w := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ, φ = fun s =>
      if M.Alive q.1 s ∧ M.Alive q.2 s then M.form q s else 0 := ⟨_, rfl⟩
  have hval : M.wordIntegrand (fun _ : Fin 1 => q) =
      φ ∘ MeasurableEquiv.funUnique (Fin 1) ℝ := by
    funext τ
    rw [Picture.wordIntegrand, Fin.prod_univ_one, hφ]
    rfl
  have hanti : {τ : Fin 1 → ℝ | StrictAnti τ} = Set.univ :=
    Set.eq_univ_of_forall fun τ => Subsingleton.strictAnti τ
  have hint : Integrable φ := by
    rw [hanti, integrableOn_univ, hval] at hq
    exact ((volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mp hq
  have hone : M.wordIntegral (fun _ : Fin 1 => q) = ∫ s, φ s := by
    rw [Picture.wordIntegral, hanti, setIntegral_univ, hval]
    exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding φ
  obtain ⟨g, hg⟩ : ∃ g : (Fin d → ℝ) → ℂ,
      g = {τ : Fin d → ℝ | StrictAnti τ}.indicator (M.wordIntegrand w) := ⟨_, rfl⟩
  have hgint : Integrable g := by
    rw [hg, integrable_indicator_iff (measurableSet_strictAnti d)]
    exact hw
  have hterm : ∀ j : Fin (d + 1),
      M.wordIntegral (j.insertNth q w : Fin (d + 1) → Fin M.c × Fin M.c) =
        ∫ p in {p : ℝ × (Fin d → ℝ) | StrictAnti (j.insertNth p.1 p.2 : Fin (d + 1) → ℝ)},
          φ p.1 * g p.2 := by
    intro j
    rw [← setIntegral_strictAnti_succAbove j fun p : ℝ × (Fin d → ℝ) => φ p.1 * g p.2,
      Picture.wordIntegral]
    refine setIntegral_congr_fun (measurableSet_strictAnti (d + 1)) fun τ hτ => ?_
    rw [hg, Set.indicator_of_mem (show StrictAnti fun i => τ (j.succAbove i) from
      fun a b h => hτ (j.strictMono_succAbove h))]
    rw [Picture.wordIntegrand, Fin.prod_univ_succAbove _ j, Picture.wordIntegrand, hφ]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [Finset.sum_congr rfl fun j _ => hterm j,
    sum_setIntegral_strictAnti_insertNth (hint.mul_prod hgint), hone, Picture.wordIntegral]
  simp only [integral_const_mul, integral_mul_const]
  congr 1
  rw [hg]
  exact setIntegral_congr_fun (measurableSet_strictAnti d) fun τ hτ => Set.indicator_of_mem hτ _

/-- The feet of a word without one chord are the feet of the word without this letter. -/
theorem eraseChord_wordFeet {w : Fin (d + 1) → Fin M.c × Fin M.c} (hw : ∀ j, (w j).1 ≠ (w j).2)
    (j : Fin (d + 1)) :
    eraseChord (M.wordFeet w) j = M.wordFeet fun i => w (j.succAbove i) := by
  have he : ∀ g : Fin d × Bool,
      M.footEdge w (liftFoot j g) = M.footEdge (fun i => w (j.succAbove i)) g := fun g => rfl
  refine eq_wordFeet (fun i => hw _) (fun i g => ?_) fun i => ?_
  · rw [mem_eraseChord_iff, mem_wordFeet, he]
  · have h := (pairwise_wordFeet (M := M) hw i).filter (fun f => decide (f.1 ≠ j))
    rw [← map_liftFoot_eraseChord, List.pairwise_map] at h
    refine h.imp fun {f g} hfg => ?_
    unfold FootLT at hfg ⊢
    rw [he, he] at hfg
    simpa [liftFoot_apply, Fin.succAbove_lt_succAbove_iff] using hfg

/-- A chord of a word joins two strands exactly if its edges lie on them. -/
theorem joinsStrands_wordFeet_iff (w : Fin d → Fin M.c × Fin M.c) (a b : Fin m) (j : Fin d) :
    JoinsStrands (M.wordFeet w) a b j ↔
      (M.strand (w j).1 = a ∧ M.strand (w j).2 = b) ∨
        (M.strand (w j).1 = b ∧ M.strand (w j).2 = a) := by
  simp [JoinsStrands, mem_wordFeet]

/-- A word of one chord between two strands is guarded, as no critical point lies between two
strands. -/
theorem isGuarded_of_strand_ne {q : Fin M.c × Fin M.c} (hq : M.strand q.1 ≠ M.strand q.2) :
    M.IsGuarded (fun _ : Fin 1 => q) := by
  intro e j he hj
  obtain ⟨h, hs⟩ := he
  refine absurd ?_ hq
  simp only at hj
  subst hj
  simp only [next, dif_pos h, hs]

end StringPicture

end Milnor

namespace stringLinkIntegral

open Jacobi TangleSpace Milnor Invariance

variable {m : ℕ} {T : TangleB m 0} {a b : Fin m}

/-- The functional of a chord between two strands on the deframing of one chord. -/
theorem chordCount_deframed_one {W : Fin m → List (Fin 1 × Bool)} (hW : IsFeetCode W)
    (hab : a ≠ b) :
    chordCount ℂ (fun _ : Fin m => SiteKind.interval) a b (deframed W) =
      if JoinsStrands W a b 0 then 1 else 0 := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have hall : ∀ x, chordColouring W hW Finset.univ x = 0 := by
    rintro (v | ⟨j, s⟩)
    · exact Fin.elim0 v
    · exact chordColouring_of_mem W hW (Finset.mem_univ j) s
  have h := chordCount_part_chordColouring hW hab (Finset.univ : Finset (Fin 1))
  rw [TangleDiagram.of_part_of_forall_eq (feetDiagram W hW) _ _ 0 hall] at h
  have hiff : (∃ j, (Finset.univ : Finset (Fin 1)) = {j} ∧ JoinsStrands W a b j) ↔
      JoinsStrands W a b 0 :=
    ⟨fun ⟨j, _, hj⟩ => Subsingleton.elim j 0 ▸ hj, fun hj => ⟨0, huniv, hj⟩⟩
  rw [if_congr hiff rfl rfl] at h
  have hv : chordCount ℂ (fun _ : Fin m => SiteKind.interval) a b (ofFeet W) =
      if JoinsStrands W a b 0 then 1 else 0 := by
    rw [ofFeet, dif_pos hW]
    exact h
  unfold chordCount at hv ⊢
  rw [legCount_deframed hW]
  rw [legCount_ofFeet hW] at hv
  by_cases h1 : selfChords W = ∅
  · rw [if_pos h1]
    exact hv
  · rw [if_neg h1, if_neg fun hj => h1 (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_)]
    exact JoinsStrands.notMem_selfChords hW hab hj (Subsingleton.elim x 0 ▸ hx)

/-- **The removal of a chord between two strands multiplies the preceding term without framing
by the coefficient of this chord in degree one.** -/
theorem removeChord_unframedTerm_of_ne {p : Fin m → ℝ} (hT : T.IsStringLink p) (hM : T.IsMorse)
    (hab : a ≠ b) (d : ℕ) :
    removeChord (intervals_ne_circledAsterisk m) a b (unframedTerm T (d + 1)) =
      chordCount ℂ (fun _ : Fin m => SiteKind.interval) a b (unframedTerm T 1) •
        unframedTerm T d := by
  classical
  obtain ⟨M, hMT, hML⟩ := exists_stringPicture hT hM
  obtain ⟨C, hC, hform⟩ := hML.exists_hasFormBound fun i j hij =>
    hT.point_injective (Complex.ofReal_injective hij)
  have hint : ∀ (n : ℕ) (w : Fin n → Fin M.c × Fin M.c), (∀ j, (w j).1 < (w j).2) →
      deframed (M.wordFeet w) ≠ 0 → IntegrableOn (M.wordIntegrand w) {τ | StrictAnti τ} :=
    fun n w hw hne => hML.integrableOn_wordIntegrand hC.le hform w hw
      (StringPicture.isGuarded_of_deframed_wordFeet_ne_zero (fun e he => hML.up_next e he)
        (fun j => (hw j).ne) hne)
  have hsum := fun n => hMT.unframedTerm_eq_sum hML.strand_mono hML.strand_surj n (hint n)
  -- the letters that count
  let r : Fin M.c × Fin M.c → ℂ := fun q =>
    if q.1 < q.2 ∧ ((M.strand q.1 = a ∧ M.strand q.2 = b) ∨
        (M.strand q.1 = b ∧ M.strand q.2 = a)) then
      ((wordSign M.up (fun _ : Fin 1 => q) : ℤ) : ℂ) * M.wordIntegral (fun _ : Fin 1 => q)
    else 0
  let π : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hone : chordCount ℂ (fun _ : Fin m => SiteKind.interval) a b (unframedTerm T 1) =
      π * ∑ q, r q := by
    rw [hsum 1, pow_one, map_smul, smul_eq_mul, map_sum,
      ← (Equiv.funUnique (Fin 1) (Fin M.c × Fin M.c)).symm.sum_comp]
    refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
    change chordCount ℂ _ a b (if ∀ _ : Fin 1, q.1 < q.2 then _ else 0) = r q
    by_cases hlt : q.1 < q.2
    · rw [if_pos fun _ => hlt, map_smul, smul_eq_mul,
        chordCount_deframed_one (StringPicture.isFeetCode_wordFeet _) hab,
        if_congr (StringPicture.joinsStrands_wordFeet_iff _ a b 0) rfl rfl]
      simp only [r, hlt, true_and, mul_ite, mul_one, mul_zero]
      rfl
    · rw [if_neg fun h => hlt (h 0), map_zero]
      simp only [r, hlt, false_and, if_false]
  have hterm : ∀ w : Fin (d + 1) → Fin M.c × Fin M.c,
      removeChord (intervals_ne_circledAsterisk m) a b
          (if ∀ j, (w j).1 < (w j).2 then
            (((wordSign M.up w : ℤ) : ℂ) * M.wordIntegral w) • deframed (M.wordFeet w) else 0) =
        ∑ j, if (∀ i, (w i).1 < (w i).2) ∧
              ((M.strand (w j).1 = a ∧ M.strand (w j).2 = b) ∨
                (M.strand (w j).1 = b ∧ M.strand (w j).2 = a)) then
            (((wordSign M.up w : ℤ) : ℂ) * M.wordIntegral w) •
              deframed (M.wordFeet fun i => w (j.succAbove i))
          else 0 := by
    intro w
    by_cases hw : ∀ i, (w i).1 < (w i).2
    · rw [if_pos hw, map_smul,
        removeChord_deframed_of_ne (StringPicture.isFeetCode_wordFeet w) hab, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [StringPicture.eraseChord_wordFeet (fun i => (hw i).ne) j, smul_ite, smul_zero]
      exact if_congr ((StringPicture.joinsStrands_wordFeet_iff w a b j).trans
        (and_iff_right hw).symm) rfl rfl
    · rw [if_neg hw, map_zero]
      exact (Finset.sum_eq_zero fun j _ => if_neg fun h => hw h.1).symm
  rw [hone, hsum (d + 1), hsum d, map_smul, map_sum, Finset.sum_congr rfl fun w _ => hterm w,
    smul_smul, show π * (∑ q, r q) * π ^ d = π ^ (d + 1) * ∑ q, r q by ring, ← smul_smul]
  refine congrArg _ ?_
  rw [Finset.sum_comm]
  calc ∑ j : Fin (d + 1), ∑ w : Fin (d + 1) → Fin M.c × Fin M.c, _
      = ∑ j : Fin (d + 1), ∑ x : (Fin M.c × Fin M.c) × (Fin d → Fin M.c × Fin M.c), _ :=
        Finset.sum_congr rfl fun j _ =>
          ((Fin.insertNthEquiv (fun _ => Fin M.c × Fin M.c) j).sum_comp _).symm
    _ = _ := by
      rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_smul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hgood : ∀ j : Fin (d + 1),
          (∀ i, ((Fin.insertNthEquiv (fun _ => Fin M.c × Fin M.c) j (q, w)) i).1 <
            ((Fin.insertNthEquiv (fun _ => Fin M.c × Fin M.c) j (q, w)) i).2) ↔
          q.1 < q.2 ∧ ∀ i, (w i).1 < (w i).2 := fun j => by
        simp [Fin.forall_iff_succAbove j]
      simp only [hgood]
      have hins : ∀ j : Fin (d + 1), Fin.insertNthEquiv (fun _ => Fin M.c × Fin M.c) j (q, w) =
          (j.insertNth q w : Fin (d + 1) → Fin M.c × Fin M.c) := fun j => rfl
      simp only [hins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      by_cases hj : q.1 < q.2 ∧ ((M.strand q.1 = a ∧ M.strand q.2 = b) ∨
          (M.strand q.1 = b ∧ M.strand q.2 = a))
      · by_cases hw : ∀ i, (w i).1 < (w i).2
        · by_cases hD : deframed (M.wordFeet w) = 0
          · simp [hD]
          · have hne : M.strand q.1 ≠ M.strand q.2 := by
              rcases hj.2 with h | h <;> rw [h.1, h.2]
              · exact hab
              · exact hab.symm
            have hI := StringPicture.sum_wordIntegral_insertNth
              (hML.integrableOn_wordIntegrand hC.le hform _ (fun _ => hj.1)
                (StringPicture.isGuarded_of_strand_ne hne)) (hint d w hw hD)
            have hs : ∀ j : Fin (d + 1), wordSign M.up
                (j.insertNth q w : Fin (d + 1) → Fin M.c × Fin M.c) =
                  wordSign M.up (fun _ : Fin 1 => q) * wordSign M.up w := fun j => by
              simp only [wordSign, Fin.prod_univ_succAbove _ j, Fin.prod_univ_one,
                Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            simp only [hj.1, hj.2, hw, implies_true, and_self, if_true, r]
            rw [← Finset.sum_smul, smul_smul]
            refine congrArg (· • _) ?_
            simp only [hs, ← Finset.mul_sum, hI]
            push_cast
            ring
        · simp [hw]
      · refine (Finset.sum_eq_zero fun j _ => if_neg fun h => hj ⟨h.1.1, h.2⟩).trans ?_
        simp only [r, if_neg hj, zero_smul]

end stringLinkIntegral

end Kontsevich
