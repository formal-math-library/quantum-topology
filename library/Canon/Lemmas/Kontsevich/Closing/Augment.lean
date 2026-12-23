/-
A string picture with vertical strands beside it.
-/
import Canon.Lemmas.Kontsevich.Milnor.WordIntegrable
import Canon.Lemmas.Kontsevich.Milnor.WordFeet

/-!
# A string picture with vertical strands beside it

To a string picture `M` on `m` strings in a box of height `h` we add `m` vertical strands over
the points `q r`, far from the strings.  The iterated integrals of words with a chord between a
string and a vertical strand tend to zero as the vertical strands move away, in proportion to
the inverse of their distance.

## Main definitions

* `Kontsevich.Closing.augment`: the string picture with the vertical strands.

## Main results

* `Kontsevich.Closing.isMorseLike_augment`: it is the picture of a Morse string link.
* `Kontsevich.Closing.wordIntegral_augment_castAdd`: words among the strings do not see the
  vertical strands.
* `Kontsevich.Closing.norm_wordIntegral_augment_le`: words with a chord from a string to a
  vertical strand are small when the vertical strands are far.
-/

open MeasureTheory Set Filter

open scoped ContDiff Topology

noncomputable section

namespace Kontsevich

namespace Closing

open Milnor

variable {m : ℕ}

/-- The string picture `M` in a box of height `h`, with vertical strands over the points `q`. -/
abbrev augment (M : StringPicture m) (h : ℝ) (q : Fin m → ℂ) : StringPicture (m + m) where
  c := M.c + m
  up := Fin.addCases M.up fun _ => false
  lo := Fin.addCases M.lo fun _ => 0
  hi := Fin.addCases M.hi fun _ => h
  pos := Fin.addCases M.pos fun r _ => q r
  strand := Fin.addCases (fun e => Fin.castAdd m (M.strand e)) (Fin.natAdd m)

variable {M : StringPicture m} {h : ℝ} {q : Fin m → ℂ} {p : Fin m → ℂ}

/-- A string of the picture is alive in the augmented picture when it is alive in the picture. -/
theorem augment_alive_castAdd (e : Fin M.c) (t : ℝ) :
    (augment M h q).Alive (Fin.castAdd m e) t ↔ M.Alive e t := by
  simp [Invariance.Picture.Alive]

/-- An added vertical strand is alive exactly at the heights strictly between `0` and `h`. -/
theorem augment_alive_natAdd (r : Fin m) (t : ℝ) :
    (augment M h q).Alive (Fin.natAdd M.c r) t ↔ 0 < t ∧ t < h := by
  simp [Invariance.Picture.Alive]

/-- The edge after an edge of a string, in the picture with vertical strands. -/
theorem isTip_augment_castAdd (e : Fin M.c) :
    (augment M h q).IsTip (Fin.castAdd m e) ↔ M.IsTip e := by
  constructor
  · rintro ⟨hlt, hs⟩
    by_cases h1 : (e : ℕ) + 1 < M.c
    · refine ⟨h1, ?_⟩
      have h2 : (⟨((Fin.castAdd m e : Fin (M.c + m)) : ℕ) + 1, hlt⟩ : Fin (M.c + m)) =
          Fin.castAdd m ⟨(e : ℕ) + 1, h1⟩ := Fin.ext rfl
      have hs2 := (congrArg (augment M h q).strand h2).symm.trans hs
      simpa [-Fin.castAdd_mk] using hs2
    · have hlt' : (e : ℕ) + 1 < M.c + m := hlt
      have h2 : (⟨((Fin.castAdd m e : Fin (M.c + m)) : ℕ) + 1, hlt⟩ : Fin (M.c + m)) =
          Fin.natAdd M.c ⟨(e : ℕ) + 1 - M.c, by omega⟩ := Fin.ext (by simp; omega)
      have hs' := congrArg Fin.val ((congrArg (augment M h q).strand h2).symm.trans hs)
      simp [-Fin.natAdd_mk] at hs'
      have := (M.strand e).isLt
      omega
  · rintro ⟨h1, hs⟩
    have h2 : (⟨((Fin.castAdd m e : Fin (M.c + m)) : ℕ) + 1, show (e : ℕ) + 1 < M.c + m by omega⟩ :
        Fin (M.c + m)) = Fin.castAdd m ⟨(e : ℕ) + 1, h1⟩ := Fin.ext rfl
    refine ⟨show (e : ℕ) + 1 < M.c + m by omega,
      (congrArg (augment M h q).strand h2).trans ?_⟩
    simp [-Fin.castAdd_mk, hs]

/-- A vertical strand is one edge. -/
theorem not_isTip_augment_natAdd (r : Fin m) :
    ¬ (augment M h q).IsTip (Fin.natAdd M.c r) := by
  rintro ⟨hlt, hs⟩
  have hlt' : M.c + (r : ℕ) + 1 < M.c + m := hlt
  have h2 : (⟨((Fin.natAdd M.c r : Fin (M.c + m)) : ℕ) + 1, hlt⟩ : Fin (M.c + m)) =
      Fin.natAdd M.c ⟨(r : ℕ) + 1, by omega⟩ := Fin.ext (by simp; omega)
  have hs' := congrArg Fin.val ((congrArg (augment M h q).strand h2).symm.trans hs)
  simp [-Fin.natAdd_mk] at hs'

/-- The next edge of an edge of a string. -/
theorem next_augment_castAdd {e : Fin M.c} (he : M.IsTip e) :
    (augment M h q).next (Fin.castAdd m e) = Fin.castAdd m (M.next e) := by
  obtain ⟨h1, -⟩ := he
  have h1' : ((Fin.castAdd m e : Fin (M.c + m)) : ℕ) + 1 < (augment M h q).c :=
    show (e : ℕ) + 1 < M.c + m by omega
  unfold StringPicture.next
  rw [dif_pos h1', dif_pos h1]
  rfl

/-- The first edge of a string. -/
theorem isFirst_augment_castAdd (e : Fin M.c) :
    (augment M h q).IsFirst (Fin.castAdd m e) ↔ M.IsFirst e := by
  constructor
  · intro hF f hf hs
    refine hF (Fin.castAdd m f) hf ?_
    simp [-Fin.castAdd_mk, hs]
  · intro hF f hf
    induction f using Fin.addCases with
    | left f =>
      intro hs
      refine hF f hf ?_
      simpa using hs
    | right r =>
      have := e.isLt
      simp at hf
      omega

/-- A bound of a curve near a point bounds it at the point. -/
theorem norm_le_of_eventually {g : ℝ → ℂ} (hg : Continuous g) {B δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ u ∈ Ioo (0 : ℝ) δ, ‖g u‖ ≤ B) : ‖g 0‖ ≤ B :=
  le_of_tendsto ((hg.norm.tendsto 0).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsGT hδ) hb)

/-- A chart at a critical point of the strings stays within their bound. -/
theorem norm_chart_le (hM : M.IsMorseLike h p) {B : ℝ}
    (hB : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) {e : Fin M.c}
    (he : M.IsTip e) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hlt : δ ^ 2 < M.hi e - M.lo e)
    (hlt' : δ ^ 2 < M.hi (M.next e) - M.lo (M.next e))
    (hch : ∀ u ∈ Ioo (0 : ℝ) δ, M.pos (M.next e) (M.tipHeight e u) = f u) : ‖f 0‖ ≤ B := by
  refine norm_le_of_eventually hf.continuous hδ fun u hu => ?_
  rw [← hch u hu]
  refine hB _ _ ?_
  have h1 : u ^ 2 < δ ^ 2 := by nlinarith [hu.1, hu.2]
  unfold StringPicture.tipHeight Invariance.Picture.tipHeight Invariance.Picture.Alive
  have hpos : 0 < u ^ 2 := pow_pos hu.1 2
  cases hup : M.up e
  · rw [if_neg Bool.false_ne_true]
    rw [hM.lo_next e he hup] at hlt' ⊢
    exact ⟨by linarith, by linarith⟩
  · rw [if_pos rfl]
    rw [hM.hi_next e he hup] at hlt' ⊢
    exact ⟨by linarith, by linarith⟩

/-- **The picture with vertical strands is the picture of a Morse string link.** -/
theorem isMorseLike_augment (hM : M.IsMorseLike h p) (hh : 0 < h) {B : ℝ}
    (hB : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B) (hq : ∀ r, B < ‖q r‖)
    (hqi : Function.Injective q) :
    (augment M h q).IsMorseLike h (Fin.addCases p q) := by
  obtain ⟨f, δ, hδ, hf1, hf2, hf3⟩ := hM.tips
  obtain ⟨g₀, g₁, δ', hδ', hg0, hg1⟩ := hM.ends
  have hfB : ∀ e, M.IsTip e → ‖f e 0‖ ≤ B := fun e he =>
    norm_chart_le hM hB hδ he (hf1 e he).1 (hf1 e he).2.2.1 (hf1 e he).2.2.2.1
      fun u hu => ((hf1 e he).2.2.2.2 u hu).2
  refine
    { strand_mono := ?_
      strand_surj := ?_
      lo_lt_hi := ?_
      up_next := ?_
      hi_next := ?_
      lo_next := ?_
      tipLevel_mem := ?_
      first := ?_
      last := ?_
      smooth := ?_
      pos_ne := ?_
      tips := ?_
      ends := ?_ }
  · intro a b hab
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [Fin.addCases_left, Fin.le_def, Fin.val_castAdd]
        exact hM.strand_mono hab
      | right s =>
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.le_def, Fin.val_castAdd,
          Fin.val_natAdd]
        omega
    | right r =>
      induction b using Fin.addCases with
      | left b =>
        have := b.isLt
        simp [Fin.le_def] at hab
        omega
      | right s =>
        simp only [Fin.addCases_right, Fin.le_def, Fin.val_natAdd] at hab ⊢
        omega
  · intro i
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨e, he⟩ := hM.strand_surj i
      exact ⟨Fin.castAdd m e, by simp [he]⟩
    | right r => exact ⟨Fin.natAdd M.c r, by simp⟩
  · intro e
    induction e using Fin.addCases with
    | left e => simpa using hM.lo_lt_hi e
    | right r => simpa using hh
  · intro e he
    induction e using Fin.addCases with
    | left e =>
      have he' := (isTip_augment_castAdd e).1 he
      rw [next_augment_castAdd he']
      simpa using hM.up_next e he'
    | right r => exact absurd he (not_isTip_augment_natAdd r)
  · intro e he hup
    induction e using Fin.addCases with
    | left e =>
      have he' := (isTip_augment_castAdd e).1 he
      rw [next_augment_castAdd he']
      simp only [Fin.addCases_left] at hup ⊢
      exact hM.hi_next e he' hup
    | right r => exact absurd he (not_isTip_augment_natAdd r)
  · intro e he hup
    induction e using Fin.addCases with
    | left e =>
      have he' := (isTip_augment_castAdd e).1 he
      rw [next_augment_castAdd he']
      simp only [Fin.addCases_left] at hup ⊢
      exact hM.lo_next e he' hup
    | right r => exact absurd he (not_isTip_augment_natAdd r)
  · intro e he
    induction e using Fin.addCases with
    | left e =>
      have := hM.tipLevel_mem e ((isTip_augment_castAdd e).1 he)
      simpa [StringPicture.tipLevel, Invariance.Picture.tipLevel] using this
    | right r => exact absurd he (not_isTip_augment_natAdd r)
  · intro e he
    induction e using Fin.addCases with
    | left e => simpa using hM.first e ((isFirst_augment_castAdd e).1 he)
    | right r => simp
  · intro e he
    induction e using Fin.addCases with
    | left e =>
      simpa using hM.last e fun h' => he ((isTip_augment_castAdd e).2 h')
    | right r => simp
  · intro e
    induction e using Fin.addCases with
    | left e => simpa using hM.smooth e
    | right r => simpa using contDiffOn_const
  · intro e e' t hne ha ha'
    induction e using Fin.addCases with
    | left e =>
      rw [augment_alive_castAdd] at ha
      induction e' using Fin.addCases with
      | left e' =>
        rw [augment_alive_castAdd] at ha'
        simpa using hM.pos_ne e e' t (fun hc => hne (congrArg _ hc)) ha ha'
      | right s =>
        simp only [Fin.addCases_left, Fin.addCases_right]
        exact fun hc => (hq s).not_ge (hc ▸ hB e t ha)
    | right r =>
      induction e' using Fin.addCases with
      | left e' =>
        rw [augment_alive_castAdd] at ha'
        simp only [Fin.addCases_left, Fin.addCases_right]
        exact fun hc => (hq r).not_ge (hc ▸ hB e' t ha')
      | right s =>
        simp only [Fin.addCases_right]
        exact fun hc => hne (congrArg _ (hqi hc))
  · refine ⟨Fin.addCases f fun _ _ => 0, δ, hδ, fun e he => ?_, fun e g he hg hg' ha => ?_,
      fun e e' he he' hne hlev => ?_⟩
    · induction e using Fin.addCases with
      | left e =>
        have he' := (isTip_augment_castAdd e).1 he
        rw [next_augment_castAdd he']
        simpa [StringPicture.tipHeight, Invariance.Picture.tipHeight] using hf1 e he'
      | right r => exact absurd he (not_isTip_augment_natAdd r)
    · induction e using Fin.addCases with
      | right r => exact absurd he (not_isTip_augment_natAdd r)
      | left e =>
        have he' := (isTip_augment_castAdd e).1 he
        rw [next_augment_castAdd he'] at hg'
        induction g using Fin.addCases with
        | left g =>
          rw [augment_alive_castAdd] at ha
          simp only [StringPicture.tipLevel, Invariance.Picture.tipLevel,
            Fin.addCases_left] at ha ⊢
          exact hf2 e g he' (fun hc => hg (congrArg _ hc)) (fun hc => hg' (congrArg _ hc)) ha
        | right s =>
          simp only [Fin.addCases_left, Fin.addCases_right]
          exact fun hc => (hq s).not_ge (hc ▸ hfB e he')
    · induction e using Fin.addCases with
      | right r => exact absurd he (not_isTip_augment_natAdd r)
      | left e =>
        induction e' using Fin.addCases with
        | right r => exact absurd he' (not_isTip_augment_natAdd r)
        | left e' =>
          simp only [StringPicture.tipLevel, Invariance.Picture.tipLevel,
            Fin.addCases_left] at hlev ⊢
          exact hf3 e e' ((isTip_augment_castAdd e).1 he) ((isTip_augment_castAdd e').1 he')
            (fun hc => hne (congrArg _ hc)) hlev
  · obtain ⟨η, hη, hη1, hηh⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ' ∧ η ^ 2 < h := by
      refine ⟨min δ' (min 1 (h / 2)), lt_min hδ' (lt_min one_pos (half_pos hh)), min_le_left _ _,
        ?_⟩
      have h1 : min δ' (min 1 (h / 2)) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : min δ' (min 1 (h / 2)) ≤ h / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have h3 : 0 < min δ' (min 1 (h / 2)) := lt_min hδ' (lt_min one_pos (half_pos hh))
      nlinarith
    have hη2 : η ^ 2 ≤ δ' ^ 2 := pow_le_pow_left₀ hη.le hη1 2
    refine ⟨Fin.addCases g₀ fun r _ => q r, Fin.addCases g₁ fun r _ => q r, η, hη,
      fun e he => ?_, fun e he => ?_⟩
    · induction e using Fin.addCases with
      | left e =>
        obtain ⟨h1, h2, h3, h4⟩ := hg0 e ((isFirst_augment_castAdd e).1 he)
        simp only [Fin.addCases_left]
        exact ⟨h1, h2, hη2.trans_lt h3, fun u hu => h4 u ⟨hu.1, hu.2.trans_le hη1⟩⟩
      | right r =>
        simp only [Fin.addCases_right]
        exact ⟨contDiff_const, trivial, by linarith, fun u _ => trivial⟩
    · induction e using Fin.addCases with
      | left e =>
        obtain ⟨h1, h2, h3, h4⟩ := hg1 e fun h' => he ((isTip_augment_castAdd e).2 h')
        simp only [Fin.addCases_left]
        exact ⟨h1, h2, hη2.trans_lt h3, fun u hu => h4 u ⟨hu.1, hu.2.trans_le hη1⟩⟩
      | right r =>
        simp only [Fin.addCases_right]
        exact ⟨contDiff_const, trivial, by linarith, fun u _ => trivial⟩

/-- The form of a pair of edges of the strings does not see the vertical strands. -/
theorem form_augment_castAdd (a b : Fin M.c) (t : ℝ) :
    (augment M h q).form (Fin.castAdd m a, Fin.castAdd m b) t = M.form (a, b) t := by
  simp [Invariance.Picture.form]

/-- The form of an edge of a string and a vertical strand. -/
theorem form_augment_castAdd_natAdd (e : Fin M.c) (r : Fin m) (t : ℝ) :
    (augment M h q).form (Fin.castAdd m e, Fin.natAdd M.c r) t =
      deriv (M.pos e) t / (M.pos e t - q r) := by
  simp [Invariance.Picture.form]

/-- The form of a vertical strand and an edge of a string. -/
theorem form_augment_natAdd_castAdd (e : Fin M.c) (r : Fin m) (t : ℝ) :
    (augment M h q).form (Fin.natAdd M.c r, Fin.castAdd m e) t =
      deriv (M.pos e) t / (M.pos e t - q r) := by
  simp [Invariance.Picture.form]
  rw [← neg_div_neg_eq, neg_neg, neg_sub]

/-- Two vertical strands have no form. -/
theorem form_augment_natAdd (r s : Fin m) (t : ℝ) :
    (augment M h q).form (Fin.natAdd M.c r, Fin.natAdd M.c s) t = 0 := by
  simp [Invariance.Picture.form]

/-- A word is guarded in the picture with vertical strands when its chords at the critical points
of the strings have guards. -/
theorem isGuarded_augment {d : ℕ} {w : Fin d → Fin (M.c + m) × Fin (M.c + m)}
    (hg : ∀ (e : Fin M.c) (j : Fin d), M.IsTip e →
      w j = (Fin.castAdd m e, Fin.castAdd m (M.next e)) →
      ∃ i, (if M.up e then i < j else j < i) ∧
        ((w i).1 = Fin.castAdd m e ∨ (w i).2 = Fin.castAdd m e ∨
          (w i).1 = Fin.castAdd m (M.next e) ∨ (w i).2 = Fin.castAdd m (M.next e)) ∧
        w i ≠ (Fin.castAdd m e, Fin.castAdd m (M.next e))) :
    (augment M h q).IsGuarded w := by
  intro e j he hj
  induction e using Fin.addCases with
  | right r => exact absurd he (not_isTip_augment_natAdd r)
  | left e =>
    have he' := (isTip_augment_castAdd e).1 he
    rw [next_augment_castAdd he'] at hj ⊢
    simpa using hg e j he' hj

/-- A word among the strings does not see the vertical strands. -/
theorem wordIntegral_augment_castAdd {d : ℕ} (w : Fin d → Fin M.c × Fin M.c) :
    (augment M h q).wordIntegral (fun j => (Fin.castAdd m (w j).1, Fin.castAdd m (w j).2)) =
      M.wordIntegral w := by
  unfold Invariance.Picture.wordIntegral Invariance.Picture.wordIntegrand
  refine integral_congr_ae (Eventually.of_forall fun τ => Finset.prod_congr rfl fun j _ => ?_)
  simp only [Invariance.Picture.Alive, Invariance.Picture.form, Fin.addCases_left]
  congr

/-- The integrand of a word with a chord from a string to a vertical strand gets small when the
vertical strands move away. -/
theorem norm_wordIntegrand_augment_le {B Q Q' : ℝ} {q' : Fin m → ℂ}
    (hB : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B) (hBQ : B < Q) (hQ : ∀ r, Q ≤ ‖q r‖)
    (hq' : ∀ r, ‖q' r‖ ≤ Q') (hq'B : ∀ r, B < ‖q' r‖) (hρ : (B + Q') / (Q - B) ≤ 1) {d : ℕ}
    (w : Fin d → Fin (M.c + m) × Fin (M.c + m))
    (hw : ∃ j e r, w j = (Fin.castAdd m e, Fin.natAdd M.c r)) (τ : Fin d → ℝ) :
    ‖(augment M h q).wordIntegrand w τ‖ ≤
      (B + Q') / (Q - B) * ‖(augment M h q').wordIntegrand w τ‖ := by
  let S := augment M h q
  let S' := augment M h q'
  set ρ := (B + Q') / (Q - B) with hρdef
  obtain ⟨j₀, e₀, r₀, hj₀⟩ := hw
  unfold Invariance.Picture.wordIntegrand
  rw [norm_prod, norm_prod]
  have hal : ∀ x t, S.Alive x t ↔ S'.Alive x t := fun x t => Iff.rfl
  by_cases hall : ∀ j, S.Alive (w j).1 (τ j) ∧ S.Alive (w j).2 (τ j)
  swap
  · obtain ⟨j, hj⟩ := not_forall.1 hall
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj, norm_zero]),
      Finset.prod_eq_zero (Finset.mem_univ j) (by
        rw [if_neg fun h' => hj ⟨(hal _ _).2 h'.1, (hal _ _).2 h'.2⟩, norm_zero]), mul_zero]
  have hmix : ∀ e r t, M.Alive e t →
      ‖S.form (Fin.castAdd m e, Fin.natAdd M.c r) t‖ ≤
        ρ * ‖S'.form (Fin.castAdd m e, Fin.natAdd M.c r) t‖ ∧ 0 ≤ ρ := by
    intro e r t ha
    have hb := hB e t ha
    have hBQ' : 0 < Q - B := by linarith
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hb
    have hQ'0 : 0 ≤ Q' := (norm_nonneg _).trans (hq' r)
    refine ⟨?_, div_nonneg (by linarith) hBQ'.le⟩
    rw [form_augment_castAdd_natAdd, form_augment_castAdd_natAdd, norm_div, norm_div]
    have h1 : Q - B ≤ ‖M.pos e t - q r‖ := by
      have := norm_sub_norm_le (q r) (M.pos e t)
      rw [norm_sub_rev] at this
      linarith [hQ r]
    have h2 : ‖M.pos e t - q' r‖ ≤ B + Q' := (norm_sub_le _ _).trans (by linarith [hq' r])
    have h3 : 0 < ‖M.pos e t - q' r‖ := by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun hc => (hq'B r).not_ge (hc ▸ hb))
    rw [div_mul_div_comm, div_le_div_iff₀ (hBQ'.trans_le h1) (mul_pos hBQ' h3)]
    calc ‖deriv (M.pos e) t‖ * ((Q - B) * ‖M.pos e t - q' r‖)
        ≤ ‖deriv (M.pos e) t‖ * (‖M.pos e t - q r‖ * (B + Q')) := by gcongr
      _ = (B + Q') * ‖deriv (M.pos e) t‖ * ‖M.pos e t - q r‖ := by ring
  have hpair : ∀ j, ‖S.form (w j) (τ j)‖ ≤ ‖S'.form (w j) (τ j)‖ := by
    intro j
    have hle : ∀ a b, S.Alive a (τ j) → S.Alive b (τ j) →
        ‖S.form (a, b) (τ j)‖ ≤ ‖S'.form (a, b) (τ j)‖ := by
      intro a b ha hb
      induction a using Fin.addCases with
      | left a =>
        induction b using Fin.addCases with
        | left b => rw [form_augment_castAdd, form_augment_castAdd]
        | right s =>
          rw [augment_alive_castAdd] at ha
          obtain ⟨h1, h0⟩ := hmix a s _ ha
          exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) hρ)
      | right r =>
        induction b using Fin.addCases with
        | left b =>
          rw [augment_alive_castAdd] at hb
          obtain ⟨h1, h0⟩ := hmix b r _ hb
          have := h1.trans (mul_le_of_le_one_left (norm_nonneg _) hρ)
          rw [form_augment_castAdd_natAdd, form_augment_castAdd_natAdd] at this
          rwa [form_augment_natAdd_castAdd, form_augment_natAdd_castAdd]
        | right s => rw [form_augment_natAdd, form_augment_natAdd]
    exact hle _ _ (hall j).1 (hall j).2
  rw [Finset.prod_congr rfl fun j _ => congrArg norm (if_pos (hall j)),
    Finset.prod_congr rfl fun j _ =>
      congrArg norm (if_pos (show S'.Alive (w j).1 (τ j) ∧ S'.Alive (w j).2 (τ j) from
        ⟨(hal _ _).1 (hall j).1, (hal _ _).1 (hall j).2⟩)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase Finset.univ (fun j => ‖S'.form (w j) (τ j)‖) (Finset.mem_univ j₀),
    ← mul_assoc]
  have ha := (hall j₀).1
  rw [hj₀, augment_alive_castAdd] at ha
  refine mul_le_mul ?_ (Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => hpair j)
    (Finset.prod_nonneg fun j _ => norm_nonneg _)
    (mul_nonneg (hmix e₀ r₀ _ ha).2 (norm_nonneg _))
  rw [hj₀]
  exact (hmix e₀ r₀ _ ha).1

/-- **Words with a chord to a far vertical strand are small.** -/
theorem norm_wordIntegral_augment_le {B Q Q' : ℝ} {q' : Fin m → ℂ}
    (hB : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B) (hBQ : B < Q) (hQ : ∀ r, Q ≤ ‖q r‖)
    (hq' : ∀ r, ‖q' r‖ ≤ Q') (hq'B : ∀ r, B < ‖q' r‖) (hρ : (B + Q') / (Q - B) ≤ 1) {d : ℕ}
    (w : Fin d → Fin (M.c + m) × Fin (M.c + m))
    (hw : ∃ j e r, w j = (Fin.castAdd m e, Fin.natAdd M.c r))
    (hint : IntegrableOn ((augment M h q').wordIntegrand w) {τ : Fin d → ℝ | StrictAnti τ}) :
    ‖(augment M h q).wordIntegral w‖ ≤ (B + Q') / (Q - B) *
      ∫ τ in {τ : Fin d → ℝ | StrictAnti τ}, ‖(augment M h q').wordIntegrand w τ‖ := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hint.norm.const_mul _)
    (Eventually.of_forall fun τ => norm_wordIntegrand_augment_le hB hBQ hQ hq' hq'B hρ w hw τ)

end Closing

end Kontsevich

end
