/-
The series of the guarded words of a string picture and the formal transport.
-/
import Canon.Lemmas.Kontsevich.Closing.MiddleLimit
import Canon.Lemmas.Links2.Proofs.Kontsevich.IteratedIntegral
import Canon.Published2.KZ.FormalTransport

/-!
# The guarded words of a string picture

The picture of a Morse string link consists of edges between critical points.  A word of pairs of
edges is guarded when each chord between the two edges at a critical point has another chord at one
of these edges nearer to the critical point; then its iterated integral converges.  In the proofs
the guarded words of a picture form a series of chords between its edges.

The coefficients of this series are the official iterated integrals.  A picture without critical
points is a path of distinct points, all its words are guarded, and the series is the official
formal transport along the path.  With critical points the words without guards are left out.

## Main results

* `Published2.Links.StringPicture.component_guardedSeries`: the series of any picture.
* `Published2.Links.StringPicture.component_guardedSeries_of_forall_not_isTip`: without critical
  points it is the official transport.
-/

open Kontsevich Kontsevich.Invariance Kontsevich.Milnor MeasureTheory Set StrandChord
open Canon.Kontsevich (belowSimplex cons_mem_belowSimplex iterIntegral measurableSet_belowSimplex)

noncomputable section

namespace Published2.Links.StringPicture

/-- The integral of a product of functions of the separate levels over the decreasing tuples below
`t` is the iterated integral, if the product is integrable there and each function vanishes up to
`t₀`. -/
theorem setIntegral_belowSimplex {t₀ : ℝ} : ∀ {k : ℕ} {g : Fin k → ℝ → ℂ} {t : ℝ},
    (∀ j, ∀ x ≤ t₀, g j x = 0) → IntegrableOn (fun x => ∏ j, g j (x j)) (belowSimplex k t) →
    ∫ x in belowSimplex k t, ∏ j, g j (x j) = iterIntegral t₀ g t
  | 0, g, t, _, _ => by
    have h : belowSimplex 0 t = univ := eq_univ_of_forall fun x =>
      ⟨fun i => i.elim0, fun i => i.elim0⟩
    simp [h, iterIntegral, measureReal_def, volume_pi]
  | k + 1, g, t, h0, hint => by
    rcases le_total t t₀ with ht | ht
    · rw [iterIntegral, intervalIntegral.integral_of_ge ht, setIntegral_eq_zero_of_forall_eq_zero,
        setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
      · exact fun x hx => by rw [h0 0 x hx.2, zero_mul]
      · exact fun x hx => Finset.prod_eq_zero (Finset.mem_univ 0) (h0 0 _ ((hx.2 0).le.trans ht))
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
    have hcons (y : ℝ) (z : Fin k → ℝ) :
        (belowSimplex (k + 1) t).indicator (fun x => ∏ j, g j (x j))
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (y, z)) =
        (Iio t).indicator (g 0) y *
          (belowSimplex k y).indicator (fun z => ∏ j, Fin.tail g j (z j)) z := by
      have e : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (y, z) =
          Fin.cons y z := by
        ext j
        induction j using Fin.cases <;> simp [MeasurableEquiv.piFinSuccAbove]
      rw [e]
      by_cases h : y < t ∧ z ∈ belowSimplex k y
      · rw [indicator_of_mem (cons_mem_belowSimplex.2 h), indicator_of_mem (mem_Iio.2 h.1),
          indicator_of_mem h.2, Fin.prod_univ_succ]
        simp [Fin.tail]
      · rw [indicator_of_notMem (mt cons_mem_belowSimplex.1 h)]
        rcases not_and_or.1 h with h | h <;> simp [h]
    have hF := hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm.measurableEmbedding
      (g := (belowSimplex (k + 1) t).indicator fun x => ∏ j, g j (x j)) |>.2
        (hint.integrable_indicator (measurableSet_belowSimplex _ t))
    rw [← integral_indicator (measurableSet_belowSimplex _ t), ← hmp.integral_comp'
      (g := (belowSimplex (k + 1) t).indicator fun x => ∏ j, g j (x j))]
    refine (integral_prod _ hF).trans ?_
    rw [iterIntegral, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hF.prod_right_ae] with y hy
    simp only [Function.comp_apply, hcons] at hy ⊢
    by_cases hg : (Iio t).indicator (g 0) y = 0
    · have : (Ioo t₀ t).indicator (fun x => g 0 x * iterIntegral t₀ (Fin.tail g) x) y = 0 := by
        rw [indicator_apply_eq_zero] at hg ⊢
        exact fun h => by rw [hg h.2, zero_mul]
      simp [hg, this]
    · have hyt : y < t := by_contra fun h => hg (indicator_of_notMem (s := Iio t) h _)
      have hy0 : t₀ < y := by_contra fun h => hg (by simp [h0 0 y (not_lt.1 h)])
      rw [integral_const_mul, integral_indicator (measurableSet_belowSimplex k y),
        indicator_of_mem (mem_Iio.2 hyt), indicator_of_mem (show y ∈ Ioo t₀ t from ⟨hy0, hyt⟩),
        setIntegral_belowSimplex (g := Fin.tail g) fun j => h0 _]
      exact (integrable_indicator_iff (measurableSet_belowSimplex k y)).1
        ((integrable_const_mul_iff (Ne.isUnit hg) _).1 hy)

variable {m : ℕ} {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}

open Classical in
/-- The coefficient of `dt` in `(2πi)⁻¹ d log (z_e - z_f)` for the pair `q = (e, f)` of edges of a
string picture, at the common heights of the two edges; it is zero at the other heights. -/
def coeff (M : StringPicture m) (q : Fin M.c × Fin M.c) (t : ℝ) : ℂ :=
  if M.Alive q.1 t ∧ M.Alive q.2 t then (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * M.form q t else 0

/-- **Guarded words.**  The iterated integral of a guarded word in the picture of a Morse string
link is the official iterated integral of its letters, the last letter at the lowest height. -/
theorem wordIntegral_eq (hM : M.IsMorseLike h p) (hp : Function.Injective p) {k : ℕ}
    {w : Fin k → Fin M.c × Fin M.c} (hw : ∀ j, (w j).1 < (w j).2) (hg : M.IsGuarded w) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ k * M.wordIntegral w =
      KZ.iteratedIntegral k (fun i => coeff M (w i.rev)) 0 h := by
  obtain ⟨C, hC, hform⟩ := hM.exists_hasFormBound hp
  have hprod (τ : Fin k → ℝ) : ∏ j, coeff M (w j) (τ j) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ k * M.wordIntegrand w τ := by
    simp only [coeff, Picture.wordIntegrand, ← mul_ite_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hint := (hM.integrableOn_wordIntegrand hC.le hform w hw hg).const_mul
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ k)
  simp only [← hprod] at hint
  have h0 (j : Fin k) (t : ℝ) (ht : t ≤ 0) : coeff M (w j) t = 0 :=
    if_neg fun ha => (ht.trans (hM.lo_nonneg_and_hi_le _).1).not_gt ha.1.1
  refine Eq.trans ?_ ((setIntegral_belowSimplex h0
    (IntegrableOn.mono_set hint fun τ hτ => hτ.1)).trans (Kontsevich.iterIntegral_eq 0 _ h))
  rw [Picture.wordIntegral, ← integral_const_mul]
  simp only [← hprod]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_strictAnti k)
    (fun τ hτ => hτ.1) fun τ hτ => ?_
  obtain ⟨j, hj⟩ : ∃ j, h ≤ τ j := by
    simpa [belowSimplex, show StrictAnti τ from hτ.1] using hτ.2
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (if_neg fun ha => (hj.trans' (hM.lo_nonneg_and_hi_le _).2).not_gt ha.1.2)

/-- A word and the list of its letters have the same guards. -/
theorem isGuarded_get_ofFn {k : ℕ} (w : Fin k → Fin M.c × Fin M.c) :
    M.IsGuarded (List.ofFn w).get ↔ M.IsGuarded w := by
  have key : ∀ {n : ℕ} (hn : n = k) (u : Fin n → Fin M.c × Fin M.c),
      (∀ i, u i = w (Fin.cast hn i)) → (M.IsGuarded u ↔ M.IsGuarded w) := by
    rintro n rfl u hu
    rw [funext hu]
    rfl
  exact key List.length_ofFn _ fun i => List.get_ofFn w i

open Classical in
/-- **The series of the guarded words.**  In the picture of a Morse string link with different end
points, the component of degree `k` of the series is the sum over the guarded words of `k` pairs
`e < f` of edges, of the official iterated integral of the word times the product of its chords. -/
theorem component_guardedSeries (hM : M.IsMorseLike h p) (hp : Function.Injective p) (k : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin M.c)) k (Closing.guardedSeries M) =
      ∑ w : Fin k → {q : Fin M.c × Fin M.c // q.1 < q.2},
        if M.IsGuarded fun i => (w i).1 then
          KZ.iteratedIntegral k (fun i => coeff M (w i.rev).1) 0 h • (List.ofFn fun i =>
            ChordAlgebra.of ℂ (Fin M.c) (Diagram.chord (w i).1.1 (w i).1.2)).prod
        else 0 := by
  rw [Closing.guardedSeries, component_wordSeries]
  refine (Fintype.sum_of_injective (fun w i => (w i).1) (fun w w' hw => funext fun i =>
    Subtype.ext (congrFun hw i)) _ _ (fun w hw => ?_) fun w => ?_).symm
  · obtain ⟨j, hj⟩ : ∃ j, ¬(w j).1 < (w j).2 := by
      by_contra! hall
      exact hw ⟨fun i => ⟨w i, hall i⟩, rfl⟩
    rw [wordProd, List.prod_eq_zero, smul_zero]
    exact List.mem_map.2 ⟨w j, List.mem_ofFn.2 ⟨j, rfl⟩, by simp [chordLetter, hj]⟩
  · rw [isGuarded_get_ofFn]
    split_ifs with hg
    · rw [← Picture.wordIntegral_eq_listIntegral, Plat.wordProd_smul, List.length_ofFn, smul_smul,
        mul_comm, ← wordIntegral_eq hM hp (fun j => (w j).2) hg, wordProd, List.map_ofFn]
      refine congrArg (fun l => _ • List.prod l) (congrArg List.ofFn (funext fun i => ?_))
      simp [chordLetter, (w i).2, ChordAlgebra.coe_chordPart]
    · rw [zero_smul]

/-- Iterated integrals do not see the values at the end points. -/
theorem iteratedIntegral_congr {t₀ : ℝ} : ∀ {k : ℕ} {f f' : Fin k → ℝ → ℂ} {t : ℝ}, t₀ ≤ t →
    (∀ i, EqOn (f i) (f' i) (Ioo t₀ t)) →
    KZ.iteratedIntegral k f t₀ t = KZ.iteratedIntegral k f' t₀ t
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, ht, hf =>
    intervalIntegral.integral_congr_Ioo_of_le ht fun _ hu => congrArg₂ (· * ·)
      (iteratedIntegral_congr hu.1.le fun i => (hf i.castSucc).mono (Ioo_subset_Ioo_right hu.2.le))
      (hf _ hu)

/-- Without critical points every edge runs from the top of the box to the bottom. -/
theorem alive_iff (hM : M.IsMorseLike h p) (hb : ∀ e, ¬M.IsTip e) (e : Fin M.c) (t : ℝ) :
    M.Alive e t ↔ t ∈ Ioo 0 h := by
  rw [Picture.Alive, (hM.last e (hb e)).2, (hM.first e fun f hf hs => hb f ⟨hf ▸ e.2, ?_⟩).2]
  · rfl
  · rw [hs]
    exact congrArg M.strand (Fin.ext hf)

/-- **Pictures without critical points.**  For the picture of a Morse string link with different end
points and without critical points, the component of degree `k` of the series of the guarded words
is the coefficient of `ħ ^ k` in the official formal transport along the path of the positions, with
the chords between the edges as coefficients `T_ab`. -/
theorem component_guardedSeries_of_forall_not_isTip (hM : M.IsMorseLike h p)
    (hp : Function.Injective p) (hb : ∀ e, ¬M.IsTip e) (k : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin M.c)) k (Closing.guardedSeries M) =
      PowerSeries.coeff k (KZ.formalTransport
        (fun q => ChordAlgebra.of ℂ (Fin M.c) (Diagram.chord q.1.1 q.1.2))
        (fun t e => M.pos e t) 0 h) := by
  rw [component_guardedSeries hM hp, KZ.formalTransport, PowerSeries.coeff_mk, KZ.seriesTerm,
    Finset.unop_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)) _ _ fun w => ?_
  rw [if_pos (show M.IsGuarded _ from fun e j he => (hb e he).elim), MulOpposite.unop_smul,
    MulOpposite.unop_list_prod]
  rcases k with _ | k
  · simp [KZ.iteratedIntegral]
  have hh : 0 ≤ h := ((hM.lo_nonneg_and_hi_le (w 0).1.1).1.trans (hM.lo_lt_hi _).le).trans
    (hM.lo_nonneg_and_hi_le (w 0).1.1).2
  refine congrArg₂ (· • ·) (iteratedIntegral_congr hh fun i s hs => ?_) (congrArg List.prod ?_)
  · have ha (e : Fin M.c) : M.Alive e s := (alive_iff hM hb e s).2 hs
    have hd (e : Fin M.c) : DifferentiableAt ℝ (M.pos e) s :=
      ((hM.smooth e).contDiffAt (isOpen_Ioo.mem_nhds (ha e))).differentiableAt (by simp)
    rw [coeff, if_pos ⟨ha _, ha _⟩, KZ.pullbackCoeff, deriv_pi hd]
    rfl
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    rw [List.length_ofFn] at hi
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_ofFn, List.length_map,
      List.length_ofFn, MulOpposite.unop_op]
    have hr : Fin.rev ⟨k + 1 - 1 - i, by omega⟩ = (⟨i, hi⟩ : Fin (k + 1)) :=
      Fin.ext (by rw [Fin.val_rev]; dsimp only; omega)
    exact congrArg (fun j => ChordAlgebra.of ℂ (Fin M.c) (Diagram.chord (w j).1.1 (w j).1.2))
      hr.symm

end Published2.Links.StringPicture
