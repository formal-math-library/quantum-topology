/-
Pictures beside each other exchange their heights.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Beside

/-!
# Pictures beside each other exchange their heights

Two pictures beside each other are isotopic to each of the two pictures in which one of them lies
above the other: the heights of one half go up while those of the other half go down.  An isotopy
moves nothing at the sides, so the gaps are first made constant there.

## Main definition

* `FoamCat.SpaceFoam.IsFlat`: foams whose heights can be moved.

## Main result

* `FoamCat.SpaceFoam.AreIsotopic.exchange`: the exchange of the heights.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {ι ι' : Type} {κ : ι → ℕ × ℕ × ℕ} {κ' : ι' → ℕ × ℕ × ℕ} {N : ℕ} {F G : SpaceFoam ι}
  {O : Finset ℕ} {x y x' y' : List ℕ} {h h' g g' : ℕ → ℝ → ℝ}

/-- A left-directed foam whose gaps are multiplied by positive functions. -/
theorem IsLeftDirected.scale {a : ℕ → ℂ → ℝ} (hF : F.IsLeftDirected κ N)
    (ha : ∀ k, ContDiff ℝ ∞ (a k)) (hp : ∀ k z, 0 < a k z)
    (ho : ∀ k, k = 0 ∨ N ≤ k → ∀ z, a k z = 1) : (F.scale a).IsLeftDirected κ N := by
  have ha' := fun k => (ha k).differentiable (by simp)
  have hF' := fun k => (hF.smooth k).differentiable (by simp)
  have hr : ∀ z, IsRegularAt (F.scale a).gap z := fun z => (hF.isRegularAt z).mul ha' hF' (hp · z)
  refine ⟨fun k => (ha k).mul (hF.smooth k), fun k hk z => ?_,
    fun k z hz => mul_ne_zero (hp k z).ne' (hF.side k z hz), fun t ht => ?_,
    fun k z => (hr z).seam k, fun k l z => (hr z).vertex k l, fun k l m z => (hr z).corner k l m,
    fun i b c j hi => ?_⟩
  · exact (congrArg₂ _ (ho k hk z) (hF.outer k hk z)).trans (one_mul 1)
  · obtain ⟨w, hw⟩ := hF.ends t ht
    exact ⟨w, hw.scale ha' hF' fun _ _ k => (hp k _).ne'⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hF.dot i b c j hi
    exact ⟨h₁, h₂, h₃, h₄, mul_pos (hp _ _) h₅, mul_pos (hp _ _) h₆,
      fun k hk hk' => mul_neg_of_pos_of_neg (hp _ _) (h₇ k hk hk')⟩

/-- A foam which is vertical below and above the square, and whose gaps are constant on the vertical
lines at the sides. -/
structure IsFlat (κ : ι → ℕ × ℕ × ℕ) (N : ℕ) (G : SpaceFoam ι) (g g' : ℕ → ℝ → ℝ) : Prop where
  /-- The foam is left-directed. -/
  isLeftDirected : G.IsLeftDirected κ N
  /-- The gaps below the square. -/
  below : ∀ k z, z.im ≤ -1 → G.gap k z = g k z.re
  /-- The gaps above the square. -/
  above : ∀ k z, 1 ≤ z.im → G.gap k z = g' k z.re
  /-- The gaps at the sides. -/
  side : ∀ k z w, 1 ≤ |z.re| → z.re = w.re → G.gap k z = G.gap k w

/-- The heights of a flat foam can be moved. -/
theorem IsFlat.isTube (hG : IsFlat κ N G g g') {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc' : ∀ s, |c s| ≤ 1) : IsTube κ N (fun s => G.move 1 0 2 (c s)) g g' := by
  have hlow : ∀ s (z : ℂ), z.im ≤ -1 → 2 * z.im + c s ≤ -1 := fun s z hz => by
    linarith [(abs_le.1 (hc' s)).2]
  have hhigh : ∀ s (z : ℂ), 1 ≤ z.im → 1 ≤ 2 * z.im + c s := fun s z hz => by
    linarith [(abs_le.1 (hc' s)).1]
  have hb : ∀ s k z, z.im ≤ -1 → (G.move 1 0 2 (c s)).gap k z = g k z.re := fun s k z hz =>
    (hG.below k _ (hlow s z hz)).trans (congrArg (g k) (by simp [place]))
  have ha : ∀ s k z, 1 ≤ z.im → (G.move 1 0 2 (c s)).gap k z = g' k z.re := fun s k z hz =>
    (hG.above k _ (hhigh s z hz)).trans (congrArg (g' k) (by simp [place]))
  refine { isLeftDirected := fun s => hG.isLeftDirected.move (by simp) (by linarith [hc' s])
           gap := fun k => (hG.isLeftDirected.smooth k).comp (contDiff_mk
             ((contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd)).add contDiff_const)
             ((contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)).add
               (hc.comp contDiff_fst)))
           dot := fun i => contDiff_mk contDiff_const ((contDiff_const.sub hc).div_const _)
           fixed := fun s k z hz => ?_
           below := hb
           above := ha }
  rcases hz with hz | hz
  · exact hG.side k _ _ (by simpa [place] using hz) rfl
  · rcases le_abs.1 hz with hz | hz
    · rw [ha s k z hz, ha 0 k z hz]
    · rw [hb s k z (by linarith), hb 0 k z (by linarith)]

/-- A row whose gaps are made constant at the sides. -/
theorem IsRow.side {ρ : ℝ} (hh : IsRow N O x h) (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (h₀ : ∀ k a, h k a = 0 → |a| < ρ) : IsRow N O x fun k a => sideFactor ρ a (h k a) * h k a where
  colour := hh.colour
  outer k hk a := by
    rw [hh.outer k hk, sideFactor]
    simp
  exists_rowProd := by
    obtain ⟨xs, h₁, h₂, h₃, h₄⟩ := hh.exists_rowProd
    refine ⟨xs, h₁, h₂, h₃, fun k hk hk' => ?_⟩
    obtain ⟨e, he, he', h₅⟩ := h₄ k hk hk'
    refine ⟨fun a => sideFactor ρ a (h k a) * e a,
      (contDiff_sideFactor hρ (hh.contDiff k) contDiff_id (h₀ k)).mul he,
      fun a => mul_pos (sideFactor_pos hρ (h₀ k a)) (he' a), fun a => ?_⟩
    dsimp only
    generalize sideFactor ρ a (h k a) = c
    rw [h₅]
    split_ifs <;> ring

theorem sign_eq_of_ne_zero {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, f t ≠ 0) (t t' : ℝ) :
    SignType.sign (f t) = SignType.sign (f t') := by
  rcases (h t).lt_or_gt with h₀ | h₀
  · have := pos_of_ne_zero (f := fun t => -f t) hf.neg (fun t => neg_ne_zero.2 (h t))
      (neg_pos.2 h₀) t'
    rw [sign_neg h₀, sign_neg (neg_pos.1 this)]
  · rw [sign_pos h₀, sign_pos (pos_of_ne_zero hf h h₀ t')]

/-- The gaps of a foam can be made constant at the sides. -/
theorem IsTube.exists_isFlat {F : ℝ → SpaceFoam ι} (hF : IsTube κ N F h h') (hh : IsRow N O x h)
    (hh' : IsRow N O x' h') : ∃ G g g', IsFlat κ N G g g' ∧ IsRow N O x g ∧ IsRow N O x' g' ∧
      ∀ {t₀ t₁ : ℝ} {v w : List ℕ} {D : List Layer},
        (F 0).Reads κ t₀ v D t₁ w → G.Reads κ t₀ v D t₁ w := by
  have hF₀ := hF.isLeftDirected 0
  have hc : ∀ k, Continuous fun q : ℝ × ℝ => (F 0).gap k ⟨q.2, q.1⟩ := fun k =>
    ((hF₀.smooth k).comp (contDiff_mk contDiff_snd contDiff_fst)).continuous
  have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ k ∈ Finset.range N, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ a,
      (F 0).gap k ⟨a, t⟩ = 0 → |a| < ρ := (Filter.eventually_all_finset _).2 fun k _ =>
    eventually_abs_lt isCompact_Icc (hc k) fun t _ a ha => hF₀.side k ⟨a, t⟩ ha
  obtain ⟨ρ, hρ₀, hρ⟩ := (hev.and (Ioo_mem_nhdsLT one_pos)).exists
  have hρ' : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
  have hz : ∀ k z, (F 0).gap k z = 0 → |z.re| < ρ := fun k z hz => by
    have hk : k ∈ Finset.range N :=
      Finset.mem_range.2 (not_le.1 fun hk => by simp [hF₀.outer k (.inr hk)] at hz)
    rcases le_total z.im (-1) with h₁ | h₁
    · refine hρ₀ k hk (-1) ⟨le_rfl, by norm_num⟩ z.re ?_
      rwa [hF.below 0 k ⟨z.re, -1⟩ le_rfl, ← hF.below 0 k z h₁]
    · rcases le_total 1 z.im with h₂ | h₂
      · refine hρ₀ k hk 1 ⟨by norm_num, le_rfl⟩ z.re ?_
        rwa [hF.above 0 k ⟨z.re, 1⟩ le_rfl, ← hF.above 0 k z h₂]
      · exact hρ₀ k hk z.im ⟨h₁, h₂⟩ z.re hz
  have ha : ∀ k, ContDiff ℝ ∞ fun z : ℂ => sideFactor ρ z.re ((F 0).gap k z) := fun k =>
    contDiff_sideFactor hρ' (hF₀.smooth k) Complex.reCLM.contDiff (hz k)
  have hp : ∀ k z, 0 < sideFactor ρ z.re ((F 0).gap k z) := fun k z => sideFactor_pos hρ' (hz k z)
  refine ⟨(F 0).scale fun k z => sideFactor ρ z.re ((F 0).gap k z), _, _,
    ⟨hF₀.scale ha hp fun k hk z => ?_, fun k z hz => ?_, fun k z hz => ?_, fun k z w hz' hzw => ?_⟩,
    hh.side hρ' fun k a ha => ?_, hh'.side hρ' fun k a ha => ?_, fun h => h.scale ha hF₀.smooth
      fun k z => (hp k z).ne'⟩
  · rw [hF₀.outer k hk, sideFactor]
    simp
  · simp only [SpaceFoam.scale, hF.below 0 k z hz]
  · simp only [SpaceFoam.scale, hF.above 0 k z hz]
  · have hs := sign_eq_of_ne_zero (f := fun t => (F 0).gap k ⟨z.re, t⟩)
      ((hc k).comp (Continuous.prodMk_left z.re)) (fun t => hF₀.side k _ hz') z.im w.im
    simp only [SpaceFoam.scale]
    rw [sideFactor_mul hρ' hz', sideFactor_mul hρ' (hzw ▸ hz')]
    exact congrArg _ (hs.trans (by rw [hzw]))
  · exact hz k ⟨a, -1⟩ (by rwa [hF.below 0 k ⟨a, -1⟩ le_rfl])
  · exact hz k ⟨a, 1⟩ (by rwa [hF.above 0 k ⟨a, 1⟩ le_rfl])

/-! ### The exchange -/

variable {A B : List Layer} {t c : ℝ}

namespace IsFlat

variable (hG : IsFlat κ N G g g')
include hG

/-- A flat foam whose heights are moved. -/
theorem reads {u v : ℝ} (hc : |c| ≤ 1) (hu : 2 * u + c = -1) (hv : 2 * v + c = 1)
    (h : G.Reads κ (-1) x A 1 y) : (G.move 1 0 2 c).Reads κ u x A v y := by
  have := abs_le.1 hc
  exact (isTransport_move hG.isLeftDirected (by simp) (by linarith) le_rfl).reads
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by simpa only [hu, hv] using h)

theorem isSlice_below (hg : IsRow N O x g) (ht : 2 * t + c ≤ -1) :
    (G.move 1 0 2 c).IsSlice univ t x := by
  refine hg.isSlice (fun k => ((hG.isLeftDirected.smooth k).comp contDiff_place).differentiable
    (by simp)) (fun k a => (hG.below k _ ht).trans (by simp [place])) fun i hi => ?_
  have h₁ := (abs_lt.1 (hG.isLeftDirected.dot i _ _ _ rfl).2.2.2.1).1
  change ((G.dot i).im - c) / 2 = t at hi
  linarith

theorem isSlice_above (hg : IsRow N O x g') (ht : 1 ≤ 2 * t + c) :
    (G.move 1 0 2 c).IsSlice univ t x := by
  refine hg.isSlice (fun k => ((hG.isLeftDirected.smooth k).comp contDiff_place).differentiable
    (by simp)) (fun k a => (hG.above k _ ht).trans (by simp [place])) fun i hi => ?_
  have h₁ := (abs_lt.1 (hG.isLeftDirected.dot i _ _ _ rfl).2.2.2.1).2
  change ((G.dot i).im - c) / 2 = t at hi
  linarith

end IsFlat

/-- **Pictures beside each other exchange their heights.** -/
theorem AreIsotopic.exchange (hA : AreIsotopic N (openAt O y) x x' A A)
    (hB : AreIsotopic N O y y' B B) :
    AreIsotopic N O (x ++ y) (x' ++ y') (SpaceFoam.beside [] A y ++ SpaceFoam.beside x' B [])
      (SpaceFoam.beside x B [] ++ SpaceFoam.beside [] A y') := by
  obtain ⟨ι, _, κ, F, h, h', hF, hh, hh', hFA, -⟩ := hA
  obtain ⟨ι', _, κ', F', k, k', hF', hk, hk', hFB, -⟩ := hB
  obtain ⟨G, g, g', hG, hg, hg', hGr⟩ := hF.exists_isFlat hh hh'
  obtain ⟨G', i, i', hG', hi, hi', hGr'⟩ := hF'.exists_isFlat hk hk'
  have hA := hGr hFA
  have hB := hGr' hFB
  obtain ⟨c, hc, hc', hc₀, hc₁⟩ : ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ s, |c s| ≤ 1) ∧ c 0 = 1 ∧
      c 1 = -1 :=
    ⟨fun s => 1 - 2 * Real.smoothTransition s,
      contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff),
      fun s => abs_le.2 ⟨by linarith [Real.smoothTransition.le_one s],
        by linarith [Real.smoothTransition.nonneg s]⟩, by simp, by norm_num⟩
  have hd : ∀ s, |-c s| ≤ 1 := fun s => by simpa using hc' s
  have T := hG.isTube hc hc'
  have T' := hG'.isTube hc.neg hd
  have hap := T.isApart T' hg hi
  have hxy := hB.isPath.openAt_eq (O := O)
  refine ⟨ι ⊕ ι', inferInstance, _, _, _, _, T.beside T' hg hi, hg.beside hi, ?_, ?_, ?_⟩
  · rw [hxy]
    exact (hxy ▸ hg').beside hi'
  · refine ((hap 0).reads_left (t₁ := 0) (((hG.reads (hc' 0) (v := 0) ?_ ?_ hA).move
      (T.isLeftDirected 0) (by norm_num) le_rfl zero_le_one)) fun t ht => ?_).append
      ((hap 0).reads_right (fun t ht => ?_) ((hG'.reads (hd 0) (u := 0) (v := 1) ?_ ?_ hB).move
        (T'.isLeftDirected 0) (by norm_num) (by norm_num) le_rfl))
    · rw [hc₀]; norm_num
    · rw [hc₀]; norm_num
    · exact (hG'.isSlice_below hi (by rw [hc₀]; linarith [ht.2])).move (T'.isLeftDirected 0)
        (by norm_num) ⟨ht.1, ht.2.trans zero_le_one⟩
    · exact (hG.isSlice_above hg' (by rw [hc₀]; linarith [ht.1])).move (T.isLeftDirected 0)
        (by norm_num) ⟨by linarith [ht.1], ht.2⟩
    · rw [hc₀]; norm_num
    · rw [hc₀]; norm_num
  · refine ((hap 1).reads_right (t₁ := 0) (fun t ht => ?_)
      ((hG'.reads (hd 1) (v := 0) ?_ ?_ hB).move
        (T'.isLeftDirected 1) (by norm_num) le_rfl zero_le_one)).append
      ((hap 1).reads_left (((hG.reads (hc' 1) (u := 0) (v := 1) ?_ ?_ hA).move
        (T.isLeftDirected 1) (by norm_num) (by norm_num) le_rfl)) fun t ht => ?_)
    · exact (hG.isSlice_below hg (by rw [hc₁]; linarith [ht.2])).move (T.isLeftDirected 1)
        (by norm_num) ⟨ht.1, ht.2.trans zero_le_one⟩
    · rw [hc₁]; norm_num
    · rw [hc₁]; norm_num
    · rw [hc₁]; norm_num
    · rw [hc₁]; norm_num
    · exact (hG'.isSlice_above hi' (by rw [hc₁]; linarith [ht.1])).move (T'.isLeftDirected 1)
        (by norm_num) ⟨by linarith [ht.1], ht.2⟩

end FoamCat.SpaceFoam
