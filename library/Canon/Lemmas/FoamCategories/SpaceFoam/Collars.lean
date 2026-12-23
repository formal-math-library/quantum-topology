/-
Foams with a given collar.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Beside
import Canon.Lemmas.FoamCategories.SpaceFoam.CollarWidth
import Canon.Lemmas.FoamCategories.SpaceFoam.Stack
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Foams with a given collar

Near the boundary of the square a foam is replaced by another foam with the same slices at the top
and at the bottom.

## Main definitions

* `FoamCat.SpaceFoam.collar`: the foam with the new collar.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι ι' : Type} {κ : ι → ℕ × ℕ × ℕ} {κ' : ι' → ℕ × ℕ × ℕ} {F : SpaceFoam ι}
  {G : SpaceFoam ι'} {N : ℕ} {x y w : List ℕ} {D : List Layer} {t t₀ t₁ c : ℝ} {I : Set ℝ}

/-! ### Slices and nodes -/

/-- Foams with the same seams at one height, near them, have the same slices there. -/
theorem IsSlice.congr (h : F.IsSlice I t w) (hF : ∀ k, Differentiable ℝ (F.gap k))
    (hG : ∀ k, Differentiable ℝ (G.gap k)) (h₀ : ∀ k, ∀ a ∈ I, G.gap k ⟨a, t⟩ = 0 →
      F.gap k ⟨a, t⟩ = 0)
    (h₁ : ∀ k, ∀ a ∈ I, F.gap k ⟨a, t⟩ = 0 → ∀ᶠ a' : ℝ in 𝓝 a, G.gap k ⟨a', t⟩ = F.gap k ⟨a', t⟩)
    (hd : ∀ i, (G.dot i).im = t → (G.dot i).re ∉ I) : G.IsSlice I t w := by
  obtain ⟨⟨xs, hl, hxs, h₂⟩, h₃, -⟩ := h
  have h₄ : ∀ k, ∀ a ∈ I, G.gap k ⟨a, t⟩ = 0 ↔ F.gap k ⟨a, t⟩ = 0 := fun k a ha =>
    ⟨h₀ k a ha, fun hk => (h₁ k a ha hk).self_of_nhds.trans hk⟩
  refine ⟨⟨xs, hl, hxs, fun a k => (and_congr_right fun ha => h₄ k a ha).trans (h₂ a k)⟩,
    fun a ha k hk => ?_, hd⟩
  have h₅ := (h₄ k a ha).1 hk
  have h₆ := hasDerivAt_dx (hG k ⟨a, t⟩)
  have h₇ := (hasDerivAt_dx (hF k ⟨a, t⟩)).congr_of_eventuallyEq (h₁ k a ha h₅)
  rw [h₆.unique h₇]
  exact h₃ a ha k h₅

/-- A foam is read as another one if it has the same slices and layers. -/
theorem Reads.congr (h : F.Reads κ t₀ x D t₁ y)
    (hs : ∀ t ∈ Icc t₀ t₁, ∀ w, F.IsSlice univ t w → G.IsSlice univ t w)
    (hl : ∀ t ∈ Ioo t₀ t₁, ∀ l, F.IsLayerAt κ t l → G.IsLayerAt κ' t l) :
    G.Reads κ' t₀ x D t₁ y := by
  induction h with
  | nil h slice => exact .nil h fun t ht => hs t ht _ (slice t ht)
  | @cons t₀ t t' t₁ u v y g D h₀ h₁ below node above rest ih =>
    have hle := rest.le
    refine .cons h₀ h₁ (fun s hs' => hs s ⟨hs'.1, by linarith [hs'.2]⟩ _ (below s hs'))
      (hl t ⟨h₀, by linarith⟩ _ node)
      (fun s hs' => hs s ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ _ (above s hs'))
      (ih (fun s hs' => hs s ⟨by linarith [hs'.1], hs'.2⟩)
        fun s hs' => hl s ⟨by linarith [hs'.1], hs'.2⟩)

/-- The points of a slice are regular. -/
theorem IsSlice.isRegularAt {z : ℂ} (h : F.IsSlice univ z.im w) : IsRegularAt F.gap z := by
  have h₀ : ∀ {k l : ℕ}, k < l → F.gap k z = 0 → F.gap l z ≠ 0 := fun {k l} hkl hk hl =>
    hkl.ne (h.eq_of_gap_eq_zero (mem_univ z.re) hk hl)
  exact ⟨fun k hk h' => h.dx_ne_zero z.re (mem_univ _) k hk (fderiv_eq_zero_iff.1 h').1,
    fun k l hkl hk hl => absurd hl (h₀ hkl hk), fun k l m hkl _ hk hl => absurd hl (h₀ hkl hk)⟩

/-- There is no node on a web. -/
theorem IsSlice.not_isLayerAt {l : Layer} (h : F.IsSlice univ t w) : ¬F.IsLayerAt κ t l := by
  rintro ⟨a, hn, -, -⟩
  have h₀ := h.dx_ne_zero a (mem_univ a)
  obtain ⟨u, g, v⟩ := l
  cases g with
  | cup k => exact h₀ k hn.1 hn.2.1
  | cap k => exact h₀ k hn.1 hn.2.1
  | cross k l =>
    have := h.eq_of_gap_eq_zero (mem_univ a) hn.1 hn.2.1
    subst this
    exact lt_irrefl _ hn.2.2.2.2.1
  | dot c d j =>
    obtain ⟨-, i, hi, -⟩ := hn
    exact h.dot_notMem i (by rw [hi]) (mem_univ _)

/-! ### Collars -/

/-- The foam `F`, where outside a smaller square the part `c` of its gaps is replaced by those of
`G`. -/
def collar (b : ContDiffBump (0 : ℝ)) (c : ℝ) (F : SpaceFoam ι) (G : SpaceFoam ι') :
    SpaceFoam ι where
  gap k z := (mix (c * (1 - b z.re * b z.im)) F G).gap k z
  dot := F.dot

theorem collar_gap (b : ContDiffBump (0 : ℝ)) (k : ℕ) (z : ℂ) : (collar b c F G).gap k z =
    (mix (c * (1 - b z.re * b z.im)) F G).gap k z := rfl

/-- Mixed gaps keep a common sign. -/
theorem mix_pos (hc : c ∈ Icc (0 : ℝ) 1) {k : ℕ} {z : ℂ} (h : 0 < F.gap k z * G.gap k z) :
    0 < F.gap k z * (mix c F G).gap k z := by
  have h₁ : 0 < F.gap k z * F.gap k z := mul_self_pos.2 (left_ne_zero_of_mul h.ne')
  have h₂ : F.gap k z * (mix c F G).gap k z =
      (1 - c) * (F.gap k z * F.gap k z) + c * (F.gap k z * G.gap k z) := by
    simp only [mix]
    ring
  rw [h₂]
  rcases hc.1.eq_or_lt with rfl | h₃
  · simpa using h₁
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hc.2) h₁.le) (mul_pos h₃ h)

/-- The gaps with the new collar depend smoothly on all data. -/
theorem contDiff_collar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ContDiffBump (0 : ℝ)) {T : E → SpaceFoam ι} {c : E → ℝ} {z : E → ℂ} {k : ℕ}
    (hT : ContDiff ℝ ∞ fun e => (T e).gap k (z e)) (hG : ContDiff ℝ ∞ (G.gap k))
    (hc : ContDiff ℝ ∞ c) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun e => (collar b (c e) (T e) G).gap k (z e) := by
  have h₁ : ContDiff ℝ ∞ fun e => c e * (1 - b (z e).re * b (z e).im) :=
    hc.mul (contDiff_const.sub ((b.contDiff.comp (Complex.reCLM.contDiff.comp hz)).mul
      (b.contDiff.comp (Complex.imCLM.contDiff.comp hz))))
  exact ((contDiff_const.sub h₁).mul hT).add (h₁.mul (hG.comp hz))

section collar

variable {b : ContDiffBump (0 : ℝ)} {a : ℝ}

theorem bump_eq_one (h : |a| ≤ b.rIn) : b a = 1 := b.one_of_mem_closedBall (by simpa using h)

theorem bump_eq_zero (h : b.rOut ≤ |a|) : b a = 0 := b.zero_of_le_dist (by simpa using h)

/-- Outside the square the collar is full. -/
theorem collar_gap_of_rOut_le {k : ℕ} {z : ℂ} (h : b.rOut ≤ |z.re| ∨ b.rOut ≤ |z.im|) :
    (collar b c F G).gap k z = (mix c F G).gap k z := by
  have h₁ : b z.re * b z.im = 0 := by
    rcases h with h | h <;> simp [bump_eq_zero h]
  simp [collar, h₁]

theorem weight_mem (hc : c ∈ Icc (0 : ℝ) 1) (a a' : ℝ) : c * (1 - b a * b a') ∈ Icc (0 : ℝ) 1 := by
  have h₃ := mul_nonneg (b.nonneg' a) (b.nonneg' a')
  have h₄ := mul_le_one₀ (b.le_one (x := a)) (b.nonneg' a') (b.le_one (x := a'))
  exact ⟨mul_nonneg hc.1 (by linarith), mul_le_one₀ hc.2 (by linarith) (by linarith)⟩

variable (h : HaveCollar b.rIn F G) (hc : c ∈ Icc (0 : ℝ) 1)
include h hc

/-- In the square the signs stay. -/
theorem HaveCollar.collar_pos {k : ℕ} {z : ℂ} (hz : |z.im| ≤ 1)
    (hz' : |z.im| ≤ b.rIn ∨ b.rIn ≤ |z.re|) (hk : F.gap k z ≠ 0) :
    0 < F.gap k z * (collar b c F G).gap k z := by
  rcases le_or_gt b.rIn |z.re| with h₁ | h₁
  · rw [collar_gap]
    exact mix_pos (weight_mem hc _ _) (h.pos k z hz h₁)
  · simpa [collar, mix, bump_eq_one h₁.le, bump_eq_one (hz'.resolve_right h₁.not_ge)] using hk

variable (hF : F.IsLeftDirected κ N) (hG : G.IsLeftDirected κ' N)
include hF hG

/-- Near the top and the bottom of the square there are the same webs. -/
theorem HaveCollar.exists_isSlice (ht : b.rIn ≤ |t|) (ht' : |t| ≤ 1) :
    ∃ w, F.IsSlice univ t w ∧ (collar b c F G).IsSlice univ t w := by
  obtain ⟨w, hw⟩ := h.slice t ht ht'
  have hm : ∀ c k, Differentiable ℝ ((mix c F G).gap k) := fun c k =>
    (((contDiff_const.mul (hF.smooth k)).add (contDiff_const.mul (hG.smooth k))).differentiable
      (by simp) : Differentiable ℝ fun z => (1 - c) * F.gap k z + c * G.gap k z)
  have hd : ∀ i, (F.dot i).im ≠ t := fun i hi => (h.dot i).not_ge (by rwa [hi])
  have h₀ : ∀ k z, (mix 0 F G).gap k z = F.gap k z := fun k z => by simp [mix]
  have h₁ : ∀ {a : ℝ}, |a| ≤ b.rIn → ∀ k, (collar b c F G).gap k ⟨a, t⟩ =
      (mix (c * (1 - b t)) F G).gap k ⟨a, t⟩ := fun ha k => by
    simp [collar, bump_eq_one ha]
  have h₂ : c * (1 - b t) ∈ Icc (0 : ℝ) 1 := by
    simpa [bump_eq_one (b := b) (a := 0) (by simpa using b.rIn_pos.le)] using
      weight_mem (b := b) hc 0 t
  have h₃ : ∀ {a : ℝ}, b.rIn ≤ |a| → ∀ k, (collar b c F G).gap k ⟨a, t⟩ ≠ 0 := fun ha k => by
    rw [collar_gap]
    exact right_ne_zero_of_mul (mix_pos (weight_mem hc _ _) (h.pos k ⟨_, t⟩ ht' ha)).ne'
  have h₄ : ∀ {a : ℝ}, b.rIn ≤ |a| → ∀ k, (mix (c * (1 - b t)) F G).gap k ⟨a, t⟩ ≠ 0 :=
    fun ha k => right_ne_zero_of_mul (mix_pos h₂ (h.pos k ⟨_, t⟩ ht' ha)).ne'
  refine ⟨w, (hw 0 (by simp)).congr (hm 0) (fun k => (hF.smooth k).differentiable (by simp))
    (fun k a _ hk => by rw [h₀, hk]) (fun k a _ _ => .of_forall fun a' => (h₀ k _).symm)
    fun i hi => (hd i hi).elim, (hw _ h₂).congr (hm _)
    (fun k => (contDiff_collar b (hF.smooth k) (hG.smooth k) contDiff_const
      contDiff_id).differentiable (by simp)) (fun k a _ hk => ?_) (fun k a _ hk => ?_)
    fun i hi => (hd i hi).elim⟩
  · rwa [← h₁ (not_le.1 fun ha => h₃ ha k hk).le]
  · filter_upwards [continuous_abs.continuousAt.eventually_lt_const
      (not_le.1 fun ha => h₄ ha k hk)] with a' ha'
    exact h₁ ha'.le k

/-- In the smaller square nothing changes. -/
theorem HaveCollar.isTransport (hb : b.rIn < 1) :
    IsTransport κ κ F (collar b c F G) 1 0 (-b.rIn) b.rIn id (Ioo (-b.rIn) b.rIn) id where
  smooth := hF.smooth
  smooth' k := contDiff_collar b (hF.smooth k) (hG.smooth k) contDiff_const contDiff_id
  pos := one_pos
  continuousOn := continuousOn_id
  strictMonoOn := strictMono_id.strictMonoOn _
  hasDerivAt t _ := ⟨1, one_pos, hasDerivAt_id t⟩
  isOpen := isOpen_Ioo
  gap k z hz hz' := by
    simp [collar, mix, bump_eq_one (abs_le.2 hz), bump_eq_one (abs_lt.2 hz').le]
  gap_ne k z hz hz' := by
    have h₁ : |z.im| ≤ 1 := (abs_le.2 hz).trans hb.le
    have h₂ : b.rIn ≤ |z.re| := not_lt.1 (mt abs_lt.1 hz')
    have h₃ := h.pos k z h₁ h₂
    have h₄ := left_ne_zero_of_mul h₃.ne'
    exact ⟨right_ne_zero_of_mul (h.collar_pos hc h₁ (.inr h₂) h₄).ne', by simpa using h₄⟩
  dot i := ⟨(abs_le.1 (h.dot i).le), by simp [collar], rfl⟩
  exists_dot i _ := ⟨i, rfl⟩

variable (hb : b.rOut ≤ 1) (ho : ∀ k z, 1 ≤ |z.im| → (mix c F G).gap k z = G.gap k z)
include hb ho

/-- **A left-directed foam stays left-directed with the new collar.** -/
theorem HaveCollar.isLeftDirected : (collar b c F G).IsLeftDirected κ N := by
  have hb₀ : b.rIn < 1 := b.rIn_lt_rOut.trans_le hb
  have hs : ∀ k, ContDiff ℝ ∞ ((collar b c F G).gap k) := fun k =>
    contDiff_collar b (hF.smooth k) (hG.smooth k) contDiff_const contDiff_id
  have h₀ : ∀ k z, 1 ≤ |z.im| → (collar b c F G).gap k z = G.gap k z := fun k z hz => by
    rw [collar_gap_of_rOut_le (.inr (hb.trans hz)), ho k z hz]
  have h₁ : ∀ t : ℝ, 1 ≤ |t| → ∃ w, (collar b c F G).IsSlice univ t w := fun t ht => by
    obtain ⟨w, hw⟩ := hG.ends t ht
    exact ⟨w, hw.congr (fun k => (hG.smooth k).differentiable (by simp))
      (fun k => (hs k).differentiable (by simp)) (fun k a _ hk => by rwa [← h₀ k ⟨a, t⟩ ht])
      (fun k a _ _ => .of_forall fun a' => h₀ k ⟨a', t⟩ ht)
      fun i hi => absurd (h.dot i) (not_lt.2 (hb₀.le.trans (by rwa [← hi] at ht)))⟩
  have hr : ∀ z, IsRegularAt (collar b c F G).gap z := fun z => by
    rcases le_or_gt b.rIn |z.im| with hz | hz
    · obtain ⟨w, hw⟩ : ∃ w, (collar b c F G).IsSlice univ z.im w := by
        rcases le_total 1 |z.im| with h₂ | h₂
        · exact h₁ _ h₂
        · obtain ⟨w, -, hw⟩ := h.exists_isSlice hc hF hG hz h₂
          exact ⟨w, hw⟩
      exact hw.isRegularAt
    · have T := h.isTransport hc hF hG hb₀
      have hz' := abs_lt.1 hz
      exact ⟨fun k => T.fderiv_ne_zero hF hz', fun k l => T.vertex hF hz',
        fun k l m => T.corner hF (Ioo_subset_Icc_self hz')⟩
  refine ⟨hs, fun k hk z => ?_, fun k z hz => ?_, h₁, fun k z => (hr z).seam k,
    fun k l z => (hr z).vertex k l, fun k l m z => (hr z).corner k l m, fun i d a j hi => ?_⟩
  · simp [collar, mix, hF.outer k hk, hG.outer k hk]
  · rcases le_total 1 |z.im| with h₂ | h₂
    · rw [h₀ k z h₂]
      exact hG.side k z hz
    · exact right_ne_zero_of_mul (h.collar_pos hc h₂ (.inr (hb₀.le.trans hz)) (hF.side k z hz)).ne'
  · obtain ⟨h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hF.dot i d a j hi
    have h₉ : ∀ {k}, F.gap k (F.dot i) ≠ 0 → 0 < F.gap k (F.dot i) *
        (collar b c F G).gap k (F.dot i) := fun hk => h.collar_pos hc h₅.le (.inl (h.dot i).le) hk
    exact ⟨h₂, h₃, h₄, h₅, (pos_iff_pos_of_mul_pos (h₉ h₆.ne')).1 h₆,
      (pos_iff_pos_of_mul_pos (h₉ h₇.ne')).1 h₇, fun k hk hk' =>
      (neg_iff_neg_of_mul_pos (h₉ (h₈ k hk hk').ne)).1 (h₈ k hk hk')⟩

omit hb ho in
/-- **A foam with a new collar is read in the same way.** -/
theorem HaveCollar.reads (hb : b.rIn < 1) (hr : F.Reads κ (-1) x D 1 y) :
    (collar b c F G).Reads κ (-1) x D 1 y := by
  have T := h.isTransport hc hF hG hb
  refine hr.congr (fun t ht w hw => ?_) fun t ht l hl => ?_
  · rcases le_or_gt b.rIn |t| with h₁ | h₁
    · obtain ⟨w', hw', h₂⟩ := h.exists_isSlice hc hF hG h₁ (abs_le.2 ht)
      rwa [hw.unique hw']
    · simpa using T.isSlice (Ioo_subset_Icc_self (abs_lt.1 h₁)) hw
  · rcases le_or_gt b.rIn |t| with h₁ | h₁
    · obtain ⟨w', hw', h₂⟩ := h.exists_isSlice hc hF hG h₁ (abs_lt.2 ht).le
      exact absurd hl hw'.not_isLayerAt
    · exact T.isLayerAt (abs_lt.1 h₁) hl

end collar

/-! ### Isotopies with a given collar -/

/-- An isotopy with a new collar. -/
theorem IsIsotopy.collar {T : ℝ → SpaceFoam ι} {b : ContDiffBump (0 : ℝ)} {c : ℝ → ℝ}
    (hT : IsIsotopy κ N T) (hG : G.IsLeftDirected κ' N) (hb : b.rOut ≤ 1)
    (h : ∀ s, HaveCollar b.rIn (T s) G) (hc : ContDiff ℝ ∞ c) (hc' : ∀ s, c s ∈ Icc (0 : ℝ) 1)
    (ho : ∀ s k z, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → (mix (c s) (T s) G).gap k z = G.gap k z) :
    IsIsotopy κ N fun s => SpaceFoam.collar b (c s) (T s) G where
  isLeftDirected s := (h s).isLeftDirected (hc' s) (hT.isLeftDirected s) hG hb
    fun k z hz => ho s k z (.inr hz)
  gap k := contDiff_collar b (hT.gap k) ((hG.smooth k)) (hc.comp contDiff_fst) contDiff_snd
  dot := hT.dot
  fixed s k z hz := by
    have hz' : b.rOut ≤ |z.re| ∨ b.rOut ≤ |z.im| := hz.imp hb.trans hb.trans
    rw [collar_gap_of_rOut_le hz', collar_gap_of_rOut_le hz', ho s k z hz, ho 0 k z hz]

end FoamCat.SpaceFoam
