/-
Collars in which two foams may be mixed.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.MixedSlices
import Canon.Lemmas.FoamCategories.SpaceFoam.Sides

/-!
# Collars in which two foams may be mixed

Near the boundary of the square two left-directed foams with the same slices at the bottom and at
the top may be mixed: they have no seams at the sides, and webs with the same words below and above.

## Main definition

* `FoamCat.SpaceFoam.HaveCollar`: a collar in which two foams may be mixed.

## Main result

* `FoamCat.SpaceFoam.IsIsotopy.exists_haveCollar`: one collar for all times of an isotopy.
-/

open Set Filter Topology

namespace FoamCat.SpaceFoam

variable {ι ι' : Type} {κ : ι → ℕ × ℕ × ℕ} {κ' : ι' → ℕ × ℕ × ℕ} {F : SpaceFoam ι'} {N : ℕ}

/-- Outside the square `|re| < ρ`, `|im| < ρ` the seams of `F` and `G` may be mixed: there is no
seam at the sides, and below and above there are webs. -/
structure HaveCollar (ρ : ℝ) (F : SpaceFoam ι) (G : SpaceFoam ι') : Prop where
  /-- At the sides the gaps have the same signs. -/
  pos : ∀ k z, |z.im| ≤ 1 → ρ ≤ |z.re| → 0 < F.gap k z * G.gap k z
  /-- Below and above the mixed slices are webs with the same word. -/
  slice : ∀ t : ℝ, ρ ≤ |t| → |t| ≤ 1 → ∃ w, ∀ c ∈ Icc (0 : ℝ) 1, (mix c F G).IsSlice univ t w
  /-- The dots of the first foam do not lie in the collar. -/
  dot : ∀ i, |(F.dot i).im| < ρ

/-- Two foams with the same slices at the top and at the bottom have a common collar. -/
theorem IsIsotopy.exists_haveCollar {T : ℝ → SpaceFoam ι} {m : ℝ} (hT : IsIsotopy κ N T)
    (hF : F.IsLeftDirected κ' N) (hm : m < 1)
    (hgap : ∀ s k z, m ≤ |z.im| → (T s).gap k z = (T 0).gap k z)
    (hdot : ∀ s i, |((T s).dot i).im| < m)
    (h : ∀ k (t : ℝ), |t| = 1 → ∀ a : ℝ, (T 0).gap k ⟨a, t⟩ = F.gap k ⟨a, t⟩) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, HaveCollar ρ (T s) F := by
  have hTc : ∀ k, Continuous fun p : (ℝ × ℝ) × ℝ =>
      (T p.1.1).gap k ⟨p.2, p.1.2⟩ * F.gap k ⟨p.2, p.1.2⟩ := fun k => by
    have h₁ : Continuous fun p : (ℝ × ℝ) × ℝ => (⟨p.2, p.1.2⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact ((hT.gap k).continuous.comp ((continuous_fst.comp continuous_fst).prodMk h₁)).mul
      ((hF.smooth k).continuous.comp h₁)
  -- the signs at the sides of the square
  have hone : ∀ s k z, 1 ≤ |z.re| → 0 < (T s).gap k z * F.gap k z := fun s k z hz => by
    have h₁ := mul_pos ((hT.isLeftDirected 0).gap_mul_gap_pos k hz z.im 1)
      (hF.gap_mul_gap_pos k hz z.im 1)
    rw [h k 1 (by simp), mul_mul_mul_comm] at h₁
    rw [hT.fixed s k z (.inl hz)]
    exact pos_of_mul_pos_left h₁ (mul_self_nonneg _)
  have hpos : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, |z.im| ≤ 1 → ρ ≤ |z.re| →
      0 < (T s).gap k z * F.gap k z := by
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have h₁ := (Finset.range N).eventually_all.2 fun k _ =>
      eventually_abs_lt hK (hTc k) fun q _ a ha => (hone q.1 k ⟨a, q.2⟩ ha).ne'
    filter_upwards [h₁, self_mem_nhdsWithin] with ρ h₂ hρ k s hs z hz hz'
    by_cases hk : k < N
    · have h₃ : ∀ a, ρ ≤ |a| → (T s).gap k ⟨a, z.im⟩ * F.gap k ⟨a, z.im⟩ ≠ 0 := fun a ha h₃ =>
        (h₂ k (Finset.mem_range.2 hk) (s, z.im) ⟨hs, abs_le.1 hz⟩ a h₃).not_ge ha
      have h₄ : Continuous fun a : ℝ => (T s).gap k ⟨a, z.im⟩ * F.gap k ⟨a, z.im⟩ :=
        (hTc k).comp (f := fun a : ℝ => ((s, z.im), a)) (by fun_prop)
      rcases le_abs.1 hz' with h₅ | h₅
      · exact (pos_iff_of_isPreconnected isPreconnected_Ici h₄.continuousOn
          (fun a ha => h₃ a (le_trans ha (le_abs_self a))) h₅ (mem_Ici.2 (le_of_lt hρ))).2
          (hone s k ⟨1, z.im⟩ (by simp))
      · exact (pos_iff_of_isPreconnected (S := Iic (-ρ)) isPreconnected_Iic h₄.continuousOn
          (fun a ha => h₃ a ((le_neg.1 ha).trans (neg_le_abs a))) (le_neg.1 h₅)
          (mem_Iic.2 (neg_le_neg (le_of_lt hρ)))).2 (hone s k ⟨-1, z.im⟩ (by simp))
    · rw [(hT.isLeftDirected s).outer k (.inr (not_lt.1 hk)), hF.outer k (.inr (not_lt.1 hk))]
      norm_num
  -- the slices below and above
  have hslice : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ t : ℝ, ρ ≤ |t| → |t| ≤ 1 →
      ∃ w, ∀ c ∈ Icc (0 : ℝ) 1, (mix c (T 0) F).IsSlice univ t w := by
    have hT₀ := hT.isLeftDirected 0
    obtain ⟨w, hw⟩ := hT₀.ends 1 (by simp)
    obtain ⟨v, hv⟩ := hT₀.ends (-1) (by simp)
    have h₁ := eventually_isSlice_mix hT₀ hF hw fun k => h k 1 (by simp)
    have h₂ := (continuous_neg.tendsto' (1 : ℝ) (-1) rfl).eventually
      (eventually_isSlice_mix hT₀ hF hv fun k => h k (-1) (by simp))
    obtain ⟨l, hl, hl'⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (nhdsWithin_le_nhds (h₁.and h₂))
    filter_upwards [Ioo_mem_nhdsLT hl] with ρ hρ t ht ht'
    obtain ⟨h₃, h₄⟩ := hl' ⟨hρ.1.trans_le ht, ht'⟩
    rcases abs_choice t with h' | h'
    · exact ⟨w, by rwa [h'] at h₃⟩
    · exact ⟨v, by rwa [h', neg_neg] at h₄⟩
  obtain ⟨ρ, ⟨h₁, h₂⟩, h₃⟩ := ((hpos.and hslice).and (Ioo_mem_nhdsLT (max_lt hm one_pos))).exists
  have hmρ : m < ρ := (le_max_left _ _).trans_lt h₃.1
  refine ⟨ρ, ⟨(le_max_right _ _).trans_lt h₃.1, h₃.2⟩, fun s hs => ⟨fun k => h₁ k s hs,
    fun t ht ht' => ?_, fun i => (hdot s i).trans hmρ⟩⟩
  obtain ⟨w, hw⟩ := h₂ t ht ht'
  refine ⟨w, fun c hc => ?_⟩
  have h₄ : ∀ k z, m ≤ |z.im| → (mix c (T s) F).gap k z = (mix c (T 0) F).gap k z :=
    fun k z hz => by simp only [mix, hgap s k z hz]
  have hmt := hmρ.trans_le ht
  have h₅ : ∀ k x, (mix c (T s) F).gap k ⟨x, t⟩ = (mix c (T 0) F).gap k ⟨x, t⟩ :=
    fun k x => h₄ k _ hmt.le
  refine ⟨by simpa only [h₅] using (hw c hc).exists_zip, fun x hx k hk => ?_, fun i => i.elim⟩
  have h₆ : (mix c (T s) F).gap k =ᶠ[𝓝 ⟨x, t⟩] (mix c (T 0) F).gap k := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds hmt]
      with z hz using h₄ k z (le_of_lt hz)
  rw [dx, h₆.fderiv_eq]
  exact (hw c hc).dx_ne_zero x hx k (by rwa [← h₅])

end FoamCat.SpaceFoam
