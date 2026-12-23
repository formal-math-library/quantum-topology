/-
Isotopic pictures above each other.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Rows
import Canon.Lemmas.FoamCategories.SpaceFoam.Transport

/-!
# Isotopic pictures above each other

Two isotopies of foams are put above each other when the upper one begins where the lower one ends.

## Main definitions

* `FoamCat.SpaceFoam.stack`: a foam above another one.

## Main results

* `FoamCat.SpaceFoam.AreIsotopic.append`: isotopic pictures above isotopic pictures are isotopic.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {ι ι' : Type} {κ : ι → ℕ × ℕ × ℕ} {κ' : ι' → ℕ × ℕ × ℕ} {F : SpaceFoam ι}
  {G : SpaceFoam ι'} {N : ℕ}

/-! ### Left-directed foams in other coordinates -/

namespace IsTransport

variable {a b p q : ℝ} {θ : ℝ → ℝ} {U : Set ℝ} {e : ι → ι'}
  (h : IsTransport κ κ' F G a b p q θ U e) (hF : F.IsLeftDirected κ N)

include h

theorem re_mem {k : ℕ} {z : ℂ} (hz : z.im ∈ Icc p q) (hk : G.gap k z = 0) : z.re ∈ U := by
  by_contra hU
  exact (h.gap_ne k z hz hU).1 hk

include hF

/-- The seams stay smooth curves. -/
theorem fderiv_ne_zero {k : ℕ} {z : ℂ} (hz : z.im ∈ Ioo p q) (hk : G.gap k z = 0) :
    fderiv ℝ (G.gap k) z ≠ 0 := by
  have hz' := Ioo_subset_Icc_self hz
  have hU := h.re_mem hz' hk
  obtain ⟨c, hc, hdt⟩ := h.exists_dt_eq hz
  refine fun h₀ => hF.seam k _ ((h.gap_eq_zero_iff hz').1 hk) (fderiv_eq_zero_iff.2 ?_)
  rw [fderiv_eq_zero_iff] at h₀
  exact ⟨(mul_eq_zero_iff_left h.pos.ne').1 ((h.dx_eq hz' hU).symm.trans h₀.1),
    (mul_eq_zero_iff_left hc.ne').1 ((hdt k _ hU).symm.trans h₀.2)⟩

/-- Two seams which touch still cross each other transversally. -/
theorem vertex {k l : ℕ} {z : ℂ} (hz : z.im ∈ Ioo p q) (hkl : k < l) (hk : G.gap k z = 0)
    (hl : G.gap l z = 0) : (∃ m, k < m ∧ m < l ∧ 0 < G.gap m z) ∨
      dx (G.gap k) z * dt (G.gap l) z ≠ dt (G.gap k) z * dx (G.gap l) z := by
  have hz' := Ioo_subset_Icc_self hz
  have hU := h.re_mem hz' hk
  obtain ⟨c, hc, hdt⟩ := h.exists_dt_eq hz
  refine (hF.vertex k l _ hkl ((h.gap_eq_zero_iff hz').1 hk) ((h.gap_eq_zero_iff hz').1 hl)).imp
    (fun ⟨m, h₁, h₂, h₃⟩ => ⟨m, h₁, h₂, ?_⟩) fun h₁ h₂ => h₁ ?_
  · rwa [h.gap m z hz' hU]
  · have hx := fun k => h.dx_eq (k := k) hz' hU
    have ht := fun k => hdt k z.re hU
    simp only [Complex.eta] at hx ht
    rw [hx, hx, ht, ht] at h₂
    exact mul_left_cancel₀ (mul_pos h.pos hc).ne' (by linear_combination h₂)

/-- No three seams touch in one point. -/
theorem corner {k l m : ℕ} {z : ℂ} (hz : z.im ∈ Icc p q) (hkl : k < l) (hlm : l < m)
    (hk : G.gap k z = 0) (hl : G.gap l z = 0) (hm : G.gap m z = 0) :
    ∃ i, k < i ∧ i < m ∧ 0 < G.gap i z := by
  obtain ⟨i, h₁, h₂, h₃⟩ := hF.corner k l m _ hkl hlm ((h.gap_eq_zero_iff hz).1 hk)
    ((h.gap_eq_zero_iff hz).1 hl) ((h.gap_eq_zero_iff hz).1 hm)
  exact ⟨i, h₁, h₂, by rwa [h.gap i z hz (h.re_mem hz hk)]⟩

end IsTransport

/-! ### Foams above each other -/

/-- The foam `G` above the foam `F`; at the height `0` the gaps are `h`. -/
noncomputable def stack (h : ℕ → ℝ → ℝ) (F : SpaceFoam ι) (G : SpaceFoam ι') :
    SpaceFoam (ι ⊕ ι') where
  gap k z := F.gap k ⟨z.re, 2 * z.im + 1⟩ + G.gap k ⟨z.re, 2 * z.im - 1⟩ - h k z.re
  dot := Sum.elim (fun i => ⟨(F.dot i).re, ((F.dot i).im - 1) / 2⟩)
    fun i => ⟨(G.dot i).re, ((G.dot i).im + 1) / 2⟩

section stack

variable {h : ℕ → ℝ → ℝ} (hF : F.IsLeftDirected κ N) (hG : G.IsLeftDirected κ' N)
  (hFh : ∀ k z, 1 ≤ z.im → F.gap k z = h k z.re) (hGh : ∀ k z, z.im ≤ -1 → G.gap k z = h k z.re)
  (hs : ∀ k, ContDiff ℝ ∞ ((stack h F G).gap k))

include hF hG hs

include hGh in
/-- Below the height `0` the lower foam is seen. -/
theorem isTransport_stack_left {p : ℝ} (hp : p ≤ -1) :
    IsTransport κ (Sum.elim κ κ') F (stack h F G) 1 0 p 0 (fun t => 2 * t + 1) univ Sum.inl where
  smooth := hF.smooth
  smooth' := hs
  pos := one_pos
  continuousOn := by fun_prop
  strictMonoOn _ _ _ _ h := by linarith
  hasDerivAt t _ := ⟨2, two_pos, by simpa using ((hasDerivAt_id t).const_mul 2).add_const 1⟩
  isOpen := isOpen_univ
  gap k z hz _ := by
    have h₀ : G.gap k ⟨z.re, 2 * z.im - 1⟩ = h k z.re :=
      hGh k _ (show 2 * z.im - 1 ≤ -1 by linarith [hz.2])
    simp [stack, h₀]
  gap_ne k z _ hz := absurd (mem_univ _) hz
  dot i := by
    have h₀ := abs_lt.1 (hF.dot i _ _ _ rfl).2.2.2.1
    refine ⟨?_, Complex.ext ?_ ?_, rfl⟩
    · change ((F.dot i).im - 1) / 2 ∈ _
      exact ⟨by linarith, by linarith⟩
    · simp [stack]
    · simp only [stack, Sum.elim_inl]
      ring
  exists_dot i' hi' := by
    rcases i' with i | i
    · exact ⟨i, rfl⟩
    · have h₀ := abs_lt.1 (hG.dot i _ _ _ rfl).2.2.2.1
      change ((G.dot i).im + 1) / 2 ∈ _ at hi'
      linarith [hi'.2]

include hFh in
/-- Above the height `0` the upper foam is seen. -/
theorem isTransport_stack_right {q : ℝ} (hq : 1 ≤ q) :
    IsTransport κ' (Sum.elim κ κ') G (stack h F G) 1 0 0 q (fun t => 2 * t - 1) univ Sum.inr where
  smooth := hG.smooth
  smooth' := hs
  pos := one_pos
  continuousOn := by fun_prop
  strictMonoOn _ _ _ _ h := by linarith
  hasDerivAt t _ := ⟨2, two_pos, by simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1⟩
  isOpen := isOpen_univ
  gap k z hz _ := by
    have h₀ : F.gap k ⟨z.re, 2 * z.im + 1⟩ = h k z.re :=
      hFh k _ (show 1 ≤ 2 * z.im + 1 by linarith [hz.1])
    simp [stack, h₀]
  gap_ne k z _ hz := absurd (mem_univ _) hz
  dot i := by
    have h₀ := abs_lt.1 (hG.dot i _ _ _ rfl).2.2.2.1
    refine ⟨?_, Complex.ext ?_ ?_, rfl⟩
    · change ((G.dot i).im + 1) / 2 ∈ _
      exact ⟨by linarith, by linarith⟩
    · simp [stack]
    · simp only [stack, Sum.elim_inr]
      ring
  exists_dot i' hi' := by
    rcases i' with i | i
    · have h₀ := abs_lt.1 (hF.dot i _ _ _ rfl).2.2.2.1
      change ((F.dot i).im - 1) / 2 ∈ _ at hi'
      linarith [hi'.1]
    · exact ⟨i, rfl⟩

include hFh hGh in
/-- The foams above each other are a left-directed foam. -/
theorem IsLeftDirected.stack : (stack h F G).IsLeftDirected (Sum.elim κ κ') N := by
  have hl := fun {p : ℝ} => isTransport_stack_left hF hG hGh hs (p := p)
  have hr := fun {q : ℝ} => isTransport_stack_right hF hG hFh hs (q := q)
  have hl' : ∀ {z : ℂ}, z.im < 0 → ∃ p, z.im ∈ Ioo p 0 ∧ IsTransport κ (Sum.elim κ κ') F
      (SpaceFoam.stack h F G) 1 0 p 0 (fun t => 2 * t + 1) univ Sum.inl := fun {z} hz =>
    ⟨min (z.im - 1) (-1), ⟨(min_le_left _ _).trans_lt (sub_one_lt _), hz⟩, hl (min_le_right _ _)⟩
  have hr' : ∀ {z : ℂ}, 0 < z.im → ∃ q, z.im ∈ Ioo 0 q ∧ IsTransport κ' (Sum.elim κ κ') G
      (SpaceFoam.stack h F G) 1 0 0 q (fun t => 2 * t - 1) univ Sum.inr := fun {z} hz =>
    ⟨max (z.im + 1) 1, ⟨hz, (lt_add_one _).trans_le (le_max_left _ _)⟩, hr (le_max_right _ _)⟩
  obtain ⟨w, hw⟩ : ∃ w, (SpaceFoam.stack h F G).IsSlice univ 0 w := by
    obtain ⟨w, hw⟩ := hF.ends 1 (by simp)
    exact ⟨w, by simpa using (hl le_rfl).isSlice (t := 0) (by simp) (by simpa using hw)⟩
  have h₀ : ∀ {k l : ℕ} {z : ℂ}, z.im = 0 → k < l → (SpaceFoam.stack h F G).gap k z = 0 →
      (SpaceFoam.stack h F G).gap l z ≠ 0 := fun {k l z} hz hkl hk hl => by
    obtain ⟨x, t⟩ := z
    obtain rfl : t = 0 := hz
    exact hkl.ne (hw.eq_of_gap_eq_zero (mem_univ _) hk hl)
  exact {
    smooth := hs
    outer := fun k hk z => by
      have h₁ : h k z.re = 1 := (hFh k ⟨z.re, 1⟩ le_rfl).symm.trans (hF.outer k hk _)
      simp [SpaceFoam.stack, hF.outer k hk, hG.outer k hk, h₁]
    side := fun k z hz h' => by
      rcases le_or_gt z.im 0 with h₁ | h₁
      · refine hF.side k _ ?_ (((hl (min_le_right z.im (-1))).gap_eq_zero_iff
          ⟨min_le_left _ _, h₁⟩).1 h')
        simpa using hz
      · obtain ⟨q, hq, T⟩ := hr' h₁
        refine hG.side k _ ?_ ((T.gap_eq_zero_iff (Ioo_subset_Icc_self hq)).1 h')
        simpa using hz
    ends := fun t ht => by
      rcases le_abs'.1 ht with ht | ht
      · obtain ⟨w, hw⟩ := hF.ends (2 * t + 1) (le_abs'.2 (.inl (by linarith)))
        exact ⟨w, by simpa using (hl ht).isSlice ⟨le_rfl, by linarith⟩ hw⟩
      · obtain ⟨w, hw⟩ := hG.ends (2 * t - 1) (le_abs'.2 (.inr (by linarith)))
        exact ⟨w, by simpa using (hr ht).isSlice ⟨by linarith, le_rfl⟩ hw⟩
    seam := fun k z hz => by
      rcases lt_trichotomy z.im 0 with h' | h' | h'
      · obtain ⟨p, hp, T⟩ := hl' h'
        exact T.fderiv_ne_zero hF hp hz
      · obtain ⟨x, t⟩ := z
        obtain rfl : t = 0 := h'
        exact fun h₁ => hw.dx_ne_zero _ (mem_univ _) k hz (fderiv_eq_zero_iff.1 h₁).1
      · obtain ⟨p, hp, T⟩ := hr' h'
        exact T.fderiv_ne_zero hG hp hz
    vertex := fun k l z hkl hk hl => by
      rcases lt_trichotomy z.im 0 with h' | h' | h'
      · obtain ⟨p, hp, T⟩ := hl' h'
        exact T.vertex hF hp hkl hk hl
      · exact absurd hl (h₀ h' hkl hk)
      · obtain ⟨p, hp, T⟩ := hr' h'
        exact T.vertex hG hp hkl hk hl
    corner := fun k l m z hkl hlm hk hl hm => by
      rcases lt_trichotomy z.im 0 with h' | h' | h'
      · obtain ⟨p, hp, T⟩ := hl' h'
        exact T.corner hF (Ioo_subset_Icc_self hp) hkl hlm hk hl hm
      · exact absurd hl (h₀ h' hkl hk)
      · obtain ⟨p, hp, T⟩ := hr' h'
        exact T.corner hG (Ioo_subset_Icc_self hp) hkl hlm hk hl hm
    dot := fun i b a j hi => by
      rcases i with i | i
      · have h₁ := fun m => ((hl le_rfl).gap m _ ((hl le_rfl).dot i).1 (mem_univ _)).trans
          (congrArg _ ((hl le_rfl).dot i).2.1.symm)
        obtain ⟨h₂, h₃, h₄, h₅, h₆⟩ := hF.dot i b a j hi
        simp only [h₁]
        refine ⟨h₂, h₃, h₄, ?_, h₆⟩
        change |((F.dot i).im - 1) / 2| < 1
        rw [abs_lt] at h₅ ⊢
        exact ⟨by linarith, by linarith⟩
      · have h₁ := fun m => ((hr le_rfl).gap m _ ((hr le_rfl).dot i).1 (mem_univ _)).trans
          (congrArg _ ((hr le_rfl).dot i).2.1.symm)
        obtain ⟨h₂, h₃, h₄, h₅, h₆⟩ := hG.dot i b a j hi
        simp only [h₁]
        refine ⟨h₂, h₃, h₄, ?_, h₆⟩
        change |((G.dot i).im + 1) / 2| < 1
        rw [abs_lt] at h₅ ⊢
        exact ⟨by linarith, by linarith⟩ }

/-- The words of the two foams are put above each other. -/
theorem Reads.stack (hFh : ∀ k z, 1 ≤ z.im → F.gap k z = h k z.re)
    (hGh : ∀ k z, z.im ≤ -1 → G.gap k z = h k z.re) {x y z : List ℕ} {A B : List Layer}
    (hA : F.Reads κ (-1) x A 1 y) (hB : G.Reads κ' (-1) y B 1 z) :
    (stack h F G).Reads (Sum.elim κ κ') (-1) x (A ++ B) 1 z := by
  have h₁ := (isTransport_stack_left hF hG hGh hs le_rfl).reads (u := -1) (v := 0) (x := x) (y := y)
    (D := A) (by simp) (by simp) (by norm_num; exact hA)
  have h₂ := (isTransport_stack_right hF hG hFh hs le_rfl).reads (u := 0) (v := 1) (x := y) (y := z)
    (D := B) (by simp) (by simp) (by norm_num; exact hB)
  exact h₁.append h₂

end stack

/-- Isotopies above each other. -/
theorem IsTube.stack {F : ℝ → SpaceFoam ι} {G : ℝ → SpaceFoam ι'} {h₀ h h₁ : ℕ → ℝ → ℝ}
    (hF : IsTube κ N F h₀ h) (hG : IsTube κ' N G h h₁) (hh : ∀ k, ContDiff ℝ ∞ (h k)) :
    IsTube (Sum.elim κ κ') N (fun s => stack h (F s) (G s)) h₀ h₁ := by
  have hm : ∀ c : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, (⟨q.2.re, 2 * q.2.im + c⟩ : ℂ)) := fun c =>
    contDiff_fst.prodMk (Complex.equivRealProdCLM.symm.contDiff.comp
      ((Complex.reCLM.contDiff.comp contDiff_snd).prodMk
        ((contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)).add contDiff_const)))
  have hs : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℂ => (SpaceFoam.stack h (F q.1) (G q.1)).gap k q.2 :=
    fun k => (((hF.gap k).comp (hm 1)).add ((hG.gap k).comp (hm (-1)))).sub
      ((hh k).comp (Complex.reCLM.contDiff.comp contDiff_snd))
  have hd : ∀ {f : ℝ → ℂ} (c : ℝ), ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun s => (⟨(f s).re, ((f s).im + c) / 2⟩ : ℂ) := fun {f} c hf =>
    Complex.equivRealProdCLM.symm.contDiff.comp ((Complex.reCLM.contDiff.comp hf).prodMk
      (((Complex.imCLM.contDiff.comp hf).add contDiff_const).div_const 2))
  exact {
    isLeftDirected := fun s => (hF.isLeftDirected s).stack (hG.isLeftDirected s) (hF.above s)
      (hG.below s) fun k => (hs k).comp (contDiff_const.prodMk contDiff_id)
    gap := hs
    dot := fun i => by
      rcases i with i | i
      exacts [hd (-1) (hF.dot i), hd 1 (hG.dot i)]
    fixed := fun s k z hz => by
      have h₁ : ∀ c : ℝ, |c| ≤ 1 → 1 ≤ |z.re| ∨ 1 ≤ |2 * z.im + c| := fun c hc => by
        rw [abs_le] at hc
        refine hz.imp_right fun hz => le_abs'.2 ((le_abs'.1 hz).imp ?_ ?_) <;> intro <;> linarith
      change (F s).gap k _ + (G s).gap k _ - _ = (F 0).gap k _ + (G 0).gap k _ - _
      rw [hF.fixed s k _ (h₁ 1 (by simp)), hG.fixed s k _ (h₁ (-1) (by simp))]
    below := fun s k z hz => by
      change (F s).gap k _ + (G s).gap k _ - _ = _
      rw [hF.below s k _ (show 2 * z.im + 1 ≤ -1 by linarith),
        hG.below s k _ (show 2 * z.im - 1 ≤ -1 by linarith), add_sub_cancel_right]
    above := fun s k z hz => by
      change (F s).gap k _ + (G s).gap k _ - _ = _
      rw [hF.above s k _ (show 1 ≤ 2 * z.im + 1 by linarith),
        hG.above s k _ (show 1 ≤ 2 * z.im - 1 by linarith), add_sub_cancel_left] }

/-- **Isotopic pictures above isotopic pictures are isotopic.** -/
theorem AreIsotopic.append {O : Finset ℕ} {x y z : List ℕ} {A B A' B' : List Layer}
    (h : AreIsotopic N O x y A B) (h' : AreIsotopic N O y z A' B') :
    AreIsotopic N O x z (A ++ A') (B ++ B') := by
  obtain ⟨ι, _, κ, F, f, f', hF, hf, hf', hA, hB⟩ := h
  obtain ⟨ι', _, κ', G, g, g', hG, hg, hg', hA', hB'⟩ := h'
  obtain ⟨V, hV, hVs⟩ := hf'.exists_isTube hg Empty.elim
  have h₁ := hF.stack hV hf'.contDiff
  have h₂ := h₁.stack hG hg.contDiff
  have hr : ∀ s {C C' : List Layer}, (F s).Reads κ (-1) x C 1 y → (G s).Reads κ' (-1) y C' 1 z →
      (stack g (stack f' (F s) V) (G s)).Reads (Sum.elim (Sum.elim κ Empty.elim) κ') (-1) x
        (C ++ C') 1 z := fun s C C' hC hC' => by
    have h₃ := Reads.stack (hF.isLeftDirected s) (hV.isLeftDirected s)
      (fun k => (h₁.isLeftDirected s).smooth k) (hF.above s) (hV.below s) hC
      (.nil (by norm_num) fun t _ => hVs t)
    rw [List.append_nil] at h₃
    exact Reads.stack (h₁.isLeftDirected s) (hG.isLeftDirected s)
      (fun k => (h₂.isLeftDirected s).smooth k) (h₁.above s) (hG.below s) h₃ hC'
  exact ⟨_, inferInstance, _, _, f, g', h₂, hf, hg', hr 0 hA hA', hr 1 hB hB'⟩

end FoamCat.SpaceFoam
