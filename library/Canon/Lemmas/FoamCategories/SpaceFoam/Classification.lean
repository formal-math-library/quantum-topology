/-
The classification of left-directed foams by words.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Collars
import Canon.Lemmas.FoamCategories.SpaceFoam.IsotopicWords
import Canon.Lemmas.FoamCategories.SpaceFoam.PrescribedEnds
import Canon.Lemmas.FoamCategories.SpaceFoam.SameWord
import Canon.Lemmas.FoamCategories.SpaceFoam.Soundness

/-!
# The classification of left-directed foams by words

Left-directed foams with the same boundary are isotopic if and only if they are read as equivalent
pictures, and every picture is read from a foam with given boundary.

For the proof the isotopic foams that belong to a move of pictures get the collar of a given foam,
and foams that are read as the same picture are isotopic if they have the same collar.

## Main definitions

* `FoamCat.SpaceFoam.IsIsotopicTo`: isotopic foams, whose dots may have other names.

## Main results

* `FoamCat.SpaceFoam.IsLeftDirected.exists_reads`: every picture is read from a foam.
* `FoamCat.SpaceFoam.IsLeftDirected.isIsotopicTo_iff`: the classification.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι ι' : Type} {κ : ι → ℕ × ℕ × ℕ} {κ' : ι' → ℕ × ℕ × ℕ} {F : SpaceFoam ι}
  {G : SpaceFoam ι'} {N : ℕ} {x y : List ℕ} {A B D E : List Layer}

/-- Isotopic pictures are read from isotopic foams which agree near the boundary with a given
foam. -/
theorem IsLeftDirected.exists_isIsotopy_of_areIsotopic (hF : F.IsLeftDirected κ N)
    (hx : F.IsSlice univ (-1) x) (hy : F.IsSlice univ 1 y)
    (h : AreIsotopic N (F.openRight N) x y A B) :
    ∃ (ι' : Type) (κ' : ι' → ℕ × ℕ × ℕ) (K : ℝ → SpaceFoam ι'), IsIsotopy κ' N K ∧
      (∃ r < 1, ∀ s k z, r ≤ |z.re| ∨ r ≤ |z.im| → (K s).gap k z = F.gap k z) ∧
        (K 0).Reads κ' (-1) x A 1 y ∧ (K 1).Reads κ' (-1) x B 1 y := by
  obtain ⟨ι', _, κ', T, hT, hA, hB, hgap, hdot⟩ := h.exists_isTube (hx.isRow hF) (hy.isRow hF)
  obtain ⟨ρ, hρ, hc⟩ := hT.exists_haveCollar hF (by norm_num : (1 / 2 : ℝ) < 1) hgap hdot
    fun k t ht a => by
      rcases (abs_eq zero_le_one).1 ht with rfl | rfl
      exacts [hT.above 0 k _ le_rfl, hT.below 0 k _ le_rfl]
  let b : ContDiffBump (0 : ℝ) := ⟨ρ, (ρ + 1) / 2, hρ.1, by linarith [hρ.2]⟩
  have hb : b.rOut < 1 := show (ρ + 1) / 2 < 1 by linarith [hρ.2]
  have hσ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hT' : IsIsotopy κ' N fun s => T (Real.smoothTransition s) :=
    ⟨fun s => hT.isLeftDirected _, fun k => (hT.gap k).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),
      fun i => (hT.dot i).comp Real.smoothTransition.contDiff, fun s k z hz => by
        simp only [hT.fixed _ k z hz]⟩
  have h₁ : ∀ (H : SpaceFoam ι') k z, (mix 1 H F).gap k z = F.gap k z := fun H k z => by simp [mix]
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ {C : List Layer}, (T s).Reads κ' (-1) x C 1 y →
      (collar b 1 (T s) F).Reads κ' (-1) x C 1 y := fun s hs C hC =>
    (hc s hs).reads (b := b) (by simp) (hT.isLeftDirected s) hF hρ.2 hC
  refine ⟨ι', κ', _, hT'.collar (b := b) (c := fun _ => 1) hF hb.le (fun s => hc _ (hσ s))
    contDiff_const (by simp) fun s k z _ => h₁ _ k z,
    ⟨b.rOut, hb, fun s k z hz => (collar_gap_of_rOut_le hz).trans (h₁ _ k z)⟩, ?_, ?_⟩
  · simpa using hr 0 (by simp) hA
  · simpa using hr 1 (by simp) hB

/-- A foam is isotopic to one which agrees near the boundary with a given foam, if this foam has the
same boundary. -/
theorem IsLeftDirected.exists_isIsotopy_frame (hG : G.IsLeftDirected κ' N)
    (hF : F.IsLeftDirected κ N)
    (h : ∀ k z, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → G.gap k z = F.gap k z) (hE : G.Reads κ' (-1) x E 1 y) :
    ∃ H, IsIsotopy κ' N H ∧ H 0 = G ∧
      (∃ r < 1, ∀ k z, r ≤ |z.re| ∨ r ≤ |z.im| → (H 1).gap k z = F.gap k z) ∧
        (H 1).Reads κ' (-1) x E 1 y := by
  obtain ⟨m, hm, hm'⟩ : ∃ m < 1, ∀ i, |(G.dot i).im| < m := by
    obtain ⟨z, a, b, hz⟩ := hG.exists_isScan hE
    obtain ⟨m, hm, hm'⟩ := (((eventually_all_finite (finite_lt_nat E.length)).2 fun k hk =>
      nhdsWithin_le_nhds (lt_mem_nhds (hz.abs_im_lt k hk))).and self_mem_nhdsWithin).exists
      (f := 𝓝[<] (1 : ℝ))
    refine ⟨m, hm', fun i => ?_⟩
    obtain ⟨k, hk, hi⟩ := hz.exists_eq_dot hG i
    exact hi ▸ hm k hk
  obtain ⟨ρ, hρ, hc⟩ := hG.isIsotopy.exists_haveCollar hF hm (fun _ _ _ _ => rfl) (fun _ => hm')
    fun k t ht a => h k _ (.inr ht.ge)
  let b : ContDiffBump (0 : ℝ) := ⟨ρ, (ρ + 1) / 2, hρ.1, by linarith [hρ.2]⟩
  have hb : b.rOut < 1 := show (ρ + 1) / 2 < 1 by linarith [hρ.2]
  have h₁ := hc 0 (by simp)
  refine ⟨fun s => collar b (Real.smoothTransition s) G F, hG.isIsotopy.collar hF hb.le
    (fun _ => h₁) Real.smoothTransition.contDiff
    (fun s => ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩)
    fun s k z hz => by simp only [mix, h k z hz]; ring, ?_, ⟨b.rOut, hb, fun k z hz => ?_⟩, ?_⟩
  · simp [collar, mix]
  · rw [collar_gap_of_rOut_le hz]
    simp [mix]
  · exact h₁.reads (b := b) (by simp) hG hF hρ.2 hE

/-! ### Isotopic foams -/

/-- An isotopy leads from the foam `F` to the foam `G`, and the dots of `F` to those of `G` with the
same decorations. -/
def IsIsotopicTo (κ : ι → ℕ × ℕ × ℕ) (κ' : ι' → ℕ × ℕ × ℕ) (N : ℕ) (F : SpaceFoam ι)
    (G : SpaceFoam ι') : Prop :=
  ∃ e : ι ≃ ι', (∀ i, κ' (e i) = κ i) ∧
    ∃ H, IsIsotopy κ N H ∧ H 0 = F ∧ H 1 = ⟨G.gap, G.dot ∘ e⟩

/-- The dots of an isotopy may be renamed. -/
theorem IsIsotopy.comp_equiv {H : ℝ → SpaceFoam ι'} (hH : IsIsotopy κ' N H) {e : ι ≃ ι'}
    (he : ∀ i, κ' (e i) = κ i) : IsIsotopy κ N fun s => ⟨(H s).gap, (H s).dot ∘ e⟩ where
  isLeftDirected s := (hH.isLeftDirected s).comp_equiv he
  gap := hH.gap
  dot i := hH.dot (e i)
  fixed := hH.fixed

theorem IsIsotopicTo.symm (h : IsIsotopicTo κ κ' N F G) : IsIsotopicTo κ' κ N G F := by
  obtain ⟨e, he, H, hH, h₀, h₁⟩ := h
  have he' : ∀ i, κ (e.symm i) = κ' i := fun i => by rw [← he, e.apply_symm_apply]
  have hH' := hH.comp_equiv he'
  refine ⟨e.symm, he', fun s => ⟨(H (1 - s)).gap, (H (1 - s)).dot ∘ e.symm⟩,
    ⟨fun s => hH'.isLeftDirected _, fun k => (hH'.gap k).comp
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
      fun i => (hH'.dot i).comp (contDiff_const.sub contDiff_id), fun s k z hz =>
        (hH'.fixed _ k z hz).trans (hH'.fixed _ k z hz).symm⟩, ?_, ?_⟩
  · simp [h₁, Function.comp_assoc]
  · simp [h₀]

theorem IsIsotopicTo.trans {ι'' : Type} {κ'' : ι'' → ℕ × ℕ × ℕ} {L : SpaceFoam ι''}
    (h : IsIsotopicTo κ κ' N F G) (h' : IsIsotopicTo κ' κ'' N G L) : IsIsotopicTo κ κ'' N F L := by
  obtain ⟨e, he, H, hH, h₀, h₁⟩ := h
  obtain ⟨e', he', K, hK, h₀', h₁'⟩ := h'
  obtain ⟨M, hM, hM₀, hM₁⟩ := hH.exists_trans (hK.comp_equiv he) (by rw [h₁, h₀'])
  exact ⟨e.trans e', fun i => (he' _).trans (he i), M, hM, hM₀.trans h₀, by rw [hM₁, h₁']; rfl⟩

/-- The word of a foam does not depend on the names of the dots. -/
theorem Reads.comp_equiv (h : G.Reads κ' (-1) x D 1 y) (hG : G.IsLeftDirected κ' N) {e : ι ≃ ι'}
    (he : ∀ i, κ' (e i) = κ i) : Reads κ ⟨G.gap, G.dot ∘ e⟩ (-1) x D 1 y := by
  have T : IsTransport κ' κ G ⟨G.gap, G.dot ∘ e⟩ 1 0 (-1) 1 id univ e.symm :=
    { smooth := hG.smooth
      smooth' := hG.smooth
      pos := one_pos
      continuousOn := continuousOn_id
      strictMonoOn := strictMono_id.strictMonoOn _
      hasDerivAt := fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩
      isOpen := isOpen_univ
      gap := fun k z _ _ => by simp
      gap_ne := fun _ _ _ h => absurd (mem_univ _) h
      dot := fun i => ⟨by simpa using abs_le.1 (hG.dot i _ _ _ rfl).2.2.2.1.le, by simp,
        by rw [← he, e.apply_symm_apply]⟩
      exists_dot := fun i _ => ⟨e i, by simp⟩ }
  exact T.reads (by simp) (by simp) h

/-- A foam which is read as a word has finitely many dots. -/
theorem IsLeftDirected.finite (hF : F.IsLeftDirected κ N) (h : F.Reads κ (-1) x D 1 y) :
    Finite ι := by
  obtain ⟨z, a, b, hz⟩ := hF.exists_isScan h
  choose k hk hi using hz.exists_eq_dot hF
  refine .of_injective (fun i => (⟨k i, hk i⟩ : Fin D.length)) fun i j hij => ?_
  have h₁ := hz.isNodeAt (k i) (hk i)
  exact ((h₁.exists_dot h₁ (hi i).symm).2 j (by rw [← hi j, (Fin.mk.inj hij)])).symm

/-! ### The classification -/

/-- **Every picture is read from a foam** with given boundary. -/
theorem IsLeftDirected.exists_reads (hF : F.IsLeftDirected κ N) (hx : F.IsSlice univ (-1) x)
    (hy : F.IsSlice univ 1 y) (hD : IsPath x D y) (hD' : Fit N (F.openRight N) D) :
    ∃ (ι' : Type) (κ' : ι' → ℕ × ℕ × ℕ) (G : SpaceFoam ι'), G.IsLeftDirected κ' N ∧
      (∀ k z, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → G.gap k z = F.gap k z) ∧ G.Reads κ' (-1) x D 1 y := by
  obtain ⟨ι', κ', K, hK, ⟨r, hr, hKF⟩, h, -⟩ := hF.exists_isIsotopy_of_areIsotopic hx hy
    (areIsotopic_of_isPath hD hD' fun k hk => hx.colour hF hk)
  exact ⟨ι', κ', K 0, hK.isLeftDirected 0, fun k z hz =>
    hKF 0 k z (hz.imp hr.le.trans hr.le.trans), h⟩

/-- **The classification of left-directed foams by words.** Two left-directed foams which agree
outside the square are isotopic if and only if they are read as equivalent words. -/
theorem IsLeftDirected.isIsotopicTo_iff (hF : F.IsLeftDirected κ N) (hG : G.IsLeftDirected κ' N)
    (h : ∀ k z, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → G.gap k z = F.gap k z)
    (hD : F.Reads κ (-1) x D 1 y) (hE : G.Reads κ' (-1) x E 1 y) :
    IsIsotopicTo κ κ' N F G ↔ Equivalent (F.openRight N) x y D E := by
  refine ⟨fun ⟨e, he, H, hH, h₀, h₁⟩ => ?_, fun hDE => ?_⟩
  · have := hF.finite hD
    have := hH.equivalent (h₀ ▸ hD) (h₁ ▸ hE.comp_equiv hG he)
    rw [h₀] at this
    exact this.2.2
  -- the pictures that are read from foams isotopic to `F`
  let P : List Layer → Prop := fun A => ∃ (ι₁ : Type) (κ₁ : ι₁ → ℕ × ℕ × ℕ) (K : SpaceFoam ι₁),
    K.IsLeftDirected κ₁ N ∧ (∃ r < 1, ∀ k z, r ≤ |z.re| ∨ r ≤ |z.im| → K.gap k z = F.gap k z) ∧
      K.Reads κ₁ (-1) x A 1 y ∧ IsIsotopicTo κ κ₁ N F K
  have hP : ∀ {A B}, AreIsotopic N (F.openRight N) x y A B → P A → P B := by
    rintro A B hAB ⟨ι₁, κ₁, K, hK, ⟨r, hr, hKF⟩, hA, hFK⟩
    obtain ⟨ι₂, κ₂, T, hT, ⟨s, hs, hTF⟩, hA', hB⟩ :=
      hF.exists_isIsotopy_of_areIsotopic hD.isSlice_left hD.isSlice_right hAB
    have h₁ : IsIsotopicTo κ₁ κ₂ N K (T 0) :=
      hK.exists_isIsotopy (hT.isLeftDirected 0) hA hA' (max_lt hr hs) fun k v hv => by
        rw [hTF 0 k v (hv.imp (le_max_right _ _).trans (le_max_right _ _).trans),
          hKF k v (hv.imp (le_max_left _ _).trans (le_max_left _ _).trans)]
    exact ⟨ι₂, κ₂, T 1, hT.isLeftDirected 1, ⟨s, hs, hTF 1⟩, hB,
      hFK.trans (h₁.trans ⟨.refl _, fun _ => rfl, T, hT, rfl, rfl⟩)⟩
  have hP' : ∀ {A B}, Relation.EqvGen (AreIsotopic N (F.openRight N) x y) A B → (P A ↔ P B) :=
    fun hAB => by
      induction hAB with
      | rel A B h => exact ⟨hP h, hP h.symm⟩
      | refl A => rfl
      | symm A B _ ih => exact ih.symm
      | trans A B C _ _ ih ih' => exact ih.trans ih'
  obtain ⟨ι₁, κ₁, K, hK, ⟨r, hr, hKF⟩, hA, hFK⟩ := (hP' ((hDE.eqvGen_areIsotopic fun k hk =>
    hD.isSlice_left.colour hF hk).2 (hD.fit hF))).1 ⟨ι, κ, F, hF,
      ⟨0, one_pos, fun _ _ _ => rfl⟩, hD, .refl _, fun _ => rfl, fun _ => F, hF.isIsotopy, rfl, rfl⟩
  obtain ⟨H, hH, h₀, ⟨s, hs, hHF⟩, hE'⟩ := hG.exists_isIsotopy_frame hF h hE
  have h₁ : IsIsotopicTo κ' κ' N G (H 1) := ⟨.refl _, fun _ => rfl, H, hH, h₀, rfl⟩
  have h₂ : IsIsotopicTo κ₁ κ' N K (H 1) :=
    hK.exists_isIsotopy (hH.isLeftDirected 1) hA hE' (max_lt hr hs) fun k v hv => by
      rw [hHF k v (hv.imp (le_max_right _ _).trans (le_max_right _ _).trans),
        hKF k v (hv.imp (le_max_left _ _).trans (le_max_left _ _).trans)]
  exact hFK.trans (h₂.trans h₁.symm)

end FoamCat.SpaceFoam
