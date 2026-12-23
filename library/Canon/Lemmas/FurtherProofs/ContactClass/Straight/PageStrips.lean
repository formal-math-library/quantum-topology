/-
Strips in a closed page are open in it.
-/
import Canon.Lemmas.FloerAnalysis.Contact.PageRegion
import Canon.Lemmas.FloerAnalysis.Contact.LocalDegree

/-!
# Strips in a closed page

A strip that reaches the edge of a page at its two ends is open in the closed page off its two
sides.  This follows from invariance of domain when the page is a half of a closed surface whose two
halves are exchanged by a map that fixes the edge.

## Main results

* `FurtherProofs.ContactClass.eventually_mem_strip`: strips are open in the closed page.
-/

open Set Function Filter Topology FloerAnalysis.Contact

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M]

/-- The plane folded along the ends of the strip. -/
def fold (z : ℂ) : ℂ := ⟨1 - |1 - (|z.re|)|, z.im⟩

/-- The fold is continuous. -/
theorem continuous_fold : Continuous fold := by
  have : fold = fun z : ℂ => ((1 - |1 - (|z.re|)| : ℝ) : ℂ) + (z.im : ℂ) * Complex.I :=
    funext fun z => by apply Complex.ext <;> simp [fold]
  rw [this]
  fun_prop

/-- The fold rests on the strip. -/
theorem fold_eq {z : ℂ} (h : z.re ∈ Icc (0 : ℝ) 1) : fold z = z :=
  Complex.ext (by simp only [fold, abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.2 h.2)]; ring) rfl

/-- The fold of a point near an end. -/
theorem fold_re {z : ℂ} (h : z.re ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) (h' : z.re ∉ Icc (0 : ℝ) 1) :
    z.re < 0 ∧ (fold z).re = -z.re ∨ 1 < z.re ∧ (fold z).re = 2 - z.re := by
  rcases lt_or_ge z.re 0 with h0 | h0
  · refine Or.inl ⟨h0, ?_⟩
    simp only [fold, abs_of_neg h0]
    rw [abs_of_pos (by linarith [h.1])]
    ring
  · have h1 : 1 < z.re := not_le.1 fun h1 => h' ⟨h0, h1⟩
    refine Or.inr ⟨h1, ?_⟩
    simp only [fold, abs_of_nonneg h0]
    rw [abs_of_neg (by linarith)]
    ring

/-- **Strips are open in the closed page.** -/
theorem eventually_mem_strip {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {e : S → M}
    (he : IsEmbedding e) {P : Set M} {G : ℂ → M} (hc : ContinuousOn G closedStrip)
    (hi : InjOn G closedStrip) (hG : MapsTo G closedStrip (range e))
    (hP : ∀ w ∈ closedStrip, G w ∈ P ↔ w.re ∈ Ioo (0 : ℝ) 1) (hPe : P ⊆ range e) {K : M → M}
    (hK : Continuous K) (hKi : Injective K)
    (hKP : ∀ w ∈ closedStrip, w.re ∈ Ioo (0 : ℝ) 1 → K (G w) ∈ range e \ P)
    (hKe : ∀ w ∈ closedStrip, w.re ∉ Ioo (0 : ℝ) 1 → K (G w) = G w) {w : ℂ} (hw : w ∈ closedStrip)
    (hw1 : |w.im| < 1) {U : Set ℂ} (hU : U ∈ 𝓝 w) :
    ∀ᶠ y in 𝓝 (G w), y ∈ P → y ∈ G '' (U ∩ closedStrip) := by
  classical
  obtain ⟨x₀, -⟩ := hG hw
  have : Nonempty S := ⟨x₀⟩
  set O : Set ℂ := {z | z.re ∈ Ioo (-1 / 2 : ℝ) (3 / 2) ∧ z.im ∈ Ioo (-1 : ℝ) 1} with hO
  have hOo : IsOpen O :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hfold : ∀ z ∈ O, fold z ∈ closedStrip := fun z hz => by
    by_cases h : z.re ∈ Icc (0 : ℝ) 1
    · rw [fold_eq h]
      exact ⟨h, Ioo_subset_Icc_self hz.2⟩
    · refine ⟨?_, Ioo_subset_Icc_self hz.2⟩
      have := hz.1
      rcases fold_re hz.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [mem_preimage, h2] <;>
        constructor <;> linarith [this.1, this.2]
  have hfold' : ∀ z ∈ O, z.re ∉ Icc (0 : ℝ) 1 → (fold z).re ∈ Ioo (0 : ℝ) 1 := fun z hz h => by
    have := hz.1
    rcases fold_re hz.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;>
      constructor <;> linarith [this.1, this.2]
  -- the strip and its images under the exchange, over a neighbourhood of the strip
  let A : ℂ → M := fun z => if z.re ∈ Icc (0 : ℝ) 1 then G (fold z) else K (G (fold z))
  have hGf : ContinuousOn (fun z => G (fold z)) O := hc.comp continuous_fold.continuousOn hfold
  have hA : ContinuousOn A O := by
    refine ContinuousOn.if (p := fun z : ℂ => z.re ∈ Icc (0 : ℝ) 1) ?_
      (hGf.mono inter_subset_left) ((hK.comp_continuousOn hGf).mono inter_subset_left)
    rintro z ⟨hz, hz'⟩
    have h1 : z.re ∈ frontier (Icc (0 : ℝ) 1) := by
      have := Complex.frontier_preimage_re (Icc (0 : ℝ) 1)
      rw [← mem_preimage, ← this]
      exact hz'
    rw [frontier_Icc zero_le_one] at h1
    have h2 : z.re ∈ Icc (0 : ℝ) 1 := by rcases h1 with h | h <;> rw [h] <;> simp
    refine (hKe _ (hfold z hz) ?_).symm
    rw [fold_eq h2]
    rcases h1 with h | h <;> rw [h] <;> simp
  have hAi : InjOn A O := by
    have hcase : ∀ z ∈ O, ∀ z' ∈ O, z.re ∈ Icc (0 : ℝ) 1 → z'.re ∉ Icc (0 : ℝ) 1 →
        A z ≠ A z' := by
      intro z hz z' hz' h h' he'
      simp only [A, if_pos h, if_neg h'] at he'
      have h1 := hfold' z' hz' h'
      have h2 : (fold z).re ∉ Ioo (0 : ℝ) 1 := fun h2 =>
        (hKP _ (hfold z' hz') h1).2 (he' ▸ (hP _ (hfold z hz)).2 h2)
      rw [← hKe _ (hfold z hz) h2] at he'
      exact h2 (hi (hfold z hz) (hfold z' hz') (hKi he') ▸ h1)
    intro z hz z' hz' he'
    by_cases h : z.re ∈ Icc (0 : ℝ) 1 <;> by_cases h' : z'.re ∈ Icc (0 : ℝ) 1
    · simp only [A, if_pos h, if_pos h'] at he'
      rw [← fold_eq h, ← fold_eq h', hi (hfold z hz) (hfold z' hz') he']
    · exact absurd he' (hcase z hz z' hz' h h')
    · exact absurd he'.symm (hcase z' hz' z hz h' h)
    · simp only [A, if_neg h, if_neg h'] at he'
      have h1 := hi (hfold z hz) (hfold z' hz') (hKi he')
      have h2 := congrArg Complex.re h1
      have h3 : (fold z).im = (fold z').im := congrArg Complex.im h1
      refine Complex.ext ?_ h3
      rcases fold_re hz.1 h with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
        rcases fold_re hz'.1 h' with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h5, h7] at h2 <;>
        linarith [hz.1.1, hz.1.2, hz'.1.1, hz'.1.2]
  have hAe : ∀ z ∈ O, A z ∈ range e := fun z hz => by
    by_cases h : z.re ∈ Icc (0 : ℝ) 1
    · simp only [A, if_pos h]
      exact hG (hfold z hz)
    · simp only [A, if_neg h]
      exact (hKP _ (hfold z hz) (hfold' z hz h)).1
  -- the same on the surface
  let a : ℂ → S := fun z => invFun e (A z)
  have ha : ∀ z ∈ O, e (a z) = A z := fun z hz => invFun_eq (hAe z hz)
  have hac : ContinuousOn a O := by
    rw [he.isInducing.continuousOn_iff]
    exact hA.congr fun z hz => ha z hz
  have hai : InjOn a O := fun z hz z' hz' h => hAi hz hz' (by rw [← ha z hz, ← ha z' hz', h])
  have hwO : w ∈ O := ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, abs_lt.1 hw1⟩
  have hopen : IsOpen (a '' (O ∩ interior U)) :=
    isOpen_image_plane (hOo.inter isOpen_interior) (hac.mono inter_subset_left)
      (hai.mono inter_subset_left)
  obtain ⟨V, hV, hVa⟩ := he.isInducing.isOpen_iff.1 hopen
  have hwV : G w ∈ V := by
    have h1 : a w ∈ e ⁻¹' V := hVa ▸ mem_image_of_mem a ⟨hwO, mem_interior_iff_mem_nhds.2 hU⟩
    rw [mem_preimage, ha w hwO] at h1
    simpa only [A, if_pos (show w.re ∈ Icc (0 : ℝ) 1 from hw.1), fold_eq hw.1] using h1
  filter_upwards [hV.mem_nhds hwV] with y hy hyP
  obtain ⟨x, rfl⟩ := hPe hyP
  obtain ⟨z, ⟨hz, hzU⟩, rfl⟩ : x ∈ a '' (O ∩ interior U) := hVa ▸ hy
  rw [ha z hz] at hyP ⊢
  by_cases h : z.re ∈ Icc (0 : ℝ) 1
  · simp only [A, if_pos h, fold_eq h]
    exact ⟨z, ⟨interior_subset hzU, h, Ioo_subset_Icc_self hz.2⟩, rfl⟩
  · simp only [A, if_neg h] at hyP
    exact absurd hyP (hKP _ (hfold z hz) (hfold' z hz h)).2

end FurtherProofs.ContactClass
