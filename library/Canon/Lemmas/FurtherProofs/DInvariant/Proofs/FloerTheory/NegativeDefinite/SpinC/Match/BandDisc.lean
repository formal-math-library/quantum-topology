import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates

/-!
# Rectangles of bands as discs

A rectangle of a band shorter than its period and inside the strip is, in affine coordinates, a
chart whose target contains the closed unit disc.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_bandDisc`: the chart.
-/

open Set Function Metric FloerAnalysis.Isotopy

open scoped Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **The disc of a rectangle.**  For a band the map `u ↦ (m + L re u, ε im u)` with `L < π` and
`ε < 1` gives the inverse of a chart on a neighbourhood of the closed unit disc. -/
theorem exists_bandDisc {G : ℝ × ℝ → S} (hG : IsBand G) (m : ℝ) {L ε : ℝ} (hL : 0 < L)
    (hLπ : L < π) (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ e : OpenPartialHomeomorph S ℂ, closedBall (0 : ℂ) 1 ⊆ e.target ∧
      ∀ u : ℂ, e.symm u = G (m + L * u.re, ε * u.im) := by
  set T : ℂ → ℝ × ℝ := fun u => (m + L * u.re, ε * u.im)
  have hT : Continuous T := by fun_prop
  set V : Set (ℝ × ℝ) := Ioo (m - π) (m + π) ×ˢ Ioo (-1) 1 with hV
  set U : Set ℂ := T ⁻¹' V with hU
  have hVo : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hUo : IsOpen U := hVo.preimage hT
  have hinj : InjOn (G ∘ T) U := fun u hu v hv e => by
    have h := hG.eq_of_abs_lt (abs_lt.2 hu.2) (abs_lt.2 hv.2) e
      (abs_lt.2 ⟨by linarith [hu.1.1, hv.1.2], by linarith [hu.1.2, hv.1.1]⟩)
    simp only [T, Prod.mk.injEq] at h
    exact Complex.ext (mul_left_cancel₀ hL.ne' (by linarith [h.1]))
      (mul_left_cancel₀ hε.ne' h.2)
  have hopen : IsOpenMap (U.domRestrict (G ∘ T)) := by
    intro O hO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    set T' : ℝ × ℝ → ℂ := fun p => ((p.1 - m) / L : ℝ) + (p.2 / ε : ℝ) * Complex.I
    have hTT' : ∀ p, T (T' p) = p := fun p => Prod.ext
      (by simp [T, T']; field_simp; ring) (by simp [T, T']; field_simp)
    have hT'T : ∀ u, T' (T u) = u := fun u => Complex.ext
      (by simp [T, T', hL.ne']) (by simp [T, T', hε.ne'])
    have himg : IsOpen (G '' (T' ⁻¹' O' ∩ V)) :=
      (isBandSystem (n := Unit) (G := fun _ => G) (fun _ => hG)
        fun _ _ _ _ _ _ _ => rfl).isOpen_image () _
        ((hO'.preimage (by fun_prop : Continuous T')).inter hVo)
        fun p hp => ⟨mem_univ _, hp.2.2⟩
    convert himg using 1
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨T u, ⟨by simpa [hT'T] using hu, u.2⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpV⟩, rfl⟩
      exact ⟨⟨T' p, by simpa [hU, hTT'] using hpV⟩, hp, by simp [domRestrict, hTT']⟩
  refine ⟨(OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv (G ∘ T) U)
    (hG.contMDiff.continuous.comp hT).continuousOn hopen hUo).symm, fun u hu => ?_, fun u => rfl⟩
  rw [mem_closedBall_zero_iff] at hu
  have h₁ := mul_le_of_le_one_right hL.le ((Complex.abs_re_le_norm u).trans hu)
  have h₂ := mul_le_of_le_one_right hε.le ((Complex.abs_im_le_norm u).trans hu)
  rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL, abs_le] at h₁
  rw [← abs_of_pos hε, ← abs_mul, abs_of_pos hε, abs_le] at h₂
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
