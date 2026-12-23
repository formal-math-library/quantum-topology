/-
Strips from a circle of an annulus to the binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.PastedStrip
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.PageStrip

/-!
# Strips from an annulus to the binding

A connected part of the page that lies beside a circle of an annulus and reaches the binding
contains strips of every small width from the circle to the binding.

## Main results

* `FurtherProofs.ContactClass.IsTwistAnnulus.exists_ringStrip`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **A strip from an annulus to the binding.**  The part `U` of the page lies beside the circle of
radius `a` of the annulus, outside it for `b = 1` and inside it for `b = -1`, and reaches the
binding.  Then for every small width a strip runs through `U` from the circle to the binding. -/
theorem IsTwistAnnulus.exists_ringStrip {o : Manifold.Orientation (𝓡 3) M}
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {A : ℂ → M} (hA : IsTwistAnnulus o L π A) {U W : Set M} (hW : IsOpen W)
    (hUW : U = W ∩ openPage L π) (hU : IsPreconnected U) {a b η : ℝ} (hb : |b| = 1) (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (hab : ∀ s ∈ Ioo (-η) η, a + b * s ∈ Ioo (1 / 2) 3)
    (hAU : ∀ s ∈ Ioo (-η) η, ∀ u, polarStrip A a b b (s, u) ∈ U ↔ 0 < s) {j : Fin n} {t₀ : ℝ}
    (hUT : ∀ t r : ℝ, |t - t₀| < η → 0 < r → r < η → T j (t, ((-r : ℝ) : ℂ)) ∈ U) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ (J : ℝ × ℝ → M) (δ t c k : ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧ c ≠ 0 ∧
      0 < k ∧ k ≤ 1 / 3 ∧ ContinuousOn J (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      InjOn J (Icc 0 1 ×ˢ Icc (-1) 1) ∧ (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, J p ∈ U) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ J (Ioo 0 1 ×ˢ Ioo (-1) 1) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) J p)) ∧
      (∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J (s, u) = polarStrip A a b (b * ε) (s, u)) ∧
      ∀ s ∈ Icc (1 - δ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
        J (s, u) = T j (t + c * u, ((-(k * (1 - s)) : ℝ) : ℂ)) := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  obtain ⟨J, ε₀, δ, t, c, k, hε₀, -, hδ, -, hδ4, hc, hk, hk3, hJc, hJi, hJU, hJs, hJd, hJ0, hJ1⟩ :=
    exists_pageStrip o hsm hπ hW hUW hU hη (E := polarStrip A a b b)
      (fun p hp => (hA.contMDiffAt_polarStrip (hab _ hp.1)).contMDiffWithinAt)
      (fun p hp q hq h => hA.eq_of_polarStrip_eq hb0 hb0 (hab _ hp.1) (hab _ hq.1) (by
        rw [abs_mul, hb, one_mul]
        exact abs_lt.2 ⟨by linarith [hp.2.1, hq.2.2, Real.two_le_pi],
          by linarith [hp.2.2, hq.2.1, Real.two_le_pi]⟩) h)
      (fun p hp => hA.injective_mfderiv_polarStrip hb0 hb0 (hab _ hp.1))
      (fun p hp => hA.mem_openPage (by
        rw [norm_mul_exp (by linarith [(hab _ hp.1).1])]
        exact hab _ hp.1)) (fun p hp => (hAU _ hp.1 _).2)
      (fun h => lt_irrefl _ ((hAU 0 ⟨neg_lt_zero.2 hη, hη⟩ 0).1 h)) hUT
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  have hr : 0 < ε / ε₀ := by positivity
  have hr1 : ε / ε₀ ≤ 1 := (div_le_one hε₀).2 hεε₀
  have hI : ∀ u ∈ Icc (-1 : ℝ) 1, ε / ε₀ * u ∈ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  have hO : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      ((0 + 1 * p.1, ε / ε₀ * p.2) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun p hp =>
    ⟨by rw [zero_add, one_mul]; exact hp.1, by nlinarith [hp.2.1, hp.2.2],
      by nlinarith [hp.2.1, hp.2.2]⟩
  have hs := fun p hp => hJs.contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hO p hp))
  refine ⟨fun p => J (0 + 1 * p.1, ε / ε₀ * p.2), δ, t, c * (ε / ε₀), k, hδ, hδ4,
    mul_ne_zero hc hr.ne', hk, hk3, hJc.comp (by fun_prop) fun p hp => ?_, fun p hp q hq h => ?_,
    fun p hp => hJU _ ?_, fun p hp => (contMDiffAt_rescale (hs p hp)).contMDiffWithinAt,
    fun p hp => injective_mfderiv_rescale one_ne_zero hr.ne' (hs p hp) (hJd _ (hO p hp)),
    fun s hs u hu => ?_, fun s hs u hu => ?_⟩
  · exact ⟨by rw [zero_add, one_mul]; exact hp.1, hI _ hp.2⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hJi (by rw [zero_add, one_mul]; exact ⟨hp.1, hI _ hp.2⟩)
      (by rw [zero_add, one_mul]; exact ⟨hq.1, hI _ hq.2⟩) h)
    exact Prod.ext (by simpa using h1) (mul_left_cancel₀ hr.ne' h2)
  · rw [zero_add, one_mul]
    exact ⟨hp.1, hI _ hp.2⟩
  · show J (0 + 1 * s, ε / ε₀ * u) = _
    rw [zero_add, one_mul, hJ0 s hs _ (hI u hu)]
    exact polarStrip_congr rfl (by field_simp)
  · show J (0 + 1 * s, ε / ε₀ * u) = _
    rw [zero_add, one_mul, hJ1 s hs _ (hI u hu), mul_assoc]

end FurtherProofs.ContactClass

end
