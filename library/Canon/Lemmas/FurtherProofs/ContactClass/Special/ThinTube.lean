/-
Strips that are straight in thin tubes.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.PageCutChange
import Canon.Lemmas.FurtherProofs.ContactClass.Special.SlowEnds
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.LightFloer.Knot.GreatCircleFix

/-!
# Thin tubes of open books with strips

The strips of an open book are straight in thinner tubes of the binding too, after a change of the
first coordinate that is slow near the ends.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.scale`: the book with thinner tubes.
-/

open Set Function FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)

include hr hr1

/-- The slow coordinate maps the closed and the open interval into themselves. -/
theorem slowEnds_mem : MapsTo (slowEnds r) (Icc 0 1) (Icc 0 1) ∧
    MapsTo (slowEnds r) (Ioo 0 1) (Ioo 0 1) := by
  have hm := strictMono_slowEnds hr hr1
  have h0 : slowEnds r 0 = 0 := by rw [slowEnds_of_le (by norm_num), mul_zero]
  have h1 : slowEnds r 1 = 1 := by rw [slowEnds_of_ge (by norm_num), sub_self, mul_zero, sub_zero]
  exact ⟨fun s hs => ⟨h0 ▸ hm.monotone hs.1, h1 ▸ hm.monotone hs.2⟩,
    fun s hs => ⟨h0 ▸ hm hs.1, h1 ▸ hm hs.2⟩⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L} {δ : ℝ} {d : ℕ}
  {F : Fin d → ℝ × ℝ → M}

/-- **Strips in thin tubes.**  With the slow parameter a strip system is one for the tubes scaled by
`r`. -/
theorem isStripSystem_scale [IsManifold (𝓡 3) ∞ M] (h : IsStripSystem ρ T δ F) :
    IsStripSystem ρ (T.scale r hr.ne') δ fun i p => F i (slowEnds r p.1, p.2) := by
  obtain ⟨hI, hO⟩ := slowEnds_mem hr hr1
  have hbox : MapsTo (fun p : ℝ × ℝ => (slowEnds r p.1, p.2)) (Icc 0 1 ×ˢ Icc (-1) 1)
      (Icc 0 1 ×ˢ Icc (-1) 1) := fun p hp => ⟨hI hp.1, hp.2⟩
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => (slowEnds r p.1, p.2) :=
    ((contDiff_slowEnds r).comp contDiff_fst).prodMk contDiff_snd
  have himm : ∀ i, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (F i ∘ fun p : ℝ × ℝ => (slowEnds r p.1, p.2)) p ∧
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
          (F i ∘ fun p : ℝ × ℝ => (slowEnds r p.1, p.2)) p) := fun i p hp => by
    obtain ⟨b, hb, hbd⟩ := exists_hasDerivAt_slowEnds hr hr1 p.1
    have hp' : (slowEnds r p.1, p.2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := ⟨hO hp.1, hp.2⟩
    refine immersed_comp
      ((h.contMDiffOn i).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp'))
      (h.mfderiv_injective i _ hp') hA.contDiffAt
      ((hbd.comp_hasFDerivAt p hasFDerivAt_fst).prodMk hasFDerivAt_snd) fun u v e => ?_
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext (mul_left_cancel₀ hb.ne' e1) e2
  refine ⟨h.pos, h.le_quarter, fun i => (h.continuousOn i).comp hA.continuous.continuousOn hbox,
    fun i p hp q hq e => ?_, fun i j hij => (h.disjoint hij).mono ?_ ?_,
    fun i p hp => h.mem_page i _ ⟨hO hp.1, hp.2⟩, fun i p hp => (himm i p hp).1.contMDiffWithinAt,
    fun i p hp => (himm i p hp).2, fun i => ?_, fun i => ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (h.injOn i (hbox hp) (hbox hq) e)
    exact Prod.ext ((strictMono_slowEnds hr hr1).injective e1) e2
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hbox hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hbox hp, rfl⟩
  · obtain ⟨j, t, c, k, hc, hk, hk1, he⟩ := h.exists_end_one i
    refine ⟨j, t, c, k, hc, hk, hk1, fun s hs u hu => ?_⟩
    have hs' : r * (1 - s) ≤ δ :=
      (mul_le_of_le_one_left (by linarith [hs.2]) hr1).trans (by linarith [hs.1])
    have h0 : 0 ≤ r * (1 - s) := mul_nonneg hr.le (by linarith [hs.2])
    rw [slowEnds_of_ge (by linarith [hs.1, h.le_quarter]),
      he _ ⟨by linarith, by linarith⟩ u hu, T.scale_apply]
    congr 2
    push_cast
    ring
  · obtain ⟨j, t, c, k, hc, hk, hk1, he⟩ := h.exists_end_zero i
    refine ⟨j, t, c, k, hc, hk, hk1, fun s hs u hu => ?_⟩
    have hs' : r * s ≤ δ := (mul_le_of_le_one_left hs.1 hr1).trans hs.2
    rw [slowEnds_of_le (by linarith [hs.2, h.le_quarter]),
      he _ ⟨mul_nonneg hr.le hs.1, hs'⟩ u hu, T.scale_apply]
    congr 2
    push_cast
    ring

/-- **An open book with thinner tubes.** -/
theorem IsStripBook.scale [T2Space M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (h : IsStripBook o T ρ δ F) :
    IsStripBook o (T.scale r hr.ne') ρ δ fun i p => F i (slowEnds r p.1, p.2) := by
  obtain ⟨Q, a, hQ⟩ := h.exists_isPageCut
  have hm := strictMono_slowEnds hr hr1
  have hcut := hQ.comp (Equiv.refl _) (φ := fun _ σ => 2 * slowEnds r ((σ + 1) / 2) - 1)
    (fun _ => Continuous.continuousOn <| by
      have := (contDiff_slowEnds r).continuous
      fun_prop)
    (fun _ σ _ τ _ hστ => by
      have := hm (show (σ + 1) / 2 < (τ + 1) / 2 by linarith)
      linarith)
    (fun _ => by rw [slowEnds_of_le (by norm_num)]; ring)
    (fun _ => by rw [slowEnds_of_ge (by norm_num)]; ring)
  refine ⟨h.pos, h.isOpenBook, Knot.Tube.scale_preservesOrientation' h.preservesOrientation hr,
    fun i t w hw => ?_, isStripSystem_scale hr hr1 h.isStripSystem,
    ⟨Q, _, by simpa using hcut⟩, h.exists_isOfType⟩
  rw [T.scale_apply, h.apply_tube i t _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hw),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hr.ne')]

end FurtherProofs.ContactClass

end
