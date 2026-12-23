/-
A fibre of a map to the circle is pushed over a closed curve until they are transverse.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Surgered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.StraightPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar

/-!
# Fibres are pushed over closed curves

A closed curve is transverse to almost all fibres of a map to the circle.  A connected regular fibre
is pushed to one of them next to it.

## Main results

* `InstantonKnot.exists_diffeomorph_isTransverseCurve`: the push.
-/

open scoped Manifold ContDiff
open Set Filter Topology Complex
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap exists_isCollar)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An increasing function that is a translation near a point and the identity far from zero. -/
theorem exists_shift {α δ : ℝ} (hα : α ∈ Ioo 0 δ) :
    ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧ (∀ t, 0 < deriv l t) ∧ (∀ t, δ ≤ |t| → l t = t) ∧
      ∀ᶠ t in 𝓝 α, l t = t - α := by
  have hid (t : ℝ) : 0 < deriv (fun t : ℝ => t) t := by simp
  obtain ⟨f, hf, hf', hfl, hfr⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (contDiff_id (𝕜 := ℝ)) (g := fun t => t - α) (by fun_prop) hid (fun t => by simp)
    (a := -δ) (b := α - δ / 2) (by linarith [hα.1, hα.2]) (by simp only [id]; linarith [hα.1, hα.2])
  obtain ⟨l, hl, hl', hll, hlr⟩ := RibbonGraphB.exists_smooth_increasing_glue hf
    (contDiff_id (𝕜 := ℝ)) hf' hid (a := (α + δ) / 2) (b := δ) (by linarith [hα.2])
    (by rw [hfr _ (by linarith [hα.1, hα.2])]; simp only [id]; linarith [hα.1, hα.2])
  refine ⟨l, hl, hl', fun t ht => ?_, ?_⟩
  · rcases le_abs'.1 ht with h | h
    · rw [hll t (by linarith [hα.1, hα.2]), hfl t h, id]
    · exact hlr t h
  · filter_upwards [Icc_mem_nhds (show α - δ / 2 < α by linarith [hα.1, hα.2])
      (show α < (α + δ) / 2 by linarith [hα.2])] with t ht
    rw [hll t ht.2, hfr t ht.1]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **A fibre is pushed over a closed curve** until they are transverse. -/
theorem exists_diffeomorph_isTransverseCurve (o : Manifold.Orientation (𝓡 3) Y) {θ η : Y → ℂ}
    (hη : IsCircleMap η) (hreg : ∀ y, η y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η y ≠ 0)
    (hc : IsConnected {y | η y = 1}) {w : Set Y} (hw : IsTransverseCurve (𝓡 3) θ w) {K : Set Y}
    (hK : IsClosed K) (hKη : ∀ y ∈ K, η y ≠ 1) :
    ∃ F : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, o.Preserves o F ∧ (F.toHomeomorph : C(Y, Y)).Homotopic (.id Y) ∧
      (∀ y ∈ K, F y = y) ∧ IsTransverseCurve (𝓡 3) η (F '' w) ∧
        IsTransverseCurve (𝓡 3) (η ∘ F) w := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ := exists_isCollar hη.contMDiff hη.norm_eq_one hreg hc
  -- a collar off the closed set
  obtain ⟨δ, hδ0, hδρ, hδ⟩ : ∃ δ, 0 < δ ∧ δ < ρ ∧ ∀ y ∈ K, δ ≤ |arg (η y)| := by
    obtain ⟨δ, h1, h2⟩ := hK.isCompact.exists_forall_le' hη.continuous_abs_arg.continuousOn (a := 0)
      fun y hy => abs_pos.2 fun h => hKη y hy <| by
        have := norm_mul_exp_arg_mul_I (η y)
        rwa [h, hη.norm_eq_one, ofReal_zero, zero_mul, exp_zero, ofReal_one, one_mul, eq_comm]
          at this
    obtain ⟨δ', h3, h4⟩ := exists_between (lt_min h1 hJ.pos)
    exact ⟨δ', h3, h4.trans_le (min_le_right _ _), fun y hy =>
      (h4.le.trans (min_le_left _ _)).trans (h2 y hy)⟩
  obtain ⟨n, c, hc1, hc2, hc3, hc4⟩ := hw
  obtain ⟨α, hα, n', c', hc1', hc2', hc3', hc4'⟩ := IsCircles.exists_isTransverseCurve (w := w)
    ⟨hc1, hc2, hc3, fun k t => (hc4 k t).1⟩ hη hδ0
  obtain ⟨l, hl, hl', hl1, hlα⟩ := exists_shift hα
  obtain ⟨F, hFo, hFJ, hF1, hF, -⟩ := exists_stretch_collar hJ hη hρ o hl hl' hδρ hl1
  have key : IsTransverseCurve (𝓡 3) (η ∘ F) w := by
    refine ⟨n', c', hc1', hc2', hc3', fun k t => ⟨(hc4' k t).1, fun ht => ?_⟩⟩
    have ht : η (F (c' k (Circle.exp t))) = 1 := ht
    obtain ⟨s, hs⟩ := hJ.exists_eq _ (by rw [ht, arg_one, abs_zero]; exact hJ.pos)
    rw [ht, arg_one] at hs
    have hαρ : α < ρ := hα.2.trans hδρ
    have hαJ : α ∈ Ioo (-ρ) ρ := ⟨by linarith [hα.1, hJ.pos], hαρ⟩
    have h1 : J (s, α) = c' k (Circle.exp t) :=
      F.injective ((hFJ s α hαJ).trans (by rw [hlα.self_of_nhds, sub_self]; exact hs))
    have h2 : η ∘ F =ᶠ[𝓝 (c' k (Circle.exp t))] fun y => exp (-α * I) * η y := by
      rw [← h1, ← (hJ.isLocalDiffeomorphAt s α hαJ).map_nhds_eq', EventuallyEq, eventually_map]
      filter_upwards [continuousAt_snd.eventually (hlα.and (Ioo_mem_nhds hα.1 hαρ))] with p hp
      have h3 : p.2 ∈ Ioo (-ρ) ρ := ⟨by linarith [hp.2.1, hJ.pos], hp.2.2⟩
      rw [Function.comp_apply, hFJ p.1 p.2 h3, hp.1, hJ.apply_eq _ _ h3, hJ.apply_eq _ _
        ⟨by linarith [hp.2.1], by linarith [hp.2.2, hα.1]⟩, ← exp_add]
      push_cast
      ring_nf
    have h3 {ζ : Y → ℂ} (h : η ∘ F =ᶠ[𝓝 (c' k (Circle.exp t))] ζ) :=
      angularForm_apply_mfderiv (F.contMDiff.mdifferentiableAt (by simp))
        (hη.contMDiff.mdifferentiableAt (by simp)) h
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c' k (Circle.exp s)) t (1 : ℝ))
    rw [← h3 .rfl, h3 h2]
    exact (hc4' k t).2 (h2.self_of_nhds.symm.trans ht)
  exact ⟨F, hFo, hF, fun y hy => hF1 y (hδ y hy), isTransverseCurve_image key hη.contMDiff
    F.injective.injOn fun y _ => ⟨F.contMDiff y, ((F.isLocalDiffeomorph y
      ).mfderivToContinuousLinearEquiv (by simp)).injective, .rfl⟩, key⟩

end FurtherProofs.InstantonKnot
