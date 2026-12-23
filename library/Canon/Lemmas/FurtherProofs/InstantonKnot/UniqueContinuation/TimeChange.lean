/-
Other functions for the times of products.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Equation

/-!
# Changes of the time

The time of a product may be changed by a constant, and it does not matter off the product.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsProductSystem.congr_time`: systems of products.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSliced.congr_time`: terms along the slices.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace MetricFrame

variable {n : ℕ} {T : MetricFrame I M n}

/-- A product with another time. -/
theorem IsProduct.congr_time {t t' : M → ℝ} {N : Set M} {J : Set ℝ} {c : ℝ}
    (h : T.IsProduct t N J) (ht : ∀ x ∈ N, t' x = t x + c) :
    T.IsProduct t' N ((· - c) ⁻¹' J) where
  isOpen := h.isOpen
  contMDiffOn := (h.contMDiffOn.add contMDiffOn_const).congr ht
  exists_ne_zero x hx := by
    have h1 : t' =ᶠ[𝓝 x] fun y => t y + c := by
      filter_upwards [h.isOpen.mem_nhds hx] with y hy using ht y hy
    have h2 := (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    obtain ⟨i, hi⟩ := h.exists_ne_zero x hx
    have h3 : frameDeriv T.frame i t' x = frameDeriv T.frame i (fun y => t y + c) x :=
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (T.frame i x)) h1.mfderiv_eq
    rw [frameDeriv_fun_add _ _ h2 mdifferentiableAt_const, frameDeriv_fun_const, add_zero] at h3
    exact ⟨i, h3.trans_ne hi⟩
  isOpen_times := h.isOpen_times.preimage (by fun_prop)
  ordConnected := h.ordConnected.preimage_mono fun _ _ h => sub_le_sub_right h c
  mapsTo x hx := by
    show t' x - c ∈ J
    rw [ht x hx, add_sub_cancel_right]
    exact h.mapsTo hx
  isCompact_inter K hK hKJ := by
    have h1 : N ∩ t' ⁻¹' K = N ∩ t ⁻¹' ((· + c) ⁻¹' K) :=
      Set.ext fun x => and_congr_right fun hx => by rw [mem_preimage, ht x hx]; rfl
    rw [h1]
    refine h.isCompact_inter _ ((Homeomorph.addRight c).isCompact_preimage.2 hK) fun s hs => ?_
    simpa using hKJ hs

/-- **Other times** for a system of products. -/
theorem IsProductSystem.congr_time {κ : Type*} {Ω : Set M} {t t' : κ → M → ℝ} {N : κ → Set M}
    {J : κ → Set ℝ} (h : T.IsProductSystem Ω t N J) {c : κ → ℝ}
    (ht : ∀ k, ∀ x ∈ N k, t' k x = t k x + c k) :
    T.IsProductSystem Ω t' N fun k => (· - c k) ⁻¹' J k where
  isOpen := h.isOpen
  isProduct k := (h.isProduct k).congr_time (ht k)
  mem_or_exists_mem := h.mem_or_exists_mem
  eq_of_mem := h.eq_of_mem
  exists_inter_eq k := by
    obtain ⟨O, hO, e⟩ := h.exists_inter_eq k
    refine ⟨(· - c k) ⁻¹' O, hO.preimage (by fun_prop), e.trans ?_⟩
    exact Set.ext fun x => and_congr_right fun hx => by
      rw [mem_preimage, mem_preimage, mem_preimage, ht k x hx, add_sub_cancel_right]
  isPreconnected k O hO hc hOJ := by
    have h1 : N k ∩ t' k ⁻¹' O = N k ∩ t k ⁻¹' ((· + c k) ⁻¹' O) :=
      Set.ext fun x => and_congr_right fun hx => by rw [mem_preimage, ht k x hx]; rfl
    rw [h1]
    refine h.isPreconnected k _ (hO.preimage (by fun_prop))
      (hc.preimage_mono fun _ _ h => add_le_add_left h (c k)) fun s hs => ?_
    simpa using hOJ hs

end MetricFrame

/-- **Other times** for the terms along the slices. -/
theorem QuaternionBundle.IsSliced.congr_time [FiniteDimensional ℝ E] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {κ : Type*} {Ω : Set M} {t t' : κ → M → ℝ} {N : κ → Set M}
    {Q : (M → FormSpace) → M → FormSpace} (h : F.IsSliced Ω t N Q) {c : κ → ℝ}
    (ht : ∀ k, ∀ x ∈ N k, t' k x = t k x + c k) : F.IsSliced Ω t' N Q :=
  ⟨h.eq_zero, fun k _ _ x hA hB hx hAB => h.eq_of_slice k hA hB hx fun y hy hyt => hAB y hy (by
    rw [ht k y hy, ht k x hx, hyt])⟩

end FurtherProofs.InstantonKnot
